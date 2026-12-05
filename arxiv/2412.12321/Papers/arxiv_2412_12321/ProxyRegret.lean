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

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Epoch Proxy Regret Bound (`lem:balseiro-bound`)

Proves the single-epoch proxy regret bound (`parts/main-result.tex`, Lemma
`\ref{lem:balseiro-bound}`) under standard Lean axioms. Main theorems:
`Papers.arxiv_2412_12321.exists_subgradient_Icc_of_convexOn_lipschitzOnWith`,
`Papers.arxiv_2412_12321.exists_subgradient_epochAuxReg`,
`Papers.arxiv_2412_12321.sum_proxyDualSingle_le_epochProxyOfflineOpt`,
`Papers.arxiv_2412_12321.epochProxyOnlineCost_sub_sum_dual_le`,
`Papers.arxiv_2412_12321.integral_proxyDualSingle_step_le`,
`Papers.arxiv_2412_12321.expected_epochProxyRegret_le`, and
`Papers.arxiv_2412_12321.expected_epochProxyRegret_isBigO`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2412_12321

/-! ### 1D convex Lipschitz subgradient on `[0, 1]` -/

/-- Any convex `L`-Lipschitz function on `[0, 1]` admits a subgradient `s ∈ [-L, L]`. -/
theorem exists_subgradient_Icc_of_convexOn_lipschitzOnWith {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g)
    (hlip : LipschitzOnWith L.toNNReal g (Set.Icc (0 : ℝ) 1)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ Set.Icc (-L) L, ∀ u ∈ Set.Icc (0 : ℝ) 1, g u₀ + s * (u - u₀) ≤ g u := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hslope {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a < b) :
      (g b - g a) / (b - a) ∈ Set.Icc (-L) L := by
    have hd := hlip.dist_le_mul b hb a ha; have hba := sub_pos.mpr hab
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL, abs_of_pos hba] at hd
    rw [Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba, neg_mul]; exact abs_le.mp hd
  rcases eq_or_lt_of_le hu₀.1 with rfl | hu₀_pos
  · let S : Set ℝ := {r | ∃ u ∈ Set.Ioc (0 : ℝ) 1, r = (g u - g 0) / (u - 0)}
    have hS_ne : S.Nonempty := ⟨(g 1 - g 0) / (1 - 0), 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
    have hS_bdd : BddBelow S := ⟨-L, fun _ ⟨u, hu, hr⟩ ↦ hr ▸ (hslope h01 ⟨hu.1.le, hu.2⟩ hu.1).1⟩
    refine ⟨sInf S, ⟨le_csInf hS_ne fun _ ⟨u, hu, hr⟩ ↦ hr ▸ (hslope h01 ⟨hu.1.le, hu.2⟩ hu.1).1,
      (csInf_le hS_bdd ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩).trans
        (hslope h01 ⟨zero_le_one, le_rfl⟩ zero_lt_one).2⟩, fun u hu ↦ ?_⟩
    rcases eq_or_lt_of_le hu.1 with rfl | h <;>
      [simp; linarith [(le_div_iff₀ (sub_pos.mpr h)).mp (csInf_le hS_bdd ⟨u, ⟨h, hu.2⟩, rfl⟩)]]
  · let S : Set ℝ := {r | ∃ u ∈ Set.Ico (0 : ℝ) u₀, r = (g u₀ - g u) / (u₀ - u)}
    have hS_ne : S.Nonempty := ⟨(g u₀ - g 0) / (u₀ - 0), 0, ⟨le_rfl, hu₀_pos⟩, rfl⟩
    have hS_bdd : BddAbove S :=
      ⟨L, fun _ ⟨u, hu, hr⟩ ↦ hr ▸ (hslope ⟨hu.1, hu.2.le.trans hu₀.2⟩ hu₀ hu.2).2⟩
    refine ⟨sSup S, ⟨(hslope h01 hu₀ hu₀_pos).1.trans (le_csSup hS_bdd ⟨0, ⟨le_rfl, hu₀_pos⟩,
      rfl⟩), csSup_le hS_ne fun _ ⟨u, hu, hr⟩ ↦ hr ▸ (hslope ⟨hu.1, hu.2.le.trans hu₀.2⟩ hu₀
      hu.2).2⟩, fun u hu ↦ ?_⟩
    rcases lt_trichotomy u u₀ with h | rfl | h
    · linarith [(div_le_iff₀ (sub_pos.mpr h)).mp (le_csSup hS_bdd ⟨u, ⟨hu.1, h⟩, rfl⟩)]
    · simp
    · linarith [(le_div_iff₀ (sub_pos.mpr h)).mp (csSup_le hS_ne fun _ ⟨x, hx, hr⟩ ↦
        hr ▸ hconv.slope_mono_adjacent ⟨hx.1, hx.2.le.trans hu₀.2⟩ hu hx.2 h)]

/-! ### Coupled epoch auxiliary regularizer, subgradients, and weak duality -/

/-- Auxiliary epoch regularizer aggregating future deviation costs from epoch `k` onward. -/
noncomputable def epochAuxReg {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (k : Fin K)
    (z : Fin m → ℕ) (a : Fin K → Fin m → ℝ) : ℝ :=
  ∑ k' : Fin K with k ≤ k', ((k'.1 + 1 : ℕ) : ℝ) * ∑ i : Fin m, I.devCost k' i ((z i : ℝ) /
    (((k'.1 + 1) * (T / K) : ℕ) : ℝ) + ∑ k'' ∈ Finset.Icc k k', a k'' i / ((k'.1 + 1 : ℕ) : ℝ))
/-- Unfolding formula for `epochAuxReg`. -/
lemma epochAuxReg_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (k : Fin K)
    (z : Fin m → ℕ) (a : Fin K → Fin m → ℝ) : epochAuxReg I T k z a = ∑ k' : Fin K with k ≤ k',
    ((k'.1 + 1 : ℕ) : ℝ) * ∑ i : Fin m, I.devCost k' i ((z i : ℝ) /
      (((k'.1 + 1) * (T / K) : ℕ) : ℝ) +
        ∑ k'' ∈ Finset.Icc k k', a k'' i / ((k'.1 + 1 : ℕ) : ℝ)) := by rfl

/-- Under `z i ≤ k * (T / K)` and `a k'' i ∈ [0, 1]`, `I.devCost` receives `[0, 1]` args. -/
lemma epochAuxReg_arg_mem_Icc {K m T : ℕ} (hM : 0 < T / K) (k : Fin K) {z : Fin m → ℕ}
    (hz : ∀ i, z i ≤ k.1 * (T / K)) {a : Fin K → Fin m → ℝ}
    (ha : ∀ k'' i, k ≤ k'' → a k'' i ∈ Set.Icc (0 : ℝ) 1) {k' : Fin K} (hk' : k ≤ k')
    (i : Fin m) : ((z i : ℝ) / (((k'.1 + 1) * (T / K) : ℕ) : ℝ) +
      ∑ k'' ∈ Finset.Icc k k', a k'' i / ((k'.1 + 1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hMpos : (0 : ℝ) < ((T / K : ℕ) : ℝ) := by exact_mod_cast hM
  have hk'pos : (0 : ℝ) < ((k'.1 + 1 : ℕ) : ℝ) := by positivity
  refine ⟨add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.sum_nonneg
    fun _ hm ↦ div_nonneg (ha _ i (Finset.mem_Icc.mp hm).1).1 hk'pos.le), ?_⟩
  have hz_le : (z i : ℝ) / (((k'.1 + 1) * (T / K) : ℕ) : ℝ) ≤ (k.1 : ℝ) / ((k'.1 + 1 : ℕ) : ℝ) :=
    by rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hk'pos hMpos) hk'pos]
       nlinarith [(by exact_mod_cast hz i : (z i : ℝ) ≤ (k.1 : ℝ) * ((T / K : ℕ) : ℝ))]
  have hcard : (Finset.Icc k k').card ≤ k'.1 + 1 - k.1 := by
    rw [← Nat.card_Icc, ← Finset.card_image_of_injective _ Fin.val_injective]
    exact Finset.card_le_card fun _ hx ↦ let ⟨_, hy, h⟩ := Finset.mem_image.mp hx
      h ▸ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1, (Finset.mem_Icc.mp hy).2⟩
  have ha_le : (∑ k'' ∈ Finset.Icc k k', a k'' i / ((k'.1 + 1 : ℕ) : ℝ)) ≤
      ((k'.1 + 1 - k.1 : ℕ) : ℝ) / ((k'.1 + 1 : ℕ) : ℝ) := ((Finset.sum_le_sum fun _ hm ↦
    div_le_div_of_nonneg_right (ha _ i (Finset.mem_Icc.mp hm).1).2 hk'pos.le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div])).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hcard) hk'pos.le)
  linarith [show (k.1 : ℝ) / ((k'.1 + 1 : ℕ) : ℝ) + ((k'.1 + 1 - k.1 : ℕ) : ℝ) /
    ((k'.1 + 1 : ℕ) : ℝ) = 1 by rw [← add_div, show (k.1 : ℝ) + ((k'.1 + 1 - k.1 : ℕ) : ℝ) =
      ((k'.1 + 1 : ℕ) : ℝ) from by exact_mod_cast Nat.add_sub_cancel' (Nat.le_succ_of_le hk'),
      div_self hk'pos.ne']]

/-- Existence of a bounded dual subgradient matrix `μStar` for `epochAuxReg` at `a₀`. -/
theorem exists_subgradient_epochAuxReg {K n m T : ℕ} (I : AllocationInstance K n m)
    (hM : 0 < T / K) (k : Fin K) {z : Fin m → ℕ} (hz : ∀ i, z i ≤ k.1 * (T / K))
    {a₀ : Fin K → Fin m → ℝ} (ha₀ : ∀ k' i, k ≤ k' → a₀ k' i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ μStar : Fin K → Fin m → ℝ, (∀ k' i, |μStar k' i| ≤ (K : ℝ) * I.lipschitzBound) ∧
      ∀ a : Fin K → Fin m → ℝ, (∀ k' i, k ≤ k' → a k' i ∈ Set.Icc (0 : ℝ) 1) →
        epochAuxReg I T k z a₀ + ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, μStar k' i * a₀ k' i ≤
          epochAuxReg I T k z a + ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, μStar k' i * a k' i := by
  let arg : (Fin K → Fin m → ℝ) → Fin K → Fin m → ℝ := fun a k' i ↦ (z i : ℝ) /
    (((k'.1 + 1) * (T / K) : ℕ) : ℝ) + ∑ k'' ∈ Finset.Icc k k', a k'' i / ((k'.1 + 1 : ℕ) : ℝ)
  choose s hs_mem hs_ineq using fun k' i ↦ show ∃ s ∈ Set.Icc (-I.lipschitzBound)
      I.lipschitzBound, k ≤ k' → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      I.devCost k' i (arg a₀ k' i) + s * (u - arg a₀ k' i) ≤ I.devCost k' i u by
    by_cases hk' : k ≤ k'
    · obtain ⟨s, hs, h⟩ := exists_subgradient_Icc_of_convexOn_lipschitzOnWith
        I.lipschitzBound_nonneg (I.devCost_convex k' i) (I.devCost_lipschitz k' i)
        (epochAuxReg_arg_mem_Icc hM k hz ha₀ hk' i); exact ⟨s, hs, fun _ ↦ h⟩
    · exact ⟨0, ⟨neg_nonpos.mpr I.lipschitzBound_nonneg, I.lipschitzBound_nonneg⟩,
        fun h ↦ absurd h hk'⟩
  let μStar : Fin K → Fin m → ℝ := fun k'' i ↦
    if k ≤ k'' then -∑ k' : Fin K with k'' ≤ k', s k' i else 0
  refine ⟨μStar, fun k'' i ↦ ?_, fun a ha ↦ ?_⟩
  · dsimp only [μStar]; split_ifs
    · rw [abs_neg]; refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
        fun k' _ ↦ abs_le.mpr (hs_mem k' i)).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin K))
        I.lipschitzBound_nonneg
    · rw [abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) I.lipschitzBound_nonneg
  · have hsum : epochAuxReg I T k z a₀ + ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, s k' i *
          ∑ k'' ∈ Finset.Icc k k', (a k'' i - a₀ k'' i) ≤ epochAuxReg I T k z a := by
      simp only [epochAuxReg_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k' hk' ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hk'pos : (0 : ℝ) < ((k'.1 + 1 : ℕ) : ℝ) := by positivity
      have hdiff : ((k'.1 + 1 : ℕ) : ℝ) * (arg a k' i - arg a₀ k' i) = ∑ k'' ∈ Finset.Icc k k',
          (a k'' i - a₀ k'' i) := by simp only [arg, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib, Finset.mul_sum, ← sub_div, mul_div_cancel₀ _ hk'pos.ne']
      linarith [mul_le_mul_of_nonneg_left (hs_ineq k' i (Finset.mem_filter.mp hk').2 (arg a k' i)
        (epochAuxReg_arg_mem_Icc hM k hz ha (Finset.mem_filter.mp hk').2 i)) hk'pos.le,
        show ((k'.1 + 1 : ℕ) : ℝ) * (s k' i * (arg a k' i - arg a₀ k' i)) = s k' i *
          ∑ k'' ∈ Finset.Icc k k', (a k'' i - a₀ k'' i) by rw [← hdiff]; ring]
    have hswap : (∑ k' : Fin K with k ≤ k', ∑ i : Fin m, s k' i * ∑ k'' ∈ Finset.Icc k k',
          (a k'' i - a₀ k'' i)) = (∑ k'' : Fin K with k ≤ k'', ∑ i : Fin m, μStar k'' i *
          a₀ k'' i) - ∑ k'' : Fin K with k ≤ k'', ∑ i : Fin m, μStar k'' i * a k'' i := by
      rw [Finset.sum_comm]; simp only [← Finset.sum_sub_distrib]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      have hrewrite :
          (∑ k' : Fin K, if k ≤ k' then
            ∑ k'' ∈ Finset.Icc k k', s k' i * (a k'' i - a₀ k'' i) else 0) =
          ∑ k' : Fin K, ∑ k'' : Fin K,
            if k ≤ k'' then if k'' ≤ k' then s k' i * (a k'' i - a₀ k'' i) else 0 else 0 := by
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        have h1 :
            (if k ≤ k' then ∑ k'' ∈ Finset.Icc k k', s k' i * (a k'' i - a₀ k'' i) else 0) =
            ∑ k'' : Fin K, if k ≤ k'' ∧ k'' ≤ k' then s k' i * (a k'' i - a₀ k'' i) else 0 := by
          by_cases hk' : k ≤ k'
          · simp only [hk', ↓reduceIte, ← Finset.sum_filter]
            refine Finset.sum_congr (by ext x; simp [Finset.mem_Icc]) fun _ _ ↦ rfl
          · simp only [hk', ↓reduceIte]
            exact (Finset.sum_eq_zero fun _ _ ↦
              ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2) hk').symm
        rw [h1]
        refine Finset.sum_congr rfl fun k'' _ ↦ ?_
        by_cases ha1 : k ≤ k'' <;> by_cases ha2 : k'' ≤ k' <;> simp [ha1, ha2]
      rw [hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k'' _ ↦ ?_
      by_cases hk'' : k ≤ k''
      · simp only [hk'', ↓reduceIte, μStar, Finset.sum_filter]
        rw [show (-∑ k' : Fin K, if k'' ≤ k' then s k' i else 0) * a₀ k'' i -
            (-∑ k' : Fin K, if k'' ≤ k' then s k' i else 0) * a k'' i =
            (∑ k' : Fin K, if k'' ≤ k' then s k' i else 0) * (a k'' i - a₀ k'' i) by ring,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun k' _ ↦ by by_cases h : k'' ≤ k' <;> simp [h]
      · simp [hk'']
    linarith

/-- Single-period Lagrangian dual value at arrival type `j` and shadow price matrix `μ`. -/
noncomputable def proxyDualSingle {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (k : Fin K)
    (z : Fin m → ℕ) (j : Fin n) (μ : Fin K → Fin m → ℝ) : ℝ :=
  (∑ k' : Fin K with k ≤ k', sInf ((fun x : Fin m → ℕ ↦ ∑ i : Fin m,
    (x i : ℝ) * (I.cost j i - μ k' i)) '' {x | IsFeasibleAssign I.allowed j x})) +
  sInf ((fun a : Fin K → Fin m → ℝ ↦ epochAuxReg I T k z a + ∑ k' : Fin K with k ≤ k',
    ∑ i : Fin m, μ k' i * a k' i) '' {a | ∀ k' i, a k' i ∈ Set.Icc (0 : ℝ) 1})
/-- Unfolding formula for `proxyDualSingle`. -/
lemma proxyDualSingle_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (k : Fin K)
    (z : Fin m → ℕ) (j : Fin n) (μ : Fin K → Fin m → ℝ) : proxyDualSingle I T k z j μ =
    (∑ k' : Fin K with k ≤ k', sInf ((fun x : Fin m → ℕ ↦ ∑ i : Fin m, (x i : ℝ) *
      (I.cost j i - μ k' i)) '' {x | IsFeasibleAssign I.allowed j x})) +
      sInf ((fun a : Fin K → Fin m → ℝ ↦ epochAuxReg I T k z a + ∑ k' : Fin K with k ≤ k',
        ∑ i : Fin m, μ k' i * a k' i) '' {a | ∀ k' i, a k' i ∈ Set.Icc (0 : ℝ) 1}) := by rfl

/-- Online cumulative proxy cost over epoch `k`. -/
noncomputable def epochProxyOnlineCost {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) (ω_k : Fin (T / K) → Fin n) (z : Fin m → ℕ)
    (xtilde : Fin (T / K) → Fin K → Fin m → ℕ) : ℝ :=
  (∑ s : Fin (T / K), ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, I.cost (ω_k s) i *
    (xtilde s k' i : ℝ)) + ((T / K : ℕ) : ℝ) * epochAuxReg I T k z (fun k' i ↦
      (∑ s : Fin (T / K), (xtilde s k' i : ℝ)) / ((T / K : ℕ) : ℝ))
/-- Unfolding formula for `epochProxyOnlineCost`. -/
lemma epochProxyOnlineCost_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (k : Fin K)
    (ω_k : Fin (T / K) → Fin n) (z : Fin m → ℕ) (xtilde : Fin (T / K) → Fin K → Fin m → ℕ) :
    epochProxyOnlineCost I T k ω_k z xtilde = (∑ s : Fin (T / K), ∑ k' : Fin K with k ≤ k',
      ∑ i : Fin m, I.cost (ω_k s) i * (xtilde s k' i : ℝ)) + ((T / K : ℕ) : ℝ) *
      epochAuxReg I T k z (fun k' i ↦ (∑ s : Fin (T / K), (xtilde s k' i : ℝ)) /
        ((T / K : ℕ) : ℝ)) := by rfl

/-- Feasibility of an epoch-`k` proxy offline assignment plan `Z`. -/
def IsFeasibleEpochProxyPlan {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (k : Fin K)
    (ω_k : Fin (T / K) → Fin n) (Z : Fin K → Fin n → Fin m → ℕ) : Prop :=
  (∀ k' : Fin K, k ≤ k' → ∀ j : Fin n,
    ∑ i : Fin m, Z k' j i ≤ (Finset.univ.filter (fun s : Fin (T / K) ↦ ω_k s = j)).card) ∧
    (∀ k' : Fin K, k ≤ k' → ∀ j : Fin n, ∀ i : Fin m, i ∉ I.allowed j → Z k' j i = 0)
/-- Characterization of `IsFeasibleEpochProxyPlan`. -/
@[simp] lemma isFeasibleEpochProxyPlan_iff {K n m : ℕ} {I : AllocationInstance K n m} {T : ℕ}
    {k : Fin K} {ω_k : Fin (T / K) → Fin n} {Z : Fin K → Fin n → Fin m → ℕ} :
    IsFeasibleEpochProxyPlan I T k ω_k Z ↔ (∀ k' : Fin K, k ≤ k' → ∀ j : Fin n,
      ∑ i : Fin m, Z k' j i ≤ (Finset.univ.filter (fun s : Fin (T / K) ↦ ω_k s = j)).card) ∧
        (∀ k' : Fin K, k ≤ k' → ∀ j : Fin n, ∀ i : Fin m,
          i ∉ I.allowed j → Z k' j i = 0) := by rfl

/-- The zero plan is always a feasible epoch-`k` proxy offline plan. -/
lemma isFeasibleEpochProxyPlan_zero {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) (ω_k : Fin (T / K) → Fin n) : IsFeasibleEpochProxyPlan I T k ω_k 0 := by simp

/-- Cost of an epoch-`k` proxy offline assignment plan `Z`. -/
noncomputable def epochProxyOfflinePlanCost {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) (z : Fin m → ℕ) (Z : Fin K → Fin n → Fin m → ℕ) : ℝ :=
  (∑ k' : Fin K with k ≤ k', ∑ j : Fin n, ∑ i : Fin m, I.cost j i * (Z k' j i : ℝ)) +
    ((T / K : ℕ) : ℝ) * epochAuxReg I T k z
      (fun k' i ↦ (∑ j : Fin n, (Z k' j i : ℝ)) / ((T / K : ℕ) : ℝ))
/-- Unfolding formula for `epochProxyOfflinePlanCost`. -/
lemma epochProxyOfflinePlanCost_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) (z : Fin m → ℕ) (Z : Fin K → Fin n → Fin m → ℕ) :
    epochProxyOfflinePlanCost I T k z Z = (∑ k' : Fin K with k ≤ k', ∑ j : Fin n, ∑ i : Fin m,
      I.cost j i * (Z k' j i : ℝ)) + ((T / K : ℕ) : ℝ) * epochAuxReg I T k z
      (fun k' i ↦ (∑ j : Fin n, (Z k' j i : ℝ)) / ((T / K : ℕ) : ℝ)) := by rfl

/-- Epoch-`k` proxy offline optimum `Ṽ_k^{off}[ω_k | z]`. -/
noncomputable def epochProxyOfflineOpt {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) (ω_k : Fin (T / K) → Fin n) (z : Fin m → ℕ) : ℝ :=
  sInf (epochProxyOfflinePlanCost I T k z '' {Z | IsFeasibleEpochProxyPlan I T k ω_k Z})
/-- Unfolding formula for `epochProxyOfflineOpt`. -/
lemma epochProxyOfflineOpt_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (k : Fin K)
    (ω_k : Fin (T / K) → Fin n) (z : Fin m → ℕ) : epochProxyOfflineOpt I T k ω_k z =
    sInf (epochProxyOfflinePlanCost I T k z ''
      {Z | IsFeasibleEpochProxyPlan I T k ω_k Z}) := by rfl

private lemma bddBelow_epochProxyOfflinePlanCost {K n m : ℕ} (I : AllocationInstance K n m)
    (T : ℕ) (k : Fin K) (ω_k : Fin (T / K) → Fin n) (z : Fin m → ℕ) : BddBelow
    (epochProxyOfflinePlanCost I T k z '' {Z | IsFeasibleEpochProxyPlan I T k ω_k Z}) := by
  have hfin : ({Z : Fin K → Fin n → Fin m → ℕ | IsFeasibleEpochProxyPlan I T k ω_k Z ∧
      ∀ k' j i, ¬ k ≤ k' → Z k' j i = 0}).Finite := (Set.Finite.pi' fun _ ↦ Set.Finite.pi'
    fun _ ↦ Set.Finite.pi' fun _ ↦ Set.finite_Iic (T / K)).subset fun Z hZ k' j i ↦ by
    by_cases hk' : k ≤ k'
    · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        ((hZ.1.1 k' hk' j).trans ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)))
    · simp [hZ.2 k' j i hk']
  refine (hfin.image (epochProxyOfflinePlanCost I T k z)).bddBelow.mono fun y hy ↦ ?_
  rcases hy with ⟨Z, hZ, rfl⟩
  refine ⟨fun k' j i ↦ if k ≤ k' then Z k' j i else 0, ⟨⟨fun k' hk' j ↦ by
    simpa [hk'] using hZ.1 k' hk' j, fun k' hk' j i hi ↦ by
      simpa [hk'] using hZ.2 k' hk' j i hi⟩, fun k' j i hk' ↦ by simp [hk']⟩, ?_⟩
  simp only [epochProxyOfflinePlanCost_def, epochAuxReg_def]; congr 1
  · exact Finset.sum_congr rfl fun k' hk' ↦ by simp [(Finset.mem_filter.mp hk').2]
  · refine congrArg _ <| Finset.sum_congr rfl fun k' hk' ↦ congrArg _ <|
      Finset.sum_congr rfl fun i _ ↦ congrArg (I.devCost k' i) ?_
    refine congrArg _ <| Finset.sum_congr rfl fun k'' hk'' ↦ ?_
    simp [(Finset.mem_Icc.mp hk'').1]

/-- Any feasible epoch-`k` proxy offline plan has cost at least `epochProxyOfflineOpt`. -/
lemma epochProxyOfflineOpt_le_of_isFeasibleEpochProxyPlan {K n m : ℕ}
    (I : AllocationInstance K n m) (T : ℕ) (k : Fin K) (ω_k : Fin (T / K) → Fin n)
    (z : Fin m → ℕ) {Z : Fin K → Fin n → Fin m → ℕ}
    (hZ : IsFeasibleEpochProxyPlan I T k ω_k Z) :
    epochProxyOfflineOpt I T k ω_k z ≤ epochProxyOfflinePlanCost I T k z Z :=
  epochProxyOfflineOpt_def I T k ω_k z ▸
    csInf_le (bddBelow_epochProxyOfflinePlanCost I T k ω_k z) ⟨Z, hZ, rfl⟩

/-- Any feasible sequence of epoch proxy assignments induces an equal-cost offline plan. -/
lemma epochProxyOfflineOpt_le_epochProxyOnlineCost {K n m : ℕ} (I : AllocationInstance K n m)
    (T : ℕ) (k : Fin K) (ω_k : Fin (T / K) → Fin n) (z : Fin m → ℕ)
    {xtilde : Fin (T / K) → Fin K → Fin m → ℕ} (hx : ∀ s : Fin (T / K), ∀ k' : Fin K,
      k ≤ k' → IsFeasibleAssign I.allowed (ω_k s) (xtilde s k')) :
    epochProxyOfflineOpt I T k ω_k z ≤ epochProxyOnlineCost I T k ω_k z xtilde := by
  let Z : Fin K → Fin n → Fin m → ℕ := fun k' j i ↦
    ∑ s ∈ Finset.univ.filter (fun s : Fin (T / K) ↦ ω_k s = j), xtilde s k' i
  have hZ_feas : IsFeasibleEpochProxyPlan I T k ω_k Z := by
    refine ⟨fun k' hk' j ↦ ?_, fun k' hk' j i hi ↦ Finset.sum_eq_zero fun s hs ↦
      (isFeasibleAssign_iff.mp (hx s k' hk')).2 i ((Finset.mem_filter.mp hs).2 ▸ hi)⟩
    dsimp only [Z]; rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun s _ ↦ (isFeasibleAssign_iff.mp (hx s k' hk')).1).trans_eq
      (by simp)
  refine (epochProxyOfflineOpt_le_of_isFeasibleEpochProxyPlan I T k ω_k z hZ_feas).trans_eq ?_
  rw [epochProxyOfflinePlanCost_def, epochProxyOnlineCost_def]; congr 1
  · refine (Finset.sum_congr rfl fun k' _ ↦ ?_).trans Finset.sum_comm
    simp only [Z, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]; rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_comm]; simp).trans Finset.sum_comm
  · congr 2; ext k' i; congr 1; simp only [Z, Nat.cast_sum, Finset.sum_filter]
    rw [Finset.sum_comm]; simp

/-- Weak duality for epoch `k` against any feasible epoch-`k` proxy offline plan `Z`. -/
theorem sum_proxyDualSingle_le_epochProxyOfflinePlanCost {K n m T : ℕ}
    (I : AllocationInstance K n m) (hM : 0 < T / K) (k : Fin K) (ω_k : Fin (T / K) → Fin n)
    {z : Fin m → ℕ} (hz : ∀ i, z i ≤ k.1 * (T / K)) (μ : Fin K → Fin m → ℝ)
    {Z : Fin K → Fin n → Fin m → ℕ} (hZ : IsFeasibleEpochProxyPlan I T k ω_k Z) :
    (∑ s : Fin (T / K), proxyDualSingle I T k z (ω_k s) μ) ≤
      epochProxyOfflinePlanCost I T k z Z := by
  classical
  have hMpos : (0 : ℝ) < ((T / K : ℕ) : ℝ) := by exact_mod_cast hM
  let q : Fin K → Fin n → ℝ := fun k' j ↦ sInf ((fun x : Fin m → ℕ ↦ ∑ i : Fin m,
    (x i : ℝ) * (I.cost j i - μ k' i)) '' {x | IsFeasibleAssign I.allowed j x})
  let ψ : ℝ := sInf ((fun a : Fin K → Fin m → ℝ ↦ epochAuxReg I T k z a +
    ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, μ k' i * a k' i) ''
    {a | ∀ k' i, a k' i ∈ Set.Icc (0 : ℝ) 1})
  have hdual_eq : (∑ s : Fin (T / K), proxyDualSingle I T k z (ω_k s) μ) =
      (∑ k' : Fin K with k ≤ k', ∑ j : Fin n, ((Finset.univ.filter
        (fun s : Fin (T / K) ↦ ω_k s = j)).card : ℝ) * q k' j) + ((T / K : ℕ) : ℝ) * ψ := by
    simp only [proxyDualSingle_def, q, ψ, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_; rw [Finset.sum_congr rfl fun s _ ↦ (by simp :
      q k' (ω_k s) = ∑ j : Fin n, if ω_k s = j then q k' j else 0), Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpart1 : (∑ k' : Fin K with k ≤ k', ∑ j : Fin n, ((Finset.univ.filter
        (fun s : Fin (T / K) ↦ ω_k s = j)).card : ℝ) * q k' j) ≤
      (∑ k' : Fin K with k ≤ k', ∑ j : Fin n, ∑ i : Fin m, I.cost j i * (Z k' j i : ℝ)) -
      ∑ k' : Fin K with k ≤ k', ∑ j : Fin n, ∑ i : Fin m, (Z k' j i : ℝ) * μ k' i := by
    refine ((Finset.sum_le_sum (g := fun k' ↦ ∑ j : Fin n, ∑ i : Fin m, (Z k' j i : ℝ) *
        (I.cost j i - μ k' i)) fun k' hk' ↦ Finset.sum_le_sum fun j _ ↦ ?_)).trans_eq ?_
    · have hb : BddBelow ((fun x : Fin m → ℕ ↦ ∑ i : Fin m, (x i : ℝ) *
        (I.cost j i - μ k' i)) '' {x | IsFeasibleAssign I.allowed j x}) :=
        ((finite_isFeasibleAssign I.allowed j).image _).bddBelow
      have hk'le := (Finset.mem_filter.mp hk').2
      refine (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr (hZ.1 k' hk'le j))
        (csInf_le hb ⟨0, isFeasibleAssign_zero I.allowed j, by simp⟩ : q k' j ≤ 0)).trans ?_
      rw [Nat.cast_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ I.allowed j
      · exact mul_le_mul_of_nonneg_left (csInf_le hb ⟨fun i' ↦ if i' = i then 1 else 0,
          isFeasibleAssign_single hi, by simp⟩) (Nat.cast_nonneg _)
      · rw [hZ.2 k' hk'le j i hi]; simp
    · simp only [mul_sub, Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let aZ : Fin K → Fin m → ℝ := fun k' i ↦
    if k ≤ k' then (∑ j : Fin n, (Z k' j i : ℝ)) / ((T / K : ℕ) : ℝ) else 0
  have haZ_mem (k' : Fin K) (i : Fin m) : aZ k' i ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [aZ]; split_ifs with hk'
    · refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hMpos.le,
        (div_le_one hMpos).mpr ?_⟩
      have hcard : ∑ j : Fin n, (Finset.univ.filter (fun s : Fin (T / K) ↦ ω_k s = j)).card =
          T / K := by simp only [Finset.card_filter]; rw [Finset.sum_comm]; simp
      exact_mod_cast (Finset.sum_le_sum fun j _ ↦ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans (hZ.1 k' hk' j)).trans_eq hcard
    · exact ⟨le_rfl, zero_le_one⟩
  have hbdd_a : BddBelow ((fun a : Fin K → Fin m → ℝ ↦ epochAuxReg I T k z a +
      ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, μ k' i * a k' i) ''
      {a | ∀ k' i, a k' i ∈ Set.Icc (0 : ℝ) 1}) := by
    refine ⟨-∑ k' : Fin K with k ≤ k', ∑ i : Fin m, |μ k' i|, fun _ ⟨a, ha, h⟩ ↦ h ▸ ?_⟩
    have hreg : 0 ≤ epochAuxReg I T k z a := Finset.sum_nonneg fun k' hk' ↦ mul_nonneg
      (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ I.devCost_nonneg k' i _
        (epochAuxReg_arg_mem_Icc hM k hz (fun k'' i _ ↦ ha k'' i) (Finset.mem_filter.mp hk').2 i))
    have hlin := Finset.sum_le_sum (s := Finset.univ.filter fun k' : Fin K ↦ k ≤ k') fun k' _ ↦
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦ show -|μ k' i| ≤
        μ k' i * a k' i by
      nlinarith [(ha k' i).1, (ha k' i).2, neg_abs_le (μ k' i), abs_nonneg (μ k' i)]
    simp only [Finset.sum_neg_distrib] at hlin; linarith
  have hpart2 : ((T / K : ℕ) : ℝ) * ψ ≤ ((T / K : ℕ) : ℝ) * epochAuxReg I T k z
        (fun k' i ↦ (∑ j : Fin n, (Z k' j i : ℝ)) / ((T / K : ℕ) : ℝ)) +
      ∑ k' : Fin K with k ≤ k', ∑ j : Fin n, ∑ i : Fin m, (Z k' j i : ℝ) * μ k' i := by
    have hmul := mul_le_mul_of_nonneg_left (csInf_le hbdd_a ⟨aZ, haZ_mem, rfl⟩ : ψ ≤ _) hMpos.le
    rw [mul_add, show epochAuxReg I T k z aZ = epochAuxReg I T k z
      (fun k' i ↦ (∑ j : Fin n, (Z k' j i : ℝ)) / ((T / K : ℕ) : ℝ)) from by
        simp only [epochAuxReg_def]; exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ <|
          Finset.sum_congr rfl fun _ _ ↦ congrArg _ <| congrArg _ <| Finset.sum_congr rfl
            fun _ hk'' ↦ by simp [aZ, (Finset.mem_Icc.mp hk'').1]] at hmul
    have hlin : ((T / K : ℕ) : ℝ) * (∑ k' : Fin K with k ≤ k', ∑ i : Fin m, μ k' i * aZ k' i) =
        ∑ k' : Fin K with k ≤ k', ∑ j : Fin n, ∑ i : Fin m, (Z k' j i : ℝ) * μ k' i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' hk' ↦ ?_; rw [Finset.mul_sum,
        Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [aZ,
        (Finset.mem_filter.mp hk').2, ↓reduceIte]; rw [mul_left_comm, mul_div_cancel₀ _ hMpos.ne',
        mul_comm, Finset.sum_mul]
    linarith
  rw [hdual_eq, epochProxyOfflinePlanCost_def]; linarith

/-- Weak duality against the epoch-`k` proxy offline optimum. -/
theorem sum_proxyDualSingle_le_epochProxyOfflineOpt {K n m T : ℕ}
    (I : AllocationInstance K n m) (hM : 0 < T / K) (k : Fin K) (ω_k : Fin (T / K) → Fin n)
    {z : Fin m → ℕ} (hz : ∀ i, z i ≤ k.1 * (T / K)) (μ : Fin K → Fin m → ℝ) :
    (∑ s : Fin (T / K), proxyDualSingle I T k z (ω_k s) μ) ≤ epochProxyOfflineOpt I T k ω_k z :=
  (epochProxyOfflineOpt_def I T k ω_k z).symm ▸ le_csInf ⟨epochProxyOfflinePlanCost I T k z 0,
    0, isFeasibleEpochProxyPlan_zero I T k ω_k, rfl⟩ fun _ ⟨_, hZ, h⟩ ↦
      h ▸ sum_proxyDualSingle_le_epochProxyOfflinePlanCost I hM k ω_k hz μ hZ

/-! ### Pathwise OGD telescoping inequality -/

/-- Causal single-epoch proxy OGD trajectory on `T / K` steps starting from `μInit`. -/
def IsEpochProxyOGDTraj {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (k : Fin K)
    (ω_k : Fin (T / K) → Fin n) (z : Fin m → ℕ) (μInit : Fin K → Fin m → ℝ) (η : ℝ)
    (xtilde : Fin (T / K) → Fin K → Fin m → ℕ) (a : Fin (T / K) → Fin K → Fin m → ℝ)
    (μ : Fin (T / K + 1) → Fin K → Fin m → ℝ) : Prop :=
  (∀ k' : Fin K, k ≤ k' → ∀ i : Fin m, μ 0 k' i = μInit k' i) ∧
    (∀ s : Fin (T / K), ∀ k' : Fin K, k ≤ k' → IsFeasibleAssign I.allowed (ω_k s) (xtilde s k') ∧
      IsMinOn (fun x : Fin m → ℕ ↦ ∑ i : Fin m, (x i : ℝ) * (I.cost (ω_k s) i -
        μ s.castSucc k' i)) {x | IsFeasibleAssign I.allowed (ω_k s) x} (xtilde s k')) ∧
    (∀ s : Fin (T / K), (∀ k' i, a s k' i ∈ Set.Icc (0 : ℝ) 1) ∧ IsMinOn
      (fun b : Fin K → Fin m → ℝ ↦ epochAuxReg I T k z b + ∑ k' : Fin K with k ≤ k', ∑ i : Fin m,
        μ s.castSucc k' i * b k' i) {b | ∀ k' i, b k' i ∈ Set.Icc (0 : ℝ) 1} (a s)) ∧
    (∀ s : Fin (T / K), ∀ k' : Fin K, k ≤ k' → ∀ i : Fin m,
      μ s.succ k' i = μ s.castSucc k' i + η * (a s k' i - (xtilde s k' i : ℝ)))

/-- Characterization of `IsEpochProxyOGDTraj`. -/
@[simp] lemma isEpochProxyOGDTraj_iff {K n m : ℕ} {I : AllocationInstance K n m} {T : ℕ}
    {k : Fin K} {ω_k : Fin (T / K) → Fin n} {z : Fin m → ℕ} {μInit : Fin K → Fin m → ℝ} {η : ℝ}
    {xtilde : Fin (T / K) → Fin K → Fin m → ℕ} {a : Fin (T / K) → Fin K → Fin m → ℝ}
    {μ : Fin (T / K + 1) → Fin K → Fin m → ℝ} :
    IsEpochProxyOGDTraj I T k ω_k z μInit η xtilde a μ ↔
      (∀ k' : Fin K, k ≤ k' → ∀ i : Fin m, μ 0 k' i = μInit k' i) ∧ (∀ s : Fin (T / K),
        ∀ k' : Fin K, k ≤ k' → IsFeasibleAssign I.allowed (ω_k s) (xtilde s k') ∧ IsMinOn
          (fun x : Fin m → ℕ ↦ ∑ i : Fin m, (x i : ℝ) * (I.cost (ω_k s) i - μ s.castSucc k' i))
          {x | IsFeasibleAssign I.allowed (ω_k s) x} (xtilde s k')) ∧ (∀ s : Fin (T / K),
        (∀ k' i, a s k' i ∈ Set.Icc (0 : ℝ) 1) ∧ IsMinOn (fun b : Fin K → Fin m → ℝ ↦
          epochAuxReg I T k z b + ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, μ s.castSucc k' i *
            b k' i) {b | ∀ k' i, b k' i ∈ Set.Icc (0 : ℝ) 1} (a s)) ∧ (∀ s : Fin (T / K),
        ∀ k' : Fin K, k ≤ k' → ∀ i : Fin m,
          μ s.succ k' i = μ s.castSucc k' i + η * (a s k' i - (xtilde s k' i : ℝ))) := by rfl

private lemma sInf_image_eq_of_isMinOn {α : Type*} {f : α → ℝ} {S : Set α} {x₀ : α}
    (hx₀ : x₀ ∈ S) (hmin : IsMinOn f S x₀) : sInf (f '' S) = f x₀ :=
  le_antisymm (csInf_le ⟨f x₀, fun _ ⟨_, hy, h⟩ ↦ h ▸ hmin hy⟩ ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ fun _ ⟨_, hy, h⟩ ↦ h ▸ hmin hy)

private lemma sum_fin_sub_succ {M : ℕ} (f : Fin (M + 1) → ℝ) :
    (∑ s : Fin M, (f s.castSucc - f s.succ)) = f 0 - f (Fin.last M) := by
  induction M with | zero => simp | succ M ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]; rw [ih (fun i ↦ f i.castSucc)]; simp

private lemma ogd_coord_bound {M : ℕ} {η : ℝ} (hη : 0 < η) (μInit μStar : ℝ)
    (μ : Fin (M + 1) → ℝ) (a x : Fin M → ℝ) (h0 : μ 0 = μInit)
    (ha : ∀ s, a s ∈ Set.Icc (0 : ℝ) 1) (hx : ∀ s, x s ∈ Set.Icc (0 : ℝ) 1)
    (hupd : ∀ s : Fin M, μ s.succ = μ s.castSucc + η * (a s - x s)) :
    (∑ s : Fin M, (μStar - μ s.castSucc) * (a s - x s)) ≤
      (μInit - μStar) ^ 2 / (2 * η) + (η / 2) * (M : ℝ) := by
  refine (Finset.sum_le_sum (g := fun s ↦ ((μ s.castSucc - μStar) ^ 2 -
      (μ s.succ - μStar) ^ 2) / (2 * η) + (η / 2)) fun s _ ↦ ?_).trans ?_
  · have hd : (a s - x s) ^ 2 ≤ 1 := by nlinarith [(ha s).1, (ha s).2, (hx s).1, (hx s).2]
    rw [show (μStar - μ s.castSucc) * (a s - x s) = ((μ s.castSucc - μStar) ^ 2 -
        (μ s.succ - μStar) ^ 2) / (2 * η) + (η / 2) * (a s - x s) ^ 2 from by
      rw [hupd s]; field_simp [hη.ne']; ring]
    linarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ η / 2)]
  · rw [Finset.sum_add_distrib, ← Finset.sum_div, sum_fin_sub_succ (fun s ↦ (μ s - μStar) ^ 2),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (M : ℝ), h0]
    linarith [div_le_div_of_nonneg_right (sub_le_self ((μInit - μStar) ^ 2)
      (sq_nonneg (μ (Fin.last M) - μStar))) (by positivity : 0 ≤ 2 * η)]

/-- Pathwise OGD telescoping inequality yielding a bounded subgradient `μStar`. -/
theorem epochProxyOnlineCost_sub_sum_dual_le {K n m T : ℕ} (I : AllocationInstance K n m)
    (hM : 0 < T / K) (k : Fin K) (ω_k : Fin (T / K) → Fin n) {z : Fin m → ℕ}
    (hz : ∀ i, z i ≤ k.1 * (T / K)) (μInit : Fin K → Fin m → ℝ) {η : ℝ} (hη : 0 < η)
    {xtilde : Fin (T / K) → Fin K → Fin m → ℕ} {a : Fin (T / K) → Fin K → Fin m → ℝ}
    {μ : Fin (T / K + 1) → Fin K → Fin m → ℝ}
    (htraj : IsEpochProxyOGDTraj I T k ω_k z μInit η xtilde a μ) :
    ∃ μStar : Fin K → Fin m → ℝ, (∀ k' i, |μStar k' i| ≤ (K : ℝ) * I.lipschitzBound) ∧
      epochProxyOnlineCost I T k ω_k z xtilde -
          ∑ s : Fin (T / K), proxyDualSingle I T k z (ω_k s) (μ s.castSucc) ≤
        (∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i - μStar k' i) ^ 2) / (2 * η) +
          (η / 2) * ((T / K : ℕ) : ℝ) * ((K : ℝ) * (m : ℝ)) := by
  have hMpos : (0 : ℝ) < ((T / K : ℕ) : ℝ) := by exact_mod_cast hM
  let xbar : Fin K → Fin m → ℝ := fun k' i ↦
    (∑ s : Fin (T / K), (xtilde s k' i : ℝ)) / ((T / K : ℕ) : ℝ)
  have hxbar_mem (k' : Fin K) (i : Fin m) (hk' : k ≤ k') : xbar k' i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hMpos.le, (div_le_one hMpos).mpr
      ((Finset.sum_le_sum fun s _ ↦ Nat.cast_le_one.mpr
        ((htraj.2.1 s k' hk').1.le_one i)).trans_eq (by simp))⟩
  obtain ⟨μStar, hμStar_bound, hμStar_sub⟩ := exists_subgradient_epochAuxReg I hM k hz hxbar_mem
  refine ⟨μStar, hμStar_bound, ?_⟩
  have hdual_step (s : Fin (T / K)) : proxyDualSingle I T k z (ω_k s) (μ s.castSucc) =
      (∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (xtilde s k' i : ℝ) * (I.cost (ω_k s) i -
        μ s.castSucc k' i)) + epochAuxReg I T k z (a s) + ∑ k' : Fin K with k ≤ k', ∑ i : Fin m,
        μ s.castSucc k' i * a s k' i := by
    rw [proxyDualSingle_def, add_assoc]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k' hk' ↦ sInf_image_eq_of_isMinOn
      (htraj.2.1 s k' (Finset.mem_filter.mp hk').2).1
      (htraj.2.1 s k' (Finset.mem_filter.mp hk').2).2)
      (sInf_image_eq_of_isMinOn (htraj.2.2.1 s).1 (htraj.2.2.1 s).2)
  have hxbar_sum : ((T / K : ℕ) : ℝ) * (∑ k' : Fin K with k ≤ k', ∑ i : Fin m, μStar k' i *
        xbar k' i) = ∑ s : Fin (T / K), ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, μStar k' i *
        (xtilde s k' i : ℝ) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, xbar, mul_left_comm ((T / K : ℕ) : ℝ),
      mul_div_cancel₀ _ hMpos.ne', Finset.mul_sum,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]; exact Finset.sum_comm
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin (T / K)))) ↦
    hμStar_sub (a s) (fun k' i _ ↦ (htraj.2.2.1 s).1 k' i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hxbar_sum] at hsum
  have hc : ((Finset.univ.filter (fun k' : Fin K ↦ k ≤ k')).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin K)
  have hcost_le : epochProxyOnlineCost I T k ω_k z xtilde - ∑ s : Fin (T / K),
        proxyDualSingle I T k z (ω_k s) (μ s.castSucc) ≤ ∑ k' : Fin K with k ≤ k', ∑ i : Fin m,
        ∑ s : Fin (T / K), (μStar k' i - μ s.castSucc k' i) *
          (a s k' i - (xtilde s k' i : ℝ)) := by
    rw [epochProxyOnlineCost_def, show (∑ k' : Fin K with k ≤ k', ∑ i : Fin m, ∑ s : Fin (T / K),
          (μStar k' i - μ s.castSucc k' i) * (a s k' i - (xtilde s k' i : ℝ))) =
        ∑ s : Fin (T / K), ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μStar k' i -
          μ s.castSucc k' i) * (a s k' i - (xtilde s k' i : ℝ)) from by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
        (t := (Finset.univ : Finset (Fin (T / K))))]; exact Finset.sum_comm]
    simp only [hdual_step, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.sum_sub_distrib]
    simp_rw [mul_comm (xtilde _ _ _ : ℝ) (I.cost _ _), mul_comm (xtilde _ _ _ : ℝ) (μ _ _ _)]
    linarith
  have hogd : (∑ k' : Fin K with k ≤ k', ∑ i : Fin m, ∑ s : Fin (T / K),
        (μStar k' i - μ s.castSucc k' i) * (a s k' i - (xtilde s k' i : ℝ))) ≤
      (∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i - μStar k' i) ^ 2) / (2 * η) +
        ((Finset.univ.filter (fun k' : Fin K ↦ k ≤ k')).card : ℝ) * ((m : ℝ) *
          ((η / 2) * ((T / K : ℕ) : ℝ))) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'))
      fun k' hk' ↦ Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦
        ogd_coord_bound hη (μInit k' i) (μStar k' i) (fun s ↦ μ s k' i) (fun s ↦ a s k' i)
          (fun s ↦ (xtilde s k' i : ℝ)) (htraj.1 k' (Finset.mem_filter.mp hk').2 i)
          (fun s ↦ (htraj.2.2.1 s).1 k' i) (fun s ↦ ⟨Nat.cast_nonneg _, Nat.cast_le_one.mpr
            ((htraj.2.1 s k' (Finset.mem_filter.mp hk').2).1.le_one i)⟩)
          (fun s ↦ htraj.2.2.2 s k' (Finset.mem_filter.mp hk').2 i)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div] using h1
  nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg m)
    (mul_nonneg (div_nonneg hη.le zero_le_two) hMpos.le))]

/-- Uniform pathwise OGD telescoping bound eliminating `μStar`. -/
theorem epochProxyOnlineCost_sub_sum_dual_le_init {K n m T : ℕ} (I : AllocationInstance K n m)
    (hM : 0 < T / K) (k : Fin K) (ω_k : Fin (T / K) → Fin n) {z : Fin m → ℕ}
    (hz : ∀ i, z i ≤ k.1 * (T / K)) (μInit : Fin K → Fin m → ℝ) {η : ℝ} (hη : 0 < η)
    {xtilde : Fin (T / K) → Fin K → Fin m → ℕ} {a : Fin (T / K) → Fin K → Fin m → ℝ}
    {μ : Fin (T / K + 1) → Fin K → Fin m → ℝ}
    (htraj : IsEpochProxyOGDTraj I T k ω_k z μInit η xtilde a μ) :
    epochProxyOnlineCost I T k ω_k z xtilde -
        ∑ s : Fin (T / K), proxyDualSingle I T k z (ω_k s) (μ s.castSucc) ≤
      ((∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i) ^ 2) +
          (m : ℝ) * (K : ℝ) ^ 3 * I.lipschitzBound ^ 2) / η +
        (η / 2) * ((T / K : ℕ) : ℝ) * ((K : ℝ) * (m : ℝ)) := by
  obtain ⟨μStar, hμStar, hle⟩ := epochProxyOnlineCost_sub_sum_dual_le I hM k ω_k hz μInit hη htraj
  have hc : ((Finset.univ.filter (fun k' : Fin K ↦ k ≤ k')).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin K)
  have hsq : (∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i - μStar k' i) ^ 2) ≤ 2 *
      ((∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i) ^ 2) + (m : ℝ) * (K : ℝ) ^ 3 *
        I.lipschitzBound ^ 2) := by
    refine (Finset.sum_le_sum (g := fun k' ↦ ∑ i : Fin m, (2 * (μInit k' i) ^ 2 +
      2 * ((K : ℝ) * I.lipschitzBound) ^ 2)) fun k' _ ↦ Finset.sum_le_sum fun i _ ↦ ?_).trans ?_
    · have := sq_abs (μStar k' i) ▸ pow_le_pow_left₀ (abs_nonneg _) (hμStar k' i) 2
      nlinarith [sq_nonneg (μInit k' i + μStar k' i)]
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hmK : 0 ≤ 2 * (m : ℝ) * ((K : ℝ) * I.lipschitzBound) ^ 2 := by
        have := I.lipschitzBound_nonneg; positivity
      nlinarith [mul_le_mul_of_nonneg_right hc hmK]
  have hdiv := (div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * η)).trans_eq
    (mul_div_mul_left _ _ two_ne_zero); linarith

/-! ### Stochastic expectation step, finite-sample bound, and `O(√(T / K))` asymptotic bound -/

/-- Period index `t ∈ Fin T` corresponding to step `s` of epoch `k`. -/
def epochPeriodIdx (K T : ℕ) (k : Fin K) (hdiv : K ∣ T) (s : Fin (T / K)) : Fin T :=
  ⟨k.1 * (T / K) + s.1, ((Nat.add_one_mul k.1 (T / K)).symm ▸ Nat.add_lt_add_left s.2 _).trans_le
    ((Nat.mul_le_mul_right _ k.2).trans_eq (Nat.mul_div_cancel' hdiv))⟩

/-- Value formula for `epochPeriodIdx`. -/
@[simp] lemma epochPeriodIdx_val (K T : ℕ) (k : Fin K) (hdiv : K ∣ T) (s : Fin (T / K)) :
    (epochPeriodIdx K T k hdiv s).1 = k.1 * (T / K) + s.1 := by rfl

/-- Periods strictly preceding epoch `k`. -/
def epochBeforeFinset (K T : ℕ) (k : Fin K) : Finset (Fin T) :=
  Finset.univ.filter (fun τ : Fin T ↦ τ.1 < k.1 * (T / K))

/-- Unfolding formula for `epochBeforeFinset`. -/
lemma epochBeforeFinset_def (K T : ℕ) (k : Fin K) : epochBeforeFinset K T k =
    Finset.univ.filter (fun τ : Fin T ↦ τ.1 < k.1 * (T / K)) := by rfl

/-- Periods strictly preceding step `s` of epoch `k`. -/
def stepBeforeFinset (K T : ℕ) (k : Fin K) (s : ℕ) : Finset (Fin T) :=
  Finset.univ.filter (fun τ : Fin T ↦ τ.1 < k.1 * (T / K) + s)

/-- Unfolding formula for `stepBeforeFinset`. -/
lemma stepBeforeFinset_def (K T : ℕ) (k : Fin K) (s : ℕ) : stepBeforeFinset K T k s =
    Finset.univ.filter (fun τ : Fin T ↦ τ.1 < k.1 * (T / K) + s) := by rfl

/-- Periods belonging to epoch `k`. -/
def epochFinset (K T : ℕ) (k : Fin K) : Finset (Fin T) :=
  Finset.univ.filter (fun τ : Fin T ↦ k.1 * (T / K) ≤ τ.1 ∧ τ.1 < (k.1 + 1) * (T / K))

/-- Unfolding formula for `epochFinset`. -/
lemma epochFinset_def (K T : ℕ) (k : Fin K) : epochFinset K T k = Finset.univ.filter
    (fun τ : Fin T ↦ k.1 * (T / K) ≤ τ.1 ∧ τ.1 < (k.1 + 1) * (T / K)) := by rfl

/-- Random variable `X : Ω → α` depends only on the arrival types at periods in `S`. -/
def DependsOnlyOnArrivals {Ω α : Type*} {T n : ℕ} (j : Fin T → Ω → Fin n) (S : Finset (Fin T))
    (X : Ω → α) : Prop := ∃ f : (↥S → Fin n) → α, ∀ ω, X ω = f (fun t ↦ j t.1 ω)

/-- Characterization of `DependsOnlyOnArrivals`. -/
lemma dependsOnlyOnArrivals_iff {Ω α : Type*} {T n : ℕ} {j : Fin T → Ω → Fin n}
    {S : Finset (Fin T)} {X : Ω → α} : DependsOnlyOnArrivals j S X ↔
      ∃ f : (↥S → Fin n) → α, ∀ ω, X ω = f (fun t ↦ j t.1 ω) := by rfl

private lemma integrable_comp_of_fin {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P) (f : α → ℝ) : Integrable (fun ω ↦ f (X ω)) P :=
  (integrable_map_measure Integrable.of_finite.aestronglyMeasurable hX).mp .of_finite

private lemma integral_comp_indep_eq {Ω α β : Type*} [MeasurableSpace Ω] [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hind : X ⟂ᵢ[P] Y) (f : α × β → ℝ) :
    ∫ ω, f (X ω, Y ω) ∂P = ∫ x, (∫ y, f (x, y) ∂(P.map Y)) ∂(P.map X) := by
  rw [← integral_map (hX.prodMk hY)
      Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable,
    hind.map_prod_eq_prod_map_map hX hY, integral_prod f .of_finite]

/-- A real random variable depending only on finitely many i.i.d. arrivals is measurable. -/
lemma aestronglyMeasurable_of_dependsOnlyOnArrivals {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T n : ℕ} {j : Fin T → Ω → Fin n}
    (hj_meas : ∀ t : Fin T, AEMeasurable (j t) P) {S : Finset (Fin T)} {X : Ω → ℝ}
    (hX : DependsOnlyOnArrivals j S X) : AEStronglyMeasurable X P := by
  obtain ⟨f, hf⟩ := hX; rw [show X = f ∘ (fun ω (t : ↥S) ↦ j t.1 ω) from funext hf]
  exact ((Measurable.of_discrete (α := ↥S → Fin n)).comp_aemeasurable
    (AEMeasurable.of_eval fun t ↦ hj_meas t.1)).aestronglyMeasurable

/-- Single-step stochastic expectation inequality via independence and Fubini's theorem. -/
theorem integral_proxyDualSingle_step_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K n m T : ℕ} (I : AllocationInstance K n m) (hdiv : K ∣ T) (hM : 0 < T / K) (k : Fin K)
    {p : Fin n → ℝ} (hp : IsProbDist p) {j_arr : Fin T → Ω → Fin n}
    (hj_iid : IsIIDArrivals P hp j_arr) {z₀ : Ω → Fin m → ℕ}
    (hz₀_dep : DependsOnlyOnArrivals j_arr (epochBeforeFinset K T k) z₀)
    (hz₀_le : ∀ ω i, z₀ ω i ≤ k.1 * (T / K)) (s : Fin (T / K)) {μ_s : Ω → Fin K → Fin m → ℝ}
    (hμ_dep : DependsOnlyOnArrivals j_arr (stepBeforeFinset K T k s.1) μ_s) :
    ∫ ω, proxyDualSingle I T k (z₀ ω) (j_arr (epochPeriodIdx K T k hdiv s) ω) (μ_s ω) ∂P ≤
      (1 / ((T / K : ℕ) : ℝ)) * ∫ ω, epochProxyOfflineOpt I T k
        (fun s' ↦ j_arr (epochPeriodIdx K T k hdiv s') ω) (z₀ ω) ∂P := by
  have ⟨hj_ind, hj_law⟩ := (isIIDArrivals_def P hp j_arr).mp hj_iid
  have := hj_ind.isProbabilityMeasure; have := hp.nonempty
  have hMpos : (0 : ℝ) < ((T / K : ℕ) : ℝ) := by exact_mod_cast hM
  let t_s := epochPeriodIdx K T k hdiv s
  let X (S : Finset (Fin T)) : Ω → (↥S → Fin n) := fun ω τ ↦ j_arr τ.1 ω
  have hm (t : Fin T) : AEMeasurable (j_arr t) P := (hj_law t).aemeasurable
  have hX (S : Finset (Fin T)) : AEMeasurable (X S) P := AEMeasurable.of_eval fun τ ↦ hm τ.1
  have hIndep_step : X (stepBeforeFinset K T k s.1) ⟂ᵢ[P] j_arr t_s :=
    (hj_ind.indepFun_finset₀ _ {t_s} (Finset.disjoint_singleton_right.mpr fun h ↦ Nat.lt_irrefl _
      (show t_s.1 < k.1 * (T / K) + s.1 from (Finset.mem_filter.mp h).2)) hm).comp
      measurable_id (measurable_pi_apply (⟨t_s, Finset.mem_singleton_self t_s⟩ :
        ↥({t_s} : Finset (Fin T))))
  have ⟨fz, hfz⟩ := hz₀_dep; have ⟨fμ, hfμ⟩ := hμ_dep
  let Φ : (↥(stepBeforeFinset K T k s.1) → Fin n) × Fin n → ℝ := fun q ↦ proxyDualSingle I T k
    (fz fun τ ↦ q.1 ⟨τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.lt_of_lt_of_le (Finset.mem_filter.mp τ.2).2 (Nat.le_add_right _ _)⟩⟩) q.2 (fμ q.1)
  let ψ_hist := fun x ↦ ∫ j₀, Φ (x, j₀) ∂(arrivalMeasure hp)
  have hLHS_eq : (∫ ω, proxyDualSingle I T k (z₀ ω) (j_arr t_s ω) (μ_s ω) ∂P) =
      ∫ ω, ψ_hist (X (stepBeforeFinset K T k s.1) ω) ∂P := calc
    _ = ∫ ω, Φ (X _ ω, j_arr t_s ω) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by dsimp only [Φ, X]; rw [hfz ω, hfμ ω])
    _ = ∫ x, ψ_hist x ∂(P.map (X _)) := by
        rw [integral_comp_indep_eq (hX _) (hm t_s) hIndep_step Φ]
        exact integral_congr_ae (.of_forall fun x ↦ by simp only [ψ_hist, (hj_law t_s).map_eq])
    _ = _ := integral_map (hX _)
        (Measurable.of_discrete (f := ψ_hist)).stronglyMeasurable.aestronglyMeasurable
  let g_ep : (↥(epochFinset K T k) → Fin n) → (Fin (T / K) → Fin n) := fun x s' ↦
    x ⟨epochPeriodIdx K T k hdiv s', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.le_add_right _ _, by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left s'.2 _⟩⟩
  let Ψ : (↥(epochBeforeFinset K T k) → Fin n) × (↥(epochFinset K T k) → Fin n) → ℝ :=
    fun q ↦ epochProxyOfflineOpt I T k (g_ep q.2) (fz q.1)
  have hIndep_pe : X (epochBeforeFinset K T k) ⟂ᵢ[P] X (epochFinset K T k) :=
    hj_ind.indepFun_finset₀ _ _ (Finset.disjoint_left.mpr fun τ h1 h2 ↦ by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]) hm
  let ψ_pre := fun x ↦ (1 / ((T / K : ℕ) : ℝ)) * ∫ y, Ψ (x, y) ∂(P.map (X (epochFinset K T k)))
  have hpt_ω (ω : Ω) : ψ_hist (X _ ω) ≤ ψ_pre (X _ ω) := by
    let f₀ : Fin n → ℝ := fun j₀ ↦ proxyDualSingle I T k (z₀ ω) j₀ (μ_s ω)
    have hint (s' : Fin (T / K)) : Integrable (fun ω' ↦ f₀ (g_ep (X _ ω') s')) P :=
      integrable_comp_of_fin (hm (epochPeriodIdx K T k hdiv s')) f₀
    have hl : ψ_hist (X _ ω) = ∫ j₀, f₀ j₀ ∂(arrivalMeasure hp) :=
      integral_congr_ae (.of_forall fun j₀ ↦ by dsimp only [Φ, X, f₀]; rw [← hfz ω, ← hfμ ω])
    have heq : ∫ y, Ψ (X _ ω, y) ∂(P.map (X _)) = ∫ ω', epochProxyOfflineOpt I T k
        (g_ep (X _ ω')) (z₀ ω) ∂P := (integral_map (hX (epochFinset K T k))
      (Measurable.of_discrete (f := fun y ↦ Ψ (X _ ω, y))
        ).stronglyMeasurable.aestronglyMeasurable).trans <|
      integral_congr_ae (.of_forall fun ω' ↦ by dsimp only [Ψ, X]; rw [← hfz ω])
    dsimp only [ψ_pre]; rw [hl, heq, one_div, inv_mul_eq_div, le_div_iff₀ hMpos, mul_comm]
    refine le_of_eq_of_le ?_ (integral_mono (integrable_finsetSum Finset.univ fun s' _ ↦ hint s')
      (integrable_comp_of_fin (hX _) fun x ↦ epochProxyOfflineOpt I T k (g_ep x) (z₀ ω))
      fun ω' ↦ sum_proxyDualSingle_le_epochProxyOfflineOpt I hM k (g_ep (X _ ω')) (hz₀_le ω)
        (μ_s ω))
    rw [integral_finsetSum Finset.univ fun s' _ ↦ hint s', Finset.sum_congr rfl fun s' _ ↦
      show ∫ ω', f₀ (g_ep (X _ ω') s') ∂P = ∫ j₀, f₀ j₀ ∂(arrivalMeasure hp) from by
        dsimp only [g_ep, X]
        rw [← integral_map (hm (epochPeriodIdx K T k hdiv s'))
          (Measurable.of_discrete (f := f₀)).stronglyMeasurable.aestronglyMeasurable,
          (hj_law _).map_eq]]; simp
  rw [hLHS_eq, show (1 / ((T / K : ℕ) : ℝ)) * ∫ ω, epochProxyOfflineOpt I T k (fun s' ↦ j_arr
      (epochPeriodIdx K T k hdiv s') ω) (z₀ ω) ∂P = ∫ ω, ψ_pre (X _ ω) ∂P from by
    rw [← integral_map (hX (epochBeforeFinset K T k))
      (Measurable.of_discrete (f := ψ_pre)).stronglyMeasurable.aestronglyMeasurable]
    simp_rw [ψ_pre, integral_const_mul]; rw [← integral_comp_indep_eq (hX _) (hX _) hIndep_pe Ψ]
    exact congrArg _ (integral_congr_ae (.of_forall fun ω ↦ by dsimp only [Ψ, X]; rw [← hfz ω]))]
  exact integral_mono (integrable_comp_of_fin (hX _) ψ_hist)
    (integrable_comp_of_fin (hX _) ψ_pre) hpt_ω

private lemma integrable_epochProxyOnlineCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {K n m T : ℕ} (I : AllocationInstance K n m) (hM : 0 < T / K)
    (k : Fin K) (ω_k : Ω → Fin (T / K) → Fin n) {z₀ : Ω → Fin m → ℕ}
    (hz₀_le : ∀ ω i, z₀ ω i ≤ k.1 * (T / K)) {xtilde : Ω → Fin (T / K) → Fin K → Fin m → ℕ}
    (hx_meas : AEStronglyMeasurable (fun ω ↦ epochProxyOnlineCost I T k (ω_k ω) (z₀ ω)
      (xtilde ω)) P) (hx_feas : ∀ ω s k', k ≤ k' → IsFeasibleAssign I.allowed (ω_k ω s)
      (xtilde ω s k')) :
    Integrable (fun ω ↦ epochProxyOnlineCost I T k (ω_k ω) (z₀ ω) (xtilde ω)) P := by
  have hMpos : (0 : ℝ) < ((T / K : ℕ) : ℝ) := by exact_mod_cast hM
  refine .of_bound hx_meas (((T / K : ℕ) : ℝ) * (K : ℝ) * (m : ℝ) * cMax I + ((T / K : ℕ) : ℝ) *
    (K : ℝ) * (K : ℝ) * (m : ℝ) * I.lipschitzBound) (.of_forall fun ω ↦ ?_)
  have hc : ((Finset.univ.filter (fun k' : Fin K ↦ k ≤ k')).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin K)
  rw [Real.norm_eq_abs, epochProxyOnlineCost_def]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k' hk' ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum (g := fun _ ↦ cMax I)
      fun i _ ↦ by rw [abs_mul, Nat.abs_cast]; exact (mul_le_mul (abs_cost_le_cMax I _ _)
        (Nat.cast_le_one.mpr ((hx_feas ω s k' (Finset.mem_filter.mp hk').2).le_one i))
        (Nat.cast_nonneg _) (cMax_nonneg I)).trans_eq (mul_one _)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg m) (cMax_nonneg I))]
  · have hdev (k' : Fin K) (i : Fin m) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        |I.devCost k' i u| ≤ I.lipschitzBound := by
      have ht := I.target_mem_Icc k' i; have hle := devCost_le_add_lipschitz I k' i hu ht
      rw [I.devCost_target, zero_add] at hle; rw [abs_of_nonneg (I.devCost_nonneg k' i u hu)]
      exact hle.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hu.1, ht.2],
        by linarith [hu.2, ht.1]⟩) I.lipschitzBound_nonneg).trans_eq (mul_one _))
    have hxbar (k' : Fin K) (i : Fin m) (hk' : k ≤ k') : (∑ s : Fin (T / K),
        (xtilde ω s k' i : ℝ)) / ((T / K : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hMpos.le, (div_le_one hMpos).mpr
        <| (Finset.sum_le_sum fun s _ ↦ Nat.cast_le_one.mpr ((hx_feas ω s k' hk').le_one i))
        |>.trans_eq (by simp)⟩
    rw [abs_mul, abs_of_nonneg hMpos.le, epochAuxReg_def]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum
      (g := fun _ ↦ (K : ℝ) * ((m : ℝ) * I.lipschitzBound)) fun k' hk' ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul (by exact_mod_cast k'.2) ((Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ hdev k' i (epochAuxReg_arg_mem_Icc hM k (hz₀_le ω) hxbar
            (Finset.mem_filter.mp hk').2 i)).trans_eq (by simp))
          (abs_nonneg _) (Nat.cast_nonneg _)) hMpos.le).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]; nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg K) (mul_nonneg
        (Nat.cast_nonneg m) I.lipschitzBound_nonneg))) hMpos.le]

/-- Explicit finite-sample bound on expected single-epoch proxy regret under i.i.d. arrivals. -/
theorem expected_epochProxyRegret_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K n m T : ℕ} (I : AllocationInstance K n m) (hdiv : K ∣ T) (hM : 0 < T / K) (k : Fin K)
    {p : Fin n → ℝ} (hp : IsProbDist p) {j_arr : Fin T → Ω → Fin n}
    (hj_iid : IsIIDArrivals P hp j_arr) {z₀ : Ω → Fin m → ℕ}
    (hz₀_dep : DependsOnlyOnArrivals j_arr (epochBeforeFinset K T k) z₀)
    (hz₀_le : ∀ ω i, z₀ ω i ≤ k.1 * (T / K)) (μInit : Fin K → Fin m → ℝ) {η : ℝ} (hη : 0 < η)
    {xtilde : Ω → Fin (T / K) → Fin K → Fin m → ℕ} {a : Ω → Fin (T / K) → Fin K → Fin m → ℝ}
    {μ : Ω → Fin (T / K + 1) → Fin K → Fin m → ℝ} (hμ_dep : ∀ s : Fin (T / K),
      DependsOnlyOnArrivals j_arr (stepBeforeFinset K T k s.1) (fun ω ↦ μ ω s.castSucc))
    (hx_meas : AEStronglyMeasurable (fun ω ↦ epochProxyOnlineCost I T k
      (fun s ↦ j_arr (epochPeriodIdx K T k hdiv s) ω) (z₀ ω) (xtilde ω)) P)
    (htraj : ∀ ω, IsEpochProxyOGDTraj I T k (fun s ↦ j_arr (epochPeriodIdx K T k hdiv s) ω)
      (z₀ ω) μInit η (xtilde ω) (a ω) (μ ω)) :
    ∫ ω, (epochProxyOnlineCost I T k (fun s ↦ j_arr (epochPeriodIdx K T k hdiv s) ω) (z₀ ω)
      (xtilde ω) - epochProxyOfflineOpt I T k (fun s ↦ j_arr (epochPeriodIdx K T k hdiv s) ω)
      (z₀ ω)) ∂P ≤ ((∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i) ^ 2) +
        (m : ℝ) * (K : ℝ) ^ 3 * I.lipschitzBound ^ 2) / η +
      (η / 2) * ((T / K : ℕ) : ℝ) * ((K : ℝ) * (m : ℝ)) := by
  have ⟨hj_ind, hj_law⟩ := (isIIDArrivals_def P hp j_arr).mp hj_iid
  have := hj_ind.isProbabilityMeasure; have := hp.nonempty
  have hMpos : (0 : ℝ) < ((T / K : ℕ) : ℝ) := by exact_mod_cast hM
  let ω_k : Ω → Fin (T / K) → Fin n := fun ω s ↦ j_arr (epochPeriodIdx K T k hdiv s) ω
  have hint_on := integrable_epochProxyOnlineCost I hM k ω_k hz₀_le hx_meas
    fun ω s k' hk' ↦ ((htraj ω).2.1 s k' hk').1
  have hXa : AEMeasurable (fun ω (τ : Fin T) ↦ j_arr τ ω) P :=
    AEMeasurable.of_eval fun t ↦ (hj_law t).aemeasurable
  have ⟨fz, hfz⟩ := hz₀_dep
  have hint_off : Integrable (fun ω ↦ epochProxyOfflineOpt I T k (ω_k ω) (z₀ ω)) P :=
    (integrable_comp_of_fin hXa fun x ↦ epochProxyOfflineOpt I T k
      (fun s' ↦ x (epochPeriodIdx K T k hdiv s')) (fz fun τ ↦ x τ.1)).congr
      (.of_forall fun ω ↦ by dsimp only; rw [← hfz ω])
  have hint_dual (s : Fin (T / K)) : Integrable (fun ω ↦ proxyDualSingle I T k (z₀ ω) (ω_k ω s)
      (μ ω s.castSucc)) P := let ⟨fμ, hfμ⟩ := hμ_dep s
    (integrable_comp_of_fin hXa fun x ↦ proxyDualSingle I T k (fz fun τ ↦ x τ.1)
      (x (epochPeriodIdx K T k hdiv s)) (fμ fun τ ↦ x τ.1)).congr
      (.of_forall fun ω ↦ by dsimp only; rw [← hfz ω, ← hfμ ω])
  have hint_sum := integrable_finsetSum Finset.univ fun s _ ↦ hint_dual s
  have h1 := integral_mono (hint_on.sub hint_sum) (integrable_const _) fun ω ↦
    epochProxyOnlineCost_sub_sum_dual_le_init I hM k (ω_k ω) (hz₀_le ω) μInit hη (htraj ω)
  rw [Pi.sub_def, integral_sub hint_on hint_sum, integral_finsetSum Finset.univ fun s _ ↦
    hint_dual s, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] at h1
  rw [integral_sub hint_on hint_off]
  refine (sub_le_sub_left ((Finset.sum_le_sum fun s _ ↦ integral_proxyDualSingle_step_le I hdiv hM
    k hp hj_iid hz₀_dep hz₀_le s (hμ_dep s)).trans_eq ?_) _).trans h1
  simp [ω_k, Finset.sum_const, nsmul_eq_mul]; field_simp [hMpos.ne']

/-- Asymptotic single-epoch proxy regret bound: `O(√(T / K))`. -/
theorem expected_epochProxyRegret_isBigO {K n m : ℕ} (I : AllocationInstance K n m) (k : Fin K)
    {p : Fin n → ℝ} (hp : IsProbDist p) (μInit : Fin K → Fin m → ℝ) {Ω : ℕ → Type*}
    [∀ T, MeasurableSpace (Ω T)] {P : ∀ T, Measure (Ω T)} {j_arr : ∀ T, Fin T → Ω T → Fin n}
    (hj_iid : ∀ T, K ∣ T → 0 < T / K → IsIIDArrivals (P T) hp (j_arr T))
    {z₀ : ∀ T, Ω T → Fin m → ℕ} (hz₀_dep : ∀ T, K ∣ T → 0 < T / K →
      DependsOnlyOnArrivals (j_arr T) (epochBeforeFinset K T k) (z₀ T))
    (hz₀_le : ∀ T, K ∣ T → 0 < T / K → ∀ ω i, z₀ T ω i ≤ k.1 * (T / K)) {η : ℕ → ℝ}
    (hη_pos : ∀ᶠ T in atTop ⊓ 𝓟 {T : ℕ | K ∣ T}, 0 < η T) (hη_theta : η =Θ[atTop ⊓
      𝓟 {T : ℕ | K ∣ T}] (fun T : ℕ ↦ Real.sqrt ((K : ℝ) / (T : ℝ))))
    {xtilde : ∀ T, Ω T → Fin (T / K) → Fin K → Fin m → ℕ}
    {a : ∀ T, Ω T → Fin (T / K) → Fin K → Fin m → ℝ}
    {μ : ∀ T, Ω T → Fin (T / K + 1) → Fin K → Fin m → ℝ} (hμ_dep : ∀ T, K ∣ T → 0 < T / K →
      ∀ s : Fin (T / K), DependsOnlyOnArrivals (j_arr T) (stepBeforeFinset K T k s.1)
        (fun ω ↦ μ T ω s.castSucc)) (hx_meas : ∀ T (hdiv : K ∣ T), 0 < T / K →
      AEStronglyMeasurable (fun ω ↦ epochProxyOnlineCost I T k (fun s ↦ j_arr T
        (epochPeriodIdx K T k hdiv s) ω) (z₀ T ω) (xtilde T ω)) (P T))
    (htraj : ∀ T (hdiv : K ∣ T), 0 < T / K → ∀ ω, IsEpochProxyOGDTraj I T k (fun s ↦ j_arr T
      (epochPeriodIdx K T k hdiv s) ω) (z₀ T ω) μInit (η T) (xtilde T ω) (a T ω) (μ T ω)) :
    (fun T : ℕ ↦ if hdiv : K ∣ T then ∫ ω, (epochProxyOnlineCost I T k (fun s ↦ j_arr T
      (epochPeriodIdx K T k hdiv s) ω) (z₀ T ω) (xtilde T ω) - epochProxyOfflineOpt I T k
      (fun s ↦ j_arr T (epochPeriodIdx K T k hdiv s) ω) (z₀ T ω)) ∂(P T) else 0)
      =O[atTop ⊓ 𝓟 {T : ℕ | K ∣ T}] (fun T : ℕ ↦ Real.sqrt ((T / K : ℕ) : ℝ)) := by
  have hKpos : 0 < K := Nat.pos_of_ne_zero (Fin.pos k |>.ne')
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := (isBigO_iff'').mp hη_theta.isBigO_symm
  obtain ⟨C₂, _, hC₂⟩ := isBigO_iff'.mp hη_theta.isBigO
  let C_init := (∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i) ^ 2) +
    (m : ℝ) * (K : ℝ) ^ 3 * I.lipschitzBound ^ 2
  refine IsBigO.of_bound (C_init / c₁ + (C₂ / 2) * ((K : ℝ) * (m : ℝ))) ?_
  filter_upwards [Filter.eventually_inf_principal.mpr (.of_forall fun _ h ↦ h),
    (eventually_ge_atTop K).filter_mono inf_le_left, hη_pos, hc₁, hC₂] with
      T hdiv hKT hηT hc₁T hC₂T
  have hM : 0 < T / K := Nat.div_pos hKT hKpos
  have hMposR : (0 : ℝ) < ((T / K : ℕ) : ℝ) := by exact_mod_cast hM
  have hsqrt_pos := Real.sqrt_pos.mpr hMposR
  have hsqrt_eq : Real.sqrt ((K : ℝ) / (T : ℝ)) = (Real.sqrt ((T / K : ℕ) : ℝ))⁻¹ := by
    rw [Nat.cast_div hdiv (by exact_mod_cast hKpos.ne'), ← Real.sqrt_inv, inv_div]
  simp only [Real.norm_eq_abs, abs_of_pos hηT, hsqrt_eq,
    abs_of_pos (inv_pos.mpr hsqrt_pos)] at hc₁T hC₂T
  have := ((isIIDArrivals_def (P T) hp (j_arr T)).mp (hj_iid T hdiv hM)).1.isProbabilityMeasure
  have hreg_le := expected_epochProxyRegret_le I hdiv hM k hp (hj_iid T hdiv hM)
    (hz₀_dep T hdiv hM) (hz₀_le T hdiv hM) μInit hηT (hμ_dep T hdiv hM)
    (hx_meas T hdiv hM) (htraj T hdiv hM)
  have ht1 : C_init / η T ≤ (C_init / c₁) * Real.sqrt ((T / K : ℕ) : ℝ) :=
    (div_eq_mul_one_div C_init (η T) ▸ mul_le_mul_of_nonneg_left (show 1 / η T ≤ (1 / c₁) *
      Real.sqrt ((T / K : ℕ) : ℝ) from (one_div_le_one_div_of_le (by positivity) hc₁T).trans_eq
      (by field_simp [hc₁_pos.ne', hsqrt_pos.ne'])) (add_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by have := I.lipschitzBound_nonneg; positivity))).trans_eq (by ring)
  have ht2 : (η T / 2) * ((T / K : ℕ) : ℝ) * ((K : ℝ) * (m : ℝ)) ≤
      (C₂ / 2) * ((K : ℝ) * (m : ℝ)) * Real.sqrt ((T / K : ℕ) : ℝ) := by
    have : η T * ((T / K : ℕ) : ℝ) ≤ C₂ * Real.sqrt ((T / K : ℕ) : ℝ) :=
      (mul_le_mul hC₂T (Real.sq_sqrt hMposR.le).symm.le hMposR.le (by positivity)).trans_eq
        (by field_simp [hsqrt_pos.ne'])
    have : (η T / 2) * ((T / K : ℕ) : ℝ) * ((K : ℝ) * (m : ℝ)) ≤
        (C₂ / 2) * ((K : ℝ) * (m : ℝ)) * Real.sqrt ((T / K : ℕ) : ℝ) := by
      have hm : (0 : ℝ) ≤ (K : ℝ) * (m : ℝ) := mul_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg m)
      nlinarith
    exact this
  simp only [hdiv, ↓reduceDIte, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦
    sub_nonneg.mpr (epochProxyOfflineOpt_le_epochProxyOnlineCost I T k _ (z₀ T ω) fun s k' hk' ↦
      ((htraj T hdiv hM ω).2.1 s k' hk').1)), abs_of_nonneg hsqrt_pos.le]; linarith

end Papers.arxiv_2412_12321
