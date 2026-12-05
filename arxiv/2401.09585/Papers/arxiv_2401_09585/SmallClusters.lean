module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "Lower Bounds on
   $0$-Extension with Steiner Nodes", arXiv:2401.09585, https://arxiv.org/abs/2401.09585.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2401_09585.MetricGraphGirth
public import Papers.arxiv_2401_09585.PermCycles
public import Papers.arxiv_2401_09585.RandomGraph
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Cluster Lower Bound for Canonical Solutions (Section 3.2, Case 1)

This module formalizes Observations 3.10–3.11, Claim 3.9 (`clm: number of permutation`), Lemma 3.7
(`lem:small`), and Case 1 of Section 3.2 of Yu Chen and Zihan Tan,
*Lower Bounds on $0$-Extension with Steiner Nodes* (`arXiv:2401.09585`).

## Main definitions

* `Papers.arxiv_2401_09585.IsBadClusterLabel`: predicate for clusters having no friend cluster
  (including themselves) of size at least `n^(0.4)`.

## Main results

* `Papers.arxiv_2401_09585.obs_3_10_bad_cluster_total_size` (Observation 3.10): at least `0.8 n`
  vertices lie in bad clusters.
* `Papers.arxiv_2401_09585.claim_3_9_prob_few_unfriendly_le` (Observation 3.11 and Claim 3.9):
  a uniform random permutation creates fewer than `n / 10` unfriendly edges with probability at
  most `n^(-n / 3)`.
* `Papers.arxiv_2401_09585.lemma_3_7_small_clusters` (Lemma 3.7, `lem:small`): with probability
  `1 - o(1)`, every valid clustering-friendship pair has at least `n / 10` unfriendly directed
  edges in `σ 0` or `σ 2`.
* `Papers.arxiv_2401_09585.card_ball_permSimpleGraph_le`: degree-6 ball growth `≤ 7^r`.
* `Papers.arxiv_2401_09585.canonical_cost_ge_case1`: Case 1 canonical cost lower bound
  `≥ (ε / 600) · n · log₂ (log₂ n)`.
-/

public section

namespace Papers.arxiv_2401_09585

open Finset SimpleGraph Equiv Filter
open scoped Nat

/-! ### Observations 3.10–3.11, Claim 3.9, and Lemma 3.7 -/

section ObservationsAndLemma37

/-- A cluster label `a : Fin L` is **bad** if neither `a` nor any friend `b` of `a` has size
at least `n^(0.4)` (`main.tex` line 516). -/
@[expose] def IsBadClusterLabel (n L : ℕ) (c : Fin n → Fin L) (R : Fin L → Fin L → Bool)
    (a : Fin L) : Prop :=
  ∀ b : Fin L, (b = a ∨ R a b = true) →
    (#{v : Fin n | c v = b} : ℝ) < (n : ℝ) ^ (4 / 10 : ℝ)

/-- Finset of vertices lying in bad clusters. -/
noncomputable def badClusterVerts {n L : ℕ} (c : Fin n → Fin L)
    (R : Fin L → Fin L → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦ IsBadClusterLabel n L c R (c v)

theorem mem_badClusterVerts {n L : ℕ} {c : Fin n → Fin L} {R : Fin L → Fin L → Bool} {v : Fin n} :
    v ∈ badClusterVerts c R ↔ IsBadClusterLabel n L c R (c v) := by
  classical
  simp [badClusterVerts]

/-- **Observation 3.10 (`main.tex` line 518)**: for any valid pair `(c, R)` with `n ≥ 1` and
`D ≤ n^(0.3)`, at least `0.8 n` vertices lie in bad clusters. -/
theorem obs_3_10_bad_cluster_total_size {n L D : ℕ} (hn : 1 ≤ n)
    (hD : (D : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ))
    {c : Fin n → Fin L} {R : Fin L → Fin L → Bool} (hval : ValidColoringPair n L D c R) :
    (8 / 10 : ℝ) * (n : ℝ) ≤ ((badClusterVerts c R).card : ℝ) := by
  classical
  obtain ⟨hRsymm, hRdeg, hlarge⟩ := hval
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let Large : Finset (Fin L) := Finset.univ.filter fun a ↦
    (n : ℝ) ^ (1 / 10 : ℝ) ≤ (#{v : Fin n | c v = a} : ℝ)
  let Huge : Finset (Fin L) := Finset.univ.filter fun b ↦
    (n : ℝ) ^ (4 / 10 : ℝ) ≤ (#{v : Fin n | c v = b} : ℝ)
  have hHuge_sub : Huge ⊆ Large := fun b hb ↦ by
    simp only [Huge, Large, mem_filter, mem_univ, true_and] at hb ⊢
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 10 : ℝ) ≤ 4 / 10)).trans hb
  have hHuge_card : (Huge.card : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) ^ (6 / 10 : ℝ) := by
    have hmul : (Huge.card : ℝ) * (n : ℝ) ^ (4 / 10 : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
      calc (Huge.card : ℝ) * (n : ℝ) ^ (4 / 10 : ℝ)
          = ∑ _b ∈ Huge, (n : ℝ) ^ (4 / 10 : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ Huge, (#{v : Fin n | c v = b} : ℝ) :=
            sum_le_sum fun b hb ↦ (mem_filter.mp hb).2
        _ ≤ ∑ b ∈ Large, (#{v : Fin n | c v = b} : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hHuge_sub fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ (1 / 10 : ℝ) * (n : ℝ) := hlarge
    have h4pos : 0 < (n : ℝ) ^ (4 / 10 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hdiv : (1 / 10 : ℝ) * (n : ℝ) / (n : ℝ) ^ (4 / 10 : ℝ) =
        (1 / 10 : ℝ) * (n : ℝ) ^ (6 / 10 : ℝ) := by
      have hsub : (n : ℝ) / (n : ℝ) ^ (4 / 10 : ℝ) = (n : ℝ) ^ (6 / 10 : ℝ) := by
        rw [div_eq_iff h4pos.ne', ← Real.rpow_add hn_pos]; norm_num
      rw [mul_div_assoc, hsub]
    rw [← hdiv, le_div_iff₀ h4pos]
    exact hmul
  let Good : Finset (Fin L) := Finset.univ.filter fun a ↦ ¬ IsBadClusterLabel n L c R a
  let SmallGood : Finset (Fin L) := Good \ Large
  have hSG_sub : SmallGood ⊆ Huge.biUnion fun b ↦ Finset.univ.filter fun a ↦ R b a = true := by
    intro a ha
    have ⟨haG, haNL⟩ := mem_sdiff.mp ha
    have hnotbad : ¬ IsBadClusterLabel n L c R a := (mem_filter.mp haG).2
    simp only [IsBadClusterLabel, not_forall, not_lt] at hnotbad
    obtain ⟨b, hba | hRab, hb4⟩ := hnotbad
    · subst hba
      have hb1 : (n : ℝ) ^ (1 / 10 : ℝ) ≤ (#{v : Fin n | c v = b} : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 10 : ℝ) ≤ 4 / 10)).trans hb4
      exact absurd (mem_filter.mpr ⟨mem_univ b, hb1⟩) haNL
    · refine mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hb4⟩,
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [hRsymm b a]; exact hRab
  have hSG_card : (SmallGood.card : ℝ) ≤ (1 / 10 : ℝ) * (D : ℝ) * (n : ℝ) ^ (6 / 10 : ℝ) := by
    have hnat : SmallGood.card ≤ Huge.card * D := by
      calc SmallGood.card
          ≤ (Huge.biUnion fun b ↦ Finset.univ.filter fun a ↦ R b a = true).card :=
            card_le_card hSG_sub
        _ ≤ ∑ b ∈ Huge, #{a : Fin L | R b a = true} := card_biUnion_le
        _ ≤ ∑ _b ∈ Huge, D := sum_le_sum fun b _ ↦ hRdeg b
        _ = Huge.card * D := by rw [sum_const, smul_eq_mul]
    have hR : (SmallGood.card : ℝ) ≤ (Huge.card : ℝ) * (D : ℝ) := by exact_mod_cast hnat
    calc (SmallGood.card : ℝ) ≤ (Huge.card : ℝ) * (D : ℝ) := hR
      _ ≤ ((1 / 10 : ℝ) * (n : ℝ) ^ (6 / 10 : ℝ)) * (D : ℝ) :=
          mul_le_mul_of_nonneg_right hHuge_card (Nat.cast_nonneg _)
      _ = (1 / 10 : ℝ) * (D : ℝ) * (n : ℝ) ^ (6 / 10 : ℝ) := by ring
  have hGood_sum : (∑ a ∈ Good, (#{v : Fin n | c v = a} : ℝ)) ≤ (2 / 10 : ℝ) * (n : ℝ) := by
    have hsubG : Good ⊆ Large ∪ SmallGood := fun a ha ↦ by
      by_cases hL : a ∈ Large
      · exact mem_union_left _ hL
      · exact mem_union_right _ (mem_sdiff.mpr ⟨ha, hL⟩)
    have hSG_sum : (∑ a ∈ SmallGood, (#{v : Fin n | c v = a} : ℝ)) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
      calc ∑ a ∈ SmallGood, (#{v : Fin n | c v = a} : ℝ)
          ≤ ∑ _a ∈ SmallGood, (n : ℝ) ^ (1 / 10 : ℝ) := by
            refine sum_le_sum fun a ha ↦ ?_
            have haNL := (mem_sdiff.mp ha).2
            simp only [Large, mem_filter, mem_univ, true_and, not_le] at haNL
            exact haNL.le
        _ = (SmallGood.card : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((1 / 10 : ℝ) * (D : ℝ) * (n : ℝ) ^ (6 / 10 : ℝ)) * (n : ℝ) ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right hSG_card (Real.rpow_nonneg hn_pos.le _)
        _ ≤ ((1 / 10 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (6 / 10 : ℝ)) *
              (n : ℝ) ^ (1 / 10 : ℝ) := by gcongr
        _ = (1 / 10 : ℝ) * ((n : ℝ) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (6 / 10 : ℝ) *
              (n : ℝ) ^ (1 / 10 : ℝ)) := by ring
        _ = (1 / 10 : ℝ) * (n : ℝ) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            norm_num
    calc ∑ a ∈ Good, (#{v : Fin n | c v = a} : ℝ)
        ≤ ∑ a ∈ Large ∪ SmallGood, (#{v : Fin n | c v = a} : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsubG fun _ _ _ ↦ Nat.cast_nonneg _
      _ = (∑ a ∈ Large, (#{v : Fin n | c v = a} : ℝ)) +
            ∑ a ∈ SmallGood, (#{v : Fin n | c v = a} : ℝ) :=
          sum_union Finset.disjoint_sdiff
      _ ≤ (1 / 10 : ℝ) * (n : ℝ) + (1 / 10 : ℝ) * (n : ℝ) := add_le_add hlarge hSG_sum
      _ = (2 / 10 : ℝ) * (n : ℝ) := by ring
  have hGood_verts : (#{v : Fin n | ¬ IsBadClusterLabel n L c R (c v)} : ℝ) =
      ∑ a ∈ Good, (#{v : Fin n | c v = a} : ℝ) := by
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp [Good]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hva hvb
      exact hab ((mem_filter.mp hva).2.symm.trans (mem_filter.mp hvb).2)
  have htot : ((badClusterVerts c R).card : ℝ) +
      (#{v : Fin n | ¬ IsBadClusterLabel n L c R (c v)} : ℝ) = (n : ℝ) := by
    have hnat : (badClusterVerts c R).card +
        #{v : Fin n | ¬ IsBadClusterLabel n L c R (c v)} = n := by
      have hcard_eq : (badClusterVerts c R).card =
          #{v : Fin n | IsBadClusterLabel n L c R (c v)} := by
        congr 1
      rw [hcard_eq, ← card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _)]
      have hun : (Finset.univ.filter fun v : Fin n ↦ IsBadClusterLabel n L c R (c v)) ∪
          (Finset.univ.filter fun v : Fin n ↦ ¬ IsBadClusterLabel n L c R (c v)) =
          Finset.univ := by ext v; simp [em]
      rw [hun, card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  linarith

/-- Lower bound on the descending factorial: `(n - m)^m ≤ n.descFactorial m` for `m ≤ n`. -/
private theorem sub_pow_le_descFactorial {n m : ℕ} (hm : m ≤ n) :
    (n - m) ^ m ≤ n.descFactorial m := by
  have haux : ∀ k : ℕ, k ≤ m → (n - m) ^ k ≤ n.descFactorial k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [pow_succ, Nat.descFactorial_succ, mul_comm (n - k)]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  exact haux m le_rfl

/-- **Observation 3.11 & Claim 3.9 (`clm: number of permutation`, `main.tex` lines 511 & 533)**:
for any `0 < ε ≤ 1`, for all sufficiently large `n`, for every valid pair `(c, R)` with
`D ≤ (log₂ n)^(0.1 ε)`, a uniform random permutation `π : Perm (Fin n)` creates fewer than
`n / 10` unfriendly directed edges with probability at most `n^(-n / 3)`. -/
theorem claim_3_9_prob_few_unfriendly_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let D := Nat.floor ((Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε))
      ∀ (L : ℕ) (c : Fin n → Fin L) (R : Fin L → Fin L → Bool),
        ValidColoringPair n L D c R →
        (#{π : Equiv.Perm (Fin n) | 10 * unfriendlyDirectedCount π c R < n} : ℝ) / (n ! : ℝ) ≤
          (n : ℝ) ^ (-(n : ℝ) / 3) := by
  classical
  have hev_D3 : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) * (Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε) ≤ (n : ℝ) ^ (3 / 10 : ℝ) :=
    eventually_mul_logb_rpow_le_rpow ((1 / 10 : ℝ) * ε) (by norm_num) 1
  have hev_D20 : ∀ᶠ n : ℕ in atTop,
      (20 / 3 : ℝ) * (Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε) ≤ (n : ℝ) ^ (1 / 20 : ℝ) :=
    eventually_mul_logb_rpow_le_rpow ((1 / 10 : ℝ) * ε) (by norm_num) (20 / 3)
  have hev_Dge : ∀ᶠ n : ℕ in atTop,
      1 ≤ (Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε) :=
    eventually_le_logb_rpow (by positivity) 1
  filter_upwards [hev_D3, hev_D20, hev_Dge, eventually_ge_atTop (2 ^ 40)] with
      n hD3 hD20 hDge hn40
  intro D L c R hval
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
  have hlog2_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hD_le_real : (D : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε) :=
    Nat.floor_le (by positivity)
  have hD_le_n3 : (D : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ) := by linarith
  have hVbad_ge := obs_3_10_bad_cluster_total_size (by omega) hD_le_n3 hval
  let Vbad : Finset (Fin n) := badClusterVerts c R
  let FriendVerts (v : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun w ↦ c w = c v ∨ R (c v) (c w) = true
  let B : ℕ := Nat.floor (((D : ℝ) + 1) * (n : ℝ) ^ (4 / 10 : ℝ))
  have hFV_le : ∀ v ∈ Vbad, (FriendVerts v).card ≤ B := by
    intro v hv
    have hv_bad : IsBadClusterLabel n L c R (c v) := mem_badClusterVerts.mp hv
    let Fcl : Finset (Fin L) := insert (c v) (Finset.univ.filter fun b ↦ R (c v) b = true)
    have hFcl_card : Fcl.card ≤ D + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (hval.2.1 (c v)) 1)
    have hsub : FriendVerts v ⊆ Fcl.biUnion fun b ↦ Finset.univ.filter fun w ↦ c w = b := by
      intro w hw
      simp only [FriendVerts, mem_filter, mem_univ, true_and] at hw
      refine mem_biUnion.mpr ⟨c w, ?_, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      rcases hw with hEq | hRvw
      · exact hEq ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hRvw⟩)
    have hreal : ((FriendVerts v).card : ℝ) ≤ ((D : ℝ) + 1) * (n : ℝ) ^ (4 / 10 : ℝ) := by
      calc ((FriendVerts v).card : ℝ)
          ≤ ((Fcl.biUnion fun b ↦ Finset.univ.filter fun w ↦ c w = b).card : ℝ) := by
            exact_mod_cast card_le_card hsub
        _ ≤ (∑ b ∈ Fcl, (#{w : Fin n | c w = b} : ℝ)) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _b ∈ Fcl, (n : ℝ) ^ (4 / 10 : ℝ) := by
            refine sum_le_sum fun b hb ↦ ?_
            have hb_rel : b = c v ∨ R (c v) b = true := by
              rcases mem_insert.mp hb with rfl | hb'
              · exact Or.inl rfl
              · exact Or.inr (mem_filter.mp hb').2
            exact (hv_bad b hb_rel).le
        _ = (Fcl.card : ℝ) * (n : ℝ) ^ (4 / 10 : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((D : ℝ) + 1) * (n : ℝ) ^ (4 / 10 : ℝ) := by
            gcongr; exact_mod_cast hFcl_card
    exact Nat.le_floor hreal
  let m₀ : ℕ := (7 * n) / 10
  have hsub_perm : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      10 * unfriendlyDirectedCount π c R < n) ⊆
      (Vbad.powersetCard m₀).biUnion fun I ↦
        Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ v ∈ I, π v ∈ FriendVerts v := by
    intro π hπ
    have hunf : 10 * unfriendlyDirectedCount π c R < n := (mem_filter.mp hπ).2
    let GoodV : Finset (Fin n) := Vbad.filter fun v ↦ π v ∈ FriendVerts v
    let BadV : Finset (Fin n) := Vbad.filter fun v ↦ π v ∉ FriendVerts v
    have hBadV_le : BadV.card ≤ unfriendlyDirectedCount π c R := by
      refine card_le_card fun v hv ↦ ?_
      have hnot := (mem_filter.mp hv).2
      simp only [FriendVerts, mem_filter, mem_univ, true_and, not_or, Bool.not_eq_true] at hnot
      exact mem_filter.mpr ⟨mem_univ _, hnot.1, hnot.2⟩
    have hsum_V : GoodV.card + BadV.card = Vbad.card := by
      rw [← card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _)]
      congr 1; ext v; simp only [mem_union, mem_filter]
      by_cases h : π v ∈ FriendVerts v <;> simp [h]
    have hVbad_nat : 4 * n ≤ 5 * Vbad.card := by
      have hR : (4 : ℝ) * (n : ℝ) ≤ 5 * (Vbad.card : ℝ) := by linarith
      exact_mod_cast hR
    have hm₀_le : m₀ ≤ GoodV.card := by omega
    obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hm₀_le
    refine mem_biUnion.mpr ⟨I, mem_powersetCard.mpr ⟨hI_sub.trans (filter_subset _ _), hI_card⟩,
      mem_filter.mpr ⟨mem_univ _, fun v hv ↦ (mem_filter.mp (hI_sub hv)).2⟩⟩
  have hper_I : ∀ I ∈ Vbad.powersetCard m₀,
      #{π : Equiv.Perm (Fin n) | ∀ v ∈ I, π v ∈ FriendVerts v} ≤ B ^ m₀ * (n - m₀)! := by
    intro I hI
    obtain ⟨hIV, hIc⟩ := mem_powersetCard.mp hI
    let Fset : Finset ({v : Fin n // v ∈ I} → Fin n) :=
      Fintype.piFinset fun v : {v : Fin n // v ∈ I} ↦ FriendVerts v.1
    have hfib : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ v ∈ I, π v ∈ FriendVerts v) =
        Fset.biUnion fun f ↦
          Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            ∀ v : {v : Fin n // v ∈ I}, π v.1 = f v := by
      ext π
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, Fset, Fintype.mem_piFinset]
      constructor
      · intro h; exact ⟨fun v ↦ π v.1, fun v ↦ h v.1 v.2, fun _ ↦ rfl⟩
      · rintro ⟨f, hf, hEq⟩ v hv; rw [hEq ⟨v, hv⟩]; exact hf ⟨v, hv⟩
    have hper_f : ∀ f ∈ Fset,
        #{π : Equiv.Perm (Fin n) | ∀ v : {v : Fin n // v ∈ I}, π v.1 = f v} ≤ (n - m₀)! := by
      intro f _
      by_cases hinj : Function.Injective f
      · let g : Fin n → Fin n := fun x ↦ if hx : x ∈ I then f ⟨x, hx⟩ else x
        have hg_inj : Set.InjOn g I := fun a ha b hb hab ↦ by
          have ha' : a ∈ I := mem_coe.mp ha
          have hb' : b ∈ I := mem_coe.mp hb
          simp only [g, ha', hb', ↓reduceDIte] at hab
          exact congrArg Subtype.val (hinj hab)
        have hfix := Equiv.Perm.card_filter_forall_eq_of_injOn I g hg_inj
        rw [Fintype.card_fin, hIc] at hfix
        refine le_of_eq (hfix.symm ▸ ?_)
        congr 1; ext π
        simp only [mem_filter, mem_univ, true_and, g]
        constructor
        · intro h v hv; simp [hv, h ⟨v, hv⟩]
        · intro h ⟨v, hv⟩; simpa [hv] using h v hv
      · have hempty : #{π : Equiv.Perm (Fin n) |
            ∀ v : {v : Fin n // v ∈ I}, π v.1 = f v} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro π _ hπ
          apply hinj
          intro a b hab
          exact Subtype.ext (π.injective ((hπ a).trans (hab.trans (hπ b).symm)))
        rw [hempty]; exact Nat.zero_le _
    have hFset_le : Fset.card ≤ B ^ m₀ := by
      calc Fset.card = ∏ v : {v : Fin n // v ∈ I}, (FriendVerts v.1).card :=
            Fintype.card_piFinset _
        _ ≤ ∏ _v : {v : Fin n // v ∈ I}, B :=
            Finset.prod_le_prod fun v _ ↦ hFV_le v.1 (hIV v.2)
        _ = B ^ m₀ := by rw [prod_const, card_univ, Fintype.card_coe, hIc]
    calc #{π : Equiv.Perm (Fin n) | ∀ v ∈ I, π v ∈ FriendVerts v}
        ≤ ∑ f ∈ Fset, #{π : Equiv.Perm (Fin n) | ∀ v : {v : Fin n // v ∈ I}, π v.1 = f v} := by
          rw [hfib]; exact card_biUnion_le
      _ ≤ ∑ _f ∈ Fset, (n - m₀)! := sum_le_sum hper_f
      _ = Fset.card * (n - m₀)! := by rw [sum_const, smul_eq_mul]
      _ ≤ B ^ m₀ * (n - m₀)! := Nat.mul_le_mul_right _ hFset_le
  have hcard_nat : #{π : Equiv.Perm (Fin n) | 10 * unfriendlyDirectedCount π c R < n} ≤
      2 ^ n * B ^ m₀ * (n - m₀)! := by
    have hpow_le : (Vbad.powersetCard m₀).card ≤ 2 ^ n := by
      calc (Vbad.powersetCard m₀).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
            card_le_univ _
        _ = 2 ^ n := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    calc #{π : Equiv.Perm (Fin n) | 10 * unfriendlyDirectedCount π c R < n}
        ≤ ∑ I ∈ Vbad.powersetCard m₀,
            #{π : Equiv.Perm (Fin n) | ∀ v ∈ I, π v ∈ FriendVerts v} :=
          (card_le_card hsub_perm).trans card_biUnion_le
      _ ≤ ∑ _I ∈ Vbad.powersetCard m₀, (B ^ m₀ * (n - m₀)!) := sum_le_sum hper_I
      _ = (Vbad.powersetCard m₀).card * (B ^ m₀ * (n - m₀)!) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 ^ n * (B ^ m₀ * (n - m₀)!) := Nat.mul_le_mul_right _ hpow_le
      _ = 2 ^ n * B ^ m₀ * (n - m₀)! := by ring
  have hm₀_le_n : m₀ ≤ n := by omega
  have hfac_split : (n - m₀)! * (n - m₀) ^ m₀ ≤ n ! :=
    (Nat.mul_le_mul_left _ (sub_pow_le_descFactorial hm₀_le_n)).trans_eq
      (Nat.factorial_mul_descFactorial hm₀_le_n)
  have hnm₀_pos : (0 : ℝ) < ((n - m₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m₀)
  have hprob1 : (#{π : Equiv.Perm (Fin n) | 10 * unfriendlyDirectedCount π c R < n} : ℝ) /
      (n ! : ℝ) ≤ (2 : ℝ) ^ n * ((B : ℝ) / ((n - m₀ : ℕ) : ℝ)) ^ m₀ := by
    have h1 : (#{π : Equiv.Perm (Fin n) | 10 * unfriendlyDirectedCount π c R < n} : ℝ) ≤
        (2 : ℝ) ^ n * (B : ℝ) ^ m₀ * ((n - m₀)! : ℝ) := by exact_mod_cast hcard_nat
    have h2 : (((n - m₀)! : ℝ) * ((n - m₀ : ℕ) : ℝ) ^ m₀) ≤ (n ! : ℝ) := by
      exact_mod_cast hfac_split
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hfac_pos (by positivity)]
    calc (#{π : Equiv.Perm (Fin n) | 10 * unfriendlyDirectedCount π c R < n} : ℝ) *
            ((n - m₀ : ℕ) : ℝ) ^ m₀
        ≤ ((2 : ℝ) ^ n * (B : ℝ) ^ m₀ * ((n - m₀)! : ℝ)) * ((n - m₀ : ℕ) : ℝ) ^ m₀ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ n * (B : ℝ) ^ m₀ * (((n - m₀)! : ℝ) * ((n - m₀ : ℕ) : ℝ) ^ m₀) := by ring
      _ ≤ (2 : ℝ) ^ n * (B : ℝ) ^ m₀ * (n ! : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hB_div_le : (B : ℝ) / ((n - m₀ : ℕ) : ℝ) ≤ (n : ℝ) ^ (-(11 / 20 : ℝ)) := by
    have hB_le : (B : ℝ) ≤ ((D : ℝ) + 1) * (n : ℝ) ^ (4 / 10 : ℝ) := Nat.floor_le (by positivity)
    have hnm_ge : (3 / 10 : ℝ) * (n : ℝ) ≤ ((n - m₀ : ℕ) : ℝ) := by
      have : 3 * n ≤ 10 * (n - m₀) := by omega
      have hR : (3 : ℝ) * (n : ℝ) ≤ 10 * ((n - m₀ : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hD1_le : (10 / 3 : ℝ) * ((D : ℝ) + 1) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by linarith
    calc (B : ℝ) / ((n - m₀ : ℕ) : ℝ)
        ≤ (((D : ℝ) + 1) * (n : ℝ) ^ (4 / 10 : ℝ)) / ((3 / 10 : ℝ) * (n : ℝ)) :=
          div_le_div₀ (by positivity) hB_le (by positivity) hnm_ge
      _ = ((10 / 3 : ℝ) * ((D : ℝ) + 1)) * ((n : ℝ) ^ (4 / 10 : ℝ) / (n : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ (1 / 20 : ℝ) * ((n : ℝ) ^ (4 / 10 : ℝ) / (n : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (-(11 / 20 : ℝ)) := by
          have hdiv : (n : ℝ) ^ (4 / 10 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(6 / 10 : ℝ)) := by
            rw [div_eq_iff hn_pos.ne', ← Real.rpow_add_one hn_pos.ne']; norm_num
          rw [hdiv, ← Real.rpow_add hn_pos]; congr 1; norm_num
  have h2_pow : (2 : ℝ) ^ n ≤ (n : ℝ) ^ ((n : ℝ) / 40) := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
      have h40 : (2 : ℝ) ^ (40 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn40
      calc (2 : ℝ) = ((2 : ℝ) ^ (40 : ℝ)) ^ (1 / 40 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
            apply Real.rpow_le_rpow (by positivity)
            · simpa [Real.rpow_natCast] using h40
            · norm_num
    calc (2 : ℝ) ^ n ≤ ((n : ℝ) ^ (1 / 40 : ℝ)) ^ n := pow_le_pow_left₀ (by norm_num) h2le n
      _ = ((n : ℝ) ^ (1 / 40 : ℝ)) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (n : ℝ) ^ ((n : ℝ) / 40) := by rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hm₀_ge : (69 / 100 : ℝ) * (n : ℝ) ≤ (m₀ : ℝ) := by
    have : 69 * n ≤ 100 * m₀ := by omega
    have hR : (69 : ℝ) * (n : ℝ) ≤ 100 * (m₀ : ℝ) := by exact_mod_cast this
    linarith
  calc (#{π : Equiv.Perm (Fin n) | 10 * unfriendlyDirectedCount π c R < n} : ℝ) / (n ! : ℝ)
      ≤ (2 : ℝ) ^ n * ((B : ℝ) / ((n - m₀ : ℕ) : ℝ)) ^ m₀ := hprob1
    _ ≤ (n : ℝ) ^ ((n : ℝ) / 40) * ((n : ℝ) ^ (-(11 / 20 : ℝ))) ^ m₀ := by gcongr
    _ = (n : ℝ) ^ ((n : ℝ) / 40) * (n : ℝ) ^ (-(11 / 20 : ℝ) * (m₀ : ℝ)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
    _ = (n : ℝ) ^ ((n : ℝ) / 40 - (11 / 20 : ℝ) * (m₀ : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
    _ ≤ (n : ℝ) ^ (-(n : ℝ) / 3) := by
        apply Real.rpow_le_rpow_of_exponent_le hn1
        linarith

/-- Bad triples `σ : Fin 3 → Perm (Fin n)` admitting a valid pair `(c, R)` with fewer than `n / 10`
unfriendly directed edges in both `σ 0` and `σ 2`. -/
noncomputable def badSmallClusterTriples (n L D : ℕ) : Finset (Fin 3 → Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun σ ↦
    ∃ (c : Fin n → Fin L) (R : Fin L → Fin L → Bool),
      ValidColoringPair n L D c R ∧
      10 * unfriendlyDirectedCount (σ 0) c R < n ∧
      10 * unfriendlyDirectedCount (σ 2) c R < n

theorem mem_badSmallClusterTriples {n L D : ℕ} {σ : Fin 3 → Equiv.Perm (Fin n)} :
    σ ∈ badSmallClusterTriples n L D ↔
      ∃ (c : Fin n → Fin L) (R : Fin L → Fin L → Bool),
        ValidColoringPair n L D c R ∧
        10 * unfriendlyDirectedCount (σ 0) c R < n ∧
        10 * unfriendlyDirectedCount (σ 2) c R < n := by
  classical
  simp [badSmallClusterTriples]

/-- **Lemma 3.7 (`lem:small`, `main.tex` line 460)**: for any `0 < ε` and `c_star > 0`, for all
sufficiently large `n`, with probability at least `1 - 1 / log₂ n - n^(-n / 12)` over three
independent uniform random permutations `σ : Fin 3 → Perm (Fin n)`, every valid pair `(c, R)`
incurs at least `n / 10` unfriendly directed edges in `σ 0` or `σ 2`. -/
theorem lemma_3_7_small_clusters {ε c_star : ℝ} (hε : 0 < ε) (hc : 0 < c_star) :
    ∀ᶠ n : ℕ in atTop,
      let L := Nat.floor (c_star * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ ε)
      let D := Nat.floor ((Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε))
      ((badSmallClusterTriples n L D).card : ℝ) / ((n ! : ℝ) ^ 3) ≤
        1 / Real.logb 2 (n : ℝ) + (n : ℝ) ^ (-(n : ℝ) / 12) := by
  classical
  filter_upwards [card_bad_pairs_of_cycleCount_le hε hc,
    claim_3_9_prob_few_unfriendly_le hε, eventually_ge_atTop 4] with n h38 h39 hn4
  intro L D
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
  have hlog2_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  let M : ℝ := 10 * (Real.logb 2 (n : ℝ)) ^ 2
  have hM_pos : 0 < M := by positivity
  let E_bad := badSmallClusterTriples n L D
  let E_cyc := Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦
    M < (permCycleCount (σ 0) : ℝ)
  let E_good := Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦
    (permCycleCount (σ 0) : ℝ) ≤ M ∧
    ∃ (c : Fin n → Fin L) (R : Fin L → Fin L → Bool),
      ValidColoringPair n L D c R ∧
      10 * unfriendlyDirectedCount (σ 0) c R < n ∧
      10 * unfriendlyDirectedCount (σ 2) c R < n
  have hsub : E_bad ⊆ E_cyc ∪ E_good := by
    intro σ hσ
    by_cases hgt : M < (permCycleCount (σ 0) : ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hgt⟩)
    · exact mem_union_right _
        (mem_filter.mpr ⟨mem_univ _, not_lt.mp hgt, mem_badSmallClusterTriples.mp hσ⟩)
  let eTriple : (Fin 3 → Equiv.Perm (Fin n)) ≃
      Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
    { toFun := fun σ ↦ (σ 0, σ 1, σ 2)
      invFun := fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
      left_inv := fun σ ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hEcyc_le : (E_cyc.card : ℝ) / ((n ! : ℝ) ^ 3) ≤ 1 / Real.logb 2 (n : ℝ) := by
    have hcard_cyc : E_cyc.card ≤
        #{π : Equiv.Perm (Fin n) | M ≤ (permCycleCount π : ℝ)} * (n !) ^ 2 := by
      have hbij : E_cyc.card ≤
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ M ≤ (permCycleCount π : ℝ)) ×ˢ
            ((Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ
              (Finset.univ : Finset (Equiv.Perm (Fin n))))).card := by
        refine Finset.card_le_card_of_injOn eTriple ?_ (fun _ _ _ _ h ↦ eTriple.injective h)
        intro σ hσ
        have hgt := (mem_filter.mp (mem_coe.mp hσ)).2
        exact mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hgt.le⟩,
          mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩)
      simpa [card_product, Fintype.card_perm, Fintype.card_fin, sq, mul_assoc] using hbij
    have h1 : (E_cyc.card : ℝ) / ((n ! : ℝ) ^ 3) ≤
        (#{π : Equiv.Perm (Fin n) | M ≤ (permCycleCount π : ℝ)} : ℝ) / (n ! : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hfac_pos]
      have hR : (E_cyc.card : ℝ) ≤
          (#{π : Equiv.Perm (Fin n) | M ≤ (permCycleCount π : ℝ)} : ℝ) * (n ! : ℝ) ^ 2 := by
        exact_mod_cast hcard_cyc
      nlinarith [sq_nonneg (n ! : ℝ)]
    have hmark := prob_permCycleCount_ge_le (n := n) (by omega) hM_pos
    have hlog_cmp : (1 + Real.log (n : ℝ)) / M ≤ 1 / Real.logb 2 (n : ℝ) := by
      have hlog2_lt : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hlog_le : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
        have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        nlinarith
      have hlog2_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn4
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) := by
              rw [Real.logb_rpow (by norm_num) (by norm_num)]
          _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
      rw [div_le_div_iff₀ hM_pos hlog2_pos]
      dsimp only [M]; nlinarith
    exact h1.trans (hmark.trans hlog_cmp)
  have hEgood_le : (E_good.card : ℝ) / ((n ! : ℝ) ^ 3) ≤ (n : ℝ) ^ (-(n : ℝ) / 12) := by
    let Good0 : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun π₀ ↦ (permCycleCount π₀ : ℝ) ≤ M
    let BadPairs (π₀ : Equiv.Perm (Fin n)) :
        Finset ((Fin n → Fin L) × (Fin L → Fin L → Bool)) := badValidPairs L D π₀
    let Bad2 (π₀ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
      (BadPairs π₀).biUnion fun p ↦
        Finset.univ.filter fun π₂ ↦ 10 * unfriendlyDirectedCount π₂ p.1 p.2 < n
    have hper_π₀ : ∀ π₀ ∈ Good0,
        ((Bad2 π₀).card : ℝ) ≤ (n ! : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 12) := by
      intro π₀ hπ₀
      have hbp_card : ((BadPairs π₀).card : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 4) :=
        h38 π₀ (mem_filter.mp hπ₀).2
      have hper_p : ∀ p ∈ BadPairs π₀,
          (#{π₂ : Equiv.Perm (Fin n) | 10 * unfriendlyDirectedCount π₂ p.1 p.2 < n} : ℝ) ≤
            (n ! : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 3) := by
        intro p hp
        have hprob := h39 L p.1 p.2 (mem_badValidPairs.mp hp).1
        rwa [div_le_iff₀ hfac_pos, mul_comm] at hprob
      calc ((Bad2 π₀).card : ℝ)
          ≤ ∑ p ∈ BadPairs π₀,
              (#{π₂ : Equiv.Perm (Fin n) | 10 * unfriendlyDirectedCount π₂ p.1 p.2 < n} : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _p ∈ BadPairs π₀, ((n ! : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 3)) := sum_le_sum hper_p
        _ = ((BadPairs π₀).card : ℝ) * ((n ! : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 3)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ ((n : ℝ) / 4) * ((n ! : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 3)) := by gcongr
        _ = (n ! : ℝ) * ((n : ℝ) ^ ((n : ℝ) / 4) * (n : ℝ) ^ (-(n : ℝ) / 3)) := by ring
        _ = (n ! : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 12) := by
            rw [← Real.rpow_add hn_pos]; congr 2; ring
    have hfib_good : (E_good.card : ℝ) ≤
        (n ! : ℝ) * ∑ π₀ ∈ Good0, ((Bad2 π₀).card : ℝ) := by
      have hnat : E_good.card ≤
          (Good0.biUnion fun π₀ ↦
            ((Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ Bad2 π₀).image
              fun q ↦ eTriple.symm (π₀, q.1, q.2)).card := by
        refine card_le_card fun σ hσ ↦ ?_
        obtain ⟨hcyc, c, R, hval, hu0, hu2⟩ := (mem_filter.mp hσ).2
        refine mem_biUnion.mpr ⟨σ 0, mem_filter.mpr ⟨mem_univ _, hcyc⟩,
          mem_image.mpr ⟨(σ 1, σ 2), mem_product.mpr ⟨mem_univ _,
            mem_biUnion.mpr ⟨(c, R), mem_badValidPairs.mpr ⟨hval, hu0⟩,
              mem_filter.mpr ⟨mem_univ _, hu2⟩⟩⟩, eTriple.symm_apply_apply σ⟩⟩
      have hnat2 : E_good.card ≤ n ! * ∑ π₀ ∈ Good0, (Bad2 π₀).card := by
        calc E_good.card
            ≤ ∑ π₀ ∈ Good0,
                (((Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ Bad2 π₀).image
                  fun q ↦ eTriple.symm (π₀, q.1, q.2)).card := hnat.trans card_biUnion_le
          _ ≤ ∑ π₀ ∈ Good0,
                ((Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ Bad2 π₀).card :=
              sum_le_sum fun _ _ ↦ card_image_le
          _ = ∑ π₀ ∈ Good0, (n ! * (Bad2 π₀).card) := by
              refine sum_congr rfl fun _ _ ↦ ?_
              rw [card_product, card_univ, Fintype.card_perm, Fintype.card_fin]
          _ = n ! * ∑ π₀ ∈ Good0, (Bad2 π₀).card := (Finset.mul_sum ..).symm
      exact_mod_cast hnat2
    have hsum_good : (E_good.card : ℝ) ≤ ((n ! : ℝ) ^ 3) * (n : ℝ) ^ (-(n : ℝ) / 12) := by
      calc (E_good.card : ℝ)
          ≤ (n ! : ℝ) * ∑ π₀ ∈ Good0, ((Bad2 π₀).card : ℝ) := hfib_good
        _ ≤ (n ! : ℝ) * ∑ _π₀ ∈ Good0, ((n ! : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 12)) := by
            gcongr with π₀ hπ₀; exact hper_π₀ π₀ hπ₀
        _ = (n ! : ℝ) * ((Good0.card : ℝ) * ((n ! : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 12))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (n ! : ℝ) * ((n ! : ℝ) * ((n ! : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 12))) := by
            gcongr
            exact_mod_cast (card_le_univ Good0).trans_eq
              (by rw [Fintype.card_perm, Fintype.card_fin])
        _ = ((n ! : ℝ) ^ 3) * (n : ℝ) ^ (-(n : ℝ) / 12) := by ring
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hunion : (E_bad.card : ℝ) ≤ (E_cyc.card : ℝ) + (E_good.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le E_cyc E_good)
  calc (E_bad.card : ℝ) / ((n ! : ℝ) ^ 3)
      ≤ ((E_cyc.card : ℝ) + (E_good.card : ℝ)) / ((n ! : ℝ) ^ 3) :=
        div_le_div_of_nonneg_right hunion (by positivity)
    _ = (E_cyc.card : ℝ) / ((n ! : ℝ) ^ 3) + (E_good.card : ℝ) / ((n ! : ℝ) ^ 3) := add_div ..
    _ ≤ 1 / Real.logb 2 (n : ℝ) + (n : ℝ) ^ (-(n : ℝ) / 12) := add_le_add hEcyc_le hEgood_le

end ObservationsAndLemma37

/-! ### Ball growth in `permSimpleGraph` and Case 1 canonical cost lower bound -/

section Case1CanonicalLowerBound

/-- Degree-6 ball growth bound in `permSimpleGraph σ`: for every vertex `v` and radius `r`,
the number of vertices at distance at most `r` from `v` is at most `7 ^ r`. -/
theorem card_ball_permSimpleGraph_le {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n))
    (hconn : (permSimpleGraph σ).Connected) (v : Fin n) (r : ℕ) :
    #{u : Fin n | (permSimpleGraph σ).dist v u ≤ r} ≤ 7 ^ r := by
  classical
  induction r with
  | zero =>
    have hsub : (Finset.univ.filter fun u : Fin n ↦ (permSimpleGraph σ).dist v u ≤ 0) ⊆ {v} := by
      intro u hu
      have h0 : (permSimpleGraph σ).dist v u = 0 := Nat.le_zero.mp (mem_filter.mp hu).2
      have hEq : v = u := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (not_not.mpr (hconn v u))
      exact mem_singleton.mpr hEq.symm
    exact (card_le_card hsub).trans (by simp)
  | succ r ih =>
    let B := Finset.univ.filter fun u : Fin n ↦ (permSimpleGraph σ).dist v u ≤ r
    have hsub : (Finset.univ.filter fun u : Fin n ↦ (permSimpleGraph σ).dist v u ≤ r + 1) ⊆
        B.biUnion fun w ↦ insert w ((permSimpleGraph σ).neighborFinset w) := by
      intro u hu
      have hdu : (permSimpleGraph σ).dist v u ≤ r + 1 := (mem_filter.mp hu).2
      by_cases hle : (permSimpleGraph σ).dist v u ≤ r
      · exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hle⟩, mem_insert_self _ _⟩
      · have hEq : (permSimpleGraph σ).dist v u = r + 1 := by omega
        obtain ⟨p, hp⟩ := (hconn v u).exists_walk_length_eq_dist
        cases hrev : p.reverse with
        | nil =>
          have : p.length = 0 := by have := congrArg Walk.length hrev; simpa using this
          omega
        | @cons _ w _ hadj q =>
          have hqw : (permSimpleGraph σ).dist v w ≤ r := by
            have hqlen : q.length + 1 = p.length := by
              have := congrArg Walk.length hrev; simpa [Walk.length_reverse] using this.symm
            have hdw : (permSimpleGraph σ).dist v w ≤ q.length := by
              simpa [Walk.length_reverse] using (permSimpleGraph σ).dist_le q.reverse
            omega
          exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hqw⟩,
            mem_insert_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm)⟩
    calc #{u : Fin n | (permSimpleGraph σ).dist v u ≤ r + 1}
        ≤ ∑ w ∈ B, (insert w ((permSimpleGraph σ).neighborFinset w)).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _w ∈ B, 7 := sum_le_sum fun w _ ↦
          (card_insert_le _ _).trans (Nat.add_le_add_right (permSimpleGraph_degree_le_six σ w) 1)
      _ = B.card * 7 := by rw [sum_const, smul_eq_mul]
      _ ≤ 7 ^ r * 7 := Nat.mul_le_mul_right 7 ih
      _ = 7 ^ (r + 1) := (pow_succ 7 r).symm

/-- **Section 3.2, Case 1 (`main.tex` lines 438–452)**: if `σ` avoids the bad event of Lemma 3.7,
`badMultiEdgeCount σ + #(E(G') \ E(G)) ≤ n / 20`, and a canonical solution `cs` on `G ≤ G'` has
size `≤ L` and large-cluster total size `≤ 0.1 n`, then
`cs.toSteiner.cost ≥ (ε / 600) · n · log₂ (log₂ n)`. -/
theorem canonical_cost_ge_case1 {n L D : ℕ} {ε : ℝ} (hn : 4 ≤ n) (hε : 0 < ε)
    {σ : Fin 3 → Equiv.Perm (Fin n)} (hconn' : (permSimpleGraph σ).Connected)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hGconn : G.Connected)
    (hGle : G ≤ permSimpleGraph σ) (T : Finset (Fin n))
    (h7D : 7 ^ Nat.floor (ε * Real.logb 2 (Real.logb 2 (n : ℝ)) / 30) ≤ D)
    (hdel : (badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card : ℝ) ≤
      (n : ℝ) / 20)
    (hgood37 : ∀ (c : Fin n → Fin L) (R : Fin L → Fin L → Bool),
      ValidColoringPair n L D c R →
        n ≤ 10 * unfriendlyDirectedCount (σ 0) c R ∨
        n ≤ 10 * unfriendlyDirectedCount (σ 2) c R)
    (cs : CanonicalSolution G hGconn T)
    (hsize : cs.toSteiner.size ≤ L)
    (hsmall : (∑ F ∈ cs.toSteiner.clusters.filter
        (fun F ↦ (n : ℝ) ^ (1 / 10 : ℝ) ≤ (F.card : ℝ)), (F.card : ℝ)) ≤
      (1 / 10 : ℝ) * (n : ℝ)) :
    (ε / 600) * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ cs.toSteiner.cost := by
  classical
  have hlog2_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) := by
          rw [Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  have hll_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) :=
    Real.logb_pos (by norm_num) (by linarith)
  let r : ℕ := Nat.floor (ε * Real.logb 2 (Real.logb 2 (n : ℝ)) / 30)
  let M : ℕ := cs.toSteiner.clusters.card
  have hM_le_L : M ≤ L := by simpa [M, cs.toSteiner.size_eq_card] using hsize
  let eCl : cs.toSteiner.clusters ≃ Fin M := cs.toSteiner.clusters.equivFin
  let emb : Fin M ↪ Fin L := Fin.castLEEmb hM_le_L
  let c : Fin n → Fin L := fun v ↦ emb (eCl (cs.toSteiner.clusterOf v))
  let R : Fin L → Fin L → Bool := fun a b ↦
    if ha : a.1 < M then
      if hb : b.1 < M then
        decide ((permSimpleGraph σ).dist
          (cs.center (eCl.symm ⟨a.1, ha⟩)) (cs.center (eCl.symm ⟨b.1, hb⟩)) ≤ r)
      else false
    else false
  have hc_fiber : ∀ a : Fin L,
      (Finset.univ.filter fun v : Fin n ↦ c v = a) =
        if ha : a.1 < M then (eCl.symm ⟨a.1, ha⟩).1 else ∅ := by
    intro a
    by_cases ha : a.1 < M
    · simp only [ha, ↓reduceDIte]
      ext v
      simp only [mem_filter, mem_univ, true_and, c, emb, Fin.castLEEmb_apply]
      constructor
      · intro hEq
        have hfin : eCl (cs.toSteiner.clusterOf v) = ⟨a.1, ha⟩ :=
          Fin.ext (by simpa using congrArg Fin.val hEq)
        have hcl : cs.toSteiner.clusterOf v = eCl.symm ⟨a.1, ha⟩ :=
          (Equiv.eq_symm_apply eCl).mpr hfin
        rw [← hcl]; exact cs.toSteiner.mem_clusterOf v
      · intro hv
        have hcl : cs.toSteiner.clusterOf v = eCl.symm ⟨a.1, ha⟩ :=
          cs.toSteiner.clusterOf_eq_of_mem hv
        rw [hcl, eCl.apply_symm_apply]
        exact Fin.ext rfl
    · simp only [ha, ↓reduceDIte]
      ext v
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, c, emb]
      intro hEq
      have hlt : (eCl (cs.toSteiner.clusterOf v)).1 < M := (eCl (cs.toSteiner.clusterOf v)).2
      have hv_eq : (eCl (cs.toSteiner.clusterOf v)).1 = a.1 := congrArg Fin.val hEq
      exact ha (hv_eq ▸ hlt)
  have hval : ValidColoringPair n L D c R := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      by_cases ha : a.1 < M <;> by_cases hb : b.1 < M <;> simp only [R, ha, hb, ↓reduceDIte]
      rw [SimpleGraph.dist_comm]
    · intro a
      by_cases ha : a.1 < M
      · let v_a := cs.center (eCl.symm ⟨a.1, ha⟩)
        have hcard_le : #{b : Fin L | R a b = true} ≤
            #{u : Fin n | (permSimpleGraph σ).dist v_a u ≤ r} := by
          refine Finset.card_le_card_of_injOn
            (fun b ↦ if hb : b.1 < M then cs.center (eCl.symm ⟨b.1, hb⟩) else v_a) ?_ ?_
          · intro b hb
            have hRab : R a b = true := (mem_filter.mp (mem_coe.mp hb)).2
            have hbM : b.1 < M := by
              by_contra hnot; simp [R, ha, hnot] at hRab
            simp only [R, ha, hbM, ↓reduceDIte, decide_eq_true_eq] at hRab
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by simp [hbM, v_a, hRab]⟩)
          · intro b₁ hb₁ b₂ hb₂ hEq
            have hb1M : b₁.1 < M := by
              by_contra hnot
              have hRab := (mem_filter.mp (mem_coe.mp hb₁)).2
              simp [R, ha, hnot] at hRab
            have hb2M : b₂.1 < M := by
              by_contra hnot
              have hRab := (mem_filter.mp (mem_coe.mp hb₂)).2
              simp [R, ha, hnot] at hRab
            simp only [hb1M, hb2M, ↓reduceDIte] at hEq
            have hsym := cs.center_injective hEq
            exact Fin.ext (Fin.mk.inj (eCl.symm.injective hsym))
        exact hcard_le.trans ((card_ball_permSimpleGraph_le σ hconn' v_a r).trans h7D)
      · have hempty : #{b : Fin L | R a b = true} = 0 := by simp [R, ha]
        rw [hempty]; exact Nat.zero_le _
    · have haM_of : ∀ a ∈ (Finset.univ : Finset (Fin L)).filter
          (fun a ↦ (n : ℝ) ^ (1 / 10 : ℝ) ≤ (#{v : Fin n | c v = a} : ℝ)), a.1 < M := by
        intro a ha
        by_contra hnot
        have hge := (mem_filter.mp ha).2
        have hf := hc_fiber a
        simp only [hnot, ↓reduceDIte] at hf
        rw [hf, card_empty, Nat.cast_zero] at hge
        have hpos : (0 : ℝ) < (n : ℝ) ^ (1 / 10 : ℝ) :=
          Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
        linarith
      have hsum_eq :
          (∑ a ∈ (Finset.univ : Finset (Fin L)).filter
              (fun a ↦ (n : ℝ) ^ (1 / 10 : ℝ) ≤ (#{v : Fin n | c v = a} : ℝ)),
            (#{v : Fin n | c v = a} : ℝ)) =
          ∑ F ∈ cs.toSteiner.clusters.filter
              (fun F ↦ (n : ℝ) ^ (1 / 10 : ℝ) ≤ (F.card : ℝ)), (F.card : ℝ) := by
        refine Finset.sum_bij (fun a ha ↦ (eCl.symm ⟨a.1, haM_of a ha⟩).1) ?_ ?_ ?_ ?_
        · intro a ha
          have haM := haM_of a ha
          have hge := (mem_filter.mp ha).2
          have hf := hc_fiber a
          simp only [haM, ↓reduceDIte] at hf
          rw [hf] at hge
          exact mem_filter.mpr ⟨(eCl.symm ⟨a.1, haM⟩).2, hge⟩
        · intro a₁ ha₁ a₂ ha₂ hEq
          exact Fin.ext (Fin.mk.inj (eCl.symm.injective (Subtype.ext hEq)))
        · intro F hF
          obtain ⟨hFcl, hFcard⟩ := mem_filter.mp hF
          let a : Fin L := emb (eCl ⟨F, hFcl⟩)
          have haM : a.1 < M := (eCl ⟨F, hFcl⟩).2
          refine ⟨a, ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            have hf := hc_fiber a
            simp only [haM, ↓reduceDIte] at hf
            rw [hf]
            have hsym : eCl.symm ⟨a.1, haM⟩ = ⟨F, hFcl⟩ := by
              have : (⟨a.1, haM⟩ : Fin M) = eCl ⟨F, hFcl⟩ := Fin.ext rfl
              rw [this, eCl.symm_apply_apply]
            rw [hsym]; exact hFcard
          · have : (⟨a.1, haM⟩ : Fin M) = eCl ⟨F, hFcl⟩ := Fin.ext rfl
            rw [this, eCl.symm_apply_apply]
        · intro a ha
          have hf := hc_fiber a
          simp only [haM_of a ha, ↓reduceDIte] at hf
          exact congrArg (fun S : Finset (Fin n) ↦ (S.card : ℝ)) hf
      rw [hsum_eq]; exact hsmall
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, n ≤ 10 * unfriendlyDirectedCount (σ j) c R := by
    rcases hgood37 c R hval with h0 | h2
    · exact ⟨0, h0⟩
    · exact ⟨2, h2⟩
  let UnfDir : Finset (Fin n) := Finset.univ.filter fun v ↦
    c (σ j v) ≠ c v ∧ R (c v) (c (σ j v)) = false
  let GoodDir : Finset (Fin n) := UnfDir.filter fun v ↦
    (v, j) ∉ badMultiEdgeSet σ ∧ s(v, σ j v) ∈ G.edgeFinset
  have hUnf_minus : UnfDir.card ≤ GoodDir.card + badMultiEdgeCount σ +
      ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card := by
    let Bad1 := UnfDir.filter fun v ↦ (v, j) ∈ badMultiEdgeSet σ
    let Bad2 := UnfDir.filter fun v ↦
      (v, j) ∉ badMultiEdgeSet σ ∧ s(v, σ j v) ∉ G.edgeFinset
    have hcov : UnfDir ⊆ GoodDir ∪ Bad1 ∪ Bad2 := by
      intro v hv
      by_cases h1 : (v, j) ∈ badMultiEdgeSet σ
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv, h1⟩))
      · by_cases h2 : s(v, σ j v) ∈ G.edgeFinset
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv, h1, h2⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hv, h1, h2⟩)
    have hBad1_le : Bad1.card ≤ badMultiEdgeCount σ := by
      rw [badMultiEdgeCount_eq_card]
      refine Finset.card_le_card_of_injOn (fun v ↦ (v, j)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
      intro v hv; exact mem_coe.mpr (mem_filter.mp (mem_coe.mp hv)).2
    have hBad2_le : Bad2.card ≤ ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card := by
      refine Finset.card_le_card_of_injOn (fun v ↦ s(v, σ j v)) ?_ ?_
      · intro v hv
        obtain ⟨_, hnotb, hnotG⟩ := mem_filter.mp (mem_coe.mp hv)
        have hadj := adj_of_not_mem_badMultiEdgeSet hnotb
        exact mem_coe.mpr (mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, hnotG⟩)
      · intro v₁ hv₁ v₂ hv₂ hEq
        have hnotb := (mem_filter.mp (mem_coe.mp hv₁)).2.1
        exact (Prod.mk.inj (eq_of_sym2_eq_of_not_mem_badMultiEdgeSet hnotb hEq.symm)).1.symm
    have hcard := card_le_card hcov
    have hu1 := card_union_le (GoodDir ∪ Bad1) Bad2
    have hu2 := card_union_le GoodDir Bad1
    omega
  let UnfEdges : Finset (Sym2 (Fin n)) := GoodDir.image fun v ↦ s(v, σ j v)
  have hUnfEdges_card : UnfEdges.card = GoodDir.card := by
    refine card_image_of_injOn fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_
    have hnotb := (mem_filter.mp (mem_coe.mp hv₁)).2.1
    exact (Prod.mk.inj (eq_of_sym2_eq_of_not_mem_badMultiEdgeSet hnotb hEq.symm)).1.symm
  have hUnfEdges_sub : UnfEdges ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hv).2.2
  have hUnfEdges_ge : (n : ℝ) / 20 ≤ (UnfEdges.card : ℝ) := by
    have h1 : (n : ℝ) ≤ 10 * (UnfDir.card : ℝ) := by exact_mod_cast hj
    have h2 : (UnfDir.card : ℝ) ≤ (GoodDir.card : ℝ) + (badMultiEdgeCount σ : ℝ) +
        (((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card : ℝ) := by
      exact_mod_cast hUnf_minus
    rw [hUnfEdges_card]
    linarith
  have hcost_edge : ∀ e ∈ UnfEdges,
      ε * Real.logb 2 (Real.logb 2 (n : ℝ)) / 30 <
        Sym2.lift ⟨fun u v ↦ cs.toSteiner.toLpMetricSolution.metric.dist u v,
          fun _ _ ↦ cs.toSteiner.toLpMetricSolution.metric.dist_comm _ _⟩ e := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    have hv_unf := mem_filter.mp (mem_filter.mp hv).1
    have hRfalse : R (c v) (c (σ j v)) = false := hv_unf.2.2
    have haM : (c v).1 < M := (eCl (cs.toSteiner.clusterOf v)).2
    have hbM : (c (σ j v)).1 < M := (eCl (cs.toSteiner.clusterOf (σ j v))).2
    simp only [R, haM, hbM, ↓reduceDIte, decide_eq_false_iff_not, not_le] at hRfalse
    have hsym_v : eCl.symm ⟨(c v).1, haM⟩ = cs.toSteiner.clusterOf v := by
      have : (⟨(c v).1, haM⟩ : Fin M) = eCl (cs.toSteiner.clusterOf v) := Fin.ext rfl
      rw [this, eCl.symm_apply_apply]
    have hsym_w : eCl.symm ⟨(c (σ j v)).1, hbM⟩ = cs.toSteiner.clusterOf (σ j v) := by
      have : (⟨(c (σ j v)).1, hbM⟩ : Fin M) = eCl (cs.toSteiner.clusterOf (σ j v)) := Fin.ext rfl
      rw [this, eCl.symm_apply_apply]
    rw [hsym_v, hsym_w] at hRfalse
    have hdist_mono :
        (permSimpleGraph σ).dist (cs.center (cs.toSteiner.clusterOf v))
          (cs.center (cs.toSteiner.clusterOf (σ j v))) ≤
        G.dist (cs.center (cs.toSteiner.clusterOf v))
          (cs.center (cs.toSteiner.clusterOf (σ j v))) := by
      obtain ⟨p, hp⟩ := (hGconn (cs.center (cs.toSteiner.clusterOf v))
        (cs.center (cs.toSteiner.clusterOf (σ j v)))).exists_walk_length_eq_dist
      rw [← hp]
      simpa using (permSimpleGraph σ).dist_le (p.mapLe hGle)
    simp only [Sym2.lift_mk, SteinerSolution.toLpMetricSolution_dist, cs.dist_eq]
    have hgt_r : r + 1 ≤ G.dist (cs.center (cs.toSteiner.clusterOf v))
        (cs.center (cs.toSteiner.clusterOf (σ j v))) := by omega
    have hfl_lt : ε * Real.logb 2 (Real.logb 2 (n : ℝ)) / 30 < (r : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hgt_R : ((r : ℝ) + 1) ≤ (G.dist (cs.center (cs.toSteiner.clusterOf v))
        (cs.center (cs.toSteiner.clusterOf (σ j v))) : ℝ) := by exact_mod_cast hgt_r
    linarith
  rw [SteinerSolution.cost_eq_edgeCost, ZeroExtInstance.ofUnweightedGraph_graph,
    ZeroExtInstance.ofUnweightedGraph_edgeWeight, edgeCost_eq_sum]
  calc (ε / 600) * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ))
      = ((n : ℝ) / 20) * (ε * Real.logb 2 (Real.logb 2 (n : ℝ)) / 30) := by ring
    _ ≤ (UnfEdges.card : ℝ) * (ε * Real.logb 2 (Real.logb 2 (n : ℝ)) / 30) :=
        mul_le_mul_of_nonneg_right hUnfEdges_ge (by positivity)
    _ = ∑ _e ∈ UnfEdges, (ε * Real.logb 2 (Real.logb 2 (n : ℝ)) / 30) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ UnfEdges, (1 : ℝ) *
          Sym2.lift ⟨fun u v ↦ cs.toSteiner.toLpMetricSolution.metric.dist u v,
            fun _ _ ↦ cs.toSteiner.toLpMetricSolution.metric.dist_comm _ _⟩ e :=
        sum_le_sum fun e he ↦ by rw [one_mul]; exact (hcost_edge e he).le
    _ ≤ ∑ e ∈ G.edgeFinset, (1 : ℝ) *
          Sym2.lift ⟨fun u v ↦ cs.toSteiner.toLpMetricSolution.metric.dist u v,
            fun _ _ ↦ cs.toSteiner.toLpMetricSolution.metric.dist_comm _ _⟩ e := by
        refine sum_le_sum_of_subset_of_nonneg hUnfEdges_sub fun e _ _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          rw [one_mul, Sym2.lift_mk]
          exact cs.toSteiner.toLpMetricSolution.metric.dist_nonneg u v

end Case1CanonicalLowerBound

end Papers.arxiv_2401_09585
