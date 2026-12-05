module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Calinescu, Gruia Calinescu, Sami
   Davies, Samir Khuller, Shirley Zhang, "Online Flexible Busy Time Scheduling on Heterogeneous
   Machines", arXiv:2402.11109, https://arxiv.org/abs/2402.11109. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2402_11109.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offline Optimal Cost Lower Bound via Valid Interval Assignments

This module formalizes Section 3.2 (`sec: lower-bound`) and Appendix B (`sec: app-tight-lb`) of
*Online Flexible Busy Time Scheduling on Heterogeneous Machines* (`arXiv:2402.11109`):

## Main definitions

- `IntervalEntry`: a tuple `(I, t_I, J_I)` consisting of a nonempty closed interval `[lo, hi]`,
  a machine type `t_I : ℕ`, and a job subset `J_I : Finset ι`.
- `IsValidIntervalAssignment`: Definition `def: characterization` (Conditions 1–4 for a multiset
  of interval entries).
- `sigma`: total weight `∑_{I ∈ ℒ} 2^{t_I}` of an interval assignment.
- `batchJobCredit`: the credit distribution function from the proof of Lemma `lem: valid-assgn-lb`.

## Main results

- `claim_helper_1`: Claim `claim: helper-1`, `2^{t_I} / |J_I| ≤ 2^{k + 1} / B_k` when `t_I > k`.
- `claim_helper_2`: Claim `claim: helper-2`, total credits distributed by a batch of type `k` to
  jobs in intervals of type `≤ k` is at most `2^{k + 1}`.
- `claim_helper_3`: Claim `claim: helper-3`, total credits distributed by a batch of type `k` to
  jobs in intervals of type `> k` is at most `2^{k + 1}`.
- `valid_interval_assignment_opt_lb`: Lemma `lem: valid-assgn-lb`,
  `(1 / 4) * sigma A ≤ optCost M.capacity Pow2MachineSpec.cost job J`.
- `valid_interval_assignment_lb_tight`: Appendix B Lemma `l_lb_tight`, showing the constant `1 / 4`
  is tight up to any `ε > 0`.
-/

public section

namespace Papers.arxiv_2402_11109

open scoped BigOperators

/-! ### Definition `def: characterization`: Valid Interval Assignments -/

/-- A single tuple `(I, t_I, J_I)` of an interval assignment (Definition `def: characterization`),
where `I = [lo, hi]` is a nonempty closed integral interval, `machineType` is `t_I`, and `jobs` is
`J_I`. -/
@[ext]
structure IntervalEntry (ι : Type*) where
  /-- Left endpoint of the closed interval `I`. -/
  lo : ℕ
  /-- Right endpoint of the closed interval `I`. -/
  hi : ℕ
  /-- The interval `[lo, hi]` is nonempty (`lo ≤ hi`). -/
  lo_le_hi : lo ≤ hi
  /-- Associated machine type `t_I`. -/
  machineType : ℕ
  /-- Set of jobs `J_I` assigned to this interval. -/
  jobs : Finset ι

/-- Required job count for an interval of type `t` in a valid interval assignment:
`1` when `t = 0`, and `B_{t - 1}` when `t ≥ 1`. -/
def intervalTargetCard (M : Pow2MachineSpec) (t : ℕ) : ℕ :=
  if t = 0 then 1 else M.capacity (t - 1)

/-- `intervalTargetCard M 0 = 1`. -/
@[simp] theorem intervalTargetCard_zero (M : Pow2MachineSpec) :
    intervalTargetCard M 0 = 1 := by rfl

/-- `intervalTargetCard M t = M.capacity (t - 1)` for `t ≠ 0`. -/
theorem intervalTargetCard_of_ne_zero (M : Pow2MachineSpec) {t : ℕ} (ht : t ≠ 0) :
    intervalTargetCard M t = M.capacity (t - 1) := by
  unfold intervalTargetCard
  simp [ht]

/-- `intervalTargetCard M t` is always at least `1`. -/
theorem intervalTargetCard_pos (M : Pow2MachineSpec) (t : ℕ) : 1 ≤ intervalTargetCard M t := by
  unfold intervalTargetCard
  split_ifs
  · exact le_rfl
  · exact M.capacity_pos (t - 1)

/-- A list (representing a multiset) `A` of `IntervalEntry` tuples is a *valid interval assignment*
for `(M, job, J)` (Definition `def: characterization`) when:
1. every `J_I ⊆ J` has `|J_I| = 1` if `t_I = 0` and `|J_I| = B_{t_I - 1}` if `t_I ≥ 1`,
2. for every `j ∈ J_I`, `[r_j, d_j] ⊆ I`,
3. distinct entries in `A` with the same type have disjoint intervals (`hi₁ < lo₂ ∨ hi₂ < lo₁`),
4. every job belongs to at most one `J_I` (distinct entries have disjoint job sets). -/
structure IsValidIntervalAssignment {ι : Type*} (M : Pow2MachineSpec) (job : ι → Job)
    (J : Finset ι) (A : List (IntervalEntry ι)) : Prop where
  /-- Every assigned job set is contained in `J`. -/
  subset : ∀ e ∈ A, e.jobs ⊆ J
  /-- Condition (1): `|J_I| = 1` for `t_I = 0` and `|J_I| = B_{t_I - 1}` for `t_I ≥ 1`. -/
  card_eq : ∀ e ∈ A, e.jobs.card = intervalTargetCard M e.machineType
  /-- Condition (2): `[r_j, d_j] ⊆ [lo, hi]` for every `j ∈ J_I`. -/
  in_interval : ∀ e ∈ A, ∀ j ∈ e.jobs, e.lo ≤ (job j).release ∧ (job j).deadline ≤ e.hi
  /-- Condition (3): distinct entries with the same type have disjoint closed intervals. -/
  same_type_disjoint :
    A.Pairwise (fun e₁ e₂ ↦
      e₁.machineType = e₂.machineType → e₁.hi < e₂.lo ∨ e₂.hi < e₁.lo)
  /-- Condition (4): distinct entries have pairwise disjoint job sets. -/
  jobs_disjoint : A.Pairwise (fun e₁ e₂ ↦ Disjoint e₁.jobs e₂.jobs)

/-- Total weight `σ(A) = ∑_{I ∈ ℒ} 2^{t_I}` of an interval assignment `A`
(Lemma `lem: valid-assgn-lb` and Appendix B). -/
def sigma {ι : Type*} (A : List (IntervalEntry ι)) : ℝ :=
  (A.map fun e ↦ Pow2MachineSpec.cost e.machineType).sum

/-- Semantic characterization of `sigma` as a list sum of machine costs. -/
theorem sigma_eq_sum {ι : Type*} (A : List (IntervalEntry ι)) :
    sigma A = (A.map fun e ↦ Pow2MachineSpec.cost e.machineType).sum := by rfl

/-- Semantic characterization of `sigma` as a sum over indices `Fin A.length`. -/
theorem sigma_eq_sum_fin {ι : Type*} (A : List (IntervalEntry ι)) :
    sigma A = ∑ i : Fin A.length, Pow2MachineSpec.cost A[i].machineType := by
  unfold sigma
  rw [Fin.sum_univ_def]
  have hfin : (List.finRange A.length).map (fun i : Fin A.length ↦ A[i]) = A := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  conv_lhs => rw [← hfin, List.map_map]
  rfl

/-- `sigma A` is nonnegative. -/
theorem sigma_nonneg {ι : Type*} (A : List (IntervalEntry ι)) : 0 ≤ sigma A := by
  rw [sigma_eq_sum_fin]
  exact Finset.sum_nonneg fun i _ ↦ Pow2MachineSpec.cost_nonneg _

/-! ### Credit Distribution and Claims `claim: helper-1` – `claim: helper-3` -/

/-- Per-job credit awarded by a batch of type `k` to a job assigned to interval entry `e`:
- `2^{t_I} / |J_I|` when `t_I ≤ k`, and
- `2^{k + 1} / B_k` when `t_I > k`. -/
noncomputable def batchJobCredit {ι : Type*} (M : Pow2MachineSpec) (k : ℕ) (e : IntervalEntry ι) :
    ℝ :=
  if e.machineType ≤ k then
    Pow2MachineSpec.cost e.machineType / (e.jobs.card : ℝ)
  else
    Pow2MachineSpec.cost (k + 1) / (M.capacity k : ℝ)

/-- Claim `claim: helper-1`: whenever `t_I > k` and `|J_I| = B_{t_I - 1}`,
`2^{t_I} / |J_I| ≤ 2^{k + 1} / B_k`. -/
theorem claim_helper_1 {ι : Type*} (M : Pow2MachineSpec) (k : ℕ) (e : IntervalEntry ι)
    (hgt : k < e.machineType) (hcard : e.jobs.card = intervalTargetCard M e.machineType) :
    Pow2MachineSpec.cost e.machineType / (e.jobs.card : ℝ) ≤
      Pow2MachineSpec.cost (k + 1) / (M.capacity k : ℝ) := by
  have hne : e.machineType ≠ 0 := by omega
  have hc : e.jobs.card = M.capacity (e.machineType - 1) := by
    simpa [intervalTargetCard, hne] using hcard
  have hle : k ≤ e.machineType - 1 := by omega
  have hanti : Pow2MachineSpec.cost (e.machineType - 1) / (M.capacity (e.machineType - 1) : ℝ) ≤
      Pow2MachineSpec.cost k / (M.capacity k : ℝ) :=
    M.costPerJob_antitone hle
  have hpow1 : Pow2MachineSpec.cost e.machineType =
      2 * Pow2MachineSpec.cost (e.machineType - 1) := by
    have hsucc : e.machineType = (e.machineType - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact Pow2MachineSpec.cost_succ _
  have hpow2 : Pow2MachineSpec.cost (k + 1) = 2 * Pow2MachineSpec.cost k :=
    Pow2MachineSpec.cost_succ k
  rw [hc, hpow1, hpow2, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hanti (by norm_num)

/-- Every job in `e.jobs` receives credit at least `2^{t_I} / |J_I|` from any batch of type `k`. -/
theorem div_le_batchJobCredit {ι : Type*} (M : Pow2MachineSpec) (k : ℕ) (e : IntervalEntry ι)
    (hcard : e.jobs.card = intervalTargetCard M e.machineType) :
    Pow2MachineSpec.cost e.machineType / (e.jobs.card : ℝ) ≤ batchJobCredit M k e := by
  unfold batchJobCredit
  split_ifs with hle
  · exact le_rfl
  · exact claim_helper_1 M k e (Nat.lt_of_not_ge hle) hcard

/-- Claim `claim: helper-2`: the total credits distributed by a batch `X` of type `k` to jobs
belonging to intervals of type `≤ k` is at most `2^{k + 1}`. -/
theorem claim_helper_2 {ι : Type*} [DecidableEq ι] (M : Pow2MachineSpec) (job : ι → Job)
    (J : Finset ι) (A : List (IntervalEntry ι)) (hA : IsValidIntervalAssignment M job J A)
    (X : Batch ι ℕ) (hwin : ∀ j ∈ X.jobs, (job j).release ≤ X.time ∧ X.time ≤ (job j).deadline) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin A.length ↦ A[i].machineType ≤ X.machineType),
      ∑ _j ∈ X.jobs ∩ A[i].jobs, batchJobCredit M X.machineType A[i] ≤
        Pow2MachineSpec.cost (X.machineType + 1) := by
  let k := X.machineType
  -- Group indices by their machine type `t ∈ {0, ..., k}`.
  have hgroup :
      ∑ i ∈ Finset.univ.filter (fun i : Fin A.length ↦ A[i].machineType ≤ k),
        ∑ _j ∈ X.jobs ∩ A[i].jobs, batchJobCredit M k A[i] =
      ∑ t ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin A.length ↦ A[i].machineType = t),
          ∑ _j ∈ X.jobs ∩ A[i].jobs, batchJobCredit M k A[i] := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext i
      simp [Nat.lt_succ_iff]
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (hi₁.symm.trans hi₂)
  rw [hgroup]
  have hper_type : ∀ t ∈ Finset.range (k + 1),
      ∑ i ∈ Finset.univ.filter (fun i : Fin A.length ↦ A[i].machineType = t),
        ∑ _j ∈ X.jobs ∩ A[i].jobs, batchJobCredit M k A[i] ≤
          Pow2MachineSpec.cost t := by
    intro t ht
    have htle : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    -- Only indices with nonempty `X.jobs ∩ A[i].jobs` can contribute.
    let S_t := Finset.univ.filter
      (fun i : Fin A.length ↦ A[i].machineType = t ∧ (X.jobs ∩ A[i].jobs).Nonempty)
    have hsum_eq :
        ∑ i ∈ Finset.univ.filter (fun i : Fin A.length ↦ A[i].machineType = t),
          ∑ _j ∈ X.jobs ∩ A[i].jobs, batchJobCredit M k A[i] =
        ∑ i ∈ S_t, ∑ _j ∈ X.jobs ∩ A[i].jobs, batchJobCredit M k A[i] := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro i hi
        simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.1
      · intro i hi hni
        simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and] at hi hni
        have hnotne : ¬ (X.jobs ∩ A[i].jobs).Nonempty := fun hne ↦ hni ⟨hi, hne⟩
        rw [Finset.not_nonempty_iff_eq_empty.mp hnotne, Finset.sum_empty]
    rw [hsum_eq]
    -- At most one index in `S_t` exists because `X.time` lies in `A[i]` for every `i ∈ S_t`.
    have hsub : S_t.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i₁ hi₁ i₂ hi₂
      by_contra hne
      simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      obtain ⟨j₁, hj₁⟩ := hi₁.2
      obtain ⟨j₂, hj₂⟩ := hi₂.2
      have h1w := hwin j₁ (Finset.mem_inter.mp hj₁).1
      have h2w := hwin j₂ (Finset.mem_inter.mp hj₂).1
      have h1I := hA.in_interval A[i₁] (List.getElem_mem _) j₁ (Finset.mem_inter.mp hj₁).2
      have h2I := hA.in_interval A[i₂] (List.getElem_mem _) j₂ (Finset.mem_inter.mp hj₂).2
      have hdisj : A[i₁].hi < A[i₂].lo ∨ A[i₂].hi < A[i₁].lo := by
        have hv : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hA.same_type_disjoint) i₁.val i₂.val
            i₁.isLt i₂.isLt hlt (hi₁.1.trans hi₂.1.symm)
        · exact ((List.pairwise_iff_getElem.mp hA.same_type_disjoint) i₂.val i₁.val
            i₂.isLt i₁.isLt hgt (hi₂.1.trans hi₁.1.symm)).symm
      omega
    rcases Nat.eq_zero_or_pos S_t.card with hcard0 | hcardpos
    · have hemp : S_t = ∅ := Finset.card_eq_zero.mp hcard0
      rw [hemp, Finset.sum_empty]
      exact Pow2MachineSpec.cost_nonneg t
    · have hcard1 : S_t.card = 1 := le_antisymm hsub hcardpos
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard1
      have hi : i ∈ S_t := hi_eq ▸ Finset.mem_singleton_self i
      simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hi_eq, Finset.sum_singleton, Finset.sum_const, nsmul_eq_mul]
      unfold batchJobCredit
      simp only [hi.1, htle, ↓reduceIte]
      have hpos_card : (0 : ℝ) < (A[i].jobs.card : ℝ) := by
        have hc := hA.card_eq A[i] (List.getElem_mem _)
        have h1 := intervalTargetCard_pos M A[i].machineType
        exact Nat.cast_pos.mpr (by omega)
      have hle_card : ((X.jobs ∩ A[i].jobs).card : ℝ) ≤ (A[i].jobs.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      have hcost_nn : 0 ≤ Pow2MachineSpec.cost t := Pow2MachineSpec.cost_nonneg t
      calc
        ((X.jobs ∩ A[i].jobs).card : ℝ) * (Pow2MachineSpec.cost t / (A[i].jobs.card : ℝ))
            ≤ (A[i].jobs.card : ℝ) * (Pow2MachineSpec.cost t / (A[i].jobs.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hle_card (div_nonneg hcost_nn (le_of_lt hpos_card))
        _ = Pow2MachineSpec.cost t := mul_div_cancel₀ _ (ne_of_gt hpos_card)
  calc
    ∑ t ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin A.length ↦ A[i].machineType = t),
          ∑ _j ∈ X.jobs ∩ A[i].jobs, batchJobCredit M k A[i]
      ≤ ∑ t ∈ Finset.range (k + 1), Pow2MachineSpec.cost t :=
        Finset.sum_le_sum hper_type
    _ = (2 : ℝ) ^ (k + 1) - 1 := by
        simp only [Pow2MachineSpec.cost_eq_pow]
        have hgeom : ∀ m : ℕ, ∑ t ∈ Finset.range m, (2 : ℝ) ^ t = (2 : ℝ) ^ m - 1 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
        exact hgeom (k + 1)
    _ ≤ Pow2MachineSpec.cost (k + 1) := by
        rw [Pow2MachineSpec.cost_eq_pow]
        linarith

/-- Claim `claim: helper-3`: the total credits distributed by a batch `X` of type `k` (with
`|X.jobs| ≤ B_k`) to jobs belonging to intervals of type `> k` is at most `2^{k + 1}`. -/
theorem claim_helper_3 {ι : Type*} [DecidableEq ι] (M : Pow2MachineSpec) (job : ι → Job)
    (J : Finset ι) (A : List (IntervalEntry ι)) (hA : IsValidIntervalAssignment M job J A)
    (X : Batch ι ℕ) (hcap : X.jobs.card ≤ M.capacity X.machineType) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin A.length ↦ X.machineType < A[i].machineType),
      ∑ _j ∈ X.jobs ∩ A[i].jobs, batchJobCredit M X.machineType A[i] ≤
        Pow2MachineSpec.cost (X.machineType + 1) := by
  let k := X.machineType
  let I_gt := Finset.univ.filter (fun i : Fin A.length ↦ k < A[i].machineType)
  have hterm : ∀ i ∈ I_gt,
      ∑ _j ∈ X.jobs ∩ A[i].jobs, batchJobCredit M k A[i] =
        ((X.jobs ∩ A[i].jobs).card : ℝ) * (Pow2MachineSpec.cost (k + 1) / (M.capacity k : ℝ)) := by
    intro i hi
    have hgt : k < A[i].machineType := (Finset.mem_filter.mp hi).2
    have hnotle : ¬ A[i].machineType ≤ k := by omega
    simp only [batchJobCredit, hnotle, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  -- Pairwise disjointness of `X.jobs ∩ A[i].jobs` across indices `i`.
  have hdisj : Set.PairwiseDisjoint (I_gt : Set (Fin A.length)) (fun i ↦ X.jobs ∩ A[i].jobs) := by
    intro i₁ _ i₂ _ hne
    have hdisjA : Disjoint A[i₁].jobs A[i₂].jobs := by
      have hv : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hA.jobs_disjoint) i₁.val i₂.val i₁.isLt i₂.isLt hlt
      · exact ((List.pairwise_iff_getElem.mp hA.jobs_disjoint)
          i₂.val i₁.val i₂.isLt i₁.isLt hgt).symm
    exact hdisjA.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum_card : (∑ i ∈ I_gt, (X.jobs ∩ A[i].jobs).card) ≤ M.capacity k := by
    rw [← Finset.card_biUnion hdisj]
    have hsub : I_gt.biUnion (fun i ↦ X.jobs ∩ A[i].jobs) ⊆ X.jobs := by
      intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨i, _, hji⟩
      exact (Finset.mem_inter.mp hji).1
    exact le_trans (Finset.card_le_card hsub) hcap
  have hpos_cap : (0 : ℝ) < (M.capacity k : ℝ) := Nat.cast_pos.mpr (M.capacity_pos k)
  have hcast : (∑ i ∈ I_gt, ((X.jobs ∩ A[i].jobs).card : ℝ)) ≤ (M.capacity k : ℝ) := by
    exact_mod_cast hsum_card
  calc
    (∑ i ∈ I_gt, ((X.jobs ∩ A[i].jobs).card : ℝ)) *
        (Pow2MachineSpec.cost (k + 1) / (M.capacity k : ℝ))
      ≤ (M.capacity k : ℝ) * (Pow2MachineSpec.cost (k + 1) / (M.capacity k : ℝ)) :=
        mul_le_mul_of_nonneg_right hcast
          (div_nonneg (Pow2MachineSpec.cost_nonneg _) (le_of_lt hpos_cap))
    _ = Pow2MachineSpec.cost (k + 1) := mul_div_cancel₀ _ (ne_of_gt hpos_cap)

/-- Schedule-level form of Lemma `lem: valid-assgn-lb`: every valid schedule `S` has cost at least
`(1 / 4) * sigma A`. -/
theorem valid_interval_assignment_schedule_lb {ι : Type*} (M : Pow2MachineSpec) (job : ι → Job)
    (J : Finset ι) (A : List (IntervalEntry ι)) (hA : IsValidIntervalAssignment M job J A)
    (S : List (Batch ι ℕ)) (hS : IsValidSchedule M.capacity job J S) :
    (1 / 4 : ℝ) * sigma A ≤ scheduleCost Pow2MachineSpec.cost S := by
  classical
  -- Consider the double sum of credits over all batches `b` in `S` and all intervals `i` in `A`.
  let totalCredit : ℝ :=
    ∑ b : Fin S.length, ∑ i : Fin A.length,
      ∑ _j ∈ S[b].jobs ∩ A[i].jobs, batchJobCredit M S[b].machineType A[i]
  -- Upper bound: each batch `b` distributes at most `4 * 2^{k_b}` credits.
  have hupper : totalCredit ≤ 4 * scheduleCost Pow2MachineSpec.cost S := by
    have hbatch_ub : ∀ b : Fin S.length,
        ∑ i : Fin A.length,
          ∑ _j ∈ S[b].jobs ∩ A[i].jobs, batchJobCredit M S[b].machineType A[i] ≤
            4 * Pow2MachineSpec.cost S[b].machineType := by
      intro b
      have hsplit := (Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin A.length)))
        (p := fun i : Fin A.length ↦ A[i].machineType ≤ S[b].machineType)
        (f := fun i : Fin A.length ↦
          ∑ _j ∈ S[b].jobs ∩ A[i].jobs, batchJobCredit M S[b].machineType A[i])).symm
      rw [hsplit]
      have hfilt_eq :
          Finset.univ.filter (fun i : Fin A.length ↦ ¬ A[i].machineType ≤ S[b].machineType) =
          Finset.univ.filter (fun i : Fin A.length ↦ S[b].machineType < A[i].machineType) := by
        ext i; simp [not_le]
      rw [hfilt_eq]
      have hc2 := claim_helper_2 M job J A hA S[b] (hS.in_window S[b] (List.getElem_mem _))
      have hc3 := claim_helper_3 M job J A hA S[b] (hS.card_le S[b] (List.getElem_mem _))
      have hpow : Pow2MachineSpec.cost (S[b].machineType + 1) =
          2 * Pow2MachineSpec.cost S[b].machineType :=
        Pow2MachineSpec.cost_succ _
      linarith
    have hsum_ub := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hbatch_ub b
    rw [← Finset.mul_sum] at hsum_ub
    have hsc : scheduleCost Pow2MachineSpec.cost S =
        ∑ b : Fin S.length, Pow2MachineSpec.cost S[b].machineType := by
      rw [scheduleCost_eq_sum, Fin.sum_univ_def]
      have hfin : (List.finRange S.length).map (fun b : Fin S.length ↦ S[b]) = S := by
        apply List.ext_getElem (by simp)
        intro i _ _; simp
      conv_lhs => rw [← hfin, List.map_map]
      rfl
    rw [hsc]
    exact hsum_ub
  -- Lower bound: every job `j ∈ A[i].jobs` is covered by `S` and receives `≥ 2^{t_i}/|J_i|`.
  have hlower : sigma A ≤ totalCredit := by
    rw [sigma_eq_sum_fin]
    change ∑ i : Fin A.length, Pow2MachineSpec.cost A[i].machineType ≤
      ∑ b : Fin S.length, ∑ i : Fin A.length,
        ∑ _j ∈ S[b].jobs ∩ A[i].jobs, batchJobCredit M S[b].machineType A[i]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcard_eq : A[i].jobs.card = intervalTargetCard M A[i].machineType :=
      hA.card_eq A[i] (List.getElem_mem _)
    have hpos_card : (0 : ℝ) < (A[i].jobs.card : ℝ) := by
      have h1 := intervalTargetCard_pos M A[i].machineType
      exact Nat.cast_pos.mpr (by omega)
    have hstep1 :
        ∑ b : Fin S.length,
          ∑ _j ∈ S[b].jobs ∩ A[i].jobs,
            (Pow2MachineSpec.cost A[i].machineType / (A[i].jobs.card : ℝ)) ≤
        ∑ b : Fin S.length,
          ∑ _j ∈ S[b].jobs ∩ A[i].jobs, batchJobCredit M S[b].machineType A[i] := by
      refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      exact div_le_batchJobCredit M S[b].machineType A[i] hcard_eq
    have hdisj_b : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin S.length)) : Set (Fin S.length))
        (fun b ↦ S[b].jobs ∩ A[i].jobs) := by
      intro b₁ _ b₂ _ hne
      have hv : b₁.val ≠ b₂.val := fun h ↦ hne (Fin.ext h)
      have hdisjS : Disjoint S[b₁].jobs S[b₂].jobs := by
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hS.pairwise_disjoint)
            b₁.val b₂.val b₁.isLt b₂.isLt hlt
        · exact ((List.pairwise_iff_getElem.mp hS.pairwise_disjoint)
            b₂.val b₁.val b₂.isLt b₁.isLt hgt).symm
      exact hdisjS.mono Finset.inter_subset_left Finset.inter_subset_left
    have hbiUnion_eq : (Finset.univ : Finset (Fin S.length)).biUnion
        (fun b ↦ S[b].jobs ∩ A[i].jobs) = A[i].jobs := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, hj⟩; exact hj
      · intro hj
        have hjJ : j ∈ J := hA.subset A[i] (List.getElem_mem _) hj
        obtain ⟨b, hb, _⟩ := hS.existsUnique_batch_index hjJ
        exact ⟨b, hb, hj⟩
    have heq_cost : Pow2MachineSpec.cost A[i].machineType =
        ∑ b : Fin S.length,
          ∑ _j ∈ S[b].jobs ∩ A[i].jobs,
            (Pow2MachineSpec.cost A[i].machineType / (A[i].jobs.card : ℝ)) := by
      rw [← Finset.sum_biUnion hdisj_b, hbiUnion_eq, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ (ne_of_gt hpos_card)]
    rw [heq_cost]
    exact hstep1
  linarith

/-- Lemma `lem: valid-assgn-lb`: for any valid interval assignment `A` on `(M, job, J)` under
Assumption `assm: cost-ratios` and Proposition `prop: cost-per-person`,
`optCost M.capacity Pow2MachineSpec.cost job J ≥ (1 / 4) * sigma A`. -/
theorem valid_interval_assignment_opt_lb {ι : Type*} (M : Pow2MachineSpec) (job : ι → Job)
    (J : Finset ι) (A : List (IntervalEntry ι)) (hA : IsValidIntervalAssignment M job J A) :
    (1 / 4 : ℝ) * sigma A ≤ optCost M.capacity Pow2MachineSpec.cost job J :=
  le_optCost 0 (M.capacity_pos 0) fun S hS ↦
    valid_interval_assignment_schedule_lb M job J A hA S hS

/-! ### Appendix B (`sec: app-tight-lb`): Tightness of the Constant `1 / 4` (Lemma `l_lb_tight`) -/

section Tightness

/-- Machine specification for parameter `q : ℕ` in Lemma `l_lb_tight`:
`B_k = 2^k` for `k ≤ q`, and `B_k = 2^{q + k}` for `k > q`. -/
private def tightSpec (q : ℕ) : Pow2MachineSpec where
  capacity k := if k ≤ q then 2 ^ k else 2 ^ (q + k)
  capacity_pos k := by
    split_ifs <;> exact Nat.one_le_two_pow
  two_mul_capacity_le k := by
    split_ifs with h1 h2 h2
    · rw [pow_succ, mul_comm]
    · have hkq : k = q := by omega
      subst hkq
      calc
        2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ (k + (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    · omega
    · rw [show q + (k + 1) = (q + k) + 1 by omega, pow_succ, mul_comm]

/-- Job instance for parameter `q` in Lemma `l_lb_tight`:
- jobs `j < 2^{2q + 1}` belong to group `r = j / 2^{q + 1} < 2^q` with interval
  `[2*(r + 1), 2*(r + 1) + 1]`,
- jobs `j ≥ 2^{2q + 1}` belong to the long interval `[0, 2^{q + 1} + 2]`. -/
private def tightJob (q : ℕ) (j : ℕ) : Job :=
  if j < 2 ^ (2 * q + 1) then
    let r := j / 2 ^ (q + 1)
    ⟨2 * (r + 1), 2 * (r + 1) + 1, by omega⟩
  else
    ⟨0, 2 ^ (q + 1) + 2, Nat.zero_le _⟩

/-- Job set for Lemma `l_lb_tight`: `2^{2q + 1} + 2^{3q + 1}` jobs indexed `0, 1, ...`. -/
private def tightJobSet (q : ℕ) : Finset ℕ :=
  Finset.range (2 ^ (2 * q + 1) + 2 ^ (3 * q + 1))

/-- Job subset `J(τ_r^s)` for `r < 2^q` and `s ≤ q + 1`, partitioning
`[r * 2^{q + 1}, (r + 1) * 2^{q + 1})`. -/
private def tightSmallJobs (q r s : ℕ) : Finset ℕ :=
  let base := r * 2 ^ (q + 1)
  if s = 0 then Finset.Ico base (base + 1)
  else Finset.Ico (base + 2 ^ (s - 1)) (base + 2 ^ s)

/-- Entry `τ_r^s` for `r < 2^q`, `s ≤ q + 1`. -/
private def tightSmallEntry (q r s : ℕ) : IntervalEntry ℕ where
  lo := 2 * (r + 1)
  hi := 2 * (r + 1) + 1
  lo_le_hi := by omega
  machineType := s
  jobs := tightSmallJobs q r s

/-- Long entry `τ'` of type `2q + 2` covering `[0, 2^{q + 1} + 2]` with `2^{3q + 1}` jobs. -/
private def tightLongEntry (q : ℕ) : IntervalEntry ℕ where
  lo := 0
  hi := 2 ^ (q + 1) + 2
  lo_le_hi := Nat.zero_le _
  machineType := 2 * q + 2
  jobs := Finset.Ico (2 ^ (2 * q + 1)) (2 ^ (2 * q + 1) + 2 ^ (3 * q + 1))

/-- Full interval assignment `A` for Lemma `l_lb_tight`. -/
private def tightAssignment (q : ℕ) : List (IntervalEntry ℕ) :=
  ((List.range (2 ^ q)).flatMap fun r ↦
    (List.range (q + 2)).map fun s ↦ tightSmallEntry q r s) ++ [tightLongEntry q]

private theorem tightSmallJobs_bounds {q r s j : ℕ} (hs : s < q + 2)
    (hj : j ∈ tightSmallJobs q r s) :
    r * 2 ^ (q + 1) ≤ j ∧ j < (r + 1) * 2 ^ (q + 1) := by
  unfold tightSmallJobs at hj
  dsimp only at hj
  split_ifs at hj with hs0
  · rw [Finset.mem_Ico] at hj
    have h1 : 1 ≤ 2 ^ (q + 1) := Nat.one_le_two_pow
    have hmul : (r + 1) * 2 ^ (q + 1) = r * 2 ^ (q + 1) + 2 ^ (q + 1) := by ring
    omega
  · rw [Finset.mem_Ico] at hj
    have hpow : 2 ^ s ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : (r + 1) * 2 ^ (q + 1) = r * 2 ^ (q + 1) + 2 ^ (q + 1) := by ring
    exact ⟨le_trans (Nat.le_add_right _ _) hj.1,
      lt_of_lt_of_le hj.2 (by rw [hmul]; exact Nat.add_le_add_left hpow _)⟩

private theorem tightSmallJobs_div {q r s j : ℕ} (hs : s < q + 2)
    (hj : j ∈ tightSmallJobs q r s) :
    j / 2 ^ (q + 1) = r := by
  obtain ⟨hlo, hhi⟩ := tightSmallJobs_bounds hs hj
  have hpos : 0 < 2 ^ (q + 1) := by positivity
  have h1 : r ≤ j / 2 ^ (q + 1) := (Nat.le_div_iff_mul_le hpos).mpr hlo
  have h2 : j / 2 ^ (q + 1) < r + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
  omega

private theorem tightSmallJobs_lt_pow {q r s j : ℕ} (hr : r < 2 ^ q) (hs : s < q + 2)
    (hj : j ∈ tightSmallJobs q r s) :
    j < 2 ^ (2 * q + 1) := by
  obtain ⟨_, hhi⟩ := tightSmallJobs_bounds hs hj
  have hr1 : r + 1 ≤ 2 ^ q := hr
  have hmul : (r + 1) * 2 ^ (q + 1) ≤ 2 ^ q * 2 ^ (q + 1) := Nat.mul_le_mul_right _ hr1
  have hpow : 2 ^ q * 2 ^ (q + 1) = 2 ^ (2 * q + 1) := by
    rw [← pow_add]; congr 1; omega
  omega

private theorem tightSmallJobs_disjoint {q r₁ r₂ s₁ s₂ : ℕ}
    (hs₁ : s₁ < q + 2) (hs₂ : s₂ < q + 2) (hne : r₁ ≠ r₂ ∨ s₁ ≠ s₂) :
    Disjoint (tightSmallJobs q r₁ s₁) (tightSmallJobs q r₂ s₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  have hd₁ := tightSmallJobs_div hs₁ hj₁
  have hd₂ := tightSmallJobs_div hs₂ hj₂
  have hreq : r₁ = r₂ := hd₁.symm.trans hd₂
  subst hreq
  have hsne : s₁ ≠ s₂ := hne.resolve_left (not_not.mpr rfl)
  unfold tightSmallJobs at hj₁ hj₂
  dsimp only at hj₁ hj₂
  split_ifs at hj₁ hj₂ with h1 h2 h2
  · exact hsne (h1.trans h2.symm)
  · rw [Finset.mem_Ico] at hj₁ hj₂
    have hpow : 1 ≤ 2 ^ (s₂ - 1) := Nat.one_le_two_pow
    omega
  · rw [Finset.mem_Ico] at hj₁ hj₂
    have hpow : 1 ≤ 2 ^ (s₁ - 1) := Nat.one_le_two_pow
    omega
  · rw [Finset.mem_Ico] at hj₁ hj₂
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · have hle : 2 ^ s₁ ≤ 2 ^ (s₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hle : 2 ^ s₂ ≤ 2 ^ (s₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

private theorem tightAssignment_valid (q : ℕ) :
    IsValidIntervalAssignment (tightSpec q) (tightJob q) (tightJobSet q) (tightAssignment q) := by
  have hmem_iff : ∀ e ∈ tightAssignment q,
      (∃ r < 2 ^ q, ∃ s < q + 2, e = tightSmallEntry q r s) ∨ e = tightLongEntry q := by
    intro e he
    simp only [tightAssignment, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_singleton] at he
    rcases he with ⟨r, hr, s, hs, rfl⟩ | rfl
    · exact Or.inl ⟨r, hr, s, hs, rfl⟩
    · exact Or.inr rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- subset
    intro e he j hj
    rcases hmem_iff e he with ⟨r, hr, s, hs, rfl⟩ | rfl
    · have hlt := tightSmallJobs_lt_pow hr hs hj
      simp only [tightJobSet, Finset.mem_range]
      exact lt_of_lt_of_le hlt (Nat.le_add_right _ _)
    · simp only [tightLongEntry, Finset.mem_Ico] at hj
      simp only [tightJobSet, Finset.mem_range]
      exact hj.2
  · -- card_eq
    intro e he
    rcases hmem_iff e he with ⟨r, _, s, hs, rfl⟩ | rfl
    · simp only [tightSmallEntry, tightSmallJobs, intervalTargetCard, tightSpec]
      by_cases hs0 : s = 0
      · simp [hs0]
      · have hle : s - 1 ≤ q := by omega
        simp only [hs0, ↓reduceIte, Nat.card_Ico, hle]
        have hpow : 2 ^ s = 2 ^ (s - 1) + 2 ^ (s - 1) := by
          have : s = (s - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [hpow, ← add_assoc, Nat.add_sub_cancel_left]
    · simp only [tightLongEntry, intervalTargetCard, tightSpec]
      have hne : 2 * q + 2 ≠ 0 := by omega
      have hnotle : ¬ (2 * q + 2 - 1 ≤ q) := by omega
      simp only [hne, ↓reduceIte, hnotle, Nat.card_Ico]
      have hexp : q + (2 * q + 2 - 1) = 3 * q + 1 := by omega
      rw [hexp, Nat.add_sub_cancel_left]
  · -- in_interval
    intro e he j hj
    rcases hmem_iff e he with ⟨r, hr, s, hs, rfl⟩ | rfl
    · have hlt := tightSmallJobs_lt_pow hr hs hj
      have hdiv := tightSmallJobs_div hs hj
      simp only [tightSmallEntry, tightJob, hlt, ↓reduceIte, hdiv]
      omega
    · simp only [tightLongEntry, Finset.mem_Ico] at hj
      have hnotlt : ¬ j < 2 ^ (2 * q + 1) := by omega
      simp only [tightLongEntry, tightJob, hnotlt, ↓reduceIte]
      omega
  · -- same_type_disjoint
    unfold tightAssignment
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨?_, ?_⟩
      · intro r _
        rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp fun hlt heq ↦ by
          simp only [tightSmallEntry] at heq; omega
      · refine List.pairwise_lt_range.imp ?_
        intro r₁ r₂ hlt e₁ he₁ e₂ he₂ _
        rcases List.mem_map.mp he₁ with ⟨s₁, _, rfl⟩
        rcases List.mem_map.mp he₂ with ⟨s₂, _, rfl⟩
        left
        simp only [tightSmallEntry]
        omega
    · intro e₁ he₁ e₂ he₂ heq
      rw [List.mem_singleton] at he₂
      subst he₂
      rcases List.mem_flatMap.mp he₁ with ⟨r, _, hs_mem⟩
      rcases List.mem_map.mp hs_mem with ⟨s, hs, rfl⟩
      rw [List.mem_range] at hs
      simp only [tightSmallEntry, tightLongEntry] at heq
      omega
  · -- jobs_disjoint
    unfold tightAssignment
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨?_, ?_⟩
      · intro r _
        rw [List.pairwise_map]
        have hpair : (List.range (q + 2)).Pairwise
            (fun s₁ s₂ ↦ s₁ < s₂ ∧ s₁ < q + 2 ∧ s₂ < q + 2) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hlt
          simp only [List.length_range] at hi hj
          simp only [List.getElem_range]
          omega
        exact hpair.imp fun ⟨hlt, hs₁, hs₂⟩ ↦
          tightSmallJobs_disjoint hs₁ hs₂ (Or.inr (by omega))
      · have hpair : (List.range (2 ^ q)).Pairwise (fun r₁ r₂ ↦ r₁ < r₂) := List.pairwise_lt_range
        exact hpair.imp fun hlt e₁ he₁ e₂ he₂ ↦ by
          rcases List.mem_map.mp he₁ with ⟨s₁, hs₁, rfl⟩
          rcases List.mem_map.mp he₂ with ⟨s₂, hs₂, rfl⟩
          rw [List.mem_range] at hs₁ hs₂
          exact tightSmallJobs_disjoint hs₁ hs₂ (Or.inl (by omega))
    · intro e₁ he₁ e₂ he₂
      rw [List.mem_singleton] at he₂
      subst he₂
      rcases List.mem_flatMap.mp he₁ with ⟨r, hr, hs_mem⟩
      rw [List.mem_range] at hr
      rcases List.mem_map.mp hs_mem with ⟨s, hs, rfl⟩
      rw [List.mem_range] at hs
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      have hlt := tightSmallJobs_lt_pow hr hs hj₁
      simp only [tightLongEntry, Finset.mem_Ico] at hj₂
      omega

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem tightAssignment_sigma (q : ℕ) :
    sigma (tightAssignment q) = (2 : ℝ) ^ (2 * q + 3) - (2 : ℝ) ^ q := by
  unfold sigma tightAssignment
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hinner : ∀ r, ((List.range (q + 2)).map fun s ↦
      Pow2MachineSpec.cost (tightSmallEntry q r s).machineType).sum =
      (2 : ℝ) ^ (q + 2) - 1 := by
    intro r
    have hrange_sum : ∀ m : ℕ, ((List.range m).map fun s ↦ (2 : ℝ) ^ s).sum = (2 : ℝ) ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, pow_succ]
        ring
    simpa [tightSmallEntry, Pow2MachineSpec.cost_eq_pow] using hrange_sum (q + 2)
  have hflat : (((List.range (2 ^ q)).flatMap fun r ↦
      (List.range (q + 2)).map fun s ↦ tightSmallEntry q r s).map
        fun e ↦ Pow2MachineSpec.cost e.machineType).sum =
      (2 : ℝ) ^ q * ((2 : ℝ) ^ (q + 2) - 1) := by
    rw [List.map_flatMap, list_sum_flatMap]
    have hconst : ∀ r ∈ List.range (2 ^ q),
        (((List.range (q + 2)).map fun s ↦ tightSmallEntry q r s).map
          fun e ↦ Pow2MachineSpec.cost e.machineType).sum = (2 : ℝ) ^ (q + 2) - 1 := by
      intro r _
      rw [List.map_map]
      exact hinner r
    have hmap_eq : ((List.range (2 ^ q)).map fun r ↦
        (((List.range (q + 2)).map fun s ↦ tightSmallEntry q r s).map
          fun e ↦ Pow2MachineSpec.cost e.machineType).sum) =
        List.replicate (2 ^ q) ((2 : ℝ) ^ (q + 2) - 1) := by
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact hconst i (List.mem_range.mpr (by simpa using hi₁))
    rw [hmap_eq, List.sum_replicate, nsmul_eq_mul]
    push_cast
    rfl
  rw [hflat]
  simp only [tightLongEntry, Pow2MachineSpec.cost_eq_pow]
  have h1 : (2 : ℝ) ^ q * (2 : ℝ) ^ (q + 2) = (2 : ℝ) ^ (2 * q + 2) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℝ) ^ (2 * q + 3) = (2 : ℝ) ^ (2 * q + 2) + (2 : ℝ) ^ (2 * q + 2) := by
    rw [show 2 * q + 3 = (2 * q + 2) + 1 by omega, pow_succ]; ring
  linarith

/-- Feasible schedule for Lemma `l_lb_tight` (for `q ≥ 1`): `2^q + 1` batches of type `q + 1`,
costing `(2^q + 1) * 2^{q + 1} = 2^{2q + 1} + 2^{q + 1}`. -/
private def tightSchedule (q : ℕ) : List (Batch ℕ ℕ) :=
  let fill := 2 ^ (2 * q + 1) - 2 ^ (q + 1)
  let baseLong := 2 ^ (2 * q + 1)
  ((List.range (2 ^ q)).map fun r ↦
    ⟨Finset.Ico (r * 2 ^ (q + 1)) ((r + 1) * 2 ^ (q + 1)) ∪
      Finset.Ico (baseLong + r * fill) (baseLong + (r + 1) * fill),
      q + 1, 2 * (r + 1) + 1⟩) ++
  [⟨Finset.Ico (baseLong + 2 ^ q * fill) (baseLong + 2 ^ (3 * q + 1)), q + 1, 0⟩]

private theorem tightSchedule_valid {q : ℕ} (hq : 1 ≤ q) :
    IsValidSchedule (tightSpec q).capacity (tightJob q) (tightJobSet q) (tightSchedule q) := by
  let fill := 2 ^ (2 * q + 1) - 2 ^ (q + 1)
  let baseLong := 2 ^ (2 * q + 1)
  have hle_fill : 2 ^ (q + 1) ≤ 2 ^ (2 * q + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hfill_add : fill + 2 ^ (q + 1) = 2 ^ (2 * q + 1) := Nat.sub_add_cancel hle_fill
  have hpow_base : 2 ^ q * 2 ^ (q + 1) = baseLong := by
    change 2 ^ q * 2 ^ (q + 1) = 2 ^ (2 * q + 1)
    rw [← pow_add]; congr 1; omega
  have hprod_fill : 2 ^ q * fill + baseLong = 2 ^ (3 * q + 1) := by
    have h1 : 2 ^ q * (fill + 2 ^ (q + 1)) = 2 ^ q * baseLong := by rw [hfill_add]
    rw [Nat.mul_add, hpow_base] at h1
    have h3 : 2 ^ q * baseLong = 2 ^ (3 * q + 1) := by
      change 2 ^ q * 2 ^ (2 * q + 1) = 2 ^ (3 * q + 1)
      rw [← pow_add]; congr 1; omega
    omega
  have hcap_q1 : (tightSpec q).capacity (q + 1) = baseLong := by
    simp only [tightSpec, show ¬ q + 1 ≤ q by omega, ↓reduceIte, baseLong]
    congr 1; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- subset
    intro X hX j hj
    simp only [tightSchedule, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hX
    rcases hX with ⟨r, hr, rfl⟩ | rfl
    · simp only [Finset.mem_union, Finset.mem_Ico] at hj
      simp only [tightJobSet, Finset.mem_range]
      rcases hj with ⟨_, hhi⟩ | ⟨_, hhi⟩
      · have hr1 : (r + 1) * 2 ^ (q + 1) ≤ baseLong := by
          rw [← hpow_base]; exact Nat.mul_le_mul_right _ hr
        exact lt_of_lt_of_le (lt_of_lt_of_le hhi hr1) (Nat.le_add_right _ _)
      · have hr1 : (r + 1) * fill ≤ 2 ^ q * fill := Nat.mul_le_mul_right _ hr
        exact lt_of_lt_of_le hhi (Nat.add_le_add_left (le_trans hr1 (by omega)) _)
    · simp only [Finset.mem_Ico] at hj
      simp only [tightJobSet, Finset.mem_range]
      exact hj.2
  · -- card_le
    intro X hX
    simp only [tightSchedule, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hX
    rcases hX with ⟨r, hr, rfl⟩ | rfl
    · rw [hcap_q1]
      have hdisj : Disjoint (Finset.Ico (r * 2 ^ (q + 1)) ((r + 1) * 2 ^ (q + 1)))
          (Finset.Ico (baseLong + r * fill) (baseLong + (r + 1) * fill)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_Ico] at hj1 hj2
        have hr1 : (r + 1) * 2 ^ (q + 1) ≤ baseLong := by
          rw [← hpow_base]; exact Nat.mul_le_mul_right _ hr
        exact absurd (lt_of_lt_of_le hj1.2 hr1) (not_lt.mpr (le_trans (Nat.le_add_right _ _) hj2.1))
      rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
      have h1 : (r + 1) * 2 ^ (q + 1) - r * 2 ^ (q + 1) = 2 ^ (q + 1) := by
        rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      have h2 : baseLong + (r + 1) * fill - (baseLong + r * fill) = fill := by
        rw [Nat.add_mul, one_mul, ← add_assoc, Nat.add_sub_cancel_left]
      change ((r + 1) * 2 ^ (q + 1) - r * 2 ^ (q + 1)) +
        (baseLong + (r + 1) * fill - (baseLong + r * fill)) ≤ baseLong
      rw [h1, h2, add_comm, hfill_add]
    · rw [hcap_q1, Nat.card_Ico]
      change (baseLong + 2 ^ (3 * q + 1)) - (baseLong + 2 ^ q * fill) ≤ baseLong
      rw [Nat.add_sub_add_left, ← hprod_fill, Nat.add_sub_cancel_left]
  · -- in_window
    intro X hX j hj
    simp only [tightSchedule, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hX
    rcases hX with ⟨r, hr, rfl⟩ | rfl
    · simp only [Finset.mem_union, Finset.mem_Ico] at hj
      rcases hj with ⟨hlo, hhi⟩ | ⟨hlo, _⟩
      · have hr1 : (r + 1) * 2 ^ (q + 1) ≤ baseLong := by
          rw [← hpow_base]; exact Nat.mul_le_mul_right _ hr
        have hlt : j < 2 ^ (2 * q + 1) := lt_of_lt_of_le hhi hr1
        have hpos : 0 < 2 ^ (q + 1) := by positivity
        have hd1 : r ≤ j / 2 ^ (q + 1) := (Nat.le_div_iff_mul_le hpos).mpr hlo
        have hd2 : j / 2 ^ (q + 1) < r + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
        have hdiv : j / 2 ^ (q + 1) = r := by omega
        simp only [tightJob, hlt, ↓reduceIte, hdiv]
        omega
      · have hnotlt : ¬ j < 2 ^ (2 * q + 1) :=
          not_lt.mpr (le_trans (Nat.le_add_right _ _) hlo)
        simp only [tightJob, hnotlt, ↓reduceIte]
        have hr2 : 2 * (r + 1) ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 hr
        have hpow : 2 * 2 ^ q = 2 ^ (q + 1) := by rw [pow_succ, mul_comm]
        exact ⟨Nat.zero_le _, by rw [← hpow]; omega⟩
    · simp only [Finset.mem_Ico] at hj
      have hnotlt : ¬ j < 2 ^ (2 * q + 1) :=
        not_lt.mpr (le_trans (Nat.le_add_right _ _) hj.1)
      simp only [tightJob, hnotlt, ↓reduceIte]
      exact ⟨le_rfl, Nat.zero_le _⟩
  · -- pairwise_disjoint
    unfold tightSchedule
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rw [List.pairwise_map]
      have hpair : (List.range (2 ^ q)).Pairwise
          (fun r₁ r₂ ↦ r₁ < r₂ ∧ r₁ < 2 ^ q ∧ r₂ < 2 ^ q) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hlt
        simp only [List.length_range] at hi hj
        simp only [List.getElem_range]
        omega
      refine hpair.imp ?_
      intro r₁ r₂ ⟨hlt, hr₁, hr₂⟩
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_Ico] at hj1 hj2
      have h1 : (r₁ + 1) * 2 ^ (q + 1) ≤ r₂ * 2 ^ (q + 1) := Nat.mul_le_mul_right _ hlt
      have h2 : (r₁ + 1) * fill ≤ r₂ * fill := Nat.mul_le_mul_right _ hlt
      have h3 : (r₁ + 1) * 2 ^ (q + 1) ≤ baseLong := by
        rw [← hpow_base]; exact Nat.mul_le_mul_right _ hr₁
      rcases hj1 with ⟨_, ha⟩ | ⟨ha1, ha2⟩ <;> rcases hj2 with ⟨hb1, hb2⟩ | ⟨hb1, _⟩
      · exact absurd (lt_of_lt_of_le ha h1) (not_lt.mpr hb1)
      · exact absurd (lt_of_lt_of_le ha h3) (not_lt.mpr (le_trans (Nat.le_add_right _ _) hb1))
      · have h4 : (r₂ + 1) * 2 ^ (q + 1) ≤ baseLong := by
          rw [← hpow_base]; exact Nat.mul_le_mul_right _ hr₂
        exact absurd (lt_of_lt_of_le hb2 h4) (not_lt.mpr (le_trans (Nat.le_add_right _ _) ha1))
      · exact absurd ha2 (not_lt.mpr (le_trans (Nat.add_le_add_left h2 baseLong) hb1))
    · intro X hX Y hY
      rw [List.mem_singleton] at hY
      subst hY
      rcases List.mem_map.mp hX with ⟨r, hr, rfl⟩
      rw [List.mem_range] at hr
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_Ico] at hj1 hj2
      have h1 : (r + 1) * 2 ^ (q + 1) ≤ baseLong := by
        rw [← hpow_base]; exact Nat.mul_le_mul_right _ hr
      have h2 : (r + 1) * fill ≤ 2 ^ q * fill := Nat.mul_le_mul_right _ hr
      rcases hj1 with ⟨_, ha⟩ | ⟨_, ha⟩
      · exact absurd (lt_of_lt_of_le ha h1) (not_lt.mpr (le_trans (Nat.le_add_right _ _) hj2.1))
      · exact absurd ha (not_lt.mpr (le_trans (Nat.add_le_add_left h2 baseLong) hj2.1))
  · -- covers
    intro j hj
    simp only [tightJobSet, Finset.mem_range] at hj
    by_cases hlt : j < baseLong
    · let r := j / 2 ^ (q + 1)
      have hpos : 0 < 2 ^ (q + 1) := by positivity
      have hr : r < 2 ^ q := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        exact lt_of_lt_of_eq hlt hpow_base.symm
      refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩), ?_⟩
      apply Finset.mem_union_left
      rw [Finset.mem_Ico]
      have h1 := Nat.div_mul_le_self j (2 ^ (q + 1))
      have h2 : j < (r + 1) * 2 ^ (q + 1) := by
        have hmod := Nat.mod_lt j hpos
        have hdiv := Nat.div_add_mod j (2 ^ (q + 1))
        have hmul : (r + 1) * 2 ^ (q + 1) = 2 ^ (q + 1) * r + 2 ^ (q + 1) := by ring
        rw [hmul, ← hdiv]
        exact Nat.add_lt_add_left hmod _
      exact ⟨h1, h2⟩
    · by_cases hmid : j < baseLong + 2 ^ q * fill
      · have hfill_pos : 0 < fill := by
          have : 2 ^ (q + 1) < 2 ^ (2 * q + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          exact Nat.sub_pos_of_lt this
        let r := (j - baseLong) / fill
        have hr : r < 2 ^ q := by
          rw [Nat.div_lt_iff_lt_mul hfill_pos]
          omega
        refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩), ?_⟩
        apply Finset.mem_union_right
        rw [Finset.mem_Ico]
        have h1 := Nat.div_mul_le_self (j - baseLong) fill
        have hmod := Nat.mod_lt (j - baseLong) hfill_pos
        have hdiv := Nat.div_add_mod (j - baseLong) fill
        have hmul : (r + 1) * fill = fill * r + fill := by ring
        have hge : baseLong ≤ j := not_lt.mp hlt
        refine ⟨?_, ?_⟩
        · calc
            baseLong + r * fill ≤ baseLong + (j - baseLong) := Nat.add_le_add_left h1 baseLong
            _ = j := Nat.add_sub_of_le hge
        · have hsub : j - baseLong < fill * r + fill := by
            rw [← hdiv]; exact Nat.add_lt_add_left hmod _
          calc
            j = baseLong + (j - baseLong) := (Nat.add_sub_of_le hge).symm
            _ < baseLong + (fill * r + fill) := Nat.add_lt_add_left hsub baseLong
            _ = baseLong + (r + 1) * fill := by rw [hmul]
      · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        rw [Finset.mem_Ico]
        exact ⟨not_lt.mp hmid, hj⟩

private theorem tightSchedule_cost (q : ℕ) :
    scheduleCost Pow2MachineSpec.cost (tightSchedule q) =
      (2 : ℝ) ^ (2 * q + 1) + (2 : ℝ) ^ (q + 1) := by
  unfold tightSchedule
  rw [scheduleCost_append, scheduleCost_cons, scheduleCost_nil, add_zero, scheduleCost_eq_sum]
  rw [List.map_map]
  have hmap_const : ((List.range (2 ^ q)).map
      ((fun X : Batch ℕ ℕ ↦ Pow2MachineSpec.cost X.machineType) ∘ fun r ↦
        ⟨Finset.Ico (r * 2 ^ (q + 1)) ((r + 1) * 2 ^ (q + 1)) ∪
          Finset.Ico (2 ^ (2 * q + 1) + r * (2 ^ (2 * q + 1) - 2 ^ (q + 1)))
            (2 ^ (2 * q + 1) + (r + 1) * (2 ^ (2 * q + 1) - 2 ^ (q + 1))),
          q + 1, 2 * (r + 1) + 1⟩)) =
      List.replicate (2 ^ q) (Pow2MachineSpec.cost (q + 1)) := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  rw [hmap_const, List.sum_replicate, nsmul_eq_mul]
  simp only [Pow2MachineSpec.cost_eq_pow]
  push_cast
  have hpow : (2 : ℝ) ^ q * (2 : ℝ) ^ (q + 1) = (2 : ℝ) ^ (2 * q + 1) := by
    rw [← pow_add]; congr 1; omega
  linarith

/-- Appendix B Lemma `l_lb_tight`: the constant `1 / 4` in Lemma `lem: valid-assgn-lb` is tight —
for every `ε > 0`, there exist a normalized machine specification `M`, jobs `(job, J)`, and a valid
interval assignment `A` with `optCost < (1 / 4 + ε) * sigma A`. -/
theorem valid_interval_assignment_lb_tight :
    ∀ ε : ℝ, 0 < ε →
      ∃ (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) (A : List (IntervalEntry ℕ)),
        IsValidIntervalAssignment M job J A ∧
        optCost M.capacity Pow2MachineSpec.cost job J < (1 / 4 + ε) * sigma A := by
  intro ε hε
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt ((9 / (4 * ε) + 1) / 8)
  let q := max q₀ 1
  have hq1 : 1 ≤ q := le_max_right _ _
  have hq_gt : (9 / (4 * ε) + 1) / 8 < (q : ℝ) :=
    lt_of_lt_of_le hq₀ (by exact_mod_cast le_max_left q₀ 1)
  have hq_lt_pow : (q : ℝ) < (2 : ℝ) ^ q := by
    exact_mod_cast Nat.lt_two_pow_self (n := q)
  have hpow_gt : (9 / (4 * ε) + 1) / 8 < (2 : ℝ) ^ q := lt_trans hq_gt hq_lt_pow
  refine ⟨tightSpec q, tightJob q, tightJobSet q, tightAssignment q,
    tightAssignment_valid q, ?_⟩
  have hopt_le : optCost (tightSpec q).capacity Pow2MachineSpec.cost (tightJob q) (tightJobSet q) ≤
      (2 : ℝ) ^ (2 * q + 1) + (2 : ℝ) ^ (q + 1) := by
    rw [← tightSchedule_cost q]
    exact optCost_le Pow2MachineSpec.cost_nonneg (tightSchedule_valid hq1)
  rw [tightAssignment_sigma q]
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hpow1 : (2 : ℝ) ^ (q + 1) = 2 * (2 : ℝ) ^ q := by rw [pow_succ, mul_comm]
  have hpow2 : (2 : ℝ) ^ (2 * q + 1) = 2 * ((2 : ℝ) ^ q * (2 : ℝ) ^ q) := by
    rw [show 2 * q + 1 = q + q + 1 by omega, pow_succ, pow_add]; ring
  have hpow3 : (2 : ℝ) ^ (2 * q + 3) = 8 * ((2 : ℝ) ^ q * (2 : ℝ) ^ q) := by
    rw [show 2 * q + 3 = q + q + 3 by omega, pow_add, pow_add]; norm_num; ring
  have hineq : (9 : ℝ) / 4 < ε * (8 * (2 : ℝ) ^ q - 1) := by
    have h1 : 9 / (4 * ε) < 8 * (2 : ℝ) ^ q - 1 := by linarith
    have h2 : 9 / (4 * ε) * ε = 9 / 4 := by field_simp
    have h3 : 9 / (4 * ε) * ε < (8 * (2 : ℝ) ^ q - 1) * ε :=
      mul_lt_mul_of_pos_right h1 hε
    linarith
  have hmul : (9 : ℝ) / 4 * (2 : ℝ) ^ q < ε * (8 * (2 : ℝ) ^ q - 1) * (2 : ℝ) ^ q :=
    mul_lt_mul_of_pos_right hineq h2q_pos
  have hgoal : (1 / 4 + ε) * ((2 : ℝ) ^ (2 * q + 3) - (2 : ℝ) ^ q) =
      (2 : ℝ) ^ (2 * q + 1) - (1 / 4) * (2 : ℝ) ^ q + ε * (8 * (2 : ℝ) ^ q - 1) * (2 : ℝ) ^ q := by
    rw [hpow2, hpow3]; ring
  linarith

end Tightness

end Papers.arxiv_2402_11109
