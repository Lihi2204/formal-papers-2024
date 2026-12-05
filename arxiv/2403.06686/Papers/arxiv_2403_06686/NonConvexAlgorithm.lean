module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyoung Kim and Kyungsik Lee, "Non-convex relaxation and 1/2-approximation algorithm for the
chance-constrained binary knapsack problem", arXiv:2403.06686, https://arxiv.org/abs/2403.06686.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2403_06686.DeltaBounds
public import Papers.arxiv_2403_06686.ReversePoints
public import Papers.arxiv_2403_06686.SortingComplexity

/-!
# Reduced Candidate Enumeration and Polynomial-Time Non-Convex Relaxation Solver

This module completes the formalization of Section 3.2 of Kim and Lee (arXiv:2403.06686).
Using the variance bounds `δ_L` and `δ_U`, we define the reduced candidate parameter set
`Δ★ = {q ∈ Δ | δ_L ≤ q ≤ δ_U} ∪ {max δ_L γ}`, prove `|Δ★| ≤ |Δ|` and that `Δ★` contains a
parameter `q★` with `τ(q★) = τ(δ*)` for every optimal solution `x*` of `P_NC`. Combining this with
`SortingComplexity`, we formalize the `O(n log n)` procedures `computeDeltaU` and `computeDeltaL`,
formalize Algorithm 1 (`algEnum` and `algEnumCanonical`), prove unconditional exactness even when
`δ_L = 0`, establish its `O(n^3 log n)` operation bound, and verify the subset-sum (`c_j = a_j`)
collapse `Q = ∅` noted in Section 5.1.

## Main declarations

* `Papers.«arxiv-2403.06686».CKPInstance.deltaStarFinset`,
  `Papers.«arxiv-2403.06686».CKPInstance.card_deltaStarFinset_le`,
  `Papers.«arxiv-2403.06686».CKPInstance.exists_mem_deltaStarFinset_tau_eq`,
  `Papers.«arxiv-2403.06686».CKPInstance.exists_mem_deltaStarFinset_isMaxOn_feasibleNC`:
  reduced candidate set `Δ★`, cardinality bound `|Δ★| ≤ |Δ| ≤ n * (n - 1) / 2 + 2`, and
  optimality sufficiency of `Δ★`.
* `Papers.«arxiv-2403.06686».CKPInstance.computeDeltaU`,
  `Papers.«arxiv-2403.06686».CKPInstance.computeDeltaL`: `O(n log n)` sorting-and-greedy-scan
  algorithms computing `δ_U` and `δ_L`.
* `Papers.«arxiv-2403.06686».CKPInstance.algEnumDeltaSet`,
  `Papers.«arxiv-2403.06686».CKPInstance.exists_mem_algEnumDeltaSet_obj_eq_zNC`,
  `Papers.«arxiv-2403.06686».CKPInstance.algEnum`,
  `Papers.«arxiv-2403.06686».CKPInstance.algEnumCanonical`,
  `Papers.«arxiv-2403.06686».CKPInstance.algEnum_eq_zNC`,
  `Papers.«arxiv-2403.06686».CKPInstance.algEnum_cost_le`: Algorithm 1 candidate set, unconditional
  optimality of the returned value `z* = z_NC` and solution `x(q*)`, and step-count bound
  `≤ algEnumCostBound n`.
* `Papers.«arxiv-2403.06686».CKPInstance.reversePointFinset_eq_empty_of_c_eq_a`,
  `Papers.«arxiv-2403.06686».CKPInstance.card_algEnumDeltaSet_eq_one_of_c_eq_a`: subset-sum
  (`c_j = a_j`) instances have `Q = ∅` and a single reduced candidate.

## Source correspondence

Formalizes lines 930–1007 (and the subset-sum remark at line 1214) of Junyoung Kim and Kyungsik
Lee, arXiv:2403.06686:

* `\label{prop:bound}`: `CKPInstance.computeDeltaU`, `CKPInstance.computeDeltaU_fst`,
  `CKPInstance.computeDeltaU_snd_le`, `CKPInstance.computeDeltaL`, `CKPInstance.computeDeltaL_fst`,
  `CKPInstance.computeDeltaL_snd_le`, `isBigO_deltaBoundCost`.
* `\label{prop:equivopt}`: `CKPInstance.deltaStarFinset`, `CKPInstance.card_deltaStarFinset_le`,
  `CKPInstance.exists_mem_deltaStarFinset_tau_eq`,
  `CKPInstance.exists_mem_deltaStarFinset_isMaxOn_feasibleNC`.
* `\label{chap4:alg:enum}` and `\label{thm:poly}`: `CKPInstance.algEnumDeltaSet`,
  `CKPInstance.exists_mem_algEnumDeltaSet_obj_eq_zNC`, `CKPInstance.algEnum`,
  `CKPInstance.algEnumCanonical`, `CKPInstance.algEnum_eq_zNC`, `CKPInstance.algEnum_cost_le`,
  `isBigO_algEnumCostBound`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2403_06686

namespace CKPInstance

/-! ### Reduced candidate set `Δ★` and optimality sufficiency -/

section ReducedCandidates

variable {n : ℕ} (P : CKPInstance n)

/-- The reduced finite candidate parameter set
`Δ★ = {q ∈ Δ | δ_L ≤ q ≤ δ_U} ∪ {max δ_L γ}`. -/
noncomputable def deltaStarFinset (γ : ℝ) : Finset ℝ :=
  insert (max P.deltaL γ)
    ((P.deltaCandFinset γ).filter fun q ↦ P.deltaL ≤ q ∧ q ≤ P.deltaU)

/-- Definitional formula for `CKPInstance.deltaStarFinset`. -/
theorem deltaStarFinset_def (γ : ℝ) :
    P.deltaStarFinset γ =
      insert (max P.deltaL γ)
        ((P.deltaCandFinset γ).filter fun q ↦ P.deltaL ≤ q ∧ q ≤ P.deltaU) := by rfl

/-- Membership characterization for `CKPInstance.deltaStarFinset`. -/
@[simp, grind =] theorem mem_deltaStarFinset_iff {γ q : ℝ} :
    q ∈ P.deltaStarFinset γ ↔
      q = max P.deltaL γ ∨ (q ∈ P.deltaCandFinset γ ∧ P.deltaL ≤ q ∧ q ≤ P.deltaU) := by
  simp only [deltaStarFinset_def, Finset.mem_insert, Finset.mem_filter]

/-- `P.deltaStarFinset γ` is nonempty (it always contains `max P.deltaL γ`). -/
theorem deltaStarFinset_nonempty (γ : ℝ) : (P.deltaStarFinset γ).Nonempty :=
  ⟨max P.deltaL γ, P.mem_deltaStarFinset_iff.mpr (Or.inl rfl)⟩

/-- For `P.IsValidGamma γ`, every parameter in `P.deltaStarFinset γ` is nonnegative. -/
theorem nonneg_of_mem_deltaStarFinset {γ q : ℝ} (hγ : P.IsValidGamma γ)
    (hq : q ∈ P.deltaStarFinset γ) : 0 ≤ q := by
  rcases P.mem_deltaStarFinset_iff.mp hq with rfl | ⟨hqΔ, _⟩
  · exact le_max_of_le_left P.deltaL_nonneg
  · exact P.nonneg_of_mem_deltaCandFinset hγ hqΔ

/-- For `P.IsValidGamma γ`, the reduced candidate set satisfies `|Δ★| ≤ |Δ|`. -/
theorem card_deltaStarFinset_le {γ : ℝ} (hγ : P.IsValidGamma γ) :
    (P.deltaStarFinset γ).card ≤ (P.deltaCandFinset γ).card := by
  classical
  rw [deltaStarFinset_def]
  rcases le_or_gt P.deltaL γ with hle | hlt
  · have hmax : max P.deltaL γ = γ := max_eq_right hle
    rw [hmax]
    refine Finset.card_le_card fun q hq ↦ ?_
    rcases Finset.mem_insert.mp hq with rfl | hfilt
    · exact P.mem_deltaCandFinset_iff.mpr (Or.inr (Or.inl rfl))
    · exact (Finset.mem_filter.mp hfilt).1
  · have hmax : max P.deltaL γ = P.deltaL := max_eq_left hlt.le
    rw [hmax]
    have h0_lt : 0 < P.deltaL := hγ.1.trans hlt
    have hfilt_sub :
        (P.deltaCandFinset γ).filter (fun q ↦ P.deltaL ≤ q ∧ q ≤ P.deltaU) ⊆
          P.reversePointFinset := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqΔ, hqL, _⟩
      rcases P.mem_deltaCandFinset_iff.mp hqΔ with rfl | rfl | hQ
      · exact False.elim (h0_lt.not_ge hqL)
      · exact False.elim (hlt.not_ge hqL)
      · exact hQ
    have h0_not_Q : (0 : ℝ) ∉ P.reversePointFinset := fun h0 ↦
      (P.pos_of_mem_reversePointFinset h0).ne' rfl
    have hγ_not_Q : γ ∉ P.reversePointFinset := fun hmem ↦ (hγ.2 γ hmem).ne rfl
    have h0_ne_γ : (0 : ℝ) ≠ γ := hγ.1.ne
    have hΔ_card : (P.deltaCandFinset γ).card = P.reversePointFinset.card + 2 := by
      rw [P.deltaCandFinset_def,
        Finset.card_insert_of_notMem (by simp [h0_ne_γ, h0_not_Q]),
        Finset.card_insert_of_notMem hγ_not_Q]
    calc
      (insert P.deltaL
          ((P.deltaCandFinset γ).filter (fun q ↦ P.deltaL ≤ q ∧ q ≤ P.deltaU))).card
          ≤ ((P.deltaCandFinset γ).filter (fun q ↦ P.deltaL ≤ q ∧ q ≤ P.deltaU)).card + 1 :=
            Finset.card_insert_le _ _
      _ ≤ P.reversePointFinset.card + 1 :=
            Nat.add_le_add_right (Finset.card_le_card hfilt_sub) 1
      _ ≤ P.reversePointFinset.card + 2 := by omega
      _ = (P.deltaCandFinset γ).card := hΔ_card.symm

/-- The reduced candidate set `P.deltaStarFinset γ` has cardinality at most
`n * (n - 1) / 2 + 2`. -/
theorem card_deltaStarFinset_le_nat {γ : ℝ} (hγ : P.IsValidGamma γ) :
    (P.deltaStarFinset γ).card ≤ n * (n - 1) / 2 + 2 :=
  (P.card_deltaStarFinset_le hγ).trans (P.card_deltaCandFinset_le γ)

/-- Reduced candidate sufficiency: for every optimal non-convex solution `xStar` and every valid
`γ`, there exists `qStar ∈ P.deltaStarFinset γ` such that `P.tau qStar = P.tau (P.varSum xStar)`.
-/
theorem exists_mem_deltaStarFinset_tau_eq {γ : ℝ} (hγ : P.IsValidGamma γ)
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ P.feasibleNC)
    (hoptStar : IsMaxOn P.obj P.feasibleNC xStar) :
    ∃ qStar ∈ P.deltaStarFinset γ, P.tau qStar = P.tau (P.varSum xStar) := by
  classical
  set δStar := P.varSum xStar
  obtain ⟨hL_le, h_le_U⟩ := P.deltaL_le_varSum_and_le_deltaU hxStar hoptStar
  rcases eq_or_lt_of_le (P.varSum_nonneg fun j ↦
      (mem_unitBox_iff.mp (P.mem_feasibleNC_iff.mp hxStar).1 j).1) with h0 | hpos
  · have hL0 : P.deltaL = 0 := le_antisymm (hL_le.trans_eq h0.symm) P.deltaL_nonneg
    refine ⟨0, P.mem_deltaStarFinset_iff.mpr (Or.inr
      ⟨P.mem_deltaCandFinset_iff.mpr (Or.inl rfl), hL0.le, P.deltaU_nonneg⟩), ?_⟩
    rw [h0]
  · let S := P.reversePointFinset.filter (fun q ↦ q ≤ δStar)
    by_cases hS : S.Nonempty
    · set qₘ := S.max' hS
      obtain ⟨hqₘ_Q, hqₘ_le⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
      have hqₘ_pos : 0 < qₘ := P.pos_of_mem_reversePointFinset hqₘ_Q
      have hdisj_qₘ : ∀ q ∈ P.reversePointFinset, q ∉ Set.Ioc qₘ δStar :=
        fun q hq ⟨hgt, hle⟩ ↦
          hgt.not_ge (Finset.le_max' S q (Finset.mem_filter.mpr ⟨hq, hle⟩))
      by_cases hL_qₘ : P.deltaL ≤ qₘ
      · refine ⟨qₘ, P.mem_deltaStarFinset_iff.mpr
          (Or.inr ⟨P.mem_deltaCandFinset_iff.mpr (Or.inr (Or.inr hqₘ_Q)),
            hL_qₘ, hqₘ_le.trans h_le_U⟩), ?_⟩
        exact P.tau_eq_of_disjoint_Ioc_reversePointFinset hqₘ_pos hqₘ_le hdisj_qₘ
      · have hqₘ_lt_L : qₘ < P.deltaL := lt_of_not_ge hL_qₘ
        have hγ_lt_L : γ < P.deltaL := (hγ.2 qₘ hqₘ_Q).trans hqₘ_lt_L
        have hL_pos : 0 < P.deltaL := hγ.1.trans hγ_lt_L
        have hmax : max P.deltaL γ = P.deltaL := max_eq_left hγ_lt_L.le
        refine ⟨P.deltaL, P.mem_deltaStarFinset_iff.mpr (Or.inl hmax.symm), ?_⟩
        exact P.tau_eq_of_disjoint_Ioc_reversePointFinset hL_pos hL_le
          fun q hq ⟨hgt, hle⟩ ↦ hdisj_qₘ q hq ⟨hqₘ_lt_L.trans hgt, hle⟩
    · have hδ_lt_all : ∀ q ∈ P.reversePointFinset, δStar < q := fun q hq ↦
        by_contra fun hle ↦ hS ⟨q, Finset.mem_filter.mpr ⟨hq, not_lt.mp hle⟩⟩
      by_cases hL_γ : P.deltaL ≤ γ
      · have hmax : max P.deltaL γ = γ := max_eq_right hL_γ
        refine ⟨γ, P.mem_deltaStarFinset_iff.mpr (Or.inl hmax.symm), ?_⟩
        rcases le_total γ δStar with hγδ | hδγ
        · exact P.tau_eq_of_disjoint_Ioc_reversePointFinset hγ.1 hγδ
            fun q hq ⟨_, hle⟩ ↦ (hδ_lt_all q hq).not_ge hle
        · exact (P.tau_eq_of_disjoint_Ioc_reversePointFinset hpos hδγ
            fun q hq ⟨_, hle⟩ ↦ (hγ.2 q hq).not_ge hle).symm
      · have hγ_lt_L : γ < P.deltaL := lt_of_not_ge hL_γ
        have hL_pos : 0 < P.deltaL := hγ.1.trans hγ_lt_L
        have hmax : max P.deltaL γ = P.deltaL := max_eq_left hγ_lt_L.le
        refine ⟨P.deltaL, P.mem_deltaStarFinset_iff.mpr (Or.inl hmax.symm), ?_⟩
        exact P.tau_eq_of_disjoint_Ioc_reversePointFinset hL_pos hL_le
          fun q hq ⟨_, hle⟩ ↦ (hδ_lt_all q hq).not_ge hle

/-- Every valid reduced candidate set `P.deltaStarFinset γ` contains a parameter `qStar` whose
parametric greedy solution `P.paramSol qStar` solves the non-convex relaxation and attains
`P.zNC`. -/
theorem exists_mem_deltaStarFinset_isMaxOn_feasibleNC {γ : ℝ} (hγ : P.IsValidGamma γ) :
    ∃ qStar ∈ P.deltaStarFinset γ,
      IsMaxOn P.obj P.feasibleNC (P.paramSol qStar) ∧ P.obj (P.paramSol qStar) = P.zNC := by
  obtain ⟨xStar, hxStar, hoptStar⟩ := P.exists_isMaxOn_feasibleNC
  obtain ⟨qStar, hqStar, htau⟩ := P.exists_mem_deltaStarFinset_tau_eq hγ hxStar hoptStar
  have hsol : P.paramSol qStar = P.paramSol (P.varSum xStar) := by
    rw [P.paramSol_def, P.paramSol_def, htau]
  have hoptQ : IsMaxOn P.obj P.feasibleNC (P.paramSol qStar) :=
    hsol ▸ P.paramSol_isMaxOn_feasibleNC hxStar hoptStar
  exact ⟨qStar, hqStar, hoptQ,
    (P.isMaxOn_feasibleNC_iff_obj_eq_zNC (P.paramSol_mem_feasibleNC qStar)).mp hoptQ⟩

end ReducedCandidates

/-! ### Explicit `δ_U`, `δ_L` procedures and candidate-enumeration solver -/

section AlgorithmOne

variable {n : ℕ} (P : CKPInstance n)

/-- Compute the variance upper bound `P.deltaU` via merge sort along `P.tauMaxKey` and greedy
packing, returning `(P.deltaU, stepCount)`. -/
noncomputable def computeDeltaU : ℝ × ℕ :=
  let s := sortFinWithCount P.tauMaxKey
  (P.varSum (P.greedyPack s.1), s.2 + greedyScanCost n)

/-- Definitional formula for `CKPInstance.computeDeltaU`. -/
theorem computeDeltaU_def :
    P.computeDeltaU =
      let s := sortFinWithCount P.tauMaxKey
      (P.varSum (P.greedyPack s.1), s.2 + greedyScanCost n) := by rfl

/-- `P.computeDeltaU.1` equals `P.deltaU`. -/
@[simp] theorem computeDeltaU_fst : P.computeDeltaU.1 = P.deltaU := by
  rw [computeDeltaU_def]
  dsimp only
  rw [sortFinWithCount_fst_eq P.tauMaxKey_injective, ← P.tauMax_def,
    P.deltaU_eq_varSum_greedyPack_tauMax]

/-- `P.computeDeltaU.2` is at most `n * Nat.clog 2 n + greedyScanCost n`. -/
theorem computeDeltaU_snd_le : P.computeDeltaU.2 ≤ n * Nat.clog 2 n + greedyScanCost n := by
  rw [computeDeltaU_def]
  exact Nat.add_le_add_right (sortFinWithCount_snd_le _) _

/-- Compute the variance lower bound `P.deltaL` via merge sort along `P.tauMinKey` and greedy
packing, returning `(P.deltaL, stepCount)`. -/
noncomputable def computeDeltaL : ℝ × ℕ :=
  let s := sortFinWithCount P.tauMinKey
  (P.varSum (P.greedyPack s.1), s.2 + greedyScanCost n)

/-- Definitional formula for `CKPInstance.computeDeltaL`. -/
theorem computeDeltaL_def :
    P.computeDeltaL =
      let s := sortFinWithCount P.tauMinKey
      (P.varSum (P.greedyPack s.1), s.2 + greedyScanCost n) := by rfl

/-- `P.computeDeltaL.1` equals `P.deltaL`. -/
@[simp] theorem computeDeltaL_fst : P.computeDeltaL.1 = P.deltaL := by
  rw [computeDeltaL_def]
  dsimp only
  rw [sortFinWithCount_fst_eq P.tauMinKey_injective, ← P.tauMin_def,
    P.deltaL_eq_varSum_greedyPack_tauMin]

/-- `P.computeDeltaL.2` is at most `n * Nat.clog 2 n + greedyScanCost n`. -/
theorem computeDeltaL_snd_le : P.computeDeltaL.2 ≤ n * Nat.clog 2 n + greedyScanCost n := by
  rw [computeDeltaL_def]
  exact Nat.add_le_add_right (sortFinWithCount_snd_le _) _

/-- The candidate parameter set constructed by the enumeration procedure, collecting all reverse
points in `[δ_L, δ_U]` together with `max δ_L γ`. -/
noncomputable def algEnumDeltaSet (γ : ℝ) : Finset ℝ :=
  insert (max P.deltaL γ) (P.reversePointFinset.filter fun q ↦ P.deltaL ≤ q ∧ q ≤ P.deltaU)

/-- Definitional formula for `CKPInstance.algEnumDeltaSet`. -/
theorem algEnumDeltaSet_def (γ : ℝ) :
    P.algEnumDeltaSet γ =
      insert (max P.deltaL γ)
        (P.reversePointFinset.filter fun q ↦ P.deltaL ≤ q ∧ q ≤ P.deltaU) := by rfl

/-- Membership characterization for `CKPInstance.algEnumDeltaSet`. -/
@[simp, grind =] theorem mem_algEnumDeltaSet_iff {γ q : ℝ} :
    q ∈ P.algEnumDeltaSet γ ↔
      q = max P.deltaL γ ∨ (q ∈ P.reversePointFinset ∧ P.deltaL ≤ q ∧ q ≤ P.deltaU) := by
  simp only [algEnumDeltaSet_def, Finset.mem_insert, Finset.mem_filter]

/-- `P.algEnumDeltaSet γ` is nonempty. -/
theorem algEnumDeltaSet_nonempty (γ : ℝ) : (P.algEnumDeltaSet γ).Nonempty :=
  ⟨max P.deltaL γ, P.mem_algEnumDeltaSet_iff.mpr (Or.inl rfl)⟩

/-- `P.algEnumDeltaSet γ` is contained in `P.deltaStarFinset γ`. -/
theorem algEnumDeltaSet_subset_deltaStarFinset (γ : ℝ) :
    P.algEnumDeltaSet γ ⊆ P.deltaStarFinset γ := by
  intro q hq
  rcases P.mem_algEnumDeltaSet_iff.mp hq with rfl | ⟨hqQ, hL, hU⟩
  · exact P.mem_deltaStarFinset_iff.mpr (Or.inl rfl)
  · exact P.mem_deltaStarFinset_iff.mpr
      (Or.inr ⟨P.mem_deltaCandFinset_iff.mpr (Or.inr (Or.inr hqQ)), hL, hU⟩)

/-- Every parameter in `P.algEnumDeltaSet γ` is strictly positive whenever `0 < γ`. -/
theorem pos_of_mem_algEnumDeltaSet {γ q : ℝ} (hγ : 0 < γ) (hq : q ∈ P.algEnumDeltaSet γ) :
    0 < q := by
  rcases P.mem_algEnumDeltaSet_iff.mp hq with rfl | ⟨hqQ, _⟩
  · exact lt_of_lt_of_le hγ (le_max_right _ _)
  · exact P.pos_of_mem_reversePointFinset hqQ

/-- `P.algEnumDeltaSet γ` has cardinality at most `n * (n - 1) / 2 + 1`. -/
theorem algEnumDeltaSet_card_le (γ : ℝ) :
    (P.algEnumDeltaSet γ).card ≤ n * (n - 1) / 2 + 1 := by
  rw [algEnumDeltaSet_def]
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right
      ((Finset.card_filter_le _ _).trans P.card_reversePointFinset_le) 1)

private lemma tau_zeroVar_prefix_eq_tau_gamma {γ : ℝ} (hγ : P.IsValidGamma γ)
    (hphi : 0 < P.phi) {k l : Fin n} (hk : k ∈ P.zeroVarSet) :
    P.PrecedesInTau 0 k l ↔ P.PrecedesInTau γ k l := by
  have hσk : P.σ k = 0 := P.mem_zeroVarSet_iff.mp hk
  by_cases hl : l ∈ P.zeroVarSet
  · have hσl : P.σ l = 0 := P.mem_zeroVarSet_iff.mp hl
    rw [P.precedesInTau_iff, P.tau_symm_lt_iff, P.tauKey_def, P.tauKey_def,
      ite_eq_right (by simp [hσk]), ite_eq_right (by simp [hσl]),
      P.precedesInTau_iff, P.tau_symm_lt_iff, P.tauKey_def, P.tauKey_def,
      ite_eq_right (by simp [hγ.1.ne']), ite_eq_right (by simp [hγ.1.ne'])]
    have hpw_k : P.paramWeight γ k = P.a k := by rw [P.paramWeight_of_pos hγ.1, hσk]; ring
    have hpw_l : P.paramWeight γ l = P.a l := by rw [P.paramWeight_of_pos hγ.1, hσl]; ring
    simp [P.paramRatio_def, hpw_k, hpw_l]
  · have hσl : P.σ l ≠ 0 := mt P.mem_zeroVarSet_iff.mpr hl
    have h0_pre : P.PrecedesInTau 0 k l := P.tau_zero_zeroVar_lt_nonZeroVar hσk hσl
    have hγ_pre : P.PrecedesInTau γ k l := by
      rcases le_or_gt (P.c k / P.a k) (P.c l / P.a l) with hrat | hrat
      · rcases eq_or_lt_of_le hrat with heq | hlt
        · rw [P.precedesInTau_iff_of_pos hγ.1]; left
          have hpw_k : P.paramWeight γ k = P.a k := by rw [P.paramWeight_of_pos hγ.1, hσk]; ring
          have hpw_l : P.a l < P.paramWeight γ l := by
            rw [P.paramWeight_of_pos hγ.1]
            have hterm : 0 < (P.phi / (2 * Real.sqrt γ)) * (P.σ l) ^ 2 :=
              mul_pos (div_pos hphi (mul_pos zero_lt_two (Real.sqrt_pos.mpr hγ.1)))
                (sq_pos_of_ne_zero hσl)
            linarith
          rw [P.paramRatio_def, P.paramRatio_def, hpw_k]
          exact (div_lt_div_of_pos_left (P.c_pos l) (P.a_pos l) hpw_l).trans_eq heq.symm
        · have hcond : P.HasReverseCondition k l := by
            rw [P.hasReverseCondition_iff, hσk, zero_pow two_ne_zero, zero_div]
            refine ⟨div_pos (sq_pos_of_ne_zero hσl) (P.c_pos l), ?_⟩
            rw [div_lt_div_iff₀ (P.c_pos l) (P.c_pos k)]
            have hmul := (div_lt_div_iff₀ (P.a_pos k) (P.a_pos l)).mp hlt
            linarith
          have hmemQ : P.pairReverseVal k l ∈ P.reversePointFinset :=
            P.mem_reversePointFinset_iff.mpr ⟨k, l,
              P.isReversePoint_pairReverseVal_of_hasReverseCondition hphi hcond⟩
          exact (P.precedesInTau_of_hasReverseCondition hphi hcond).1 γ hγ.1 (hγ.2 _ hmemQ)
      · rw [P.precedesInTau_iff_of_pos hγ.1]; left
        have hpw_k : P.paramWeight γ k = P.a k := by rw [P.paramWeight_of_pos hγ.1, hσk]; ring
        have hpw_l : P.a l < P.paramWeight γ l := by
          rw [P.paramWeight_of_pos hγ.1]
          have hterm : 0 < (P.phi / (2 * Real.sqrt γ)) * (P.σ l) ^ 2 :=
            mul_pos (div_pos hphi (mul_pos zero_lt_two (Real.sqrt_pos.mpr hγ.1)))
              (sq_pos_of_ne_zero hσl)
          linarith
        rw [P.paramRatio_def, P.paramRatio_def, hpw_k]
        exact (div_lt_div_of_pos_left (P.c_pos l) (P.a_pos l) hpw_l).trans hrat
    exact iff_of_true h0_pre hγ_pre

private lemma paramSol_zero_eq_paramSol_gamma_of_deltaL_zero {γ : ℝ} (hγ : P.IsValidGamma γ)
    (hphi : 0 < P.phi) (hL0 : P.deltaL = 0) : P.paramSol 0 = P.paramSol γ := by
  classical
  have hxL : P.varSum (P.greedyPack P.tauMin) = 0 := by
    rw [← P.deltaL_eq_varSum_greedyPack_tauMin, hL0]
  have hy_z : ∀ j, P.greedyPack P.tauMin j ≠ 0 → j ∈ P.zeroVarSet := by
    intro j hj
    rw [P.mem_zeroVarSet_iff]
    have hsum0 : ∑ i, (P.σ i) ^ 2 * P.greedyPack P.tauMin i = 0 := by
      rw [← P.varSum_def]; exact hxL
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (mem_unitBox_iff.mp
        (P.greedyPack_mem_unitBox P.tauMin) i).1)).mp hsum0 j (Finset.mem_univ j)
    have hsq0 : (P.σ j) ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_right hj
    exact eq_zero_of_pow_eq_zero hsq0
  have hb_le_z : P.b ≤ ∑ j ∈ P.zeroVarSet, P.a j := by
    have hg := P.g_greedyPack P.tauMin
    rw [P.g_def, hxL, Real.sqrt_zero, mul_zero, add_zero] at hg
    rw [← hg, ← Finset.sum_subset (Finset.subset_univ P.zeroVarSet)]
    · exact Finset.sum_le_sum fun j _ ↦
        (mul_le_mul_of_nonneg_left (mem_unitBox_iff.mp
          (P.greedyPack_mem_unitBox P.tauMin) j).2 (P.a_pos j).le).trans_eq (mul_one _)
    · intro j _ hj
      have hj0 : P.greedyPack P.tauMin j = 0 := by
        by_contra hne; exact hj (hy_z j hne)
      rw [hj0, mul_zero]
  have ht0_z : P.tau 0 (P.critIdx (P.tau 0)) ∈ P.zeroVarSet := by
    by_contra hnz
    have hsub : P.zeroVarSet ⊆ chainPrefix (P.tau 0) (P.critIdx (P.tau 0)).castSucc := by
      intro k hk
      rw [mem_chainPrefix_iff, Fin.val_castSucc]
      simpa using P.tau_zero_zeroVar_lt_nonZeroVar (P.mem_zeroVarSet_iff.mp hk)
        (mt P.mem_zeroVarSet_iff.mpr hnz)
    have hsum_le : P.b ≤ P.F (chainPrefix (P.tau 0) (P.critIdx (P.tau 0)).castSucc) := by
      have hnonneg_sqrt : 0 ≤ P.phi * Real.sqrt
          (∑ j ∈ chainPrefix (P.tau 0) (P.critIdx (P.tau 0)).castSucc, (P.σ j) ^ 2) :=
        mul_nonneg P.phi_nonneg (Real.sqrt_nonneg _)
      have hsub_sum : ∑ j ∈ P.zeroVarSet, P.a j ≤
          ∑ j ∈ chainPrefix (P.tau 0) (P.critIdx (P.tau 0)).castSucc, P.a j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (P.a_pos _).le
      rw [P.F_def]
      linarith
    exact (P.F_critIdx_castSucc_lt_b (P.tau 0)).not_ge hsum_le
  have hprefix_agree : ∀ j ≤ P.critIdx (P.tau 0), P.tau γ j = P.tau 0 j := by
    have hinj : ∀ j ≤ P.critIdx (P.tau 0), P.tau 0 j ∈ P.zeroVarSet := fun j hj ↦ by
      by_contra hnz
      have hlt := P.tau_zero_zeroVar_lt_nonZeroVar (P.mem_zeroVarSet_iff.mp ht0_z)
        (mt P.mem_zeroVarSet_iff.mpr hnz)
      simp only [Equiv.symm_apply_apply] at hlt
      exact hlt.not_ge hj
    have hcount : ∀ j ≤ P.critIdx (P.tau 0),
        (Finset.univ.filter (fun l : Fin n ↦ P.PrecedesInTau γ l (P.tau 0 j))).card =
          j.val := by
      intro j hj
      have heq_filt :
          Finset.univ.filter (fun l : Fin n ↦ P.PrecedesInTau γ l (P.tau 0 j)) =
            Finset.univ.filter (fun l : Fin n ↦ P.PrecedesInTau 0 l (P.tau 0 j)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hl : l ∈ P.zeroVarSet
        · exact (P.tau_zeroVar_prefix_eq_tau_gamma hγ hphi hl).symm
        · have h0_not : ¬ P.PrecedesInTau 0 l (P.tau 0 j) := P.precedesInTau_asymm
            (P.tau_zero_zeroVar_lt_nonZeroVar (P.mem_zeroVarSet_iff.mp (hinj j hj))
              (mt P.mem_zeroVarSet_iff.mpr hl))
          have hγ_not : ¬ P.PrecedesInTau γ l (P.tau 0 j) := P.precedesInTau_asymm
            ((P.tau_zeroVar_prefix_eq_tau_gamma hγ hphi (hinj j hj)).mp
              (P.tau_zero_zeroVar_lt_nonZeroVar (P.mem_zeroVarSet_iff.mp (hinj j hj))
                (mt P.mem_zeroVarSet_iff.mpr hl)))
          exact iff_of_false hγ_not h0_not
      rw [heq_filt]
      have hset : Finset.univ.filter (fun l : Fin n ↦ P.PrecedesInTau 0 l (P.tau 0 j)) =
          chainPrefix (P.tau 0) j.castSucc := by
        ext l; simp [mem_chainPrefix_iff]
      rw [hset, card_chainPrefix, Fin.val_castSucc]
    intro j hj
    have hpos_j : (P.tau γ).symm (P.tau 0 j) = j := by
      apply Fin.ext
      have hset : Finset.univ.filter (fun l : Fin n ↦ P.PrecedesInTau γ l (P.tau 0 j)) =
          chainPrefix (P.tau γ) ((P.tau γ).symm (P.tau 0 j)).castSucc := by
        ext l; simp [mem_chainPrefix_iff]
      have hc := hcount j hj
      rw [hset, card_chainPrefix, Fin.val_castSucc] at hc
      exact hc
    calc
      P.tau γ j = P.tau γ ((P.tau γ).symm (P.tau 0 j)) := by rw [hpos_j]
      _ = P.tau 0 j := (P.tau γ).apply_symm_apply _
  rw [P.paramSol_def, P.paramSol_def]
  apply P.eq_greedyPack_of_prefix_of_g_eq_b
  · refine ⟨P.critIdx (P.tau 0), P.critTheta (P.tau 0), P.critTheta_mem_Ioc (P.tau 0), fun j ↦ ?_⟩
    by_cases hj : j ≤ P.critIdx (P.tau 0)
    · rw [hprefix_agree j hj, P.greedyPack_sigma]
    · have hgt : P.critIdx (P.tau 0) < j := lt_of_not_ge hj
      have hne_pre : ∀ k ≤ P.critIdx (P.tau 0), P.tau γ j ≠ P.tau 0 k := fun k hk heq ↦ by
        rw [← hprefix_agree k hk] at heq
        exact hgt.not_ge ((P.tau γ).injective heq ▸ hk)
      have hnot_lt : ¬ (P.tau 0).symm (P.tau γ j) < P.critIdx (P.tau 0) := fun hlt ↦
        hne_pre ((P.tau 0).symm (P.tau γ j)) hlt.le ((P.tau 0).apply_symm_apply _).symm
      have hnot_eq : (P.tau 0).symm (P.tau γ j) ≠ P.critIdx (P.tau 0) := fun heq ↦
        hne_pre (P.critIdx (P.tau 0)) le_rfl (heq ▸ ((P.tau 0).apply_symm_apply _).symm)
      rw [P.greedyPack_apply, ite_eq_right hnot_lt, ite_eq_right hnot_eq,
        ite_eq_right hgt.not_gt, ite_eq_right hgt.ne']
  · exact P.g_greedyPack (P.tau 0)

/-- Unconditional completeness of `P.algEnumDeltaSet γ`: even when `δ_L = 0` and `0` is not
explicitly inserted, there exists `qStar ∈ P.algEnumDeltaSet γ` whose parametric greedy solution
solves the non-convex relaxation and attains `P.zNC`. -/
theorem exists_mem_algEnumDeltaSet_obj_eq_zNC {γ : ℝ} (hγ : P.IsValidGamma γ) :
    ∃ qStar ∈ P.algEnumDeltaSet γ,
      IsMaxOn P.obj P.feasibleNC (P.paramSol qStar) ∧ P.obj (P.paramSol qStar) = P.zNC := by
  obtain ⟨qStar, hqStar, hoptQ, hobjQ⟩ := P.exists_mem_deltaStarFinset_isMaxOn_feasibleNC hγ
  by_cases hmem : qStar ∈ P.algEnumDeltaSet γ
  · exact ⟨qStar, hmem, hoptQ, hobjQ⟩
  · have hq0 : qStar = 0 := by
      rcases P.mem_deltaStarFinset_iff.mp hqStar with hmax | ⟨hqΔ, hL, hU⟩
      · exact False.elim (hmem (P.mem_algEnumDeltaSet_iff.mpr (Or.inl hmax)))
      · rcases P.mem_deltaCandFinset_iff.mp hqΔ with hq0 | hqγ | hQ
        · exact hq0
        · have hmax : max P.deltaL γ = γ := max_eq_right (hqγ ▸ hL)
          exact False.elim (hmem (P.mem_algEnumDeltaSet_iff.mpr (Or.inl (hqγ.trans hmax.symm))))
        · exact False.elim (hmem (P.mem_algEnumDeltaSet_iff.mpr (Or.inr ⟨hQ, hL, hU⟩)))
    have hL0 : P.deltaL = 0 := by
      rcases P.mem_deltaStarFinset_iff.mp hqStar with hmax | ⟨_, hL, _⟩
      · have h0_eq : (0 : ℝ) = max P.deltaL γ := hq0 ▸ hmax
        exact False.elim ((lt_of_lt_of_le hγ.1 (le_max_right P.deltaL γ)).ne h0_eq)
      · exact le_antisymm (hq0 ▸ hL) P.deltaL_nonneg
    rcases eq_or_lt_of_le P.phi_nonneg with hphi0 | hphi_pos
    · have hmax_eq : max P.deltaL γ = γ := max_eq_right (hL0.symm ▸ hγ.1.le)
      have hγ_mem : γ ∈ P.algEnumDeltaSet γ :=
        P.mem_algEnumDeltaSet_iff.mpr (Or.inl hmax_eq.symm)
      have hopt_γ : IsMaxOn P.obj P.feasibleNC (P.paramSol γ) := by
        intro y hy
        have hbox := mem_unitBox_iff.mp (P.mem_feasibleNC_iff.mp hy).1
        let t := P.critIdx (P.tau γ)
        let r := P.c (P.tau γ t) / P.a (P.tau γ t)
        have hsum_a : ∑ i, P.a i * P.paramSol γ i = P.b := by
          have hg := P.g_paramSol γ
          rw [P.g_def, ← hphi0, zero_mul, add_zero] at hg
          exact hg
        have hy_a : ∑ i, P.a i * y i ≤ P.b := by
          have hyg := (P.mem_feasibleNC_iff.mp hy).2
          rw [P.g_def, ← hphi0, zero_mul, add_zero] at hyg
          exact hyg
        have hterm : ∀ j : Fin n,
            0 ≤ (P.c (P.tau γ j) - r * P.a (P.tau γ j)) *
              (P.paramSol γ (P.tau γ j) - y (P.tau γ j)) := fun j ↦ by
          have hyj := hbox (P.tau γ j)
          rw [P.paramSol_def]
          rcases lt_trichotomy j t with hlt | rfl | hgt
          · rw [P.greedyPack_sigma_of_lt hlt]
            have hrat : r ≤ P.c (P.tau γ j) / P.a (P.tau γ j) := by
              have hanti := P.antitone_paramRatio_comp_tau_of_pos hγ.1 hlt.le
              change P.paramRatio γ (P.tau γ t) ≤ P.paramRatio γ (P.tau γ j) at hanti
              rwa [P.paramRatio_of_pos_of_phi_eq_zero hphi0.symm hγ.1,
                P.paramRatio_of_pos_of_phi_eq_zero hphi0.symm hγ.1] at hanti
            exact mul_nonneg (by linarith [(le_div_iff₀ (P.a_pos (P.tau γ j))).mp hrat])
              (sub_nonneg.mpr hyj.2)
          · have hpw : r * P.a (P.tau γ t) = P.c (P.tau γ t) := by
              dsimp only [r]; exact div_mul_cancel₀ _ (P.a_pos (P.tau γ t)).ne'
            rw [hpw, sub_self, zero_mul]
          · rw [P.greedyPack_sigma_of_gt hgt]
            have hrat : P.c (P.tau γ j) / P.a (P.tau γ j) ≤ r := by
              have hanti := P.antitone_paramRatio_comp_tau_of_pos hγ.1 hgt.le
              change P.paramRatio γ (P.tau γ j) ≤ P.paramRatio γ (P.tau γ t) at hanti
              rwa [P.paramRatio_of_pos_of_phi_eq_zero hphi0.symm hγ.1,
                P.paramRatio_of_pos_of_phi_eq_zero hphi0.symm hγ.1] at hanti
            exact mul_nonneg_of_nonpos_of_nonpos
              (by linarith [(div_le_iff₀ (P.a_pos (P.tau γ j))).mp hrat]) (by linarith [hyj.1])
        have hsum_nonneg : 0 ≤ ∑ i, (P.c i - r * P.a i) * (P.paramSol γ i - y i) := by
          rw [← Equiv.sum_comp (P.tau γ)
            (fun i ↦ (P.c i - r * P.a i) * (P.paramSol γ i - y i))]
          exact Finset.sum_nonneg fun j _ ↦ hterm j
        have hident : ∑ i, (P.c i - r * P.a i) * (P.paramSol γ i - y i) =
            (P.obj (P.paramSol γ) - P.obj y) -
              r * (∑ i, P.a i * P.paramSol γ i - ∑ i, P.a i * y i) := by
          simp only [P.obj_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hident, hsum_a] at hsum_nonneg
        have hr_nonneg : 0 ≤ r := div_nonneg (P.c_pos _).le (P.a_pos _).le
        have hslack : 0 ≤ r * (P.b - ∑ i, P.a i * y i) :=
          mul_nonneg hr_nonneg (sub_nonneg.mpr hy_a)
        change P.obj y ≤ P.obj (P.paramSol γ)
        linarith
      exact ⟨γ, hγ_mem, hopt_γ,
        (P.isMaxOn_feasibleNC_iff_obj_eq_zNC (P.paramSol_mem_feasibleNC γ)).mp hopt_γ⟩
    · have hmax_eq : max P.deltaL γ = γ := max_eq_right (hL0.symm ▸ hγ.1.le)
      have hγ_mem : γ ∈ P.algEnumDeltaSet γ :=
        P.mem_algEnumDeltaSet_iff.mpr (Or.inl hmax_eq.symm)
      have heq_sol := P.paramSol_zero_eq_paramSol_gamma_of_deltaL_zero hγ hphi_pos hL0
      rw [hq0, heq_sol] at hoptQ hobjQ
      exact ⟨γ, hγ_mem, hoptQ, hobjQ⟩

/-- Candidate-enumeration solver for the non-convex relaxation: computes `δ_U` and `δ_L` in
`O(n log n)`, enumerates `P.algEnumDeltaSet γ` in `O(n^2)` pair steps, sorts and evaluates `x(q)`
for each candidate `q`, and returns `(qStar, zStar, xStar, totalSteps)`. -/
noncomputable def algEnum (γ : ℝ) : ℝ × ℝ × (Fin n → ℝ) × ℕ :=
  let bdU := P.computeDeltaU
  let bdL := P.computeDeltaL
  let candSet := P.algEnumDeltaSet γ
  let objFn : ℝ → ℝ := fun q ↦ P.obj (P.paramSol q)
  let qStar := (candSet.exists_max_image objFn (P.algEnumDeltaSet_nonempty γ)).choose
  let evalCost := candSet.sum fun q ↦
    (sortFinWithCount (P.tauKey q)).2 + greedyScanCost n
  (qStar, P.obj (P.paramSol qStar), P.paramSol qStar,
    bdU.2 + bdL.2 + n * (n - 1) / 2 + evalCost)

/-- Definitional formula for `CKPInstance.algEnum`. -/
theorem algEnum_def (γ : ℝ) :
    P.algEnum γ =
      let bdU := P.computeDeltaU
      let bdL := P.computeDeltaL
      let candSet := P.algEnumDeltaSet γ
      let objFn : ℝ → ℝ := fun q ↦ P.obj (P.paramSol q)
      let qStar := (candSet.exists_max_image objFn (P.algEnumDeltaSet_nonempty γ)).choose
      let evalCost := candSet.sum fun q ↦
        (sortFinWithCount (P.tauKey q)).2 + greedyScanCost n
      (qStar, P.obj (P.paramSol qStar), P.paramSol qStar,
        bdU.2 + bdL.2 + n * (n - 1) / 2 + evalCost) := by rfl

/-- Parameter-free instance of `CKPInstance.algEnum` using `P.defaultGamma` (`min Q / 2` when
`Q ≠ ∅`, else `1`). -/
noncomputable def algEnumCanonical : ℝ × ℝ × (Fin n → ℝ) × ℕ :=
  P.algEnum P.defaultGamma

/-- Definitional formula for `CKPInstance.algEnumCanonical`. -/
theorem algEnumCanonical_def : P.algEnumCanonical = P.algEnum P.defaultGamma := by rfl

/-- The parameter `qStar = (P.algEnum γ).1` lies in `P.algEnumDeltaSet γ`. -/
theorem algEnum_param_mem (γ : ℝ) : (P.algEnum γ).1 ∈ P.algEnumDeltaSet γ := by
  rw [algEnum_def]
  exact ((P.algEnumDeltaSet γ).exists_max_image (fun q ↦ P.obj (P.paramSol q))
    (P.algEnumDeltaSet_nonempty γ)).choose_spec.1

/-- The solution `(P.algEnum γ).2.2.1` equals `P.paramSol (P.algEnum γ).1`. -/
theorem algEnum_sol_eq_paramSol (γ : ℝ) :
    (P.algEnum γ).2.2.1 = P.paramSol (P.algEnum γ).1 := by rfl

/-- The objective value `(P.algEnum γ).2.1` equals `P.obj (P.algEnum γ).2.2.1`. -/
theorem algEnum_obj_eq (γ : ℝ) :
    (P.algEnum γ).2.1 = P.obj (P.algEnum γ).2.2.1 := by rfl

/-- Exactness of `CKPInstance.algEnum`: for every valid `γ`, the objective value returned by
`P.algEnum γ` equals `P.zNC` and its solution vector is feasible and optimal for `P.feasibleNC`. -/
theorem algEnum_eq_zNC {γ : ℝ} (hγ : P.IsValidGamma γ) :
    (P.algEnum γ).2.1 = P.zNC ∧
      (P.algEnum γ).2.2.1 ∈ P.feasibleNC ∧
      IsMaxOn P.obj P.feasibleNC (P.algEnum γ).2.2.1 := by
  have hspec := ((P.algEnumDeltaSet γ).exists_max_image (fun q ↦ P.obj (P.paramSol q))
    (P.algEnumDeltaSet_nonempty γ)).choose_spec
  set qStar := (P.algEnum γ).1
  have hqStar_eq :
      qStar = ((P.algEnumDeltaSet γ).exists_max_image (fun q ↦ P.obj (P.paramSol q))
        (P.algEnumDeltaSet_nonempty γ)).choose := by rfl
  have hfeas : P.paramSol qStar ∈ P.feasibleNC := P.paramSol_mem_feasibleNC qStar
  obtain ⟨qOpt, hqOpt_mem, -, hqOpt_z⟩ := P.exists_mem_algEnumDeltaSet_obj_eq_zNC hγ
  have hle : P.obj (P.paramSol qStar) ≤ P.zNC := P.obj_le_zNC hfeas
  have hge : P.zNC ≤ P.obj (P.paramSol qStar) := by
    rw [← hqOpt_z, hqStar_eq]
    exact hspec.2 qOpt hqOpt_mem
  have heq : P.obj (P.paramSol qStar) = P.zNC := le_antisymm hle hge
  rw [P.algEnum_obj_eq, P.algEnum_sol_eq_paramSol]
  exact ⟨heq, hfeas, (P.isMaxOn_feasibleNC_iff_obj_eq_zNC hfeas).mpr heq⟩

/-- Exactness of `CKPInstance.algEnumCanonical` for every CKP instance `P`. -/
theorem algEnumCanonical_eq_zNC :
    P.algEnumCanonical.2.1 = P.zNC ∧
      P.algEnumCanonical.2.2.1 ∈ P.feasibleNC ∧
      IsMaxOn P.obj P.feasibleNC P.algEnumCanonical.2.2.1 := by
  rw [algEnumCanonical_def]
  exact P.algEnum_eq_zNC P.isValidGamma_defaultGamma

/-- Concrete step-count bound for `CKPInstance.algEnum`: for every `γ`, the step count
`(P.algEnum γ).2.2.2` is bounded by `algEnumCostBound n`. -/
theorem algEnum_cost_le (γ : ℝ) : (P.algEnum γ).2.2.2 ≤ algEnumCostBound n := by
  rw [algEnum_def, algEnumCostBound_def, deltaBoundCost_def]
  dsimp only
  have hbdU := P.computeDeltaU_snd_le
  have hbdL := P.computeDeltaL_snd_le
  have heval : (P.algEnumDeltaSet γ).sum (fun q ↦
      (sortFinWithCount (P.tauKey q)).2 + greedyScanCost n) ≤
      (n * (n - 1) / 2 + 1) * (n * Nat.clog 2 n + greedyScanCost n) := by
    calc
      (P.algEnumDeltaSet γ).sum (fun q ↦
          (sortFinWithCount (P.tauKey q)).2 + greedyScanCost n)
          ≤ (P.algEnumDeltaSet γ).sum (fun _ ↦ n * Nat.clog 2 n + greedyScanCost n) :=
            Finset.sum_le_sum fun _ _ ↦ Nat.add_le_add_right (sortFinWithCount_snd_le _) _
      _ = (P.algEnumDeltaSet γ).card * (n * Nat.clog 2 n + greedyScanCost n) :=
            Finset.sum_const _
      _ ≤ (n * (n - 1) / 2 + 1) * (n * Nat.clog 2 n + greedyScanCost n) :=
            Nat.mul_le_mul_right _ (P.algEnumDeltaSet_card_le γ)
  omega

/-- Concrete step-count bound for `CKPInstance.algEnumCanonical`. -/
theorem algEnumCanonical_cost_le : P.algEnumCanonical.2.2.2 ≤ algEnumCostBound n := by
  rw [algEnumCanonical_def]
  exact P.algEnum_cost_le P.defaultGamma

/-! ### Subset-sum (`c_j = a_j`) instances have empty reverse-point set -/

/-- On subset-sum instances where `P.c j = P.a j` for every item `j`, no pair of items admits a
reverse point (`P.reversePointFinset = ∅`). -/
theorem reversePointFinset_eq_empty_of_c_eq_a (hca : ∀ j, P.c j = P.a j) :
    P.reversePointFinset = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨k, l, hrev⟩ := P.mem_reversePointFinset_iff.mp hq
  have hk1 : P.a k / P.c k = 1 := by rw [hca k, div_self (P.a_pos k).ne']
  have hl1 : P.a l / P.c l = 1 := by rw [hca l, div_self (P.a_pos l).ne']
  rcases (P.isReversePoint_iff_phi_pos_and_eq_pairReverseVal.mp hrev).2.1 with hcond | hcond
  · have hlt := hcond.2; rw [hk1, hl1] at hlt; exact lt_irrefl 1 hlt
  · have hlt := hcond.2; rw [hk1, hl1] at hlt; exact lt_irrefl 1 hlt

/-- On subset-sum instances (`∀ j, P.c j = P.a j`), `P.algEnumDeltaSet γ` is the singleton
`{max P.deltaL γ}` of cardinality `1`. -/
theorem card_algEnumDeltaSet_eq_one_of_c_eq_a (hca : ∀ j, P.c j = P.a j) (γ : ℝ) :
    (P.algEnumDeltaSet γ).card = 1 := by
  rw [algEnumDeltaSet_def, P.reversePointFinset_eq_empty_of_c_eq_a hca]
  simp

end AlgorithmOne

end CKPInstance

/-! ### Intended-domain verification on `witnessInstance` -/

/-- On the non-degenerate 3-item `witnessInstance`, `algEnumCanonical` returns
`witnessInstance.zNC` and an optimal solution for `witnessInstance.feasibleNC`. -/
theorem witnessInstance_algEnumCanonical_eq_zNC :
    witnessInstance.algEnumCanonical.2.1 = witnessInstance.zNC ∧
      witnessInstance.algEnumCanonical.2.2.1 ∈ witnessInstance.feasibleNC :=
  let h := witnessInstance.algEnumCanonical_eq_zNC
  ⟨h.1, h.2.1⟩

end Papers.arxiv_2403_06686
