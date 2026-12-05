module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_11253.AcyclicChains

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Horizontal-Sum Splitting Equivalence and KKT Optimality for Acyclic Chains

Formalizes the horizontal-sum vertex-splitting equivalence, Lemma-1 sufficiency, 1D perturbation KKT
necessity, boundary non-optimality, and unique `[0, 1]^m` existence of splitting parameters on
`(m + 1)`-block acyclic chains (Section 10, lines 823–836) of `arXiv:2401.11253v1`.
-/

public section

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph

section ChainSplittingAndKKT
variable {α : Type*}
/-- Left-neighbor split contribution `c (i - 1) * b (i - 1)` to block `i`'s total split weight. -/
def prevSplit {m : ℕ} (c b : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  Fin.cases 0 (fun j ↦ c j * b j) i
/-- Right-neighbor split contribution `(1 - c i) * b i` to block `i`'s total split weight. -/
def nextSplit {m : ℕ} (c b : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  Fin.lastCases 0 (fun j ↦ (1 - c j) * b j) i
/-- Total split weight `K c i = a i + prevSplit c b i + nextSplit c b i` of block `i`. -/
def chainRatio {m : ℕ} (a : Fin (m + 1) → ℝ) (b c : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  a i + prevSplit c b i + nextSplit c b i
/-- Unfolding lemma for `chainRatio`. -/
theorem chainRatio_def {m : ℕ} (a : Fin (m + 1) → ℝ) (b c : Fin m → ℝ) (i : Fin (m + 1)) :
    chainRatio a b c i = a i + prevSplit c b i + nextSplit c b i := by rfl
@[simp, grind =] theorem prevSplit_zero {m : ℕ} (c b : Fin m → ℝ) : prevSplit c b 0 = 0 := by
  simp [prevSplit]
@[simp, grind =] theorem prevSplit_succ {m : ℕ} (c b : Fin m → ℝ) (j : Fin m) :
    prevSplit c b j.succ = c j * b j := by simp [prevSplit]
@[simp, grind =] theorem nextSplit_last {m : ℕ} (c b : Fin m → ℝ) :
    nextSplit c b (Fin.last m) = 0 := by simp [nextSplit]
@[simp, grind =] theorem nextSplit_castSucc {m : ℕ} (c b : Fin m → ℝ) (j : Fin m) :
    nextSplit c b j.castSucc = (1 - c j) * b j := by simp [nextSplit]

theorem chainRatio_pos {m : ℕ} {a : Fin (m + 1) → ℝ} {b c : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 ≤ b j) (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin (m + 1)) : 0 < chainRatio a b c i := by
  have hp : 0 ≤ prevSplit c b i := by
    dsimp [prevSplit]; induction i using Fin.cases with
    | zero => simp | succ j => rw [Fin.cases_succ]; exact mul_nonneg (hc j).1 (hb j)
  have hn : 0 ≤ nextSplit c b i := by
    dsimp [nextSplit]; induction i using Fin.lastCases with
    | last => simp
    | cast j => rw [Fin.lastCases_castSucc]; exact mul_nonneg (sub_nonneg.mpr (hc j).2) (hb j)
  dsimp [chainRatio]; linarith [ha i]
/-- Split optimality conditions: `c j ∈ (0, 1)` and `(1 - c j) * K_{j+1} = c j * K_j`. -/
def IsChainSplitSolution {m : ℕ} (a : Fin (m + 1) → ℝ) (b c : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, c j ∈ Set.Ioo (0 : ℝ) 1) ∧
    ∀ j : Fin m, (1 - c j) * chainRatio a b c j.succ = c j * chainRatio a b c j.castSucc
@[simp, grind =] theorem isChainSplitSolution_iff {m : ℕ} {a : Fin (m + 1) → ℝ} {b c : Fin m → ℝ} :
    IsChainSplitSolution a b c ↔
      (∀ j : Fin m, c j ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ j : Fin m, (1 - c j) * chainRatio a b c j.succ = c j * chainRatio a b c j.castSucc :=
  by rfl
/-- The vertex-split horizontal sum hypergraph on `Fin (m + 1) × α` (Section 10, lines 826–828). -/
def splitChainHypergraph {m : ℕ} (A : Fin (m + 1) → Set α) : Hypergraph (Fin (m + 1) × α) :=
  horizontalSum Finset.univ (fun i ↦ classicalHypergraph (Prod.mk i '' A i))
@[simp, grind =] theorem splitChainHypergraph_vertexSet {m : ℕ} (A : Fin (m + 1) → Set α) :
    V(splitChainHypergraph A) = ⋃ i : Fin (m + 1), Prod.mk i '' A i := by
  simp [splitChainHypergraph]
@[simp, grind =] theorem splitChainHypergraph_edgeSet {m : ℕ} (A : Fin (m + 1) → Set α) :
    E(splitChainHypergraph A) = ⋃ i : Fin (m + 1), {Prod.mk i '' A i} := by
  simp [splitChainHypergraph]
/-- Split frequencies on `Fin (m + 1) × α`: interior vertices retain `n x`, while `y j` is split
as `(1 - c j) * n (y j)` in block `j` and `c j * n (y j)` in block `j + 1`. -/
noncomputable def splitWeight {m : ℕ} (A : Fin (m + 1) → Set α) (y : Fin m → α)
    (n : α → ℕ) (c : Fin m → ℝ) (z : Fin (m + 1) × α) : ℝ :=
  have := Classical.propDecidable
  if z.2 ∈ chainInterior A z.1 then (n z.2 : ℝ)
  else
    Fin.cases (motive := fun _ ↦ ℝ) 0 (fun j ↦ if z.2 = y j then c j * (n z.2 : ℝ) else 0) z.1 +
    Fin.lastCases (motive := fun _ ↦ ℝ) 0
      (fun j ↦ if z.2 = y j then (1 - c j) * (n z.2 : ℝ) else 0) z.1
/-- Weighted log-likelihood on the split horizontal sum `splitChainHypergraph A`. -/
noncomputable def splitLogLikelihood {m : ℕ} (A : Fin (m + 1) → Set α) (y : Fin m → α)
    (n : α → ℕ) (c : Fin m → ℝ) (q : Fin (m + 1) × α → ℝ) : ℝ :=
  ∑ᶠ z ∈ {z ∈ V(splitChainHypergraph A) | q z ≠ 0}, splitWeight A y n c z * Real.log (q z)
/-- Probability map on `chainHypergraph A` induced by split parameters `c : Fin m → ℝ`. -/
noncomputable def chainProbOfSplit {m : ℕ} (A : Fin (m + 1) → Set α) (y : Fin m → α)
    (n : α → ℕ) (c : Fin m → ℝ) (x : α) : ℝ :=
  have := Classical.propDecidable
  let a : Fin (m + 1) → ℝ := fun i ↦ (subsetCount (chainInterior A i) n : ℝ)
  let b : Fin m → ℝ := fun j ↦ (n (y j) : ℝ)
  if hx : ∃ i : Fin (m + 1), x ∈ chainInterior A i then (n x : ℝ) / chainRatio a b c hx.choose
  else if hj : ∃ j : Fin m, x = y j then
    (1 - c hj.choose) * (n x : ℝ) / chainRatio a b c hj.choose.castSucc
  else 0
theorem splitWeight_of_mem_chainInterior {m : ℕ} {A : Fin (m + 1) → Set α} (y : Fin m → α)
    (n : α → ℕ) (c : Fin m → ℝ) {i : Fin (m + 1)} {x : α} (hx : x ∈ chainInterior A i) :
    splitWeight A y n c (i, x) = (n x : ℝ) := by
  classical
  dsimp only [splitWeight]; rw [ite_eq_left_iff.mpr fun hm ↦ (hm hx).elim]
private lemma splitWeight_y_aux {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) (n : α → ℕ) (c : Fin m → ℝ) (j : Fin m) :
    splitWeight A y n c (j.succ, y j) = c j * (n (y j) : ℝ) ∧
    splitWeight A y n c (j.castSucc, y j) = (1 - c j) * (n (y j) : ℝ) := by
  classical
  refine ⟨?_, ?_⟩ <;> dsimp only [splitWeight]
  · rw [ite_eq_right_iff.mpr fun hm ↦ (h.y_notMem_chainInterior j j.succ hm).elim, Fin.cases_succ,
      show Fin.lastCases (motive := fun _ ↦ ℝ) 0
          (fun k ↦ if y j = y k then (1 - c k) * (n (y j) : ℝ) else 0) j.succ = 0 by
        by_cases hjm : j.1 + 1 = m
        · rw [show j.succ = Fin.last m from Fin.ext hjm, Fin.lastCases_last]
        · let k : Fin m := ⟨j.1 + 1, by omega⟩
          rw [show j.succ = k.castSucc from Fin.ext rfl, Fin.lastCases_castSucc, ite_eq_right]
          exact fun heq ↦ h.y_injective.ne (fun e ↦ by
            have := congrArg Fin.val e; simp [k] at this) heq,
      add_zero, ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
  · rw [ite_eq_right_iff.mpr fun hm ↦ (h.y_notMem_chainInterior j j.castSucc hm).elim,
      Fin.lastCases_castSucc, show Fin.cases (motive := fun _ ↦ ℝ) 0
          (fun k ↦ if y j = y k then c k * (n (y j) : ℝ) else 0) j.castSucc = 0 by
        by_cases hj0 : j.1 = 0
        · rw [show j.castSucc = 0 from Fin.ext hj0, Fin.cases_zero]
        · let k : Fin m := ⟨j.1 - 1, by omega⟩
          rw [show j.castSucc = k.succ from Fin.ext (by simp [k]; omega), Fin.cases_succ,
            ite_eq_right]
          exact fun heq ↦ h.y_injective.ne (fun e ↦ by
            have := congrArg Fin.val e; simp [k] at this; omega) heq,
      zero_add, ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
theorem splitWeight_y_succ {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) (n : α → ℕ) (c : Fin m → ℝ) (j : Fin m) :
    splitWeight A y n c (j.succ, y j) = c j * (n (y j) : ℝ) := (splitWeight_y_aux h n c j).1
theorem splitWeight_y_castSucc {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) (n : α → ℕ) (c : Fin m → ℝ) (j : Fin m) :
    splitWeight A y n c (j.castSucc, y j) = (1 - c j) * (n (y j) : ℝ) :=
  (splitWeight_y_aux h n c j).2
theorem chainProbOfSplit_of_mem_chainInterior {m : ℕ} {A : Fin (m + 1) → Set α} (y : Fin m → α)
    (n : α → ℕ) (c : Fin m → ℝ) {i : Fin (m + 1)} {x : α} (hx : x ∈ chainInterior A i) :
    chainProbOfSplit A y n c x =
      (n x : ℝ) / chainRatio (fun k ↦ (subsetCount (chainInterior A k) n : ℝ))
        (fun j ↦ (n (y j) : ℝ)) c i := by
  classical
  dsimp only [chainProbOfSplit]; split_ifs with h1 _
  · rw [show h1.choose = i from by_contra fun hne ↦ Set.disjoint_left.mp
      (pairwiseDisjoint_chainInterior A (Set.mem_univ _) (Set.mem_univ _) hne) h1.choose_spec hx]
  all_goals exact (h1 ⟨i, hx⟩).elim
theorem chainProbOfSplit_y {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) (n : α → ℕ) (c : Fin m → ℝ) (j : Fin m) :
    chainProbOfSplit A y n c (y j) = (1 - c j) * (n (y j) : ℝ) /
      chainRatio (fun k ↦ (subsetCount (chainInterior A k) n : ℝ)) (fun l ↦ (n (y l) : ℝ))
        c j.castSucc := by
  classical
  dsimp only [chainProbOfSplit]; split_ifs with h1 h2
  · exact (h.y_notMem_chainInterior j h1.choose h1.choose_spec).elim
  · rw [(h.y_injective h2.choose_spec).symm]
  · exact (h2 ⟨j, rfl⟩).elim
private lemma chainInterior_count_pos {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) {n : α → ℕ} (hn : ∀ x ∈ V(chainHypergraph A), 0 < n x)
    (i : Fin (m + 1)) : (0 : ℝ) < (subsetCount (chainInterior A i) n : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := h.nonempty_chainInterior i
  exact Nat.cast_pos.mpr ((subsetCount_pos_iff (h.finite_chainInterior i)).mpr
    ⟨x₀, hx₀, hn x₀
      (chainHypergraph_vertexSet A ▸ Set.mem_iUnion.mpr ⟨i, chainInterior_subset A i hx₀⟩)⟩)
private lemma splitWeight_pos_of_mem {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) {n : α → ℕ} (hn : ∀ x ∈ V(chainHypergraph A), 0 < n x)
    {c : Fin m → ℝ} (hc : ∀ j : Fin m, c j ∈ Set.Ioo (0 : ℝ) 1)
    {i : Fin (m + 1)} {x : α} (hx : x ∈ A i) : 0 < splitWeight A y n c (i, x) := by
  have hnx : (0 : ℝ) < n x := by
    exact_mod_cast hn x (chainHypergraph_vertexSet A ▸ Set.mem_iUnion.mpr ⟨i, hx⟩)
  by_cases hy : ∃ j : Fin m, x = y j
  · obtain ⟨j, rfl⟩ := hy; rcases h.mem_of_y_mem hx with rfl | rfl
    exacts [splitWeight_y_castSucc h n c j ▸ mul_pos (sub_pos.mpr (hc j).2) hnx,
      splitWeight_y_succ h n c j ▸ mul_pos (hc j).1 hnx]
  · push Not at hy
    exact splitWeight_of_mem_chainInterior y n c (h.mem_chainInterior_iff_of_mem.mpr ⟨hx, hy⟩) ▸ hnx
private lemma sum_splitWeight_block_eq_chainRatio {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) (n : α → ℕ) (c : Fin m → ℝ) (i : Fin (m + 1)) :
    ∑ x ∈ (h.finite i).toFinset, splitWeight A y n c (i, x) =
      chainRatio (fun k ↦ (subsetCount (chainInterior A k) n : ℝ))
        (fun j ↦ (n (y j) : ℝ)) c i := by
  rw [h.sum_block_eq_chainInterior_add (fun x ↦ splitWeight A y n c (i, x)) i]
  dsimp [chainRatio, prevSplit, nextSplit]; congr 1
  · congr 1
    · rw [subsetCount_cast_eq_sum_toFinset (h.finite_chainInterior i)]
      exact Finset.sum_congr rfl fun x hx ↦
        splitWeight_of_mem_chainInterior y n c ((h.finite_chainInterior i).mem_toFinset.mp hx)
    · induction i using Fin.cases <;> simp [splitWeight_y_succ h]
  · induction i using Fin.lastCases <;> simp [splitWeight_y_castSucc h]
private lemma splitLogLikelihood_eq_sum_blocks {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) (n : α → ℕ) (c : Fin m → ℝ) {q : α → ℝ}
    (hq : ∀ x ∈ V(chainHypergraph A), 0 < q x) :
    splitLogLikelihood A y n c (fun z ↦ q z.2) =
      ∑ i : Fin (m + 1), ∑ x ∈ (h.finite i).toFinset,
        splitWeight A y n c (i, x) * Real.log (q x) := by
  classical
  have hSVfin : V(splitChainHypergraph A).Finite := by
    rw [splitChainHypergraph_vertexSet]; exact Set.finite_iUnion fun i ↦ (h.finite i).image _
  rw [splitLogLikelihood, finsum_mem_eq_finite_toFinset_sum _ (hSVfin.subset (Set.sep_subset _ _))]
  have hset :
      (hSVfin.subset (Set.sep_subset V(splitChainHypergraph A) (fun z ↦ q z.2 ≠ 0))).toFinset =
      Finset.univ.biUnion (fun i : Fin (m + 1) ↦ ((h.finite i).toFinset).image (Prod.mk i)) := by
    ext ⟨i, x⟩; simp only [Set.Finite.mem_toFinset, splitChainHypergraph_vertexSet, Set.mem_iUnion,
      Set.mem_image, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    exact ⟨by rintro ⟨⟨_, _, ha, hja⟩, _⟩; cases hja; exact ⟨_, _, ha, rfl⟩,
      by rintro ⟨_, _, ha, hja⟩; cases hja
         exact ⟨⟨_, _, ha, rfl⟩, (hq _
           (chainHypergraph_vertexSet A ▸ Set.mem_iUnion.mpr ⟨_, ha⟩)).ne'⟩⟩
  rw [hset, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image fun _ _ _ _ e ↦ congrArg Prod.snd e
  · exact fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ hki hkj ↦ by
      simp only [Finset.mem_image] at hki hkj; obtain ⟨_, _, hik⟩ := hki; obtain ⟨_, _, hjk⟩ := hkj
      exact hij ((congrArg Prod.fst hik).trans (congrArg Prod.fst hjk).symm)
theorem logLikelihood_chainHypergraph_eq_splitLogLikelihood {m : ℕ} {A : Fin (m + 1) → Set α}
    {y : Fin m → α} (h : IsChainBlocks A y) (n : α → ℕ) (c : Fin m → ℝ) {q : α → ℝ}
    (hq : ∀ x ∈ V(chainHypergraph A), 0 < q x) :
    logLikelihood (chainHypergraph A) n q = splitLogLikelihood A y n c (fun z ↦ q z.2) := by
  have hVfin := (isOutcomeHypergraph_chainHypergraph h).vertexSet_finite
  have hpt : ∀ i : Fin (m + 1),
      ∑ x ∈ (h.finite i).toFinset, splitWeight A y n c (i, x) * Real.log (q x) =
      (∑ x ∈ (h.finite_chainInterior i).toFinset, (n x : ℝ) * Real.log (q x)) +
      Fin.cases (0 : ℝ) (fun j ↦ c j * (n (y j) : ℝ) * Real.log (q (y j))) i +
      Fin.lastCases (0 : ℝ) (fun j ↦ (1 - c j) * (n (y j) : ℝ) * Real.log (q (y j))) i := fun i ↦ by
    rw [h.sum_block_eq_chainInterior_add (fun x ↦ splitWeight A y n c (i, x) * Real.log (q x)) i]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun x hx ↦ splitWeight_of_mem_chainInterior y n c
          ((h.finite_chainInterior i).mem_toFinset.mp hx) ▸ rfl
      · induction i using Fin.cases <;> simp [splitWeight_y_succ h]
    · induction i using Fin.lastCases <;> simp [splitWeight_y_castSucc h]
  rw [splitLogLikelihood_eq_sum_blocks h n c hq, logLikelihood_eq_sum_toFinset hVfin,
    h.sum_vertexSet_eq_sum_chainInterior_add_y hVfin (fun x ↦ (n x : ℝ) * Real.log (q x)),
    Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
  congr 1; rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]; simp only [Fin.cases_zero, Fin.cases_succ,
    Fin.lastCases_last, Fin.lastCases_castSucc, zero_add, add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Under `IsChainSplitSolution`, `chainProbOfSplit` equals `splitWeight (i, x) / K_i` on `A i`. -/
theorem chainProbOfSplit_eq_splitWeight_div {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) {n : α → ℕ} (hn : ∀ x ∈ V(chainHypergraph A), 0 < n x) {c : Fin m → ℝ}
    (hsol : IsChainSplitSolution (fun k ↦ (subsetCount (chainInterior A k) n : ℝ))
      (fun j ↦ (n (y j) : ℝ)) c) {i : Fin (m + 1)} {x : α} (hx : x ∈ A i) :
    chainProbOfSplit A y n c x = splitWeight A y n c (i, x) /
      chainRatio (fun k ↦ (subsetCount (chainInterior A k) n : ℝ)) (fun j ↦ (n (y j) : ℝ)) c i := by
  have hK := chainRatio_pos (b := fun j ↦ (n (y j) : ℝ)) (chainInterior_count_pos h hn)
    (fun _ ↦ Nat.cast_nonneg _) (fun j ↦ ⟨(hsol.1 j).1.le, (hsol.1 j).2.le⟩)
  by_cases hy : ∃ j : Fin m, x = y j
  · obtain ⟨j, rfl⟩ := hy; rcases h.mem_of_y_mem hx with rfl | rfl
    · rw [chainProbOfSplit_y h n c j, splitWeight_y_castSucc h n c j]
    · rw [chainProbOfSplit_y h n c j, splitWeight_y_succ h n c j,
        div_eq_div_iff (hK j.castSucc).ne' (hK j.succ).ne']
      linear_combination (n (y j) : ℝ) * hsol.2 j
  · push Not at hy; have hxi := h.mem_chainInterior_iff_of_mem.mpr ⟨hx, hy⟩
    rw [chainProbOfSplit_of_mem_chainInterior y n c hxi, splitWeight_of_mem_chainInterior y n c hxi]
/-- Under positive counts and `IsChainSplitSolution`, `chainProbOfSplit` is a strictly positive
probability assignment on `chainHypergraph A`. -/
theorem isProb_chainProbOfSplit {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) {n : α → ℕ} (hn : ∀ x ∈ V(chainHypergraph A), 0 < n x) {c : Fin m → ℝ}
    (hsol : IsChainSplitSolution (fun k ↦ (subsetCount (chainInterior A k) n : ℝ))
      (fun j ↦ (n (y j) : ℝ)) c) :
    IsProb (chainHypergraph A) (chainProbOfSplit A y n c) ∧
      ∀ x ∈ V(chainHypergraph A), 0 < chainProbOfSplit A y n c x := by
  have hK := chainRatio_pos (b := fun j ↦ (n (y j) : ℝ)) (chainInterior_count_pos h hn)
    (fun _ ↦ Nat.cast_nonneg _) (fun j ↦ ⟨(hsol.1 j).1.le, (hsol.1 j).2.le⟩)
  have hpos : ∀ x ∈ V(chainHypergraph A), 0 < chainProbOfSplit A y n c x := fun x hx ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (chainHypergraph_vertexSet A ▸ hx)
    rw [chainProbOfSplit_eq_splitWeight_div h hn hsol hxi]
    exact div_pos (splitWeight_pos_of_mem h hn hsol.1 hxi) (hK i)
  refine ⟨isProb_chainHypergraph_of_pos_sum h hpos fun i ↦ ?_, hpos⟩
  rw [Finset.sum_congr rfl fun x hx ↦
      chainProbOfSplit_eq_splitWeight_div h hn hsol ((h.finite i).mem_toFinset.mp hx),
    ← Finset.sum_div, sum_splitWeight_block_eq_chainRatio h n c i, div_self (hK i).ne']
/-- **Sufficiency via Lemma 1 on the split horizontal sum** (Section 10, lines 823–828). -/
theorem isMLE_chainProbOfSplit_of_isChainSplitSolution {m : ℕ} {A : Fin (m + 1) → Set α}
    {y : Fin m → α} (h : IsChainBlocks A y) {n : α → ℕ}
    (hn : ∀ x ∈ V(chainHypergraph A), 0 < n x) {c : Fin m → ℝ}
    (hsol : IsChainSplitSolution (fun k ↦ (subsetCount (chainInterior A k) n : ℝ))
      (fun j ↦ (n (y j) : ℝ)) c) :
    IsMLE (chainHypergraph A) n (chainProbOfSplit A y n c) := by
  have ⟨hp_prob, hp_pos⟩ := isProb_chainProbOfSplit h hn hsol
  have hVfin := (isOutcomeHypergraph_chainHypergraph h).vertexSet_finite
  rw [isMLE_iff_isMaxOn_logLikelihood hVfin
    ⟨chainProbOfSplit A y n c, hp_prob, fun x hx _ ↦ hp_pos x hx⟩ hp_prob]
  refine ⟨fun x hx _ ↦ hp_pos x hx, fun q hq_prob hq_pos' ↦ ?_⟩
  have hq_pos : ∀ x ∈ V(chainHypergraph A), 0 < q x := fun x hx ↦ hq_pos' x hx (hn x hx)
  rw [logLikelihood_chainHypergraph_eq_splitLogLikelihood h n c hq_pos,
    logLikelihood_chainHypergraph_eq_splitLogLikelihood h n c hp_pos,
    splitLogLikelihood_eq_sum_blocks h n c hq_pos, splitLogLikelihood_eq_sum_blocks h n c hp_pos]
  refine Finset.sum_le_sum fun i _ ↦ (sum_mul_log_le_empirical
    ((h.finite i).toFinset_nonempty.mpr (h.nonempty_block i))
    (fun x hx ↦ splitWeight_pos_of_mem h hn hsol.1 ((h.finite i).mem_toFinset.mp hx))
    (fun x hx ↦ hq_pos x
      (chainHypergraph_vertexSet A ▸ Set.mem_iUnion.mpr ⟨i, (h.finite i).mem_toFinset.mp hx⟩))
    (hq_prob.sum_toFinset_eq_one (chainHypergraph_edgeSet A ▸ Set.mem_range_self i)
      (h.finite i))).trans_eq
    (Finset.sum_congr rfl fun x hx ↦ by
      rw [sum_splitWeight_block_eq_chainRatio h n c i,
        ← chainProbOfSplit_eq_splitWeight_div h hn hsol ((h.finite i).mem_toFinset.mp hx)])
private lemma sum_eq_of_pert_pair {S : Finset α} {u v : α} (huv : u ≠ v) (hu : u ∈ S) (hv : v ∈ S)
    {f g : α → ℝ} (hrest : ∀ z ∈ S, z ≠ u → z ≠ v → f z = g z)
    (hsum : f u + f v = g u + g v) : ∑ z ∈ S, f z = ∑ z ∈ S, g z := by
  classical
  have hT : ({u, v} : Finset α) ⊆ S := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hu
    · exact Finset.mem_singleton.mp hz ▸ hv
  rw [← Finset.sum_sdiff hT, ← Finset.sum_sdiff hT, Finset.sum_pair huv, Finset.sum_pair huv, hsum]
  congr 1; exact Finset.sum_congr rfl fun z hz ↦ by
    obtain ⟨hS, hN⟩ := Finset.mem_sdiff.mp hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hN; exact hrest z hS hN.1 hN.2
private lemma isLocalMax_logLikelihood_pert {H : Hypergraph α} {n : α → ℕ} {p : α → ℝ}
    {qt : ℝ → α → ℝ} {T : Finset α} {δ : ℝ} (hVfin : V(H).Finite) (hT : T ⊆ hVfin.toFinset)
    (hδ : 0 < δ) (h0 : ∀ z ∈ T, qt 0 z = p z) (hrest : ∀ t z, z ∉ T → qt t z = p z)
    (hmax : ∀ t, |t| < δ → logLikelihood H n (qt t) ≤ logLikelihood H n p) :
    IsLocalMax (fun t ↦ ∑ z ∈ T, (n z : ℝ) * Real.log (qt t z)) 0 := by
  classical
  refine Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ,
    fun t ht ↦ ?_⟩
  have hle := hmax t (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht)
  rw [logLikelihood_eq_sum_toFinset hVfin, logLikelihood_eq_sum_toFinset hVfin,
    ← Finset.sum_sdiff hT, ← Finset.sum_sdiff hT] at hle
  rw [Finset.sum_congr rfl fun z hz ↦ by rw [hrest t z (Finset.mem_sdiff.mp hz).2]] at hle
  have hT0 : ∑ z ∈ T, (n z : ℝ) * Real.log (qt 0 z) = ∑ z ∈ T, (n z : ℝ) * Real.log (p z) :=
    Finset.sum_congr rfl fun z hz ↦ by rw [h0 z hz]
  dsimp only; linarith
private lemma log_pert_deriv {n₀ n₁ n₂ p₀ p₁ p₂ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hloc : IsLocalMax (fun t ↦ n₀ * Real.log (p₀ + t) + n₁ * Real.log (p₁ - t) +
      n₂ * Real.log (p₂ - t)) 0) : n₀ / p₀ = n₁ / p₁ + n₂ / p₂ := by
  have hz := hloc.hasDerivAt_eq_zero
    ((((((hasDerivAt_id (0 : ℝ)).const_add p₀).log (by simpa using hp₀.ne')).const_mul n₀).fun_add
      ((((hasDerivAt_id (0 : ℝ)).const_sub p₁).log (by simpa using hp₁.ne')).const_mul n₁)).fun_add
      ((((hasDerivAt_id (0 : ℝ)).const_sub p₂).log (by simpa using hp₂.ne')).const_mul n₂))
  simp only [id_eq, add_zero, sub_zero] at hz; ring_nf at hz ⊢; linarith
private lemma chain_pert_kkt {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) {n : α → ℕ} {p : α → ℝ} (hp_prob : IsProb (chainHypergraph A) p)
    (hp_pos : ∀ x ∈ V(chainHypergraph A), 0 < p x)
    (hmle_log : ∀ q, IsProb (chainHypergraph A) q →
      (∀ x ∈ V(chainHypergraph A), 0 < n x → 0 < q x) →
      logLikelihood (chainHypergraph A) n q ≤ logLikelihood (chainHypergraph A) n p)
    {u v w : α} (huv : u ≠ v) (huw : u ≠ w) (huV : u ∈ V(chainHypergraph A))
    (hvV : v ∈ V(chainHypergraph A)) (hwV : w ∈ V(chainHypergraph A))
    (hblk : ∀ k : Fin (m + 1), let S := (h.finite k).toFinset
      (u ∈ S ∧ v ∈ S ∧ (v = w ∨ w ∉ S)) ∨ (v ≠ w ∧ u ∈ S ∧ w ∈ S ∧ v ∉ S) ∨
      (u ∉ S ∧ v ∉ S ∧ w ∉ S)) :
    (v = w → (n u : ℝ) / p u = (n v : ℝ) / p v) ∧
    (v ≠ w → (n u : ℝ) / p u = (n v : ℝ) / p v + (n w : ℝ) / p w) := by
  classical
  have hVfin := (isOutcomeHypergraph_chainHypergraph h).vertexSet_finite
  let qt : ℝ → α → ℝ := fun t z ↦
    if z = u then p u + t else if z = v then p v - t else if z = w then p w - t else p z
  have hqt_pos : ∀ {t : ℝ}, |t| < min (p u) (min (p v) (p w)) / 2 →
      ∀ z ∈ V(chainHypergraph A), 0 < qt t z := fun ht z hz ↦ by
    have hab := abs_lt.mp ht; have hm1 := min_le_left (p u) (min (p v) (p w))
    have hm2 := min_le_right (p u) (min (p v) (p w)); dsimp only [qt]; split_ifs
    · linarith [hp_pos _ huV]
    · linarith [min_le_left (p v) (p w), hp_pos _ hvV]
    · linarith [min_le_right (p v) (p w), hp_pos _ hwV]
    · exact hp_pos z hz
  have hqt_sum : ∀ (t : ℝ) (k : Fin (m + 1)), ∑ z ∈ (h.finite k).toFinset, qt t z = 1 :=
    fun t k ↦ by
      rw [← hp_prob.sum_toFinset_eq_one (chainHypergraph_edgeSet A ▸ Set.mem_range_self k)
        (h.finite k)]
      rcases hblk k with ⟨huS, hvS, hwS⟩ | ⟨hvw, huS, hwS, hvS⟩ | ⟨huS, hvS, hwS⟩
      · exact sum_eq_of_pert_pair huv huS hvS (fun z hz h1 h2 ↦ by
          simp [qt, h1, h2, show z ≠ w from hwS.elim (· ▸ h2) fun hnS e ↦ hnS (e ▸ hz)])
          (by simp [qt, huv.symm])
      · exact sum_eq_of_pert_pair huw huS hwS
          (fun z hz h1 h2 ↦ by simp [qt, h1, h2, show z ≠ v from fun e ↦ hvS (e ▸ hz)])
          (by simp [qt, huw.symm, hvw.symm])
      · exact Finset.sum_congr rfl fun z hz ↦ by
          simp [qt, show z ≠ u from fun e ↦ huS (e ▸ hz), show z ≠ v from fun e ↦ hvS (e ▸ hz),
            show z ≠ w from fun e ↦ hwS (e ▸ hz)]
  have hloc_of : ∀ {T : Finset α}, (∀ z ∈ T, z ∈ V(chainHypergraph A)) →
      u ∈ T → v ∈ T → w ∈ T → IsLocalMax (fun t ↦ ∑ z ∈ T, (n z : ℝ) * Real.log (qt t z)) 0 :=
    fun hT huT hvT hwT ↦ isLocalMax_logLikelihood_pert hVfin
      (fun z hz ↦ hVfin.mem_toFinset.mpr (hT z hz))
      (half_pos (lt_min (hp_pos _ huV) (lt_min (hp_pos _ hvV) (hp_pos _ hwV))))
      (fun z _ ↦ by dsimp [qt]; split_ifs <;> simp [*])
      (fun t z hz ↦ by simp [qt, show z ≠ u from fun e ↦ hz (e ▸ huT),
        show z ≠ v from fun e ↦ hz (e ▸ hvT), show z ≠ w from fun e ↦ hz (e ▸ hwT)])
      (fun t ht ↦ hmle_log (qt t) (isProb_chainHypergraph_of_pos_sum h (hqt_pos ht) (hqt_sum t))
        fun z hz _ ↦ hqt_pos ht z hz)
  refine ⟨fun hvw ↦ ?_, fun hvw ↦ ?_⟩
  · subst hvw
    have hloc := hloc_of (T := {u, v}) (fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      exacts [huV, Finset.mem_singleton.mp hz ▸ hvV]) (by simp) (by simp) (by simp)
    simpa using log_pert_deriv (hp_pos _ huV) (hp_pos _ hvV) one_pos
      (show IsLocalMax (fun t ↦ (n u : ℝ) * Real.log (p u + t) + (n v : ℝ) * Real.log (p v - t) +
          (0 : ℝ) * Real.log (1 - t)) 0 by
        convert hloc using 1; ext t; rw [Finset.sum_pair huv]; simp [qt, huv.symm])
  · have hloc := hloc_of (T := {u, v, w}) (fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz; · exact huV
      rcases Finset.mem_insert.mp hz with rfl | hz
      exacts [hvV, Finset.mem_singleton.mp hz ▸ hwV]) (by simp) (by simp) (by simp)
    exact log_pert_deriv (hp_pos _ huV) (hp_pos _ hvV) (hp_pos _ hwV)
      (show IsLocalMax (fun t ↦ (n u : ℝ) * Real.log (p u + t) + (n v : ℝ) * Real.log (p v - t) +
          (n w : ℝ) * Real.log (p w - t)) 0 by
        convert hloc using 1; ext t
        rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw]
        simp [qt, huv.symm, huw.symm, Ne.symm hvw, add_assoc])
/-- **1D perturbation KKT necessity & split characterization** (Sec. 10, lines 823–836). -/
theorem isChainSplitSolution_of_isMLE {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) {n : α → ℕ} (hn : ∀ x ∈ V(chainHypergraph A), 0 < n x)
    {p : α → ℝ} (hmle : IsMLE (chainHypergraph A) n p) :
    (∀ x ∈ V(chainHypergraph A), 0 < p x) ∧
      ∃ c : Fin m → ℝ,
        IsChainSplitSolution (fun k ↦ (subsetCount (chainInterior A k) n : ℝ))
          (fun j ↦ (n (y j) : ℝ)) c ∧
        Set.EqOn p (chainProbOfSplit A y n c) V(chainHypergraph A) := by
  classical
  have hVfin := (isOutcomeHypergraph_chainHypergraph h).vertexSet_finite
  obtain ⟨p₀, hp₀, hp₀_pos⟩ := exists_pos_isProb_chainHypergraph h
  have hex : ∃ q₀ : α → ℝ, IsProb (chainHypergraph A) q₀ ∧
      ∀ x ∈ V(chainHypergraph A), 0 < n x → 0 < q₀ x := ⟨p₀, hp₀, fun x hx _ ↦ hp₀_pos x hx⟩
  have hp_pos : ∀ x ∈ V(chainHypergraph A), 0 < p x :=
    fun x hx ↦ hmle.pos_of_exists_pos hVfin hex x hx (hn x hx)
  have hmle_log := ((isMLE_iff_isMaxOn_logLikelihood hVfin hex hmle.isProb).mp hmle).2
  let P_int : Fin (m + 1) → ℝ := fun i ↦ ∑ x ∈ (h.finite_chainInterior i).toFinset, p x
  have hP_int_pos : ∀ i, 0 < P_int i := fun i ↦
    let ⟨x₀, hx₀⟩ := h.nonempty_chainInterior i
    Finset.sum_pos (fun x hx ↦ hp_pos x (chainHypergraph_vertexSet A ▸ Set.mem_iUnion.mpr
      ⟨i, chainInterior_subset A i ((h.finite_chainInterior i).mem_toFinset.mp hx)⟩))
      ⟨x₀, (h.finite_chainInterior i).mem_toFinset.mpr hx₀⟩
  let a : Fin (m + 1) → ℝ := fun i ↦ (subsetCount (chainInterior A i) n : ℝ)
  let b : Fin m → ℝ := fun j ↦ (n (y j) : ℝ)
  have ha_pos := chainInterior_count_pos h hn
  let R : Fin (m + 1) → ℝ := fun i ↦ a i / P_int i
  have hR_pos : ∀ i, 0 < R i := fun i ↦ div_pos (ha_pos i) (hP_int_pos i)
  have hnm : ∀ {l k : Fin (m + 1)} {z : α}, z ∈ chainInterior A l → k ≠ l →
      z ∉ (h.finite k).toFinset := fun hz hkl hm ↦
    (mem_chainInterior_iff.mp hz).2 _ hkl ((h.finite _).mem_toFinset.mp hm)
  have hmemS : ∀ {i : Fin (m + 1)} {x : α}, x ∈ chainInterior A i → x ∈ (h.finite i).toFinset :=
    fun hx ↦ (h.finite _).mem_toFinset.mpr (chainInterior_subset A _ hx)
  have hmemV : ∀ {i : Fin (m + 1)} {x : α}, x ∈ chainInterior A i → x ∈ V(chainHypergraph A) :=
    fun hx ↦ chainHypergraph_vertexSet A ▸ Set.mem_iUnion.mpr ⟨_, chainInterior_subset A _ hx⟩
  have hnp : ∀ {x : α}, x ∈ V(chainHypergraph A) → (n x : ℝ) ≠ 0 :=
    fun hx ↦ by exact_mod_cast (hn _ hx).ne'
  have hp_int_ratio : ∀ (i : Fin (m + 1)) {x₁ x₂ : α},
      x₁ ∈ chainInterior A i → x₂ ∈ chainInterior A i → (n x₁ : ℝ) / p x₁ = (n x₂ : ℝ) / p x₂ := by
    intro i x₁ x₂ hx₁ hx₂; by_cases h12 : x₁ = x₂; · rw [h12]
    exact (chain_pert_kkt h hmle.isProb hp_pos hmle_log h12 h12 (hmemV hx₁) (hmemV hx₂)
      (hmemV hx₂) fun k ↦ by
        by_cases hki : k = i; · subst hki; exact Or.inl ⟨hmemS hx₁, hmemS hx₂, Or.inl rfl⟩
        exact Or.inr (Or.inr ⟨hnm hx₁ hki, hnm hx₂ hki, hnm hx₂ hki⟩)).1 rfl
  have hp_int_eq : ∀ (i : Fin (m + 1)) {x : α}, x ∈ chainInterior A i →
      p x = (n x : ℝ) / R i := fun i x hx ↦ by
    have hsum : a i = ((n x : ℝ) / p x) * P_int i := by
      dsimp only [a, P_int]; rw [subsetCount_cast_eq_sum_toFinset (h.finite_chainInterior i),
        Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzi := (h.finite_chainInterior i).mem_toFinset.mp hz
      rw [hp_int_ratio i hx hzi, div_mul_cancel₀ _ (hp_pos z (hmemV hzi)).ne']
    have hreq : R i = (n x : ℝ) / p x := by
      dsimp [R]; rw [hsum, mul_div_cancel_right₀ _ (hP_int_pos i).ne']
    rw [hreq, div_div_eq_mul_div, mul_div_cancel_left₀ _ (hnp (hmemV hx))]
  have hkkt : ∀ j : Fin m, b j / p (y j) = R j.castSucc + R j.succ := fun j ↦ by
    obtain ⟨x₀, hx₀⟩ := h.nonempty_chainInterior j.castSucc
    obtain ⟨x₁, hx₁⟩ := h.nonempty_chainInterior j.succ
    have hne : x₀ ≠ x₁ := fun e ↦ Set.disjoint_left.mp (pairwiseDisjoint_chainInterior A
      (Set.mem_univ _) (Set.mem_univ _) (by simp [Fin.ext_iff])) hx₀ (e ▸ hx₁)
    have hz := (chain_pert_kkt h hmle.isProb hp_pos hmle_log
      (fun e : y j = x₀ ↦ h.y_notMem_chainInterior j j.castSucc (e.symm ▸ hx₀))
      (fun e : y j = x₁ ↦ h.y_notMem_chainInterior j j.succ (e.symm ▸ hx₁))
      (chainHypergraph_vertexSet A ▸ Set.mem_iUnion.mpr ⟨_, h.y_mem_castSucc j⟩)
      (hmemV hx₀) (hmemV hx₁) fun k ↦ by
        by_cases hkc : k = j.castSucc
        · subst hkc; exact Or.inl ⟨(h.finite _).mem_toFinset.mpr (h.y_mem_castSucc j),
            hmemS hx₀, Or.inr (hnm hx₁ (by simp [Fin.ext_iff]))⟩
        by_cases hks : k = j.succ
        · subst hks; exact Or.inr (Or.inl ⟨hne, (h.finite _).mem_toFinset.mpr (h.y_mem_succ j),
            hmemS hx₁, hnm hx₀ (by simp [Fin.ext_iff])⟩)
        exact Or.inr (Or.inr ⟨fun hm ↦ (h.mem_of_y_mem ((h.finite k).mem_toFinset.mp hm)).elim
          hkc hks, hnm hx₀ hkc, hnm hx₁ hks⟩)).2 hne
    rw [show b j / p (y j) = (n (y j) : ℝ) / p (y j) from rfl, hz, hp_int_eq _ hx₀,
      hp_int_eq _ hx₁, div_div_eq_mul_div, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ (hnp (hmemV hx₀)), mul_div_cancel_left₀ _ (hnp (hmemV hx₁))]
  let c : Fin m → ℝ := fun j ↦ R j.succ / (R j.castSucc + R j.succ)
  have hRs : ∀ j : Fin m, 0 < R j.castSucc + R j.succ := fun j ↦ add_pos (hR_pos _) (hR_pos _)
  have h1mc : ∀ j : Fin m, 1 - c j = R j.castSucc / (R j.castSucc + R j.succ) := fun j ↦ by
    dsimp [c]; field_simp [(hRs j).ne']; ring
  have hpy_eq : ∀ j : Fin m, p (y j) = b j / (R j.castSucc + R j.succ) := fun j ↦ by
    rw [(div_eq_iff (hp_pos _ (chainHypergraph_vertexSet A ▸
        Set.mem_iUnion.mpr ⟨_, h.y_mem_castSucc j⟩)).ne').mp (hkkt j),
      mul_comm, mul_div_cancel_right₀ _ (hRs j).ne']
  have hR_eq_K : ∀ i : Fin (m + 1), R i = chainRatio a b c i := fun i ↦ by
    have hp1 := hmle.isProb.sum_toFinset_eq_one
      (chainHypergraph_edgeSet A ▸ Set.mem_range_self i) (h.finite i)
    rw [h.sum_block_eq_chainInterior_add p i] at hp1
    have hL : Fin.cases (motive := fun _ ↦ ℝ) 0 (fun j ↦ p (y j)) i = prevSplit c b i / R i := by
      dsimp [prevSplit]; induction i using Fin.cases with
      | zero => simp
      | succ j => rw [Fin.cases_succ, Fin.cases_succ, hpy_eq j]; dsimp [c]
                  field_simp [(hRs j).ne', (hR_pos j.succ).ne']
    have hRt : Fin.lastCases (motive := fun _ ↦ ℝ) 0 (fun j ↦ p (y j)) i =
        nextSplit c b i / R i := by
      dsimp [nextSplit]; induction i using Fin.lastCases with
      | last => simp
      | cast j => rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, hpy_eq j, h1mc j]
                  field_simp [(hRs j).ne', (hR_pos j.castSucc).ne']
    change P_int i + _ + _ = 1 at hp1
    rw [show P_int i = a i / R i by dsimp [R]; rw [div_div_cancel₀ (ha_pos i).ne'],
      hL, hRt, ← add_div, ← add_div, div_eq_one_iff_eq (hR_pos i).ne'] at hp1
    exact hp1.symm
  refine ⟨hp_pos, c, ⟨fun j ↦ ⟨div_pos (hR_pos _) (hRs j), (div_lt_one (hRs j)).mpr
    (by linarith [hR_pos j.castSucc])⟩, fun j ↦ by
      rw [← hR_eq_K j.succ, ← hR_eq_K j.castSucc, h1mc j]; dsimp [c]; field_simp [(hRs j).ne']⟩,
    fun x hx ↦ ?_⟩
  rcases h.mem_vertexSet_cases hx with ⟨i, hxi⟩ | ⟨j, rfl⟩
  · rw [hp_int_eq i hxi, hR_eq_K i, chainProbOfSplit_of_mem_chainInterior y n c hxi]
  · rw [hpy_eq j, chainProbOfSplit_y h n c j, ← hR_eq_K j.castSucc, h1mc j]; dsimp [b]
    field_simp [(hRs j).ne', (hR_pos j.castSucc).ne']
/-- **Boundary non-optimality in `[0, 1]^m`** (Sec. 10, line 835): any balance solution
`c ∈ [0, 1]^m` lies strictly in `(0, 1)^m`. -/
theorem isChainSplitSolution_of_mem_Icc {m : ℕ} {a : Fin (m + 1) → ℝ} {b c : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 ≤ b j) (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hbal : ∀ j : Fin m, (1 - c j) * chainRatio a b c j.succ =
      c j * chainRatio a b c j.castSucc) : IsChainSplitSolution a b c := by
  refine ⟨fun j ↦ ⟨?_, ?_⟩, hbal⟩
  · by_contra hle; have hc0 : c j = 0 := le_antisymm (not_lt.mp hle) (hc j).1
    have hKs := chainRatio_pos ha hb hc j.succ; have hb_j := hbal j; rw [hc0] at hb_j; linarith
  · by_contra hge; have hc1 : c j = 1 := le_antisymm (hc j).2 (not_lt.mp hge)
    have hKj := chainRatio_pos ha hb hc j.castSucc; have hb_j := hbal j; rw [hc1] at hb_j; linarith
/-- **Existence & uniqueness of splitting parameters in `[0, 1]^m`** (Sec. 10, lines 833–835). -/
theorem existsUnique_chainSplitSolution {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) {n : α → ℕ} (hn : ∀ x ∈ V(chainHypergraph A), 0 < n x) :
    ∃! c : Fin m → ℝ, (∀ j : Fin m, c j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ j : Fin m,
      (1 - c j) * chainRatio (fun k ↦ (subsetCount (chainInterior A k) n : ℝ))
        (fun l ↦ (n (y l) : ℝ)) c j.succ =
      c j * chainRatio (fun k ↦ (subsetCount (chainInterior A k) n : ℝ))
        (fun l ↦ (n (y l) : ℝ)) c j.castSucc := by
  let b : Fin m → ℝ := fun l ↦ (n (y l) : ℝ)
  have hb_nn : ∀ l : Fin m, 0 ≤ b l := fun _ ↦ Nat.cast_nonneg _
  have ha_pos := chainInterior_count_pos h hn
  obtain ⟨s, hs, _⟩ := existsUnique_probState_isMLE_chainHypergraph h hn
  rw [ProbState.isMLE_def] at hs
  obtain ⟨_, c₀, hc₀_sol, _⟩ := isChainSplitSolution_of_isMLE h hn hs
  refine ⟨c₀, ⟨fun j ↦ ⟨(hc₀_sol.1 j).1.le, (hc₀_sol.1 j).2.le⟩, hc₀_sol.2⟩,
    fun c₁ ⟨hc₁_Icc, hc₁_bal⟩ ↦ ?_⟩
  have hc₁_sol := isChainSplitSolution_of_mem_Icc ha_pos hb_nn hc₁_Icc hc₁_bal
  obtain ⟨p₀, hp₀, hp₀_pos⟩ := exists_pos_isProb_chainHypergraph h
  have heq := eqOn_of_isMLE (isOutcomeHypergraph_chainHypergraph h).vertexSet_finite
    ⟨p₀, hp₀, fun x hx _ ↦ hp₀_pos x hx⟩
    (isMLE_chainProbOfSplit_of_isChainSplitSolution h hn hc₁_sol)
    (isMLE_chainProbOfSplit_of_isChainSplitSolution h hn hc₀_sol)
  ext j; obtain ⟨x₀, hx₀⟩ := h.nonempty_chainInterior j.castSucc
  have hx₀V : x₀ ∈ V(chainHypergraph A) :=
    chainHypergraph_vertexSet A ▸ Set.mem_iUnion.mpr ⟨_, chainInterior_subset A _ hx₀⟩
  have hx₀_eq := heq ⟨hx₀V, hn x₀ hx₀V⟩
  rw [chainProbOfSplit_of_mem_chainInterior y n c₁ hx₀,
    chainProbOfSplit_of_mem_chainInterior y n c₀ hx₀] at hx₀_eq
  have hK₁_ne := (chainRatio_pos ha_pos hb_nn hc₁_Icc j.castSucc).ne'
  have hK₀_ne := (chainRatio_pos ha_pos hb_nn
    (fun l ↦ ⟨(hc₀_sol.1 l).1.le, (hc₀_sol.1 l).2.le⟩) j.castSucc).ne'
  have hK_eq := mul_left_cancel₀ (by exact_mod_cast (hn x₀ hx₀V).ne' : (n x₀ : ℝ) ≠ 0)
    ((div_eq_div_iff hK₁_ne hK₀_ne).mp hx₀_eq).symm
  have hy_V : y j ∈ V(chainHypergraph A) :=
    chainHypergraph_vertexSet A ▸ Set.mem_iUnion.mpr ⟨j.castSucc, h.y_mem_castSucc j⟩
  have hy_eq := heq ⟨hy_V, hn (y j) hy_V⟩
  rw [chainProbOfSplit_y h n c₁ j, chainProbOfSplit_y h n c₀ j, hK_eq,
    div_eq_div_iff hK₀_ne hK₀_ne, mul_left_inj' hK₀_ne] at hy_eq
  linarith [mul_right_cancel₀ (by exact_mod_cast (hn (y j) hy_V).ne' : (n (y j) : ℝ) ≠ 0) hy_eq]
end ChainSplittingAndKKT

end Papers.arxiv_2401_11253
