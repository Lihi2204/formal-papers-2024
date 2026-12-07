module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Khisti, M. Reza Ebrahimi, Hassan
   Dbouk, Arash Behboodi, Roland Memisevic, Christos Louizos, "Multi-Draft Speculative Sampling:
   Canonical Decomposition and Theoretical Limits", arXiv:2410.18234 (v2),
   https://arxiv.org/abs/2410.18234. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2410_18234.CanonicalDecomposition
public import Papers.arxiv_2410_18234.PairwiseElimination

import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symmetric Two-Draft Linear Program and Truncated LP Approximation (`arXiv:2410.18234v2`)

This module formalizes the symmetric `K = 2` linear-programming formulation, Algorithm 2's
truncated linear program, prefix-objective reduction, greedy sorting optimality, and Appendix F's
acceptance-probability suboptimality guarantee from `arXiv:2410.18234v2`:

1. **Symmetric `K = 2` LP**: `IsSymmPairWeightMatrix`, `symmPairWeightsKernel`,
   `symmPairWeightsMarginal`, marginal equivalence with two-draft importance-weighted kernels,
   compact attainment `exists_isMaxOn_symmPairWeightsLP`, and optimal-value identity
   `symmPairWeightsLP_sSup_eq_optimalSelectionAcceptProb`.
2. **Truncated LP and suboptimality bound**: `truncatedLp_penalty_sandwich`, `truncatedLpWeights`,
   `truncatedLpMarginal`, `truncatedLpWeights_valid`, `symmPairWeightsMarginal_truncatedLpWeights`,
   `truncatedLpObjective_split`, `isMaxOn_truncatedLpObjective_iff`,
   `truncatedLp_suboptimality_bound`, `truncatedLp_algorithm_acceptProb_ge`,
   `truncatedLp_sorted_penalty_le`, `truncatedLp_sortDesc_penalty_le`, and
   `truncatedLp_nontrivial_witness`.

## Source correspondence

* `iclr2025.tex` (`\eqref{eq:w-def}`--`\eqref{eq:p_acc_bnd}`,
  lines 347--390): symmetric `K = 2` LP, heuristic weight truncation, and acceptance lower bound.
* `appendix/complexity.tex` (`\label{alg:lp}`, lines 1--25):
  Truncated LP algorithm (decreasing `q_i - p_i^2` sort, `s`-token prefix LP, pair selection).
* `appendix/truncLP.tex` (`\label{sec:truncLP-proof}`,
  `\eqref{eq:q-def}`--`\eqref{eq:LP-Trunc-Step}`, lines 1--36): truncated LP suboptimality proof.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2410_18234

open ProbabilityTheory

/-! ### Symmetric `K = 2` LP formulation (`iclr2025.tex` `\eqref{eq:w-def}`--`\eqref{eq:p_Ieq0}`) -/

section SymmetricTwoDraftLP

/-- A pairwise weight matrix `w : Ω → Ω → ℝ` satisfies the symmetric two-draft linear-program
constraints when `0 ≤ w i j` and `w i j + w j i = 1` hold for all distinct `i ≠ j`. -/
def IsSymmPairWeightMatrix {Ω : Type*} (w : Ω → Ω → ℝ) : Prop :=
  (∀ i j : Ω, i ≠ j → 0 ≤ w i j) ∧ (∀ i j : Ω, i ≠ j → w i j + w j i = 1)

lemma isSymmPairWeightMatrix_def {Ω : Type*} (w : Ω → Ω → ℝ) :
    IsSymmPairWeightMatrix w =
      ((∀ i j : Ω, i ≠ j → 0 ≤ w i j) ∧ (∀ i j : Ω, i ≠ j → w i j + w j i = 1)) := rfl

@[simp, grind =]
lemma isSymmPairWeightMatrix_iff {Ω : Type*} (w : Ω → Ω → ℝ) :
    IsSymmPairWeightMatrix w ↔
      (∀ i j : Ω, i ≠ j → 0 ≤ w i j) ∧ (∀ i j : Ω, i ≠ j → w i j + w j i = 1) := Iff.rfl

/-- Every off-diagonal entry of a symmetric pairwise weight matrix is bounded above by `1`. -/
lemma IsSymmPairWeightMatrix.le_one {Ω : Type*} {w : Ω → Ω → ℝ}
    (hw : IsSymmPairWeightMatrix w) {i j : Ω} (hij : i ≠ j) : w i j ≤ 1 := by
  linarith [hw.1 j i hij.symm, hw.2 i j hij]

/-- Two-draft support-restricted selection kernel induced by pairwise weights `w : Ω → Ω → ℝ`,
selecting `x 0` deterministically when `x 0 = x 1` and selecting `x 0` with probability
`w (x 0) (x 1)` and `x 1` with probability `w (x 1) (x 0)` when `x 0 ≠ x 1`. -/
def symmPairWeightsKernel {Ω : Type*} [DecidableEq Ω]
    (w : Ω → Ω → ℝ) (x : Fin 2 → Ω) (y : Ω) : ℝ :=
  if x 0 = x 1 then (if y = x 0 then 1 else 0)
  else if y = x 0 then w (x 0) (x 1)
  else if y = x 1 then w (x 1) (x 0)
  else 0

lemma symmPairWeightsKernel_def {Ω : Type*} [DecidableEq Ω] (w : Ω → Ω → ℝ) :
    symmPairWeightsKernel w = fun x y ↦
      if x 0 = x 1 then (if y = x 0 then 1 else 0)
      else if y = x 0 then w (x 0) (x 1)
      else if y = x 1 then w (x 1) (x 0)
      else 0 := rfl

@[simp, grind =]
lemma symmPairWeightsKernel_apply {Ω : Type*} [DecidableEq Ω]
    (w : Ω → Ω → ℝ) (x : Fin 2 → Ω) (y : Ω) :
    symmPairWeightsKernel w x y =
      if x 0 = x 1 then (if y = x 0 then 1 else 0)
      else if y = x 0 then w (x 0) (x 1)
      else if y = x 1 then w (x 1) (x 0)
      else 0 := rfl

/-- On any linearly ordered alphabet `Ω`, whenever `w` satisfies `IsSymmPairWeightMatrix w`,
`symmPairWeightsKernel w` coincides with unordered-pair sampling that orders `{x 0, x 1}` as
`i = min (x 0) (x 1) < j = max (x 0) (x 1)` and selects `i` with probability `w i j` and `j` with
probability `1 - w i j`. -/
theorem symmPairWeightsKernel_eq_min_max_split {Ω : Type*} [LinearOrder Ω]
    {w : Ω → Ω → ℝ} (hw : IsSymmPairWeightMatrix w) (x : Fin 2 → Ω) (y : Ω) :
    symmPairWeightsKernel w x y =
      if x 0 = x 1 then (if y = x 0 then 1 else 0)
      else if y = min (x 0) (x 1) then w (min (x 0) (x 1)) (max (x 0) (x 1))
      else if y = max (x 0) (x 1) then 1 - w (min (x 0) (x 1)) (max (x 0) (x 1))
      else 0 := by
  rw [symmPairWeightsKernel_apply]
  rcases lt_trichotomy (x 0) (x 1) with hlt | heq | hgt
  · rw [ite_eq_right hlt.ne, ite_eq_right hlt.ne, min_eq_left hlt.le, max_eq_right hlt.le]
    have hw1 : 1 - w (x 0) (x 1) = w (x 1) (x 0) := by linarith [hw.2 (x 0) (x 1) hlt.ne]
    rw [hw1]
  · rw [ite_eq_left heq, ite_eq_left heq]
  · rw [ite_eq_right hgt.ne', ite_eq_right hgt.ne', min_eq_right hgt.le, max_eq_left hgt.le]
    have hw1 : 1 - w (x 1) (x 0) = w (x 0) (x 1) := by linarith [hw.2 (x 1) (x 0) hgt.ne]
    rw [hw1]
    by_cases hy0 : y = x 0
    · rw [ite_eq_left hy0, ite_eq_right (hy0 ▸ hgt.ne'), ite_eq_left hy0]
    · rw [ite_eq_right hy0]
      by_cases hy1 : y = x 1
      · rw [ite_eq_left hy1, ite_eq_left hy1]
      · rw [ite_eq_right hy1, ite_eq_right hy1, ite_eq_right hy0]

private lemma exists_isMaxOn_of_diag_invariant {Ω : Type*} [DecidableEq Ω]
    {f : (Ω → Ω → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_diag : ∀ w : Ω → Ω → ℝ, f (fun i j ↦ if i = j then 0 else w i j) = f w) :
    ∃ wStar : Ω → Ω → ℝ,
      IsSymmPairWeightMatrix wStar ∧ IsMaxOn f {w | IsSymmPairWeightMatrix w} wStar := by
  let S₀ : Set (Ω → Ω → ℝ) := {w | IsSymmPairWeightMatrix w ∧ ∀ i : Ω, w i i = 0}
  let u : Ω → Ω → ℝ := fun i j ↦ if i = j then 0 else 1 / 2
  have hS₀_ne : S₀.Nonempty := ⟨u,
    ⟨⟨fun i j hij ↦ by dsimp [u]; rw [ite_eq_right hij]; norm_num,
      fun i j hij ↦ by dsimp [u]; rw [ite_eq_right hij, ite_eq_right hij.symm]; norm_num⟩,
     fun i ↦ by dsimp [u]; exact ite_eq_left rfl⟩⟩
  let box : Set (Ω → Ω → ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : S₀ ⊆ box := fun w hw i _ j _ ↦ by
    by_cases hij : i = j
    · subst hij; rw [hw.2 i]; exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨hw.1.1 i j hij, hw.1.le_one hij⟩
  have heval (a b : Ω) : Continuous (fun w : Ω → Ω → ℝ ↦ w a b) :=
    (continuous_apply b).comp (continuous_apply a)
  have hclosed : IsClosed S₀ := by
    have heq : S₀ =
        (⋂ (i : Ω) (j : {j : Ω // i ≠ j}), {w : Ω → Ω → ℝ | 0 ≤ w i j.1}) ∩
        ((⋂ (i : Ω) (j : {j : Ω // i ≠ j}), {w : Ω → Ω → ℝ | w i j.1 + w j.1 i = 1}) ∩
          ⋂ i : Ω, {w : Ω → Ω → ℝ | w i i = 0}) := by
      ext w
      simp only [S₀, Set.mem_ofPred_eq, isSymmPairWeightMatrix_iff, Set.mem_inter_iff,
        Set.mem_iInter, Subtype.forall, and_assoc]
    rw [heq]
    exact IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le continuous_const (heval i j.1))
      (IsClosed.inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq ((heval i j.1).add (heval j.1 i)) continuous_const)
        (isClosed_iInter fun i ↦ isClosed_eq (heval i i) continuous_const))
  obtain ⟨wStar, hwStar_mem, hwStar_max⟩ :=
    (hbox.of_isClosed_subset hclosed hsub).exists_isMaxOn hS₀_ne hf_cont.continuousOn
  refine ⟨wStar, hwStar_mem.1, fun w hw ↦ ?_⟩
  change f w ≤ f wStar
  let w₀ : Ω → Ω → ℝ := fun i j ↦ if i = j then 0 else w i j
  have hw₀ : IsSymmPairWeightMatrix w₀ :=
    ⟨fun i j hij ↦ by dsimp [w₀]; rw [ite_eq_right hij]; exact hw.1 i j hij,
     fun i j hij ↦ by
       dsimp [w₀]; rw [ite_eq_right hij, ite_eq_right hij.symm]; exact hw.2 i j hij⟩
  exact (hf_diag w).symm.trans_le (hwStar_max ⟨hw₀, fun i ↦ ite_eq_left rfl⟩)

section FiniteAlphabet

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Intermediate token distribution `p_I(k) = p(k)^2 + ∑_{i ≠ k} 2 p(i) p(k) w(k, i)` induced on `Ω`
by two i.i.d. drafts from `p` under symmetric pairwise weights `w`. -/
def symmPairWeightsMarginal (p : Ω → ℝ) (w : Ω → Ω → ℝ) (k : Ω) : ℝ :=
  p k ^ 2 + ∑ i ∈ Finset.univ.erase k, 2 * p i * p k * w k i

lemma symmPairWeightsMarginal_def (p : Ω → ℝ) (w : Ω → Ω → ℝ) :
    symmPairWeightsMarginal p w = fun k ↦
      p k ^ 2 + ∑ i ∈ Finset.univ.erase k, 2 * p i * p k * w k i := rfl

@[simp, grind =]
lemma symmPairWeightsMarginal_apply (p : Ω → ℝ) (w : Ω → Ω → ℝ) (k : Ω) :
    symmPairWeightsMarginal p w k =
      p k ^ 2 + ∑ i ∈ Finset.univ.erase k, 2 * p i * p k * w k i := rfl

private lemma fin2_sum_eq_double_sum {α : Type*} [Fintype α] (g : (Fin 2 → α) → ℝ) :
    ∑ x : Fin 2 → α, g x = ∑ a : α, ∑ b : α, g ![a, b] := by
  rw [← Fintype.sum_prod_type (fun q : α × α ↦ g ![q.1, q.2])]
  exact Fintype.sum_equiv (finTwoArrowEquiv α) _ _ fun x ↦
    congrArg g (funext fun k ↦ by fin_cases k <;> rfl)

private lemma continuous_finset_sum {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma csSup_eq_of_isMaxOn {α : Type*} {f : α → ℝ} {s : Set α} {x : α}
    (hx : x ∈ s) (hmax : IsMaxOn f s x) : sSup (f '' s) = f x := by
  refine le_antisymm (csSup_le (Set.Nonempty.image f ⟨x, hx⟩) ?_)
    (le_csSup ⟨f x, ?_⟩ (Set.mem_image_of_mem f hx))
  · rintro _ ⟨y, hy, rfl⟩; exact hmax hy
  · rintro _ ⟨y, hy, rfl⟩; exact hmax hy

/-- Whenever `w` satisfies `IsSymmPairWeightMatrix w`, `symmPairWeightsKernel w` is a valid
two-draft support-restricted (importance-weighted) selection kernel. -/
theorem isImportanceWeightedKernel_symmPairWeightsKernel {w : Ω → Ω → ℝ}
    (hw : IsSymmPairWeightMatrix w) :
    IsImportanceWeightedKernel (symmPairWeightsKernel w) := by
  refine ⟨fun x ↦ isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩, fun x y hy ↦ ?_⟩
  · rw [symmPairWeightsKernel_apply]
    split_ifs with h01 hy0 hy1
    · exact zero_le_one
    · exact le_rfl
    · exact hw.1 (x 0) (x 1) h01
    · exact hw.1 (x 1) (x 0) (Ne.symm h01)
    · exact le_rfl
  · simp_rw [symmPairWeightsKernel_apply]
    split_ifs with h01
    · simp
    · have hsub : ∀ z ∈ Finset.univ, z ∉ ({x 0, x 1} : Finset Ω) →
          (if z = x 0 then w (x 0) (x 1) else if z = x 1 then w (x 1) (x 0) else 0) = 0 := by
        intro z _ hz
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rw [ite_eq_right hz.1, ite_eq_right hz.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({x 0, x 1} : Finset Ω)) hsub,
        Finset.sum_pair h01, ite_eq_left rfl, ite_eq_right (Ne.symm h01), ite_eq_left rfl]
      exact hw.2 (x 0) (x 1) h01
  · have hy0 : y ≠ x 0 := fun h ↦ hy (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ 0))
    have hy1 : y ≠ x 1 := fun h ↦ hy (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ 1))
    rw [symmPairWeightsKernel_apply]
    split_ifs <;> rfl

/-- Under two i.i.d. drafts `iidDraftDist 2 p`, `symmPairWeightsKernel w` induces the exact
intermediate marginal distribution `symmPairWeightsMarginal p w`. -/
theorem importanceMarginal_symmPairWeightsKernel (p : Ω → ℝ) (w : Ω → Ω → ℝ) :
    importanceMarginal (iidDraftDist 2 p) (symmPairWeightsKernel w) =
      symmPairWeightsMarginal p w := by
  ext k
  rw [importanceMarginal_apply, symmPairWeightsMarginal_apply, fin2_sum_eq_double_sum]
  rw [← Finset.add_sum_erase Finset.univ
    (fun a ↦ ∑ b : Ω, iidDraftDist 2 p ![a, b] * symmPairWeightsKernel w ![a, b] k)
    (Finset.mem_univ k)]
  have hdiag : iidDraftDist 2 p ![k, k] * symmPairWeightsKernel w ![k, k] k = p k ^ 2 := by
    simp [iidDraftDist_apply, Fin.prod_univ_two, symmPairWeightsKernel_apply, sq]
  have hrow :
      (∑ b : Ω, iidDraftDist 2 p ![k, b] * symmPairWeightsKernel w ![k, b] k) =
        p k ^ 2 + ∑ i ∈ Finset.univ.erase k, p k * p i * w k i := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun b ↦ iidDraftDist 2 p ![k, b] * symmPairWeightsKernel w ![k, b] k)
      (Finset.mem_univ k), hdiag]
    refine congrArg (p k ^ 2 + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hki : k ≠ i := (Finset.ne_of_mem_erase hi).symm
    simp [symmPairWeightsKernel_apply, iidDraftDist_apply, Fin.prod_univ_two, hki]
  have hcol :
      (∑ a ∈ Finset.univ.erase k,
        ∑ b : Ω, iidDraftDist 2 p ![a, b] * symmPairWeightsKernel w ![a, b] k) =
        ∑ i ∈ Finset.univ.erase k, p i * p k * w k i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    rw [Finset.sum_eq_single k]
    · simp [symmPairWeightsKernel_apply, iidDraftDist_apply, Fin.prod_univ_two, hik, hik.symm]
    · intro b _ hbk
      by_cases hib : i = b <;>
        simp [symmPairWeightsKernel_apply, hib, hik.symm, hbk.symm]
    · exact fun hk_mem ↦ False.elim (hk_mem (Finset.mem_univ k))
  rw [hrow, hcol, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg (p k ^ 2 + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Whenever `p` is a probability distribution on `Ω` and `w` satisfies `IsSymmPairWeightMatrix w`,
`symmPairWeightsMarginal p w` is a probability distribution on `Ω`. -/
theorem isProbDist_symmPairWeightsMarginal {p : Ω → ℝ} (hp : IsProbDist p)
    {w : Ω → Ω → ℝ} (hw : IsSymmPairWeightMatrix w) :
    IsProbDist (symmPairWeightsMarginal p w) := by
  rw [← importanceMarginal_symmPairWeightsKernel p w]
  exact isProbDist_importanceMarginal (isProbDist_iidDraftDist 2 hp)
    (isImportanceWeightedKernel_symmPairWeightsKernel hw).1

/-- Under `iidDraftDist 2 p`, the two-step acceptance functional of `symmPairWeightsKernel w`
equals `∑ k : Ω, min (q k) (symmPairWeightsMarginal p w k)`. -/
theorem importanceAcceptProb_symmPairWeightsKernel (p q : Ω → ℝ) (w : Ω → Ω → ℝ) :
    importanceAcceptProb (iidDraftDist 2 p) q (symmPairWeightsKernel w) =
      ∑ k : Ω, min (q k) (symmPairWeightsMarginal p w k) := by
  rw [importanceAcceptProb_apply, importanceMarginal_symmPairWeightsKernel]

/-- Conversely, every two-draft importance-weighted selection kernel `β` has the exact same
intermediate marginal under `iidDraftDist 2 p` as `symmPairWeightsKernel w` for some symmetric
pairwise weight matrix `w` satisfying `IsSymmPairWeightMatrix w`. -/
theorem exists_symmPairWeights_eq_importanceMarginal
    {β : (Fin 2 → Ω) → Ω → ℝ} (hβ : IsImportanceWeightedKernel β) (p : Ω → ℝ) :
    ∃ w : Ω → Ω → ℝ,
      IsSymmPairWeightMatrix w ∧
        symmPairWeightsMarginal p w = importanceMarginal (iidDraftDist 2 p) β := by
  let w : Ω → Ω → ℝ := fun i j ↦ if i = j then 0 else (β ![i, j] i + β ![j, i] i) / 2
  have hw : IsSymmPairWeightMatrix w := by
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [w]; rw [ite_eq_right hij]
      exact div_nonneg (add_nonneg ((hβ.1 ![i, j]).nonneg i) ((hβ.1 ![j, i]).nonneg i))
        (by norm_num)
    · have hpair : ∀ a b : Ω, a ≠ b → β ![a, b] a + β ![a, b] b = 1 := fun a b hab ↦ by
        have h1 := (hβ.1 ![a, b]).sum_eq_one
        have hsub : ∀ z ∈ Finset.univ, z ∉ ({a, b} : Finset Ω) → β ![a, b] z = 0 := fun z _ hz ↦
          hβ.2 ![a, b] z fun him ↦ hz (by
            rcases Finset.mem_image.1 him with ⟨r, _, rfl⟩; fin_cases r <;> simp)
        rwa [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset Ω)) hsub,
          Finset.sum_pair hab] at h1
      dsimp only [w]; rw [ite_eq_right hij, ite_eq_right hij.symm]
      linarith [hpair i j hij, hpair j i hij.symm]
  refine ⟨w, hw, ?_⟩
  rw [← symmPairOutflow_kernelToSymmPairFlow hβ]
  ext k
  rw [symmPairWeightsMarginal_apply, symmPairOutflow_apply]
  refine congrArg (p k ^ 2 + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hki : k ≠ i := (Finset.ne_of_mem_erase hi).symm
  dsimp only [w]
  rw [kernelToSymmPairFlow_apply, ite_eq_right hki, ite_eq_right hki]
  ring

/-- For any draft vector `p : Ω → ℝ` and target vector `q : Ω → ℝ` on a finite alphabet `Ω`, the
symmetric two-draft LP objective `w ↦ ∑ k : Ω, min (q k) (symmPairWeightsMarginal p w k)` attains
its maximum on `{w | IsSymmPairWeightMatrix w}`. -/
theorem exists_isMaxOn_symmPairWeightsLP (p q : Ω → ℝ) :
    ∃ wStar : Ω → Ω → ℝ,
      IsSymmPairWeightMatrix wStar ∧
        IsMaxOn (fun w ↦ ∑ k : Ω, min (q k) (symmPairWeightsMarginal p w k))
          {w | IsSymmPairWeightMatrix w} wStar := by
  refine exists_isMaxOn_of_diag_invariant ?_ fun w ↦ ?_
  · exact continuous_finset_sum _ _ fun k _ ↦ continuous_const.min <|
      continuous_const.add <| continuous_finset_sum _ _ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp (continuous_apply k))
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg (min (q k)) ?_
    simp only [symmPairWeightsMarginal_apply]
    refine congrArg (p k ^ 2 + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [ite_eq_right (Finset.ne_of_mem_erase hi).symm]

/-- For probability distributions `p` and `q` on `Ω`, the supremum of the symmetric two-draft LP
objective `∑ k : Ω, min (q k) (symmPairWeightsMarginal p w k)` over `IsSymmPairWeightMatrix w`
equals `optimalSelectionAcceptProb (iidDraftDist 2 p) q`. -/
theorem symmPairWeightsLP_sSup_eq_optimalSelectionAcceptProb
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    sSup ((fun w ↦ ∑ k : Ω, min (q k) (symmPairWeightsMarginal p w k)) ''
      {w | IsSymmPairWeightMatrix w}) =
      optimalSelectionAcceptProb (iidDraftDist 2 p) q := by
  obtain ⟨wStar, hwStar, hmaxW⟩ := exists_isMaxOn_symmPairWeightsLP p q
  obtain ⟨βStar, hβStar, hmaxB, _, _, himp⟩ :=
    canonicalDecomposition_iid_attains_optimal (K := 2) hp hq
  rw [csSup_eq_of_isMaxOn hwStar hmaxW, ← himp]
  refine le_antisymm ?_ ?_
  · rw [← importanceAcceptProb_symmPairWeightsKernel p q wStar]
    exact hmaxB (isImportanceWeightedKernel_symmPairWeightsKernel hwStar)
  · obtain ⟨w, hw, hmarg⟩ := exists_symmPairWeights_eq_importanceMarginal hβStar p
    have heq : importanceAcceptProb (iidDraftDist 2 p) q βStar =
        ∑ k : Ω, min (q k) (symmPairWeightsMarginal p w k) := by
      rw [importanceAcceptProb_apply, ← hmarg]
    exact heq.trans_le (hmaxW hw)

/-- Whenever `wStar` maximizes the symmetric two-draft LP objective over
`{w | IsSymmPairWeightMatrix w}` for probability distributions `p` and `q`, its LP objective equals
`optimalSelectionAcceptProb (iidDraftDist 2 p) q`, and composing `symmPairWeightsKernel wStar` with
single-draft speculative sampling yields a target-preserving selection kernel attaining
`optimalSelectionAcceptProb (iidDraftDist 2 p) q`. -/
theorem symmPairWeightsLP_attains_optimalSelectionAcceptProb
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {wStar : Ω → Ω → ℝ} (hwStar : IsSymmPairWeightMatrix wStar)
    (hmax : IsMaxOn (fun w ↦ ∑ k : Ω, min (q k) (symmPairWeightsMarginal p w k))
      {w | IsSymmPairWeightMatrix w} wStar) :
    (∑ k : Ω, min (q k) (symmPairWeightsMarginal p wStar k)) =
        optimalSelectionAcceptProb (iidDraftDist 2 p) q ∧
      IsTargetPreservingKernel (iidDraftDist 2 p) q
        (composedSpeculativeKernel (iidDraftDist 2 p) q (symmPairWeightsKernel wStar)) ∧
      selectionAcceptProb (iidDraftDist 2 p)
        (composedSpeculativeKernel (iidDraftDist 2 p) q (symmPairWeightsKernel wStar)) =
        optimalSelectionAcceptProb (iidDraftDist 2 p) q := by
  have hobj : (∑ k : Ω, min (q k) (symmPairWeightsMarginal p wStar k)) =
      optimalSelectionAcceptProb (iidDraftDist 2 p) q := by
    rw [← symmPairWeightsLP_sSup_eq_optimalSelectionAcceptProb hp hq]
    exact (csSup_eq_of_isMaxOn hwStar hmax).symm
  have hβ : IsImportanceWeightedKernel (symmPairWeightsKernel wStar) :=
    isImportanceWeightedKernel_symmPairWeightsKernel hwStar
  have hmaxB : IsMaxOn (importanceAcceptProb (iidDraftDist 2 p) q)
      {β | IsImportanceWeightedKernel β} (symmPairWeightsKernel wStar) := by
    intro β hβ'
    change importanceAcceptProb (iidDraftDist 2 p) q β ≤
      importanceAcceptProb (iidDraftDist 2 p) q (symmPairWeightsKernel wStar)
    obtain ⟨w, hw, hmarg⟩ := exists_symmPairWeights_eq_importanceMarginal hβ' p
    rw [importanceAcceptProb_symmPairWeightsKernel, importanceAcceptProb_apply, ← hmarg]
    exact hmax hw
  obtain ⟨htp, hsel, _⟩ := composedSpeculativeKernel_attains_optimalSelectionAcceptProb
    (isProbDist_iidDraftDist 2 hp) hq hβ hmaxB
  exact ⟨hobj, htp, hsel⟩

end FiniteAlphabet

end SymmetricTwoDraftLP

/-! ### Truncated LP algorithm and suboptimality bound
(`iclr2025.tex` `\eqref{eq:heur}`--`\eqref{eq:p_acc_bnd}`, `appendix/complexity.tex`
`\label{alg:lp}`, `appendix/truncLP.tex` `\label{sec:truncLP-proof}`) -/

section TruncatedLP

private lemma finset_univ_eq_union_cutoff (n s : ℕ) :
    (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter fun i : Fin n ↦ i.val < s) ∪
        (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val) := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
  exact lt_or_ge i.val s

private lemma disjoint_filter_cutoff (n s : ℕ) :
    Disjoint (Finset.univ.filter fun i : Fin n ↦ i.val < s)
      (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
  omega

private lemma sum_sdiff_min_eq_sum_max {n : ℕ} (S : Finset (Fin n)) (diag q : Fin n → ℝ) :
    (∑ i ∈ S, q i) - (∑ i ∈ S, min (diag i) (q i)) = ∑ i ∈ S, max (q i - diag i) 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total (diag i) (q i) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h)]
  · rw [min_eq_right h, sub_self, max_eq_right (sub_nonpos.2 h)]

/-- Prefix-suffix sandwich inequality for truncated linear programs on `Fin n`: whenever
`pStar i ≤ pTilde i` for all `i.val < s` and `diag i ≤ pTilde i` for all `s ≤ i.val`, the objective
`∑ i, min (pTilde i) (q i)` is bounded below by `∑ i, min (pStar i) (q i)` minus the tail penalty
`∑_{i ≥ s} max (q i - diag i) 0`. -/
theorem truncatedLp_penalty_sandwich {n : ℕ} (s : ℕ)
    {pStar pTilde q diag : Fin n → ℝ}
    (hle1 : ∀ i : Fin n, i.val < s → pStar i ≤ pTilde i)
    (hle2 : ∀ i : Fin n, s ≤ i.val → diag i ≤ pTilde i) :
    (∑ i : Fin n, min (pStar i) (q i)) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - diag i) 0 ≤
      ∑ i : Fin n, min (pTilde i) (q i) := by
  let Ω₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < s
  let Ω₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s ≤ i.val
  have hdisj : Disjoint Ω₁ Ω₂ := disjoint_filter_cutoff n s
  have hsplit_star :
      (∑ i : Fin n, min (pStar i) (q i)) =
        (∑ i ∈ Ω₁, min (pStar i) (q i)) + ∑ i ∈ Ω₂, min (pStar i) (q i) := by
    conv_lhs => rw [finset_univ_eq_union_cutoff n s, Finset.sum_union hdisj]
  have hsplit_tilde :
      (∑ i : Fin n, min (pTilde i) (q i)) =
        (∑ i ∈ Ω₁, min (pTilde i) (q i)) + ∑ i ∈ Ω₂, min (pTilde i) (q i) := by
    conv_lhs => rw [finset_univ_eq_union_cutoff n s, Finset.sum_union hdisj]
  have hsum1 : (∑ i ∈ Ω₁, min (pStar i) (q i)) ≤ ∑ i ∈ Ω₁, min (pTilde i) (q i) :=
    Finset.sum_le_sum fun i hi ↦ min_le_min (hle1 i (Finset.mem_filter.1 hi).2) le_rfl
  have hsum2_ub : (∑ i ∈ Ω₂, min (pStar i) (q i)) ≤ ∑ i ∈ Ω₂, q i :=
    Finset.sum_le_sum fun i _ ↦ min_le_right _ _
  have hsum2_lb : (∑ i ∈ Ω₂, min (diag i) (q i)) ≤ ∑ i ∈ Ω₂, min (pTilde i) (q i) :=
    Finset.sum_le_sum fun i hi ↦ min_le_min (hle2 i (Finset.mem_filter.1 hi).2) le_rfl
  have hpen := sum_sdiff_min_eq_sum_max Ω₂ diag q
  linarith

/-- Truncated linear-program weight completion on `Fin n` with cutoff `s : ℕ`: sets `w_{i,j} = 1`
(and `w_{j,i} = 0`) whenever `i < s ≤ j` or `s ≤ i < j`, while retaining the free block `w i j` for
`i, j < s`. -/
def truncatedLpWeights {n : ℕ} (s : ℕ) (w : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i.val < s ∧ s ≤ j.val then 1
  else if s ≤ i.val ∧ j.val < s then 0
  else if s ≤ i.val ∧ s ≤ j.val ∧ i < j then 1
  else if s ≤ i.val ∧ s ≤ j.val ∧ j < i then 0
  else w i j

lemma truncatedLpWeights_def {n : ℕ} (s : ℕ) (w : Fin n → Fin n → ℝ) :
    truncatedLpWeights s w = fun i j ↦
      if i.val < s ∧ s ≤ j.val then 1
      else if s ≤ i.val ∧ j.val < s then 0
      else if s ≤ i.val ∧ s ≤ j.val ∧ i < j then 1
      else if s ≤ i.val ∧ s ≤ j.val ∧ j < i then 0
      else w i j := rfl

@[simp, grind =]
lemma truncatedLpWeights_apply {n : ℕ} (s : ℕ) (w : Fin n → Fin n → ℝ) (i j : Fin n) :
    truncatedLpWeights s w i j =
      if i.val < s ∧ s ≤ j.val then 1
      else if s ≤ i.val ∧ j.val < s then 0
      else if s ≤ i.val ∧ s ≤ j.val ∧ i < j then 1
      else if s ≤ i.val ∧ s ≤ j.val ∧ j < i then 0
      else w i j := rfl

/-- Closed-form intermediate token distribution on `Fin n` for the truncated linear program with
cutoff `s : ℕ`: equals `p(k)^2 + ∑_{i < s, i ≠ k} 2 p(i) p(k) w(k, i) + ∑_{s ≤ i} 2 p(i) p(k)` for
`k.val < s`, and `p(k)^2 + ∑_{k < i} 2 p(i) p(k)` for `s ≤ k.val`. -/
def truncatedLpMarginal {n : ℕ} (s : ℕ) (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (k : Fin n) : ℝ :=
  if k.val < s then
    p k ^ 2 +
      (∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < s).erase k, 2 * p i * p k * w k i) +
      ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s ≤ i.val, 2 * p i * p k
  else
    p k ^ 2 + ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k < i, 2 * p i * p k

lemma truncatedLpMarginal_def {n : ℕ} (s : ℕ) (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    truncatedLpMarginal s p w = fun k ↦
      if k.val < s then
        p k ^ 2 +
          (∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < s).erase k, 2 * p i * p k * w k i) +
          ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s ≤ i.val, 2 * p i * p k
      else
        p k ^ 2 + ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k < i, 2 * p i * p k := rfl

@[simp, grind =]
lemma truncatedLpMarginal_apply {n : ℕ} (s : ℕ) (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (k : Fin n) :
    truncatedLpMarginal s p w k =
      if k.val < s then
        p k ^ 2 +
          (∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < s).erase k, 2 * p i * p k * w k i) +
          ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s ≤ i.val, 2 * p i * p k
      else
        p k ^ 2 + ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k < i, 2 * p i * p k := rfl

/-- Whenever `w` satisfies `IsSymmPairWeightMatrix w`, the heuristic completion
`truncatedLpWeights s w` also satisfies `IsSymmPairWeightMatrix (truncatedLpWeights s w)`. -/
theorem truncatedLpWeights_valid {n : ℕ} (s : ℕ) {w : Fin n → Fin n → ℝ}
    (hw : IsSymmPairWeightMatrix w) :
    IsSymmPairWeightMatrix (truncatedLpWeights s w) := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [truncatedLpWeights_apply]
    split_ifs <;> first | exact zero_le_one | exact le_rfl | exact hw.1 i j hij
  · have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    simp only [truncatedLpWeights_apply, Fin.lt_def]
    split_ifs <;> first | omega | linarith [hw.2 i j hij]

/-- The intermediate marginal distribution `symmPairWeightsMarginal p (truncatedLpWeights s w)`
coincides identically with the closed-form expression `truncatedLpMarginal s p w`. -/
theorem symmPairWeightsMarginal_truncatedLpWeights {n : ℕ} (s : ℕ) (p : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) :
    symmPairWeightsMarginal p (truncatedLpWeights s w) = truncatedLpMarginal s p w := by
  ext k
  rw [symmPairWeightsMarginal_apply, truncatedLpMarginal_apply]
  let Ω₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < s
  let Ω₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s ≤ i.val
  have hdisj : Disjoint Ω₁ Ω₂ := disjoint_filter_cutoff n s
  split_ifs with hks
  · have herase : Finset.univ.erase k = Ω₁.erase k ∪ Ω₂ := by
      ext i
      simp only [Ω₁, Ω₂, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      omega
    rw [herase, Finset.sum_union (hdisj.mono_left (Finset.erase_subset k Ω₁)), ← add_assoc]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have his : i.val < s := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2
      rw [truncatedLpWeights_apply]
      split_ifs <;> first | rfl | omega
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [truncatedLpWeights_apply, ite_eq_left ⟨hks, (Finset.mem_filter.1 hi).2⟩, mul_one]
  · have hsk : s ≤ k.val := Nat.le_of_not_lt hks
    congr 1
    have hfilt_sub : (Finset.univ.filter fun i : Fin n ↦ k < i) ⊆ Finset.univ.erase k :=
      fun i hi ↦ Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hi).2.ne', Finset.mem_univ i⟩
    rw [← Finset.sum_subset hfilt_sub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hki : k < i := (Finset.mem_filter.1 hi).2
      rw [truncatedLpWeights_apply]
      simp only [Fin.lt_def] at hki ⊢
      split_ifs <;> first | omega | ring
    · intro i hi hnot
      have hik : i.val ≠ k.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
      have hle : ¬ k.val < i.val := fun h ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      rw [truncatedLpWeights_apply]
      simp only [Fin.lt_def]
      split_ifs <;> first | omega | ring

/-- Whenever `p` is a probability distribution on `Fin n` and `w` satisfies
`IsSymmPairWeightMatrix w`, `truncatedLpMarginal s p w` is a probability distribution on `Fin n`. -/
theorem isProbDist_truncatedLpMarginal {n : ℕ} (s : ℕ) {p : Fin n → ℝ} (hp : IsProbDist p)
    {w : Fin n → Fin n → ℝ} (hw : IsSymmPairWeightMatrix w) :
    IsProbDist (truncatedLpMarginal s p w) := by
  rw [← symmPairWeightsMarginal_truncatedLpWeights]
  exact isProbDist_symmPairWeightsMarginal hp (truncatedLpWeights_valid s hw)

/-- The full truncated-LP acceptance objective `∑ i, min (q i) (truncatedLpMarginal s p w i)`
decomposes into the `s`-token prefix objective `∑_{i < s} min (q i) (truncatedLpMarginal s p w i)`
plus a constant tail `∑_{i ≥ s} min (q i) (p(i)^2 + ∑_{j > i} 2 p(j) p(i))` independent of `w`. -/
theorem truncatedLpObjective_split {n : ℕ} (s : ℕ) (p q : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, min (q i) (truncatedLpMarginal s p w i)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (truncatedLpMarginal s p w i)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val),
        min (q i) (p i ^ 2 + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), 2 * p j * p i) := by
  conv_lhs => rw [finset_univ_eq_union_cutoff n s, Finset.sum_union (disjoint_filter_cutoff n s)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [truncatedLpMarginal_apply, ite_eq_right (not_lt.2 (Finset.mem_filter.1 hi).2)]

/-- Because the tail sum over `s ≤ i.val` does not depend on `w`, maximizing the full objective
`∑ i : Fin n, min (q i) (truncatedLpMarginal s p w i)` over any constraint set `S` is equivalent to
maximizing the `s`-token prefix objective over `S`. -/
theorem isMaxOn_truncatedLpObjective_iff {n : ℕ} (s : ℕ) (p q : Fin n → ℝ)
    (S : Set (Fin n → Fin n → ℝ)) (w₀ : Fin n → Fin n → ℝ) :
    IsMaxOn (fun w ↦ ∑ i : Fin n, min (q i) (truncatedLpMarginal s p w i)) S w₀ ↔
      IsMaxOn (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (truncatedLpMarginal s p w i)) S w₀ := by
  constructor <;> intro hmax w hw
  · have hle : (∑ i : Fin n, min (q i) (truncatedLpMarginal s p w i)) ≤
        ∑ i : Fin n, min (q i) (truncatedLpMarginal s p w₀ i) := hmax hw
    change (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (truncatedLpMarginal s p w i)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (truncatedLpMarginal s p w₀ i)
    rw [truncatedLpObjective_split s p q w, truncatedLpObjective_split s p q w₀] at hle
    exact le_of_add_le_add_right hle
  · have hle : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (truncatedLpMarginal s p w i)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (truncatedLpMarginal s p w₀ i) := hmax hw
    change (∑ i : Fin n, min (q i) (truncatedLpMarginal s p w i)) ≤
      ∑ i : Fin n, min (q i) (truncatedLpMarginal s p w₀ i)
    rw [truncatedLpObjective_split s p q w, truncatedLpObjective_split s p q w₀]
    exact add_le_add hle le_rfl

/-- For any `s : ℕ` and vectors `p, q : Fin n → ℝ`, the `s`-token prefix LP objective
`w ↦ ∑_{i < s} min (q i) (truncatedLpMarginal s p w i)` attains its maximum on
`{w | IsSymmPairWeightMatrix w}`. -/
theorem exists_isMaxOn_truncatedLpPrefixObjective {n : ℕ} (s : ℕ) (p q : Fin n → ℝ) :
    ∃ wAlg : Fin n → Fin n → ℝ,
      IsSymmPairWeightMatrix wAlg ∧
        IsMaxOn
          (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
            min (q i) (truncatedLpMarginal s p w i))
          {w | IsSymmPairWeightMatrix w} wAlg := by
  refine exists_isMaxOn_of_diag_invariant ?_ fun w ↦ ?_
  · refine continuous_finset_sum _ _ fun i hi ↦ continuous_const.min ?_
    have his : i.val < s := (Finset.mem_filter.1 hi).2
    have hfun : (fun w : Fin n → Fin n → ℝ ↦ truncatedLpMarginal s p w i) =
        fun w ↦ p i ^ 2 +
          (∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ j.val < s).erase i,
            2 * p j * p i * w i j) +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, 2 * p j * p i := by
      ext w; rw [truncatedLpMarginal_apply, ite_eq_left his]
    rw [hfun]
    exact (continuous_const.add (continuous_finset_sum _ _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp (continuous_apply i)))).add continuous_const
  · refine Finset.sum_congr rfl fun i hi ↦ congrArg (min (q i)) ?_
    have his : i.val < s := (Finset.mem_filter.1 hi).2
    rw [truncatedLpMarginal_apply, truncatedLpMarginal_apply, ite_eq_left his, ite_eq_left his]
    congr 2
    exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]

/-- For any optimal full-alphabet symmetric weight matrix `wStar` maximizing
`∑ i, min (q i) (symmPairWeightsMarginal p w i)` on `{w | IsSymmPairWeightMatrix w}`, the
truncated weight matrix `truncatedLpWeights s wStar` induces a target-preserving two-step
speculative kernel whose intermediate objective and acceptance probability are both at least
`optimalSelectionAcceptProb (iidDraftDist 2 p) q - ∑_{i ≥ s} max (q i - p i ^ 2) 0`. -/
theorem truncatedLp_suboptimality_bound {n : ℕ} (s : ℕ)
    {p q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {wStar : Fin n → Fin n → ℝ} (hwStar : IsSymmPairWeightMatrix wStar)
    (hmax : IsMaxOn (fun w ↦ ∑ i : Fin n, min (q i) (symmPairWeightsMarginal p w i))
      {w | IsSymmPairWeightMatrix w} wStar) :
    IsTargetPreservingKernel (iidDraftDist 2 p) q
      (composedSpeculativeKernel (iidDraftDist 2 p) q
        (symmPairWeightsKernel (truncatedLpWeights s wStar))) ∧
    optimalSelectionAcceptProb (iidDraftDist 2 p) q -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p i ^ 2) 0) ≤
      ∑ i : Fin n, min (q i) (truncatedLpMarginal s p wStar i) ∧
    optimalSelectionAcceptProb (iidDraftDist 2 p) q -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p i ^ 2) 0) ≤
      selectionAcceptProb (iidDraftDist 2 p)
        (composedSpeculativeKernel (iidDraftDist 2 p) q
          (symmPairWeightsKernel (truncatedLpWeights s wStar))) := by
  obtain ⟨hopt_eq, _, _⟩ := symmPairWeightsLP_attains_optimalSelectionAcceptProb hp hq hwStar hmax
  have hβ_trunc : IsImportanceWeightedKernel
      (symmPairWeightsKernel (truncatedLpWeights s wStar)) :=
    isImportanceWeightedKernel_symmPairWeightsKernel (truncatedLpWeights_valid s hwStar)
  obtain ⟨htp, hcomp_ge⟩ := suboptimalTwoStepScheme_targetPreserving_and_ge hp hq hβ_trunc
  rw [importanceAcceptProb_symmPairWeightsKernel,
    symmPairWeightsMarginal_truncatedLpWeights] at hcomp_ge
  let Ω₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < s
  let Ω₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s ≤ i.val
  have hdisj : Disjoint Ω₁ Ω₂ := disjoint_filter_cutoff n s
  have hle1 : ∀ i : Fin n, i.val < s →
      symmPairWeightsMarginal p wStar i ≤ truncatedLpMarginal s p wStar i := by
    intro i his
    rw [symmPairWeightsMarginal_apply, truncatedLpMarginal_apply, ite_eq_left his]
    have herase : Finset.univ.erase i = Ω₁.erase i ∪ Ω₂ := by
      ext j
      simp only [Ω₁, Ω₂, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      omega
    rw [herase, Finset.sum_union (hdisj.mono_left (Finset.erase_subset i Ω₁)), ← add_assoc]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_)
    have hij : i ≠ j := fun h ↦ by
      have hsi : s ≤ i.val := h ▸ (Finset.mem_filter.1 hj).2
      omega
    exact mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (by norm_num) (hp.nonneg j)) (hp.nonneg i)) (hwStar.le_one hij)
  have hle2 : ∀ i : Fin n, s ≤ i.val → p i ^ 2 ≤ truncatedLpMarginal s p wStar i := by
    intro i hsi
    rw [truncatedLpMarginal_apply, ite_eq_right (not_lt.2 hsi)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (by norm_num) (hp.nonneg j)) (hp.nonneg i))
  have hlp_ge : optimalSelectionAcceptProb (iidDraftDist 2 p) q -
      (∑ i ∈ Ω₂, max (q i - p i ^ 2) 0) ≤
      ∑ i : Fin n, min (q i) (truncatedLpMarginal s p wStar i) := by
    rw [← hopt_eq]
    simp_rw [min_comm (q _)]
    exact truncatedLp_penalty_sandwich s hle1 hle2
  exact ⟨htp, hlp_ge, hlp_ge.trans hcomp_ge⟩

/-- For any symmetric pairwise weight matrix `wAlg` maximizing the `s`-token prefix LP objective
`∑_{i < s} min (q i) (truncatedLpMarginal s p w i)` on `{w | IsSymmPairWeightMatrix w}`, composing
`symmPairWeightsKernel (truncatedLpWeights s wAlg)` with single-draft speculative sampling yields a
target-preserving two-draft selection kernel whose acceptance probability is at least
`optimalSelectionAcceptProb (iidDraftDist 2 p) q - ∑_{i ≥ s} max (q i - p i ^ 2) 0`. -/
theorem truncatedLp_algorithm_acceptProb_ge {n : ℕ} (s : ℕ)
    {p q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {wAlg : Fin n → Fin n → ℝ} (hwAlg : IsSymmPairWeightMatrix wAlg)
    (hmax : IsMaxOn
      (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (truncatedLpMarginal s p w i))
      {w | IsSymmPairWeightMatrix w} wAlg) :
    IsTargetPreservingKernel (iidDraftDist 2 p) q
      (composedSpeculativeKernel (iidDraftDist 2 p) q
        (symmPairWeightsKernel (truncatedLpWeights s wAlg))) ∧
    optimalSelectionAcceptProb (iidDraftDist 2 p) q -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p i ^ 2) 0) ≤
      selectionAcceptProb (iidDraftDist 2 p)
        (composedSpeculativeKernel (iidDraftDist 2 p) q
          (symmPairWeightsKernel (truncatedLpWeights s wAlg))) := by
  obtain ⟨wStar, hwStar, hmaxStar⟩ := exists_isMaxOn_symmPairWeightsLP p q
  obtain ⟨_, hstar_ge, _⟩ := truncatedLp_suboptimality_bound s hp hq hwStar hmaxStar
  have hfull_max := (isMaxOn_truncatedLpObjective_iff s p q
    {w | IsSymmPairWeightMatrix w} wAlg).mpr hmax
  have hdom : (∑ i : Fin n, min (q i) (truncatedLpMarginal s p wStar i)) ≤
      ∑ i : Fin n, min (q i) (truncatedLpMarginal s p wAlg i) := hfull_max hwStar
  have hβ_alg : IsImportanceWeightedKernel
      (symmPairWeightsKernel (truncatedLpWeights s wAlg)) :=
    isImportanceWeightedKernel_symmPairWeightsKernel (truncatedLpWeights_valid s hwAlg)
  obtain ⟨htp, hcomp_ge⟩ := suboptimalTwoStepScheme_targetPreserving_and_ge hp hq hβ_alg
  rw [importanceAcceptProb_symmPairWeightsKernel,
    symmPairWeightsMarginal_truncatedLpWeights] at hcomp_ge
  exact ⟨htp, (hstar_ge.trans hdom).trans hcomp_ge⟩

private lemma antitone_sum_suffix_le_subset {n : ℕ} (s : ℕ) {g : Fin n → ℝ} (hg : Antitone g)
    {S : Finset (Fin n)}
    (hcard : S.card = (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val).card) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), g i) ≤ ∑ i ∈ S, g i := by
  let Ω₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s ≤ i.val
  change S.card = Ω₂.card at hcard
  change (∑ i ∈ Ω₂, g i) ≤ ∑ i ∈ S, g i
  rcases le_or_gt n s with hns | hsn
  · have hΩ₂ : Ω₂ = ∅ := by
      ext i
      simp only [Ω₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    have hS : S = ∅ := Finset.card_eq_zero.1 (by rw [hcard, hΩ₂, Finset.card_empty])
    rw [hΩ₂, hS]
  · let m : Fin n := ⟨s, hsn⟩
    have hle_m : ∀ i ∈ Ω₂ \ S, g i ≤ g m := fun i hi ↦
      hg (Fin.mk_le_mk.2 (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi).1).2)
    have hm_le : ∀ j ∈ S \ Ω₂, g m ≤ g j := fun j hj ↦ by
      have hj_not : ¬ (s ≤ j.val) := fun h ↦
        (Finset.mem_sdiff.1 hj).2 (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
      exact hg (Fin.mk_le_mk.2 (by omega))
    have hcard_diff : (Ω₂ \ S).card = (S \ Ω₂).card := by
      have h1 := Finset.card_sdiff_add_card_inter Ω₂ S
      have h2 := Finset.card_sdiff_add_card_inter S Ω₂
      rw [Finset.inter_comm] at h2; omega
    have hdiff : (∑ i ∈ Ω₂ \ S, g i) ≤ ∑ j ∈ S \ Ω₂, g j :=
      (Finset.sum_le_sum hle_m).trans <| (Finset.sum_const _).trans_le <|
        (congrArg (· • g m) hcard_diff).trans_le <|
          (Finset.sum_const _).symm.trans_le (Finset.sum_le_sum hm_le)
    conv_lhs =>
      rw [← Finset.sdiff_union_inter Ω₂ S,
        Finset.sum_union (Disjoint.mono_right Finset.inter_subset_right disjoint_sdiff_self_left)]
    conv_rhs =>
      rw [← Finset.sdiff_union_inter S Ω₂,
        Finset.sum_union (Disjoint.mono_right Finset.inter_subset_right disjoint_sdiff_self_left),
        Finset.inter_comm S Ω₂]
    exact add_le_add hdiff le_rfl

/-- When `Fin n` is ordered in decreasing order of `q i - p i ^ 2` (`Antitone`), the tail penalty
`∑_{i ≥ s} max (q i - p i ^ 2) 0` minimizes `∑_{i ≥ s} max (q (σ i) - p (σ i) ^ 2) 0` over all
permutations `σ : Equiv.Perm (Fin n)`. -/
theorem truncatedLp_sorted_penalty_le {n : ℕ} (s : ℕ) {p q : Fin n → ℝ}
    (hsort : Antitone fun i : Fin n ↦ q i - p i ^ 2) (σ : Equiv.Perm (Fin n)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p i ^ 2) 0) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val),
        max (q (σ i) - p (σ i) ^ 2) 0 := by
  let Ω₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s ≤ i.val
  let g : Fin n → ℝ := fun i ↦ max (q i - p i ^ 2) 0
  have hg : Antitone g := fun i j hij ↦ max_le_max_right 0 (hsort hij)
  change (∑ i ∈ Ω₂, g i) ≤ ∑ i ∈ Ω₂, g (σ i)
  have hmap : (∑ i ∈ Ω₂.map σ.toEmbedding, g i) = ∑ i ∈ Ω₂, g (σ i) :=
    Finset.sum_map Ω₂ σ.toEmbedding g
  rw [← hmap]
  exact antitone_sum_suffix_le_subset s hg (Finset.card_map σ.toEmbedding)

/-- For arbitrary unsorted distributions `p, q : Fin n → ℝ`, the descending sort permutation
`τ = Tuple.sortDesc (fun i ↦ q i - p i ^ 2)` orders `i ↦ q (τ i) - p (τ i) ^ 2` in decreasing
(`Antitone`) order and minimizes the tail penalty `∑_{i ≥ s} max (q (σ i) - p (σ i) ^ 2) 0` over
every permutation `σ : Equiv.Perm (Fin n)`. -/
theorem truncatedLp_sortDesc_penalty_le {n : ℕ} (s : ℕ) (p q : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    let τ : Equiv.Perm (Fin n) := Tuple.sortDesc (fun i : Fin n ↦ q i - p i ^ 2)
    Antitone (fun i : Fin n ↦ q (τ i) - p (τ i) ^ 2) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val),
          max (q (τ i) - p (τ i) ^ 2) 0) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val),
          max (q (σ i) - p (σ i) ^ 2) 0 := by
  intro τ
  have hanti : Antitone (fun i : Fin n ↦ q (τ i) - p (τ i) ^ 2) :=
    Tuple.antitone_sortDesc (fun i : Fin n ↦ q i - p i ^ 2)
  have hpen := truncatedLp_sorted_penalty_le s (p := p ∘ τ) (q := q ∘ τ) hanti (τ⁻¹ * σ)
  exact ⟨hanti, by simpa [Function.comp_apply, Equiv.Perm.mul_apply] using hpen⟩

/-- Explicit ternary (`Fin 3`) witness with cutoff `s = 2`, distinct strictly positive
distributions `p = (1/4, 1/4, 1/2)` and `q = (3/8, 1/4, 3/8)` (`p ≠ q`) sorted in strictly
decreasing order of `q i - p i ^ 2 = (5/16, 3/16, 1/8)`: the full-alphabet optimal acceptance
probability equals `1`, the tail penalty is strictly positive (`1 / 8`), the uniform prefix weight
matrix `wAlg` maximizes the `2`-token prefix LP objective with intermediate objective `7 / 8`
attaining the suboptimality lower bound `1 - 1 / 8` with equality, and its two-step speculative
composition preserves `q` with acceptance probability at least `7 / 8`. -/
theorem truncatedLp_nontrivial_witness :
    ∃ (p q : Fin 3 → ℝ) (wAlg : Fin 3 → Fin 3 → ℝ),
      IsProbDist p ∧ IsProbDist q ∧ p ≠ q ∧
      Antitone (fun i : Fin 3 ↦ q i - p i ^ 2) ∧
      optimalSelectionAcceptProb (iidDraftDist 2 p) q = 1 ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 2 ≤ i.val), max (q i - p i ^ 2) 0) = 1 / 8 ∧
      IsSymmPairWeightMatrix wAlg ∧
      IsMaxOn
        (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.val < 2),
          min (q i) (truncatedLpMarginal 2 p w i))
        {w | IsSymmPairWeightMatrix w} wAlg ∧
      (∑ i : Fin 3, min (q i) (truncatedLpMarginal 2 p wAlg i)) = 7 / 8 ∧
      IsTargetPreservingKernel (iidDraftDist 2 p) q
        (composedSpeculativeKernel (iidDraftDist 2 p) q
          (symmPairWeightsKernel (truncatedLpWeights 2 wAlg))) ∧
      7 / 8 ≤ selectionAcceptProb (iidDraftDist 2 p)
        (composedSpeculativeKernel (iidDraftDist 2 p) q
          (symmPairWeightsKernel (truncatedLpWeights 2 wAlg))) := by
  let p : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
  let q : Fin 3 → ℝ := ![3 / 8, 1 / 4, 3 / 8]
  let wAlg : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else 1 / 2
  let wStar : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i, j) = (0, 1) then 1 else if (i, j) = (1, 0) then 0
    else if j = 2 then 3 / 4 else if i = 2 then 1 / 4 else 0
  have hp : IsProbDist p := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> dsimp [p] <;> norm_num,
     by simp [Fin.sum_univ_three, p]; norm_num⟩
  have hq : IsProbDist q := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> dsimp [q] <;> norm_num,
     by simp [Fin.sum_univ_three, q]; norm_num⟩
  have hpq : p ≠ q := fun h ↦ by have h0 := congr_fun h 0; simp [p, q] at h0; norm_num at h0
  have hsort : Antitone (fun i : Fin 3 ↦ q i - p i ^ 2) := by
    intro i j hij
    rcases eq_or_ne i j with rfl | hne
    · exact le_rfl
    · fin_cases i <;> fin_cases j
      all_goals first | exact False.elim (hne rfl) | exact absurd hij (by decide) |
        (dsimp [p, q]; norm_num)
  have hwStar : IsSymmPairWeightMatrix wStar := by
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
      (fin_cases i <;> fin_cases j <;>
        first | exact False.elim (hij rfl) | (dsimp [wStar]; norm_num))
  have hmargStar : symmPairWeightsMarginal p wStar = q := by
    ext k; fin_cases k <;>
      simp [symmPairWeightsMarginal_apply, Fin.sum_univ_three, Finset.sum_erase_eq_sub,
        p, q, wStar] <;> norm_num
  have hopt1 : optimalSelectionAcceptProb (iidDraftDist 2 p) q = 1 := by
    rw [optimalSelectionAcceptProb_eq_one_iff_exists_marginal_eq
      (isProbDist_iidDraftDist 2 hp) hq]
    exact ⟨symmPairWeightsKernel wStar, isImportanceWeightedKernel_symmPairWeightsKernel hwStar,
      (importanceMarginal_symmPairWeightsKernel p wStar).trans hmargStar⟩
  have hfilt2 : (Finset.univ.filter fun i : Fin 3 ↦ 2 ≤ i.val) = {2} := by decide
  have hfilt_lt2 : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 2) = {0, 1} := by decide
  have hpen : (∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 2 ≤ i.val),
      max (q i - p i ^ 2) 0) = 1 / 8 := by
    rw [hfilt2, Finset.sum_singleton]; dsimp [p, q]; norm_num
  have hwAlg : IsSymmPairWeightMatrix wAlg :=
    ⟨fun i j hij ↦ by dsimp [wAlg]; rw [ite_eq_right hij]; norm_num,
     fun i j hij ↦ by dsimp [wAlg]; rw [ite_eq_right hij, ite_eq_right hij.symm]; norm_num⟩
  have hval_pref :
      (∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.val < 2),
        min (q i) (truncatedLpMarginal 2 p wAlg i)) = 5 / 8 := by
    rw [hfilt_lt2, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    have he0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
    have he1 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
    simp only [truncatedLpMarginal_apply, show (0 : Fin 3).val < 2 by decide,
      show (1 : Fin 3).val < 2 by decide, ↓reduceIte, hfilt_lt2, hfilt2, he0, he1,
      Finset.sum_singleton]
    dsimp [p, q, wAlg]; norm_num
  have hmaxAlg : IsMaxOn
      (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.val < 2),
        min (q i) (truncatedLpMarginal 2 p w i))
      {w | IsSymmPairWeightMatrix w} wAlg := by
    intro w _
    change (∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.val < 2),
        min (q i) (truncatedLpMarginal 2 p w i)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.val < 2),
        min (q i) (truncatedLpMarginal 2 p wAlg i)
    rw [hval_pref, hfilt_lt2, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    refine (add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq ?_
    dsimp [q]; norm_num
  have hfull_val : (∑ i : Fin 3, min (q i) (truncatedLpMarginal 2 p wAlg i)) = 7 / 8 := by
    rw [truncatedLpObjective_split 2 p q wAlg, hval_pref, hfilt2, Finset.sum_singleton]
    have hgt2 : (Finset.univ.filter fun j : Fin 3 ↦ (2 : Fin 3) < j) = ∅ := by decide
    rw [hgt2, Finset.sum_empty]; dsimp [p, q]; norm_num
  obtain ⟨htp, hacc_ge⟩ := truncatedLp_algorithm_acceptProb_ge 2 hp hq hwAlg hmaxAlg
  rw [hopt1, hpen] at hacc_ge
  exact ⟨p, q, wAlg, hp, hq, hpq, hsort, hopt1, hpen, hwAlg, hmaxAlg, hfull_val, htp,
    by linarith⟩

end TruncatedLP

end Papers.arxiv_2410_18234
