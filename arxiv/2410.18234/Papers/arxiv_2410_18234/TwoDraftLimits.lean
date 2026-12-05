module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Khisti, M. Reza Ebrahimi, Hassan
   Dbouk, Arash Behboodi, Roland Memisevic, Christos Louizos, "Multi-Draft Speculative Sampling:
   Canonical Decomposition and Theoretical Limits", arXiv:2410.18234 (v1),
   https://arxiv.org/abs/2410.18234. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18234.CanonicalDecomposition
public import Papers.arxiv_2410_18234.PairwiseElimination

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Analytical Limits for Two-Draft Speculative Sampling (`arXiv:2410.18234v1`)

This module formalizes the two-draft unit-acceptance characterization, binary and ternary examples,
coordinate Fourier--Motzkin linear-program elimination, closed-form optimal acceptance probability,
and exact ternary acceptance curves of Ashish Khisti, M. Reza Ebrahimi, Hassan Dbouk, Arash
Behboodi, Roland Memisevic, and Christos Louizos, *Multi-Draft Speculative Sampling: Canonical
Decomposition and Theoretical Limits* (`arXiv:2410.18234v1`):

1. **Unit-acceptance characterization for `K = 2` drafts and `K = 1` contrast** (Section 3, Theorem
   `\ref{thm:conj}`, Eq. `\eqref{eq:conj}`): `optimalSelectionAcceptProb (iidDraftDist 2 p) q = 1`
   holds iff some symmetric pairwise flow achieves outflow `q`, iff
   `(∑ x ∈ S, p x)^2 ≤ ∑ x ∈ S, q x` for every `S ⊆ Ω`, whereas `K = 1` achieves unit acceptance
   iff `p = q`.
2. **Binary and ternary examples** (Section 3 Example 1 and Appendix C Example `\ref{ex:twoalph}`):
   on `Fin 2`, two-draft unit acceptance reduces to `p 0 ^ 2 ≤ q 0 ∧ p 1 ^ 2 ≤ q 1` (giving
   `1/4 ≤ q 0 ≤ 3/4` for uniform `p = (1/2, 1/2)`, versus `q = (1/2, 1/2)` for `K = 1`); on `Fin 3`,
   the equality system `\eqref{eq:lin-eq}`, the relaxed system `\eqref{eq:lin-ineq}`, the augmented
   system `\eqref{eq:augment}`, and the eliminated subset bounds are pairwise equivalent.
3. **Coordinate Fourier--Motzkin elimination and closed-form `K = 2` optimal acceptance**
   (Appendix E Coordinate-Elimination Lemma `\eqref{eq:z-bnd}`--`\eqref{eq:t-bnd-2}`, Theorem
   `\ref{thm:opt}` Eq. `\eqref{eq:opt}`, and Remark `\ref{rem:conj2}` Eq. `\eqref{eq:opt_old}` for
   `K = 2`): exact equivalence after eliminating coordinates `t_i` (`i ∈ A`), full elimination at
   `A = Finset.univ`, closed-form formula `min_{S ⊆ Ω} (∑_{s ∈ S} q_s + (∑_{s ∈ Sᶜ} p_s)^2 +
   2(∑_{s ∈ S} p_s)(∑_{s ∈ Sᶜ} p_s))`, and algebraic rewrite `min_{S ⊆ Ω} (∑_{s ∈ S} q_s -
   (∑_{s ∈ S} p_s)^2 + 1)`.
4. **Exact piecewise-linear acceptance curves on `Fin 3`** (Section 3, Figure `\ref{fig:numerical}`,
   `figures/acc.pdf`): closed-form values and unit-acceptance plateaus for `p = (1/3, 1/3, 1/3)`
   along `q = (1/3, q_2, 2/3 - q_2)` and `q = (1/6, q_2, 5/6 - q_2)`.

## Main declarations

* `Papers.«arxiv-2410.18234».twoDraft_unitAccept_iff_exists_symmPairFlow_eq`,
  `Papers.«arxiv-2410.18234».twoDraft_unitAccept_iff_forall_subset`,
  `Papers.«arxiv-2410.18234».singleDraft_optimalAcceptProb_eq_sum_min`,
  `Papers.«arxiv-2410.18234».singleDraft_unitAccept_iff_eq`.
* `Papers.«arxiv-2410.18234».example1_binary_unitAccept_iff`,
  `Papers.«arxiv-2410.18234».example1_binary_uniform_draft_iff`,
  `Papers.«arxiv-2410.18234».example1_singleDraft_uniform_draft_iff`.
* `Papers.«arxiv-2410.18234».TernaryPairFlowEq`,
  `Papers.«arxiv-2410.18234».TernaryPairFlowRelaxed`,
  `Papers.«arxiv-2410.18234».TernaryPairFlowAugmented`,
  `Papers.«arxiv-2410.18234».example2_ternary_systems_equiv`.
* `Papers.«arxiv-2410.18234».compl_sq_add_two_mul_eq_one_sub_sq`,
  `Papers.«arxiv-2410.18234».appendixECoordElimination_iff`,
  `Papers.«arxiv-2410.18234».appendixECoordElimination_univ_iff`,
  `Papers.«arxiv-2410.18234».appendixE_fmElimination_lp_equiv`,
  `Papers.«arxiv-2410.18234».twoDraft_optimalAcceptProb_eq_inf_subset`,
  `Papers.«arxiv-2410.18234».twoDraft_optimalAcceptProb_eq_inf_sub_sq`.
* `Papers.«arxiv-2410.18234».figure2_left_panel_optimalAcceptProb`,
  `Papers.«arxiv-2410.18234».figure2_right_panel_optimalAcceptProb`.

## Source correspondence

* `iclr2025.tex` (`\label{thm:conj}`, Example 1, `\label{thm:opt}`,
  `\label{rem:conj2}`, `\label{fig:numerical}`, lines 249--320).
* `appendix/thm2_proof.tex` (`\label{ex:twoalph}`, lines 5--31).
* `appendix/thm3_proof.tex`
  (`\eqref{eq:z-bnd}`--`\eqref{eq:t-bnd-2}`, lines 19--130).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2410_18234

open ProbabilityTheory

/-! ### Section 3 Theorem 2: Unit-acceptance characterization for two drafts -/

section UnitAcceptanceTwoDrafts

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Under two i.i.d. drafts from `p` targeting `q`, the optimal multi-draft selection acceptance
probability equals `1` if and only if there exists a symmetric pairwise flow `α` for `p` whose
induced outflow distribution equals `q`. -/
theorem twoDraft_unitAccept_iff_exists_symmPairFlow_eq
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist 2 p) q = 1 ↔
      ∃ α : Ω → Ω → ℝ, IsSymmPairFlow p α ∧ symmPairOutflow p α = q :=
  (optimalSelectionAcceptProb_eq_one_iff_exists_marginal_eq
    (isProbDist_iidDraftDist 2 hp) hq).trans
    (exists_isImportanceWeightedKernel_marginal_eq_iff hp)

/-- Under two i.i.d. drafts from `p` targeting `q`, the optimal multi-draft selection acceptance
probability equals `1` if and only if `(∑ x ∈ S, p x)^2 ≤ ∑ x ∈ S, q x` holds for every subset
`S ⊆ Ω`. -/
theorem twoDraft_unitAccept_iff_forall_subset
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist 2 p) q = 1 ↔
      ∀ S : Finset Ω, (∑ x ∈ S, p x) ^ 2 ≤ ∑ x ∈ S, q x :=
  (twoDraft_unitAccept_iff_exists_symmPairFlow_eq hp hq).trans (appendixCLemma2_iff hp hq)

private lemma singleDraft_importanceWeighted_apply
    {β : (Fin 1 → Ω) → Ω → ℝ} (hβ : IsImportanceWeightedKernel β) (x : Fin 1 → Ω) (y : Ω) :
    β x y = if y = x 0 then 1 else 0 := by
  rcases (isImportanceWeightedKernel_iff β).mp hβ with ⟨hβ_sel, hβ_supp⟩
  rw [isSelectionKernel_iff] at hβ_sel
  have hzero : ∀ z : Ω, z ≠ x 0 → β x z = 0 := fun z hz ↦
    hβ_supp x z fun him ↦ by
      rcases Finset.mem_image.1 him with ⟨i, _, rfl⟩
      exact hz (congrArg x (Subsingleton.elim i 0))
  by_cases hy : y = x 0
  · subst hy
    rw [ite_eq_left rfl]
    have hsum := (hβ_sel x).sum_eq_one
    rwa [Finset.sum_eq_single (x 0) (fun z _ hz ↦ hzero z hz)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))] at hsum
  · rw [ite_eq_right hy]
    exact hzero y hy

private lemma singleDraft_importanceMarginal_eq (p : Ω → ℝ)
    {β : (Fin 1 → Ω) → Ω → ℝ} (hβ : IsImportanceWeightedKernel β) :
    importanceMarginal (iidDraftDist 1 p) β = p := by
  let e : (Fin 1 → Ω) ≃ Ω :=
    { toFun := fun x ↦ x 0
      invFun := fun z _ ↦ z
      left_inv := fun x ↦ funext fun i ↦ congrArg x (Subsingleton.elim 0 i)
      right_inv := fun _ ↦ rfl }
  ext y
  rw [importanceMarginal_apply]
  simp_rw [singleDraft_importanceWeighted_apply hβ]
  rw [Fintype.sum_equiv e (fun x ↦ iidDraftDist 1 p x * if y = x 0 then 1 else 0)
    (fun z ↦ p z * if y = z then 1 else 0) (fun x ↦ by simp [e, iidDraftDist_apply])]
  simp [mul_ite, Finset.sum_ite_eq, Finset.mem_univ]

/-- For a single draft (`K = 1`) drawn from `p` targeting `q`, the optimal selection acceptance
probability equals `∑ y : Ω, min (p y) (q y)`. -/
theorem singleDraft_optimalAcceptProb_eq_sum_min
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist 1 p) q = ∑ y : Ω, min (p y) (q y) := by
  obtain ⟨βStar, hβ_mem, _, _, _, himp⟩ :=
    canonicalDecomposition_iid_attains_optimal (K := 1) hp hq
  rw [← himp, importanceAcceptProb_apply, singleDraft_importanceMarginal_eq p hβ_mem]
  exact Finset.sum_congr rfl fun y _ ↦ min_comm (q y) (p y)

/-- For a single draft (`K = 1`) drawn from `p` targeting `q`, the optimal selection acceptance
probability equals `1` if and only if `p = q`. -/
theorem singleDraft_unitAccept_iff_eq
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist 1 p) q = 1 ↔ p = q := by
  rw [singleDraft_optimalAcceptProb_eq_sum_min hp hq, ← speculativeAcceptRate_eq_sum_min hp hq]
  exact speculativeAcceptRate_eq_one_iff hp hq

end UnitAcceptanceTwoDrafts

/-! ### Section 3 Example 1 and Appendix C Example 2 (`\label{ex:twoalph}`) -/

section Examples

private lemma finset_fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])

/-- On a binary alphabet `Fin 2`, two i.i.d. drafts from `p` targeting `q` achieve optimal
acceptance probability `1` if and only if `p 0 ^ 2 ≤ q 0` and `p 1 ^ 2 ≤ q 1`. -/
theorem example1_binary_unitAccept_iff
    {p q : Fin 2 → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist 2 p) q = 1 ↔ p 0 ^ 2 ≤ q 0 ∧ p 1 ^ 2 ≤ q 1 := by
  rw [twoDraft_unitAccept_iff_forall_subset hp hq]
  refine ⟨fun h ↦ ⟨by simpa using h {0}, by simpa using h {1}⟩, ?_⟩
  rintro ⟨h0, h1⟩ S
  rcases finset_fin2_cases S with rfl | rfl | rfl | rfl
  · simp
  · simpa using h0
  · simpa using h1
  · rw [hp.sum_eq_one, hq.sum_eq_one, one_pow]

/-- On a binary alphabet `Fin 2` with uniform draft distribution `p = (1/2, 1/2)`, two i.i.d.
drafts achieve optimal acceptance probability `1` if and only if `1 / 4 ≤ q 0 ≤ 3 / 4`. -/
theorem example1_binary_uniform_draft_iff
    {q : Fin 2 → ℝ} (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) q = 1 ↔
      (1 / 4 : ℝ) ≤ q 0 ∧ q 0 ≤ 3 / 4 := by
  have hp : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
  rw [example1_binary_unitAccept_iff hp hq]
  have hq1 : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.sum_eq_one
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- On a binary alphabet `Fin 2` with uniform draft distribution `p = (1/2, 1/2)`, a single draft
(`K = 1`) achieves optimal acceptance probability `1` if and only if `q 0 = 1 / 2` and
`q 1 = 1 / 2`. -/
theorem example1_singleDraft_uniform_draft_iff
    {q : Fin 2 → ℝ} (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist 1 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) q = 1 ↔
      q 0 = 1 / 2 ∧ q 1 = 1 / 2 := by
  have hp : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
  rw [singleDraft_unitAccept_iff_eq hp hq]
  constructor
  · intro heq
    exact ⟨(congr_fun heq 0).symm, (congr_fun heq 1).symm⟩
  · rintro ⟨hq0, hq1⟩
    ext i
    fin_cases i
    · exact hq0.symm
    · exact hq1.symm

/-- Exact marginal equality linear system on `Fin 3`: `α` is a symmetric pairwise flow for `p`
satisfying `q i = symmPairOutflow p α i` for each `i : Fin 3`. -/
def TernaryPairFlowEq (p q : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) : Prop :=
  IsSymmPairFlow p α ∧ ∀ i : Fin 3, q i = symmPairOutflow p α i

lemma ternaryPairFlowEq_def (p q : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) :
    TernaryPairFlowEq p q α = (IsSymmPairFlow p α ∧ ∀ i : Fin 3, q i = symmPairOutflow p α i) :=
  rfl

@[simp, grind =]
lemma ternaryPairFlowEq_iff (p q : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) :
    TernaryPairFlowEq p q α ↔ IsSymmPairFlow p α ∧ ∀ i : Fin 3, q i = symmPairOutflow p α i :=
  Iff.rfl

/-- Relaxed marginal inequality system on `Fin 3`: `α` is a symmetric pairwise flow for `p`
satisfying `symmPairOutflow p α i ≤ q i` for each `i : Fin 3`. -/
def TernaryPairFlowRelaxed (p q : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) : Prop :=
  IsSymmPairFlow p α ∧ ∀ i : Fin 3, symmPairOutflow p α i ≤ q i

lemma ternaryPairFlowRelaxed_def (p q : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) :
    TernaryPairFlowRelaxed p q α =
      (IsSymmPairFlow p α ∧ ∀ i : Fin 3, symmPairOutflow p α i ≤ q i) :=
  rfl

@[simp, grind =]
lemma ternaryPairFlowRelaxed_iff (p q : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) :
    TernaryPairFlowRelaxed p q α ↔
      IsSymmPairFlow p α ∧ ∀ i : Fin 3, symmPairOutflow p α i ≤ q i :=
  Iff.rfl

/-- Augmented inequality system on `Fin 3`: `α` satisfies `TernaryPairFlowRelaxed p q α` together
with all pairwise sum inequalities `(p i + p j)^2 + ∑ k ∈ (univ.erase i).erase j, (α i k + α j k) ≤
q i + q j` for distinct `i ≠ j`. -/
def TernaryPairFlowAugmented (p q : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) : Prop :=
  TernaryPairFlowRelaxed p q α ∧
    ∀ i j : Fin 3, i ≠ j →
      (p i + p j) ^ 2 + ∑ k ∈ (Finset.univ.erase i).erase j, (α i k + α j k) ≤ q i + q j

lemma ternaryPairFlowAugmented_def (p q : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) :
    TernaryPairFlowAugmented p q α =
      (TernaryPairFlowRelaxed p q α ∧
        ∀ i j : Fin 3, i ≠ j →
          (p i + p j) ^ 2 + ∑ k ∈ (Finset.univ.erase i).erase j, (α i k + α j k) ≤ q i + q j) :=
  rfl

@[simp, grind =]
lemma ternaryPairFlowAugmented_iff (p q : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) :
    TernaryPairFlowAugmented p q α ↔
      TernaryPairFlowRelaxed p q α ∧
        ∀ i j : Fin 3, i ≠ j →
          (p i + p j) ^ 2 + ∑ k ∈ (Finset.univ.erase i).erase j, (α i k + α j k) ≤ q i + q j :=
  Iff.rfl

private lemma finset_fin3_cases (S : Finset (Fin 3)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
      S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 3) ∈ S <;>
    by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (by ext i; fin_cases i <;> simp [h0, h1, h2])))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext i; fin_cases i <;> simp [h0, h1, h2])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext i; fin_cases i <;> simp [h0, h1, h2]))))))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2]))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext i; fin_cases i <;> simp [h0, h1, h2])))))))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2]))))
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])

/-- On `Fin 3`, feasibility of the equality system `TernaryPairFlowEq`, the relaxed inequality
system `TernaryPairFlowRelaxed`, the augmented inequality system `TernaryPairFlowAugmented`, and the
pairwise-eliminated bounds `(∀ i, p i ^ 2 ≤ q i) ∧ (∀ i ≠ j, (p i + p j)^2 ≤ q i + q j)` are all
mutually equivalent when `p` and `q` are probability distributions. -/
theorem example2_ternary_systems_equiv
    {p q : Fin 3 → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    ((∃ α, TernaryPairFlowEq p q α) ↔ (∃ α, TernaryPairFlowRelaxed p q α)) ∧
    ((∃ α, TernaryPairFlowRelaxed p q α) ↔ (∃ α, TernaryPairFlowAugmented p q α)) ∧
    ((∃ α, TernaryPairFlowAugmented p q α) ↔
      (∀ i : Fin 3, p i ^ 2 ≤ q i) ∧ (∀ i j : Fin 3, i ≠ j → (p i + p j) ^ 2 ≤ q i + q j)) := by
  have h_eq_rel : (∃ α, TernaryPairFlowEq p q α) ↔ (∃ α, TernaryPairFlowRelaxed p q α) := by
    refine exists_congr fun α ↦ ?_
    rw [ternaryPairFlowEq_iff, ternaryPairFlowRelaxed_iff]
    refine and_congr_right fun hα ↦ ?_
    simp_rw [eq_comm (a := q _)]
    exact symmPairOutflow_eq_iff_le hp hq hα
  have h_rel_aug :
      (∃ α, TernaryPairFlowRelaxed p q α) ↔ (∃ α, TernaryPairFlowAugmented p q α) := by
    refine ⟨fun ⟨α, hrel⟩ ↦ ⟨α, (ternaryPairFlowAugmented_iff p q α).2 ⟨hrel, fun i j hij ↦ ?_⟩⟩,
      fun ⟨α, haug⟩ ↦ ⟨α, ((ternaryPairFlowAugmented_iff p q α).1 haug).1⟩⟩
    rcases (ternaryPairFlowRelaxed_iff p q α).1 hrel with ⟨hα, hle⟩
    have hi := hle i
    have hj := hle j
    rw [symmPairOutflow_apply] at hi hj
    have hij_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    have hji_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩
    have hi_sp := (Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ α i k) hij_mem).symm
    have hj_sp := (Finset.add_sum_erase (Finset.univ.erase j) (fun k ↦ α j k) hji_mem).symm
    have herase_comm : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
      ext x; simp only [Finset.mem_erase]; tauto
    rw [herase_comm] at hj_sp
    rw [hi_sp] at hi
    rw [hj_sp] at hj
    have hsum_add : (∑ k ∈ (Finset.univ.erase i).erase j, α i k) +
        (∑ k ∈ (Finset.univ.erase i).erase j, α j k) =
        ∑ k ∈ (Finset.univ.erase i).erase j, (α i k + α j k) := Finset.sum_add_distrib.symm
    linarith [(isSymmPairFlow_iff p α).1 hα |>.2 i j hij,
      show (p i + p j) ^ 2 = p i ^ 2 + 2 * p i * p j + p j ^ 2 by ring]
  have h_aug_cond :
      (∃ α, TernaryPairFlowAugmented p q α) ↔
        (∀ i : Fin 3, p i ^ 2 ≤ q i) ∧ (∀ i j : Fin 3, i ≠ j → (p i + p j) ^ 2 ≤ q i + q j) := by
    constructor
    · rintro ⟨α, haug⟩
      rcases (ternaryPairFlowAugmented_iff p q α).1 haug with ⟨hrel, hpair⟩
      rcases (ternaryPairFlowRelaxed_iff p q α).1 hrel with ⟨hα, hle⟩
      have hα_nn := ((isSymmPairFlow_iff p α).1 hα).1
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hi := hle i
        rw [symmPairOutflow_apply] at hi
        linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ.erase i) ↦ hα_nn i k]
      · linarith [hpair i j hij, Finset.sum_nonneg fun k (_ : k ∈ (Finset.univ.erase i).erase j) ↦
          add_nonneg (hα_nn i k) (hα_nn j k)]
    · rintro ⟨h1, h2⟩
      have hsub : ∀ S : Finset (Fin 3), (∑ s ∈ S, p s) ^ 2 ≤ ∑ s ∈ S, q s := fun S ↦ by
        rcases finset_fin3_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · simpa using h1 0
        · simpa using h1 1
        · simpa using h1 2
        · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
          exact h2 0 1 (by decide)
        · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
          exact h2 0 2 (by decide)
        · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
          exact h2 1 2 (by decide)
        · rw [hp.sum_eq_one, hq.sum_eq_one, one_pow]
      obtain ⟨α, hα, heq⟩ := (appendixCLemma2_iff hp hq).2 hsub
      exact h_rel_aug.1 ⟨α, (ternaryPairFlowRelaxed_iff p q α).2 ⟨hα, fun i ↦ (congr_fun heq i).le⟩⟩
  exact ⟨h_eq_rel, h_rel_aug, h_aug_cond⟩

end Examples

/-! ### Appendix E Coordinate-Elimination Lemma, Theorem 3, and Remark 2 (`K = 2`) -/

section CoordinateEliminationAndTheorem3

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- For any probability distribution `p` on `Ω` and subset `U ⊆ Ω`, the quadratic complement term
`(∑ u ∈ Uᶜ, p u)^2 + 2 * (∑ u ∈ U, p u) * (∑ u ∈ Uᶜ, p u)` equals `1 - (∑ u ∈ U, p u)^2`. -/
lemma compl_sq_add_two_mul_eq_one_sub_sq {p : Ω → ℝ} (hp : IsProbDist p) (U : Finset Ω) :
    (∑ u ∈ Uᶜ, p u) ^ 2 + 2 * (∑ u ∈ U, p u) * (∑ u ∈ Uᶜ, p u) =
      1 - (∑ u ∈ U, p u) ^ 2 := by
  have hc : ∑ u ∈ Uᶜ, p u = 1 - ∑ u ∈ U, p u :=
    eq_sub_of_add_eq' ((Finset.sum_add_sum_compl U p).trans hp.sum_eq_one)
  rw [hc]
  ring

private lemma sq_add_two_mul_compl_eq_one_sub_compl_sq {p : Ω → ℝ} (hp : IsProbDist p)
    (W : Finset Ω) :
    (∑ v ∈ W, p v) ^ 2 + 2 * (∑ v ∈ W, p v) * (∑ u ∈ Wᶜ, p u) =
      1 - (∑ u ∈ Wᶜ, p u) ^ 2 := by
  have hc : ∑ u ∈ Wᶜ, p u = 1 - ∑ v ∈ W, p v :=
    eq_sub_of_add_eq' ((Finset.sum_add_sum_compl W p).trans hp.sum_eq_one)
  rw [hc]
  ring

private lemma exists_between_finsets {ι κ : Type*} (L : Finset ι) (U : Finset κ)
    (lo : ι → ℝ) (hi : κ → ℝ) (hL : L.Nonempty)
    (hle : ∀ i ∈ L, ∀ j ∈ U, lo i ≤ hi j) :
    ∃ x : ℝ, (∀ i ∈ L, lo i ≤ x) ∧ ∀ j ∈ U, x ≤ hi j :=
  ⟨L.sup' hL lo, fun _ hiL ↦ Finset.le_sup' lo hiL,
    fun j hjU ↦ (Finset.sup'_le hL lo) fun i hiL ↦ hle i hiL j hjU⟩

private lemma sum_sq_quad_ineq {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i)
    (S V₀ W₀ : Finset Ω) (j : Ω)
    (hSV : Disjoint S V₀) (hSW : Disjoint S W₀)
    (hjS : j ∉ S) (hjV : j ∉ V₀) (hjW : j ∉ W₀) :
    (∑ i ∈ S ∪ insert j V₀, p i) ^ 2 + (∑ i ∈ (insert j W₀)ᶜ, p i) ^ 2 ≤
      (∑ i ∈ S ∪ (V₀ \ W₀), p i) ^ 2 + (∑ i ∈ (W₀ \ V₀)ᶜ, p i) ^ 2 := by
  let U := V₀ ∩ W₀
  let V₁ := V₀ \ W₀
  let W₁ := W₀ \ V₀
  let a : ℝ := ∑ i ∈ S ∪ V₁, p i
  let b : ℝ := ∑ i ∈ (insert j W₀)ᶜ, p i
  let δ : ℝ := (∑ i ∈ U, p i) + p j
  have hjU : j ∉ U := fun h ↦ hjV (Finset.mem_inter.1 h).1
  have hdisj1 : Disjoint (S ∪ V₁) (insert j U) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_insert.1 hx2 with rfl | hxU
    · rcases Finset.mem_union.1 hx1 with hxS | hxV₁
      · exact hjS hxS
      · exact hjV (Finset.mem_sdiff.1 hxV₁).1
    · rcases Finset.mem_union.1 hx1 with hxS | hxV₁
      · exact Finset.disjoint_left.1 hSV hxS (Finset.mem_inter.1 hxU).1
      · exact (Finset.mem_sdiff.1 hxV₁).2 (Finset.mem_inter.1 hxU).2
  have hunion1 : S ∪ insert j V₀ = (S ∪ V₁) ∪ insert j U := by
    ext x
    simp only [V₁, U, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hsum1 : ∑ i ∈ S ∪ insert j V₀, p i = a + δ := by
    rw [hunion1, Finset.sum_union hdisj1, Finset.sum_insert hjU, add_comm (p j)]
  have hdisj2 : Disjoint (insert j W₀)ᶜ (insert j U) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hx1
    rcases Finset.mem_insert.1 hx2 with rfl | hxU
    · exact hx1.1 rfl
    · exact hx1.2 (Finset.mem_inter.1 hxU).2
  have hunion2 : W₁ᶜ = (insert j W₀)ᶜ ∪ insert j U := by
    ext x
    simp only [W₁, U, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_inter]
    by_cases hxj : x = j
    · subst hxj; simp [hjW]
    · tauto
  have hsum2 : ∑ i ∈ W₁ᶜ, p i = b + δ := by
    rw [hunion2, Finset.sum_union hdisj2, Finset.sum_insert hjU, add_comm (p j)]
  have hab : a ≤ b := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun x _ _ ↦ hp x)
    simp only [Finset.mem_compl, Finset.mem_insert, not_or]
    rcases Finset.mem_union.1 hx with hxS | hxV₁
    · exact ⟨fun h ↦ hjS (h ▸ hxS), fun h ↦ Finset.disjoint_left.1 hSW hxS h⟩
    · exact ⟨fun h ↦ hjV (h ▸ (Finset.mem_sdiff.1 hxV₁).1), (Finset.mem_sdiff.1 hxV₁).2⟩
  have hδ : 0 ≤ δ := add_nonneg (Finset.sum_nonneg fun x _ ↦ hp x) (hp j)
  rw [hsum1, hsum2]
  change (a + δ) ^ 2 + b ^ 2 ≤ a ^ 2 + (b + δ) ^ 2
  nlinarith

private lemma fourierMotzkin_coordElim_step {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i)
    (A₀ : Finset Ω) (j : Ω) (hjA₀ : j ∉ A₀) (z : ℝ) (t_rem : Ω → ℝ)
    (ht_z : ∀ S ⊆ insert j A₀, ∀ V ⊆ (insert j A₀)ᶜ,
      z ≤ (∑ i ∈ S, q i) + (∑ i ∈ V, t_rem i) + 1 - (∑ i ∈ S ∪ V, p i) ^ 2)
    (ht_W : ∀ W ⊆ (insert j A₀)ᶜ, ∑ i ∈ W, t_rem i ≤ 1 - (∑ i ∈ Wᶜ, p i) ^ 2)
    (ht_q : ∀ i ∈ (insert j A₀)ᶜ, t_rem i ≤ q i) :
    ∃ x : ℝ,
      let t_rem' : Ω → ℝ := fun i ↦ if i = j then x else t_rem i
      (∀ S ⊆ A₀, ∀ V ⊆ A₀ᶜ,
        z ≤ (∑ i ∈ S, q i) + (∑ i ∈ V, t_rem' i) + 1 - (∑ i ∈ S ∪ V, p i) ^ 2) ∧
      (∀ W ⊆ A₀ᶜ, ∑ i ∈ W, t_rem' i ≤ 1 - (∑ i ∈ Wᶜ, p i) ^ 2) ∧
      (∀ i ∈ A₀ᶜ, t_rem' i ≤ q i) := by
  let B' : Finset Ω := (insert j A₀)ᶜ
  have hB'_eq : B' = A₀ᶜ.erase j := by ext x; simp [B', Finset.mem_erase]
  have hdisj : Disjoint A₀ B' :=
    disjoint_compl_right.mono_right (Finset.compl_subset_compl.2 (Finset.subset_insert j A₀))
  let L : Finset (Finset Ω × Finset Ω) := A₀.powerset ×ˢ B'.powerset
  let U : Finset (Option (Finset Ω)) :=
    insert none (B'.powerset.map ⟨some, Option.some_injective _⟩)
  let lo : Finset Ω × Finset Ω → ℝ := fun ⟨S, V₀⟩ ↦
    z - (∑ i ∈ S, q i) - (∑ i ∈ V₀, t_rem i) - (1 - (∑ i ∈ S ∪ insert j V₀, p i) ^ 2)
  let hi : Option (Finset Ω) → ℝ
    | none => q j
    | some W₀ => 1 - (∑ i ∈ (insert j W₀)ᶜ, p i) ^ 2 - (∑ i ∈ W₀, t_rem i)
  have hLU : ∀ pL ∈ L, ∀ u ∈ U, lo pL ≤ hi u := by
    rintro ⟨S, V₀⟩ hpL u hu
    have hSA : S ⊆ A₀ := Finset.mem_powerset.1 (Finset.mem_product.1 hpL).1
    have hV₀B' : V₀ ⊆ B' := Finset.mem_powerset.1 (Finset.mem_product.1 hpL).2
    have hjS : j ∉ S := fun h ↦ hjA₀ (hSA h)
    have hjV₀ : j ∉ V₀ := fun h ↦ (Finset.mem_compl.1 (hV₀B' h)) (Finset.mem_insert_self j A₀)
    rcases Finset.mem_insert.1 hu with rfl | hu'
    · have hz := ht_z (insert j S) (Finset.insert_subset_insert j hSA) V₀ hV₀B'
      have hunion_eq : insert j S ∪ V₀ = S ∪ insert j V₀ := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [Finset.sum_insert hjS, hunion_eq] at hz
      dsimp only [lo, hi]
      linarith
    · obtain ⟨W₀, hW₀, rfl⟩ := Finset.mem_map.1 hu'
      have hW₀B' : W₀ ⊆ B' := Finset.mem_powerset.1 hW₀
      have hjW₀ : j ∉ W₀ := fun h ↦ (Finset.mem_compl.1 (hW₀B' h)) (Finset.mem_insert_self j A₀)
      have hz := ht_z S (hSA.trans (Finset.subset_insert j A₀)) (V₀ \ W₀)
        (Finset.sdiff_subset.trans hV₀B')
      have hW := ht_W (W₀ \ V₀) (Finset.sdiff_subset.trans hW₀B')
      have hquad := sum_sq_quad_ineq hp S V₀ W₀ j (hdisj.mono hSA hV₀B')
        (hdisj.mono hSA hW₀B') hjS hjV₀ hjW₀
      have hV₀_sp : ∑ i ∈ V₀, t_rem i = (∑ i ∈ V₀ \ W₀, t_rem i) + ∑ i ∈ V₀ ∩ W₀, t_rem i := by
        have hs : V₀ \ (V₀ ∩ W₀) = V₀ \ W₀ := by ext x; simp
        rw [← hs, Finset.sum_sdiff Finset.inter_subset_left]
      have hW₀_sp : ∑ i ∈ W₀, t_rem i = (∑ i ∈ W₀ \ V₀, t_rem i) + ∑ i ∈ V₀ ∩ W₀, t_rem i := by
        have hs : W₀ \ (V₀ ∩ W₀) = W₀ \ V₀ := by ext x; simp
        rw [← hs, Finset.sum_sdiff Finset.inter_subset_right]
      simp only [lo, hi, Function.Embedding.coeFn_mk]
      change z - (∑ i ∈ S, q i) - (∑ i ∈ V₀, t_rem i) -
          (1 - (∑ i ∈ S ∪ insert j V₀, p i) ^ 2) ≤
        1 - (∑ i ∈ (insert j W₀)ᶜ, p i) ^ 2 - (∑ i ∈ W₀, t_rem i)
      linarith
  have hL_ne : L.Nonempty := ⟨(∅, ∅), Finset.mem_product.2
    ⟨Finset.mem_powerset.2 (Finset.empty_subset _), Finset.mem_powerset.2 (Finset.empty_subset _)⟩⟩
  obtain ⟨x, hxL, hxU⟩ := exists_between_finsets L U lo hi hL_ne hLU
  let t_rem' : Ω → ℝ := fun i ↦ if i = j then x else t_rem i
  have hsum_mem : ∀ W : Finset Ω, j ∈ W → ∑ i ∈ W, t_rem' i = x + ∑ i ∈ W.erase j, t_rem i := by
    intro W hjW
    have hcongr : ∑ i ∈ W.erase j, t_rem' i = ∑ i ∈ W.erase j, t_rem i :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
    rw [← Finset.insert_erase hjW, Finset.sum_insert (Finset.notMem_erase j W), hcongr]
    simp [t_rem']
  have hsum_notMem : ∀ W : Finset Ω, j ∉ W → ∑ i ∈ W, t_rem' i = ∑ i ∈ W, t_rem i :=
    fun W hjW ↦ Finset.sum_congr rfl fun i hi ↦
      ite_eq_right fun (h : i = j) ↦ hjW (by rwa [← h])
  refine ⟨x, fun S hSA V hVB ↦ ?_, fun W hWB ↦ ?_, fun i hiB ↦ ?_⟩
  · by_cases hjV : j ∈ V
    · have hV₀B' : V.erase j ⊆ B' := hB'_eq ▸ Finset.erase_subset_erase j hVB
      have hle := hxL (S, V.erase j)
        (Finset.mem_product.2 ⟨Finset.mem_powerset.2 hSA, Finset.mem_powerset.2 hV₀B'⟩)
      rw [hsum_mem V hjV]
      change z ≤ (∑ i ∈ S, q i) + (x + ∑ i ∈ V.erase j, t_rem i) + 1 - (∑ i ∈ S ∪ V, p i) ^ 2
      have hSV : S ∪ V = S ∪ insert j (V.erase j) := by rw [Finset.insert_erase hjV]
      rw [hSV]
      dsimp only [lo] at hle
      linarith
    · have hVB' : V ⊆ B' := fun i hiV ↦ by
        rw [hB'_eq]; exact Finset.mem_erase.2 ⟨fun h ↦ hjV (h ▸ hiV), hVB hiV⟩
      rw [hsum_notMem V hjV]
      exact ht_z S (hSA.trans (Finset.subset_insert j A₀)) V hVB'
  · by_cases hjW : j ∈ W
    · have hW₀B' : W.erase j ⊆ B' := hB'_eq ▸ Finset.erase_subset_erase j hWB
      have hle := hxU (some (W.erase j))
        (Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨W.erase j, Finset.mem_powerset.2 hW₀B', rfl⟩))
      rw [hsum_mem W hjW]
      change x + ∑ i ∈ W.erase j, t_rem i ≤ 1 - (∑ i ∈ Wᶜ, p i) ^ 2
      have hWc : Wᶜ = (insert j (W.erase j))ᶜ := by rw [Finset.insert_erase hjW]
      rw [hWc]
      dsimp only [hi] at hle
      linarith
    · have hWB' : W ⊆ B' := fun i hiW ↦ by
        rw [hB'_eq]; exact Finset.mem_erase.2 ⟨fun h ↦ hjW (h ▸ hiW), hWB hiW⟩
      rw [hsum_notMem W hjW]
      exact ht_W W hWB'
  · by_cases hij : i = j
    · subst hij
      simpa [t_rem', hi] using hxU none (Finset.mem_insert_self _ _)
    · have hiB' : i ∈ B' := by rw [hB'_eq]; exact Finset.mem_erase.2 ⟨hij, hiB⟩
      simpa [t_rem', hij] using ht_q i hiB'

/-- Coordinate Fourier--Motzkin elimination invariant for the two-draft acceptance linear program:
given a probability distribution `p`, upper-bound vector `q`, eliminated coordinate set
`A : Finset Ω`, remaining coordinate assignment `t_rem : Ω → ℝ`, and objective threshold `z : ℝ`,
there exists a full vector `t : Ω → ℝ` agreeing with `t_rem` outside `A` such that `z ≤ ∑ i, t i`,
`∀ i, t i ≤ q i`, and `∀ S, ∑ i ∈ S, t i ≤ (∑ i ∈ S, p i)^2 +
2 * (∑ i ∈ S, p i) * (∑ j ∈ Sᶜ, p j)` if and only if
(1) `z ≤ (∑ s ∈ S, q s) + (∑ v ∈ V, t_rem v) + (∑ u ∈ (S ∪ V)ᶜ, p u)^2 +
2 * (∑ u ∈ S ∪ V, p u) * (∑ u ∈ (S ∪ V)ᶜ, p u)` for all `S ⊆ A` and `V ⊆ Aᶜ`,
(2) `∑ v ∈ W, t_rem v ≤ (∑ v ∈ W, p v)^2 + 2 * (∑ v ∈ W, p v) * (∑ u ∈ Wᶜ, p u)` for all `W ⊆ Aᶜ`,
and (3) `t_rem j ≤ q j` for all `j ∈ Aᶜ`. -/
theorem appendixECoordElimination_iff
    {p q : Ω → ℝ} (hp : IsProbDist p) (A : Finset Ω) (t_rem : Ω → ℝ) (z : ℝ) :
    (∃ t : Ω → ℝ,
      (∀ j ∉ A, t j = t_rem j) ∧
      z ≤ ∑ i : Ω, t i ∧
      (∀ i : Ω, t i ≤ q i) ∧
      ∀ S : Finset Ω,
        ∑ i ∈ S, t i ≤ (∑ i ∈ S, p i) ^ 2 + 2 * (∑ i ∈ S, p i) * (∑ j ∈ Sᶜ, p j)) ↔
      (∀ S ⊆ A, ∀ V ⊆ Aᶜ,
        z ≤ (∑ s ∈ S, q s) + (∑ v ∈ V, t_rem v) + (∑ u ∈ (S ∪ V)ᶜ, p u) ^ 2 +
          2 * (∑ u ∈ S ∪ V, p u) * (∑ u ∈ (S ∪ V)ᶜ, p u)) ∧
      (∀ W ⊆ Aᶜ,
        ∑ v ∈ W, t_rem v ≤ (∑ v ∈ W, p v) ^ 2 + 2 * (∑ v ∈ W, p v) * (∑ u ∈ Wᶜ, p u)) ∧
      (∀ j ∈ Aᶜ, t_rem j ≤ q j) := by
  constructor
  · rintro ⟨t, hagree, hz, htq, htS⟩
    refine ⟨fun S hSA V hVAc ↦ ?_, fun W hWAc ↦ ?_, fun j hjAc ↦ ?_⟩
    · have hdisj : Disjoint S V := disjoint_compl_right.mono hSA hVAc
      have htot : ∑ i : Ω, t i = (∑ s ∈ S, t s) + (∑ v ∈ V, t v) + ∑ u ∈ (S ∪ V)ᶜ, t u := by
        rw [← Finset.sum_union hdisj, Finset.sum_add_sum_compl (S ∪ V) t]
      have hSq : ∑ s ∈ S, t s ≤ ∑ s ∈ S, q s := Finset.sum_le_sum fun s _ ↦ htq s
      have hVt : ∑ v ∈ V, t v = ∑ v ∈ V, t_rem v :=
        Finset.sum_congr rfl fun v hv ↦ hagree v (Finset.mem_compl.1 (hVAc hv))
      have hcompl := htS (S ∪ V)ᶜ
      rw [compl_compl] at hcompl
      have hmul : 2 * (∑ u ∈ (S ∪ V)ᶜ, p u) * (∑ u ∈ S ∪ V, p u) =
          2 * (∑ u ∈ S ∪ V, p u) * (∑ u ∈ (S ∪ V)ᶜ, p u) := by ring
      linarith
    · have hWt : ∑ v ∈ W, t_rem v = ∑ v ∈ W, t v :=
        Finset.sum_congr rfl fun v hv ↦ (hagree v (Finset.mem_compl.1 (hWAc hv))).symm
      rw [hWt]
      exact htS W
    · rw [← hagree j (Finset.mem_compl.1 hjAc)]
      exact htq j
  · induction A using Finset.induction generalizing t_rem with
    | empty =>
      rintro ⟨hz_bnd, hW_bnd, hq_bnd⟩
      refine ⟨t_rem, fun _ _ ↦ rfl, ?_, fun i ↦ hq_bnd i (by simp),
        fun S ↦ hW_bnd S (by simp)⟩
      have hz0 := hz_bnd ∅ (Finset.empty_subset _) Finset.univ (by simp)
      simpa using hz0
    | insert j A₀ hjA₀ ih =>
      rintro ⟨hz_bnd, hW_bnd, hq_bnd⟩
      have hz_alt : ∀ S ⊆ insert j A₀, ∀ V ⊆ (insert j A₀)ᶜ,
          z ≤ (∑ i ∈ S, q i) + (∑ i ∈ V, t_rem i) + 1 - (∑ i ∈ S ∪ V, p i) ^ 2 := by
        intro S hS V hV
        have h1 := hz_bnd S hS V hV
        have h2 := compl_sq_add_two_mul_eq_one_sub_sq hp (S ∪ V)
        linarith
      have hW_alt : ∀ W ⊆ (insert j A₀)ᶜ, ∑ i ∈ W, t_rem i ≤ 1 - (∑ i ∈ Wᶜ, p i) ^ 2 := by
        intro W hW
        exact (hW_bnd W hW).trans_eq (sq_add_two_mul_compl_eq_one_sub_compl_sq hp W)
      obtain ⟨x, hz', hW', hq'⟩ :=
        fourierMotzkin_coordElim_step hp.nonneg A₀ j hjA₀ z t_rem hz_alt hW_alt hq_bnd
      let t_rem' : Ω → ℝ := fun i ↦ if i = j then x else t_rem i
      have hz_back : ∀ S ⊆ A₀, ∀ V ⊆ A₀ᶜ,
          z ≤ (∑ s ∈ S, q s) + (∑ v ∈ V, t_rem' v) + (∑ u ∈ (S ∪ V)ᶜ, p u) ^ 2 +
            2 * (∑ u ∈ S ∪ V, p u) * (∑ u ∈ (S ∪ V)ᶜ, p u) := by
        intro S hS V hV
        have h1 := hz' S hS V hV
        have h2 := compl_sq_add_two_mul_eq_one_sub_sq hp (S ∪ V)
        linarith
      have hW_back : ∀ W ⊆ A₀ᶜ,
          ∑ v ∈ W, t_rem' v ≤ (∑ v ∈ W, p v) ^ 2 + 2 * (∑ v ∈ W, p v) * (∑ u ∈ Wᶜ, p u) := by
        intro W hW
        exact (hW' W hW).trans_eq (sq_add_two_mul_compl_eq_one_sub_compl_sq hp W).symm
      obtain ⟨t, hagree, hz_t, htq, htS⟩ := ih t_rem' ⟨hz_back, hW_back, hq'⟩
      refine ⟨t, fun i hi ↦ ?_, hz_t, htq, htS⟩
      rw [Finset.mem_insert, not_or] at hi
      rw [hagree i hi.2]
      exact ite_eq_right hi.1

/-- Eliminating all coordinate variables (`A = Finset.univ`) from the reduced two-draft linear
program shows that there exists `t : Ω → ℝ` satisfying `z ≤ ∑ i, t i`, `∀ i, t i ≤ q i`, and
`∀ S, ∑ i ∈ S, t i ≤ (∑ i ∈ S, p i)^2 + 2 * (∑ i ∈ S, p i) * (∑ j ∈ Sᶜ, p j)` if and only if
`z ≤ (∑ s ∈ S, q s) + (∑ s ∈ Sᶜ, p s)^2 + 2 * (∑ s ∈ S, p s) * (∑ s ∈ Sᶜ, p s)` holds for every
`S ⊆ Ω`. -/
theorem appendixECoordElimination_univ_iff
    {p q : Ω → ℝ} (hp : IsProbDist p) (z : ℝ) :
    (∃ t : Ω → ℝ,
      z ≤ ∑ i : Ω, t i ∧
      (∀ i : Ω, t i ≤ q i) ∧
      ∀ S : Finset Ω,
        ∑ i ∈ S, t i ≤ (∑ i ∈ S, p i) ^ 2 + 2 * (∑ i ∈ S, p i) * (∑ j ∈ Sᶜ, p j)) ↔
      ∀ S : Finset Ω,
        z ≤ (∑ s ∈ S, q s) + (∑ s ∈ Sᶜ, p s) ^ 2 + 2 * (∑ s ∈ S, p s) * (∑ s ∈ Sᶜ, p s) := by
  have hspec := appendixECoordElimination_iff (q := q) hp Finset.univ (fun _ ↦ 0) z
  simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, true_and,
    Finset.compl_univ, Finset.subset_empty, forall_eq, Finset.sum_empty, add_zero,
    Finset.union_empty, Finset.notMem_empty] at hspec
  rw [hspec]
  refine ⟨fun h S ↦ h.1 S (Finset.subset_univ S), fun h ↦ ⟨fun S _ ↦ h S, by simp⟩⟩

/-- Complete two-stage Fourier--Motzkin linear-program equivalence for two i.i.d. drafts: for any
probability distribution `p`, target function `q`, and threshold `z : ℝ`, some two-draft
importance-weighted kernel `β` achieves `z ≤ importanceAcceptProb (iidDraftDist 2 p) q β` if and
only if `z ≤ (∑ s ∈ S, q s) + (∑ s ∈ Sᶜ, p s)^2 + 2 * (∑ s ∈ S, p s) * (∑ s ∈ Sᶜ, p s)` for every
`S ⊆ Ω`. -/
theorem appendixE_fmElimination_lp_equiv
    {p q : Ω → ℝ} (hp : IsProbDist p) (z : ℝ) :
    (∃ β : (Fin 2 → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel β ∧ z ≤ importanceAcceptProb (iidDraftDist 2 p) q β) ↔
      ∀ S : Finset Ω,
        z ≤ (∑ s ∈ S, q s) + (∑ s ∈ Sᶜ, p s) ^ 2 + 2 * (∑ s ∈ S, p s) * (∑ s ∈ Sᶜ, p s) :=
  (exists_isImportanceWeightedKernel_le_acceptProb_iff hp z).trans
    (appendixECoordElimination_univ_iff hp z)

/-- For two i.i.d. drafts drawn from `p` targeting `q` on a finite alphabet `Ω`, the optimal
multi-draft token-selection acceptance probability equals
`min_{S ⊆ Ω} ((∑ s ∈ S, q s) + (∑ s ∈ Sᶜ, p s)^2 + 2 * (∑ s ∈ S, p s) * (∑ s ∈ Sᶜ, p s))`. -/
theorem twoDraft_optimalAcceptProb_eq_inf_subset
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist 2 p) q =
      Finset.univ.inf' Finset.univ_nonempty fun S ↦
        (∑ s ∈ S, q s) + (∑ s ∈ Sᶜ, p s) ^ 2 + 2 * (∑ s ∈ S, p s) * (∑ s ∈ Sᶜ, p s) := by
  let g : Finset Ω → ℝ := fun S ↦
    (∑ s ∈ S, q s) + (∑ s ∈ Sᶜ, p s) ^ 2 + 2 * (∑ s ∈ S, p s) * (∑ s ∈ Sᶜ, p s)
  let M : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  obtain ⟨βStar, hβ_mem, hβ_max, _, _, himp⟩ :=
    canonicalDecomposition_iid_attains_optimal (K := 2) hp hq
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro S _
    exact (appendixE_fmElimination_lp_equiv hp
      (optimalSelectionAcceptProb (iidDraftDist 2 p) q)).1 ⟨βStar, hβ_mem, himp.symm.le⟩ S
  · obtain ⟨β, hβ, hM_le⟩ := (appendixE_fmElimination_lp_equiv (q := q) hp M).2
      fun S ↦ Finset.inf'_le g (Finset.mem_univ S)
    exact hM_le.trans ((hβ_max hβ).trans_eq himp)

/-- Algebraic reformulation of the optimal two-draft acceptance probability for i.i.d. drafts from
`p` targeting `q`:
`optimalSelectionAcceptProb (iidDraftDist 2 p) q = min_{S ⊆ Ω} ((∑ s ∈ S, q s) -
(∑ s ∈ S, p s)^2 + 1)`. -/
theorem twoDraft_optimalAcceptProb_eq_inf_sub_sq
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist 2 p) q =
      Finset.univ.inf' Finset.univ_nonempty fun S ↦
        (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ 2 + 1 := by
  rw [twoDraft_optimalAcceptProb_eq_inf_subset hp hq]
  congr 1
  ext S
  linarith [compl_sq_add_two_mul_eq_one_sub_sq hp S]

end CoordinateEliminationAndTheorem3

/-! ### Section 3 Figure 2 (`\label{fig:numerical}`, `figures/acc.pdf`) -/

section NumericalCurvesFigure2

/-- On `Fin 3` with uniform proposal `p = (1/3, 1/3, 1/3)` and target family
`q = ![1/3, q₂, 2/3 - q₂]` for `0 ≤ q₂ ≤ 2/3`, `q` is a probability distribution, the optimal
two-draft acceptance probability equals `min 1 (min (q₂ + 8/9) (14/9 - q₂))` (attaining `1` if and
only if `1/9 ≤ q₂ ≤ 5/9`), and single-draft speculative sampling attains `1` if and only if
`q₂ = 1/3`. -/
theorem figure2_left_panel_optimalAcceptProb (q₂ : ℝ) (hq0 : 0 ≤ q₂) (hq2 : q₂ ≤ 2 / 3) :
    let p : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let q : Fin 3 → ℝ := ![1 / 3, q₂, 2 / 3 - q₂]
    IsProbDist q ∧
      optimalSelectionAcceptProb (iidDraftDist 2 p) q =
        min 1 (min (q₂ + 8 / 9) (14 / 9 - q₂)) ∧
      (optimalSelectionAcceptProb (iidDraftDist 2 p) q = 1 ↔
        (1 / 9 : ℝ) ≤ q₂ ∧ q₂ ≤ 5 / 9) ∧
      (optimalSelectionAcceptProb (iidDraftDist 1 p) q = 1 ↔ q₂ = 1 / 3) := by
  let p : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let q : Fin 3 → ℝ := ![1 / 3, q₂, 2 / 3 - q₂]
  have hp : IsProbDist p := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hq : IsProbDist q := isProbDist_iff.mpr ⟨fun i ↦ by
    fin_cases i <;> dsimp [q] <;> linarith, by simp [Fin.sum_univ_three, q]; ring⟩
  have hq0' : q 0 = 1 / 3 := rfl
  have hq1' : q 1 = q₂ := rfl
  have hq2' : q 2 = 2 / 3 - q₂ := rfl
  have hp' : ∀ i : Fin 3, p i = 1 / 3 := fun _ ↦ rfl
  have hopt2 : optimalSelectionAcceptProb (iidDraftDist 2 p) q =
      min 1 (min (q₂ + 8 / 9) (14 / 9 - q₂)) := by
    rw [twoDraft_optimalAcceptProb_eq_inf_sub_sq hp hq]
    have hm1 : min (1 : ℝ) (min (q₂ + 8 / 9) (14 / 9 - q₂)) ≤ 1 := min_le_left _ _
    have hm2 : min (1 : ℝ) (min (q₂ + 8 / 9) (14 / 9 - q₂)) ≤ q₂ + 8 / 9 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : min (1 : ℝ) (min (q₂ + 8 / 9) (14 / 9 - q₂)) ≤ 14 / 9 - q₂ :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hval : ∀ S : Finset (Fin 3),
        min 1 (min (q₂ + 8 / 9) (14 / 9 - q₂)) ≤ (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ 2 + 1 := by
      intro S
      rcases finset_fin3_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp only [Finset.sum_singleton, hq0', hp']; linarith
      · simp only [Finset.sum_singleton, hq1', hp']; linarith
      · simp only [Finset.sum_singleton, hq2', hp']; linarith
      · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        simp only [hq0', hq1', hp']; linarith
      · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        simp only [hq0', hq2', hp']; linarith
      · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        simp only [hq1', hq2', hp']; linarith
      · simp only [Fin.sum_univ_three, hq0', hq1', hq2', hp']; linarith
    refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).2 fun S _ ↦ hval S)
    have h_empty := Finset.inf'_le (fun S : Finset (Fin 3) ↦
      (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ 2 + 1) (Finset.mem_univ (∅ : Finset (Fin 3)))
    have h_1 := Finset.inf'_le (fun S : Finset (Fin 3) ↦
      (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ 2 + 1) (Finset.mem_univ ({1} : Finset (Fin 3)))
    have h_2 := Finset.inf'_le (fun S : Finset (Fin 3) ↦
      (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ 2 + 1) (Finset.mem_univ ({2} : Finset (Fin 3)))
    simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      zero_add, Finset.sum_singleton, hq1', hq2', hp'] at h_empty h_1 h_2
    refine le_min h_empty (le_min ?_ ?_) <;> linarith
  have hplat : optimalSelectionAcceptProb (iidDraftDist 2 p) q = 1 ↔
      (1 / 9 : ℝ) ≤ q₂ ∧ q₂ ≤ 5 / 9 := by
    rw [hopt2]
    constructor
    · intro h1
      have ha : (1 : ℝ) ≤ q₂ + 8 / 9 :=
        h1 ▸ (min_le_right _ _).trans (min_le_left _ _)
      have hb : (1 : ℝ) ≤ 14 / 9 - q₂ :=
        h1 ▸ (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hu⟩
      exact min_eq_left (le_min (by linarith) (by linarith))
  have h1_iff : optimalSelectionAcceptProb (iidDraftDist 1 p) q = 1 ↔ q₂ = 1 / 3 := by
    rw [singleDraft_unitAccept_iff_eq hp hq]
    constructor
    · intro heq; exact (congr_fun heq 1).symm
    · rintro rfl; ext i; fin_cases i <;> norm_num [p, q]
  exact ⟨hq, hopt2, hplat, h1_iff⟩

/-- On `Fin 3` with uniform proposal `p = (1/3, 1/3, 1/3)` and target family
`q = ![1/6, q₂, 5/6 - q₂]` for `0 ≤ q₂ ≤ 5/6`, `q` is a probability distribution, the optimal
two-draft acceptance probability equals `min 1 (min (q₂ + 13/18) (14/9 - q₂))` (attaining `1` if and
only if `5/18 ≤ q₂ ≤ 5/9`), whereas single-draft speculative sampling has acceptance probability
strictly below `1` for every `q₂`. -/
theorem figure2_right_panel_optimalAcceptProb (q₂ : ℝ) (hq0 : 0 ≤ q₂) (hq5 : q₂ ≤ 5 / 6) :
    let p : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let q : Fin 3 → ℝ := ![1 / 6, q₂, 5 / 6 - q₂]
    IsProbDist q ∧
      optimalSelectionAcceptProb (iidDraftDist 2 p) q =
        min 1 (min (q₂ + 13 / 18) (14 / 9 - q₂)) ∧
      (optimalSelectionAcceptProb (iidDraftDist 2 p) q = 1 ↔
        (5 / 18 : ℝ) ≤ q₂ ∧ q₂ ≤ 5 / 9) ∧
      optimalSelectionAcceptProb (iidDraftDist 1 p) q < 1 := by
  let p : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let q : Fin 3 → ℝ := ![1 / 6, q₂, 5 / 6 - q₂]
  have hp : IsProbDist p := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hq : IsProbDist q := isProbDist_iff.mpr ⟨fun i ↦ by
    fin_cases i <;> dsimp [q] <;> linarith, by simp [Fin.sum_univ_three, q]; ring⟩
  have hq0' : q 0 = 1 / 6 := rfl
  have hq1' : q 1 = q₂ := rfl
  have hq2' : q 2 = 5 / 6 - q₂ := rfl
  have hp' : ∀ i : Fin 3, p i = 1 / 3 := fun _ ↦ rfl
  have hopt2 : optimalSelectionAcceptProb (iidDraftDist 2 p) q =
      min 1 (min (q₂ + 13 / 18) (14 / 9 - q₂)) := by
    rw [twoDraft_optimalAcceptProb_eq_inf_sub_sq hp hq]
    have hm1 : min (1 : ℝ) (min (q₂ + 13 / 18) (14 / 9 - q₂)) ≤ 1 := min_le_left _ _
    have hm2 : min (1 : ℝ) (min (q₂ + 13 / 18) (14 / 9 - q₂)) ≤ q₂ + 13 / 18 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : min (1 : ℝ) (min (q₂ + 13 / 18) (14 / 9 - q₂)) ≤ 14 / 9 - q₂ :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hval : ∀ S : Finset (Fin 3),
        min 1 (min (q₂ + 13 / 18) (14 / 9 - q₂)) ≤
          (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ 2 + 1 := by
      intro S
      rcases finset_fin3_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp only [Finset.sum_singleton, hq0', hp']; linarith
      · simp only [Finset.sum_singleton, hq1', hp']; linarith
      · simp only [Finset.sum_singleton, hq2', hp']; linarith
      · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        simp only [hq0', hq1', hp']; linarith
      · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        simp only [hq0', hq2', hp']; linarith
      · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        simp only [hq1', hq2', hp']; linarith
      · simp only [Fin.sum_univ_three, hq0', hq1', hq2', hp']; linarith
    refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).2 fun S _ ↦ hval S)
    have h_empty := Finset.inf'_le (fun S : Finset (Fin 3) ↦
      (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ 2 + 1) (Finset.mem_univ (∅ : Finset (Fin 3)))
    have h_01 := Finset.inf'_le (fun S : Finset (Fin 3) ↦
      (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ 2 + 1) (Finset.mem_univ ({0, 1} : Finset (Fin 3)))
    have h_02 := Finset.inf'_le (fun S : Finset (Fin 3) ↦
      (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ 2 + 1) (Finset.mem_univ ({0, 2} : Finset (Fin 3)))
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h_01 h_02
    simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, zero_add, hq0', hq1', hq2', hp'] at h_empty h_01 h_02
    refine le_min h_empty (le_min ?_ ?_) <;> linarith
  have hplat : optimalSelectionAcceptProb (iidDraftDist 2 p) q = 1 ↔
      (5 / 18 : ℝ) ≤ q₂ ∧ q₂ ≤ 5 / 9 := by
    rw [hopt2]
    constructor
    · intro h1
      have ha : (1 : ℝ) ≤ q₂ + 13 / 18 :=
        h1 ▸ (min_le_right _ _).trans (min_le_left _ _)
      have hb : (1 : ℝ) ≤ 14 / 9 - q₂ :=
        h1 ▸ (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hu⟩
      exact min_eq_left (le_min (by linarith) (by linarith))
  have h1_lt : optimalSelectionAcceptProb (iidDraftDist 1 p) q < 1 := by
    rw [singleDraft_optimalAcceptProb_eq_sum_min hp hq, Fin.sum_univ_three]
    have hm0 : min (p 0) (q 0) ≤ 1 / 6 := (min_le_right _ _).trans_eq hq0'
    have hm1 : min (p 1) (q 1) ≤ 1 / 3 := (min_le_left _ _).trans_eq (hp' 1)
    have hm2 : min (p 2) (q 2) ≤ 1 / 3 := (min_le_left _ _).trans_eq (hp' 2)
    linarith
  exact ⟨hq, hopt2, hplat, h1_lt⟩

end NumericalCurvesFigure2

end Papers.arxiv_2410_18234
