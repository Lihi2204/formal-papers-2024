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

public import Papers.arxiv_2410_18234.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symmetric Pairwise Flows and Fourier--Motzkin Pair Elimination (`arXiv:2410.18234v2`)

Two-draft symmetric pairwise flow parameterization, linear-system relaxations, subset-sum
equivalences, linear-programming reformulation, and downward Fourier--Motzkin pair elimination of
`arXiv:2410.18234v2` (`appendix/thm2_proof.tex` `\eqref{eq:rel-12}`--`\eqref{eq:rel-n}`,
`\eqref{eq:subset-bnd}`, `\label{lem:conj_ind}`, `\eqref{eq:ind-stmt}`; `appendix/thm3_proof.tex`
`\label{lem:FM-LP}`, `\eqref{eq:obj1}`--`\eqref{eq:red-o3}`, `\eqref{eq:FM-Elm}`):

1. `IsSymmPairFlow`, `symmPairOutflow`, `sum_symmPairOutflow_subset`, `isProbDist_symmPairOutflow`.
2. `symmPairFlowToKernel`, `kernelToSymmPairFlow`,
   `exists_isImportanceWeightedKernel_marginal_eq_iff`.
3. `symmPairOutflow_eq_iff_ge`, `symmPairOutflow_eq_iff_le`, `forall_le_symmPairOutflow_iff`,
   `appendixCLemma1_iff`.
4. `IsSymmIrreflPairSet`, `exists_symmPairFlow_extending_iff`, `exists_isSymmPairFlow_le_iff`,
   `subset_sq_le_iff_compl_sum_le`, `appendixCLemma2_invariant_iff`, `appendixCLemma2_iff`.
5. `appendixELemma1_iff`, `exists_isImportanceWeightedKernel_le_acceptProb_iff`.
-/

@[expose] public section
open scoped BigOperators

namespace Papers.arxiv_2410_18234
open ProbabilityTheory

section PairFlowDefs

variable {Ω : Type*}

/-- A symmetric pairwise flow `α : Ω → Ω → ℝ` for draft weights `p : Ω → ℝ` has nonnegative entries
everywhere and satisfies `α i j + α j i = 2 * p i * p j` for all distinct `i ≠ j`. -/
def IsSymmPairFlow (p : Ω → ℝ) (α : Ω → Ω → ℝ) : Prop :=
  (∀ i j : Ω, 0 ≤ α i j) ∧ ∀ i j : Ω, i ≠ j → α i j + α j i = 2 * p i * p j

lemma isSymmPairFlow_def (p : Ω → ℝ) (α : Ω → Ω → ℝ) :
    IsSymmPairFlow p α =
      ((∀ i j : Ω, 0 ≤ α i j) ∧ ∀ i j : Ω, i ≠ j → α i j + α j i = 2 * p i * p j) := rfl

@[simp, grind =] lemma isSymmPairFlow_iff (p : Ω → ℝ) (α : Ω → Ω → ℝ) :
    IsSymmPairFlow p α ↔
      (∀ i j : Ω, 0 ≤ α i j) ∧ ∀ i j : Ω, i ≠ j → α i j + α j i = 2 * p i * p j := Iff.rfl

/-- A finite set `V ⊆ Ω × Ω` of directed pairs is symmetric and irreflexive when it contains no
diagonal pair `(u, u)` and is closed under coordinate swap `(u, v) ↦ (v, u)`. -/
def IsSymmIrreflPairSet (V : Finset (Ω × Ω)) : Prop :=
  (∀ uv ∈ V, uv.1 ≠ uv.2) ∧ ∀ u v : Ω, (u, v) ∈ V → (v, u) ∈ V

lemma isSymmIrreflPairSet_def (V : Finset (Ω × Ω)) :
    IsSymmIrreflPairSet V = ((∀ uv ∈ V, uv.1 ≠ uv.2) ∧ ∀ u v : Ω, (u, v) ∈ V → (v, u) ∈ V) := rfl

@[simp, grind =] lemma isSymmIrreflPairSet_iff (V : Finset (Ω × Ω)) :
    IsSymmIrreflPairSet V ↔ (∀ uv ∈ V, uv.1 ≠ uv.2) ∧ ∀ u v : Ω, (u, v) ∈ V → (v, u) ∈ V := Iff.rfl

variable [DecidableEq Ω]

private lemma sum_offDiag_symmPairFlow {p : Ω → ℝ} {α : Ω → Ω → ℝ} (hα : IsSymmPairFlow p α)
    (S : Finset Ω) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, α i j = (∑ i ∈ S, p i) ^ 2 - ∑ i ∈ S, p i ^ 2 := by
  have hrew (f : Ω → Ω → ℝ) :
      (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) = ∑ i ∈ S, ∑ j ∈ S, if j ≠ i then f i j else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp [and_comm]) fun _ _ ↦ rfl
  have h2 : 2 * (∑ i ∈ S, ∑ j ∈ S.erase i, α i j) = ∑ i ∈ S, ∑ j ∈ S.erase i, (α i j + α j i) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, two_mul, Finset.sum_add_distrib]; congr 1
    rw [hrew (fun i j ↦ α j i), hrew α, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [ne_comm]
  have hc : (∑ i ∈ S, ∑ j ∈ S.erase i, (α i j + α j i)) =
      2 * ∑ i ∈ S, ∑ j ∈ S.erase i, p i * p j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hα.2 i j (Finset.ne_of_mem_erase hj).symm]; ring
  have hsq : (∑ i ∈ S, p i) ^ 2 = (∑ i ∈ S, p i ^ 2) + ∑ i ∈ S, ∑ j ∈ S.erase i, p i * p j := by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase S (fun j ↦ p i * p j) hi, sq]
  linarith

private lemma twoDraft_zero_outside {β : (Fin 2 → Ω) → Ω → ℝ}
    (hβ : ∀ (x : Fin 2 → Ω) (y : Ω), y ∉ Finset.univ.image x → β x y = 0)
    (u v z : Ω) (hz : z ∉ ({u, v} : Finset Ω)) : β ![u, v] z = 0 :=
  hβ ![u, v] z fun h ↦ hz (by rcases Finset.mem_image.1 h with ⟨k, _, rfl⟩; fin_cases k <;> simp)

/-- Two-draft selection kernel on `(Fin 2 → Ω)` induced by a pairwise flow `α` for draft weights
`p`, routing distinct pairs `(x_0, x_1)` in proportion to `α (x_0) (x_1)` and `α (x_1) (x_0)` (with
equal split `1 / 2` when `p (x_0) * p (x_1) = 0`) and identical pairs deterministically to `x_0`. -/
noncomputable def symmPairFlowToKernel (p : Ω → ℝ) (α : Ω → Ω → ℝ) (x : Fin 2 → Ω) (y : Ω) : ℝ :=
  if x 0 = x 1 then if y = x 0 then 1 else 0
  else if p (x 0) * p (x 1) = 0 then if y = x 0 then 1 / 2 else if y = x 1 then 1 / 2 else 0
  else if y = x 0 then α (x 0) (x 1) / (2 * p (x 0) * p (x 1))
  else if y = x 1 then α (x 1) (x 0) / (2 * p (x 0) * p (x 1)) else 0

lemma symmPairFlowToKernel_def (p : Ω → ℝ) (α : Ω → Ω → ℝ) :
    symmPairFlowToKernel p α = fun x y ↦
      if x 0 = x 1 then if y = x 0 then 1 else 0
      else if p (x 0) * p (x 1) = 0 then if y = x 0 then 1 / 2 else if y = x 1 then 1 / 2 else 0
      else if y = x 0 then α (x 0) (x 1) / (2 * p (x 0) * p (x 1))
      else if y = x 1 then α (x 1) (x 0) / (2 * p (x 0) * p (x 1)) else 0 := rfl

@[simp, grind =]
lemma symmPairFlowToKernel_apply (p : Ω → ℝ) (α : Ω → Ω → ℝ) (x : Fin 2 → Ω) (y : Ω) :
    symmPairFlowToKernel p α x y =
      if x 0 = x 1 then if y = x 0 then 1 else 0
      else if p (x 0) * p (x 1) = 0 then if y = x 0 then 1 / 2 else if y = x 1 then 1 / 2 else 0
      else if y = x 0 then α (x 0) (x 1) / (2 * p (x 0) * p (x 1))
      else if y = x 1 then α (x 1) (x 0) / (2 * p (x 0) * p (x 1)) else 0 := rfl

/-- Symmetric pairwise flow `α(i, j) = (β(![i, j], i) + β(![j, i], i)) p(i) p(j)` for `i ≠ j` (and
`0` on the diagonal) extracted from a two-draft selection kernel `β` under draft weights `p`. -/
def kernelToSymmPairFlow (p : Ω → ℝ) (β : (Fin 2 → Ω) → Ω → ℝ) (i j : Ω) : ℝ :=
  if i = j then 0 else (β ![i, j] i + β ![j, i] i) * p i * p j

lemma kernelToSymmPairFlow_def (p : Ω → ℝ) (β : (Fin 2 → Ω) → Ω → ℝ) :
    kernelToSymmPairFlow p β = fun i j ↦
      if i = j then 0 else (β ![i, j] i + β ![j, i] i) * p i * p j := rfl

@[simp, grind =] lemma kernelToSymmPairFlow_apply (p : Ω → ℝ) (β : (Fin 2 → Ω) → Ω → ℝ) (i j : Ω) :
    kernelToSymmPairFlow p β i j =
      if i = j then 0 else (β ![i, j] i + β ![j, i] i) * p i * p j := rfl

variable [Fintype Ω]

/-- Outflow token distribution `p(i)^2 + ∑_{j ≠ i} α(i, j)` induced on `Ω` by a symmetric pairwise
flow `α` for draft weights `p`. -/
noncomputable def symmPairOutflow (p : Ω → ℝ) (α : Ω → Ω → ℝ) (i : Ω) : ℝ :=
  p i ^ 2 + ∑ j ∈ Finset.univ.erase i, α i j

lemma symmPairOutflow_def (p : Ω → ℝ) (α : Ω → Ω → ℝ) :
    symmPairOutflow p α = fun i ↦ p i ^ 2 + ∑ j ∈ Finset.univ.erase i, α i j := rfl

@[simp, grind =] lemma symmPairOutflow_apply (p : Ω → ℝ) (α : Ω → Ω → ℝ) (i : Ω) :
    symmPairOutflow p α i = p i ^ 2 + ∑ j ∈ Finset.univ.erase i, α i j := rfl

/-- Summing `symmPairOutflow p α` over any subset `S ⊆ Ω` decomposes into the internal square mass
`(∑ i ∈ S, p i)^2` plus the directed boundary flow `∑ i ∈ S, ∑ j ∈ Sᶜ, α i j`. -/
theorem sum_symmPairOutflow_subset {p : Ω → ℝ} {α : Ω → Ω → ℝ}
    (hα : IsSymmPairFlow p α) (S : Finset Ω) :
    ∑ i ∈ S, symmPairOutflow p α i = (∑ i ∈ S, p i) ^ 2 + ∑ i ∈ S, ∑ j ∈ Sᶜ, α i j := by
  simp_rw [symmPairOutflow_apply, Finset.sum_add_distrib]
  have hsp : ∀ i ∈ S, (∑ j ∈ Finset.univ.erase i, α i j) =
      (∑ j ∈ S.erase i, α i j) + ∑ j ∈ Sᶜ, α i j := fun i hi ↦ by
    have hunion : S.erase i ∪ Sᶜ = Finset.univ.erase i := by
      ext j; by_cases h : j = i
      · subst h; simp [hi]
      · simp [h, em]
    rw [← hunion, Finset.sum_union (Finset.disjoint_left.2 fun _ h1 h2 ↦
      Finset.mem_compl.1 h2 (Finset.mem_of_mem_erase h1))]
  rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, ← add_assoc,
    add_comm (∑ i ∈ S, p i ^ 2), sum_offDiag_symmPairFlow hα S, sub_add_cancel]

/-- When `p` is a probability distribution on `Ω` and `α` is a symmetric pairwise flow for `p`, the
total mass of `symmPairOutflow p α` over `Ω` equals `1`. -/
lemma sum_symmPairOutflow_eq_one {p : Ω → ℝ} (hp : IsProbDist p) {α : Ω → Ω → ℝ}
    (hα : IsSymmPairFlow p α) : ∑ i : Ω, symmPairOutflow p α i = 1 := by
  simpa [hp.sum_eq_one] using sum_symmPairOutflow_subset hα Finset.univ

/-- For any probability distribution `p` on `Ω` and any symmetric pairwise flow `α` for `p`, the
induced outflow `symmPairOutflow p α` is a probability distribution on `Ω`. -/
theorem isProbDist_symmPairOutflow {p : Ω → ℝ} (hp : IsProbDist p) {α : Ω → Ω → ℝ}
    (hα : IsSymmPairFlow p α) : IsProbDist (symmPairOutflow p α) :=
  isProbDist_iff.mpr ⟨fun i ↦ add_nonneg (sq_nonneg (p i))
    (Finset.sum_nonneg fun j _ ↦ hα.1 i j), sum_symmPairOutflow_eq_one hp hα⟩

end PairFlowDefs

/-! ### Bijection between two-draft importance-weighted kernels and symmetric pairwise flows -/

section KernelFlowBijection

variable {Ω : Type*} [Fintype Ω]

private lemma fin2_sum_eq_double_sum (g : (Fin 2 → Ω) → ℝ) :
    ∑ x : Fin 2 → Ω, g x = ∑ a : Ω, ∑ b : Ω, g ![a, b] := by
  rw [← Fintype.sum_prod_type (fun q : Ω × Ω ↦ g ![q.1, q.2])]
  exact Fintype.sum_equiv (finTwoArrowEquiv Ω) _ _ fun x ↦
    congrArg g (funext fun k ↦ by fin_cases k <;> rfl)

private lemma sum_univ_eq_add_pair {u v : Ω} (huv : u ≠ v) (f : Ω → ℝ)
    (h0 : ∀ z : Ω, z ≠ u → z ≠ v → f z = 0) : (∑ z : Ω, f z) = f u + f v := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset Ω)) fun z _ hz ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz; exact h0 z hz.1 hz.2]
  exact Finset.sum_pair huv

private lemma probDist_forall_eq_iff_le {μ ν : Ω → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    (∀ i : Ω, μ i = ν i) ↔ ∀ i : Ω, μ i ≤ ν i := by
  refine ⟨fun h i ↦ (h i).le, fun hle i ↦ le_antisymm (hle i) ?_⟩
  by_contra! hlt
  have hsum := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
  rw [hμ.sum_eq_one, hν.sum_eq_one] at hsum; exact lt_irrefl 1 hsum

variable [DecidableEq Ω]

/-- Every two-draft importance-weighted selection kernel `β` under a probability distribution `p`
induces a symmetric pairwise flow `kernelToSymmPairFlow p β` for `p`. -/
theorem isSymmPairFlow_kernelToSymmPairFlow {p : Ω → ℝ} (hp : IsProbDist p)
    {β : (Fin 2 → Ω) → Ω → ℝ} (hβ : IsImportanceWeightedKernel β) :
    IsSymmPairFlow p (kernelToSymmPairFlow p β) := by
  rw [isImportanceWeightedKernel_iff, isSelectionKernel_iff] at hβ
  refine (isSymmPairFlow_iff _ _).2 ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [kernelToSymmPairFlow_apply]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (add_nonneg ((hβ.1 ![i, j]).nonneg i)
        ((hβ.1 ![j, i]).nonneg i)) (hp.nonneg i)) (hp.nonneg j)
  · rw [kernelToSymmPairFlow_apply, kernelToSymmPairFlow_apply, ite_eq_right hij,
      ite_eq_right hij.symm]
    have hp2 : ∀ u v : Ω, u ≠ v → β ![u, v] u + β ![u, v] v = 1 := fun u v huv ↦
      (sum_univ_eq_add_pair huv (β ![u, v]) fun z hzu hzv ↦
        twoDraft_zero_outside hβ.2 u v z (by simp [hzu, hzv])).symm.trans (hβ.1 ![u, v]).sum_eq_one
    linear_combination (hp2 i j hij + hp2 j i hij.symm) * (p i * p j)

/-- For any two-draft importance-weighted selection kernel `β`, the outflow of
`kernelToSymmPairFlow p β` equals `importanceMarginal (iidDraftDist 2 p) β`. -/
theorem symmPairOutflow_kernelToSymmPairFlow {p : Ω → ℝ} {β : (Fin 2 → Ω) → Ω → ℝ}
    (hβ : IsImportanceWeightedKernel β) :
    symmPairOutflow p (kernelToSymmPairFlow p β) = importanceMarginal (iidDraftDist 2 p) β := by
  rw [isImportanceWeightedKernel_iff, isSelectionKernel_iff] at hβ
  ext i; rw [symmPairOutflow_apply, importanceMarginal_apply, fin2_sum_eq_double_sum]
  have hii : β ![i, i] i = 1 := by
    have h1 := (hβ.1 ![i, i]).sum_eq_one
    rwa [← Finset.sum_subset (Finset.subset_univ ({i} : Finset Ω)) fun z _ hz ↦
      twoDraft_zero_outside hβ.2 i i z (by simpa using hz), Finset.sum_singleton] at h1
  rw [← Finset.add_sum_erase Finset.univ
    (fun a ↦ ∑ b : Ω, iidDraftDist 2 p ![a, b] * β ![a, b] i) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ
      (fun b ↦ iidDraftDist 2 p ![i, b] * β ![i, b] i) (Finset.mem_univ i)]
  have hdiag : iidDraftDist 2 p ![i, i] * β ![i, i] i = p i ^ 2 := by
    simp [iidDraftDist_apply, Fin.prod_univ_two, hii, sq]
  have hother : (∑ a ∈ Finset.univ.erase i, ∑ b : Ω, iidDraftDist 2 p ![a, b] * β ![a, b] i) =
      ∑ j ∈ Finset.univ.erase i, p j * p i * β ![j, i] i := Finset.sum_congr rfl fun j hj ↦ by
    rw [Finset.sum_eq_single i]
    · simp [iidDraftDist_apply, Fin.prod_univ_two]
    · exact fun b _ hbi ↦ by rw [twoDraft_zero_outside hβ.2 j b i
        (by simp [(Finset.ne_of_mem_erase hj).symm, hbi.symm]), mul_zero]
    · exact fun h ↦ False.elim (h (Finset.mem_univ i))
  rw [hdiag, hother, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (p i ^ 2 + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  simp only [iidDraftDist_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    kernelToSymmPairFlow_apply, ite_eq_right (Finset.ne_of_mem_erase hj).symm]; ring

/-- For any two-draft importance-weighted selection kernel `β`, the two-step speculative acceptance
functional equals `∑ i, min (q i) (symmPairOutflow p (kernelToSymmPairFlow p β) i)`. -/
theorem importanceAcceptProb_eq_sum_min_symmPairOutflow {p q : Ω → ℝ}
    {β : (Fin 2 → Ω) → Ω → ℝ} (hβ : IsImportanceWeightedKernel β) :
    importanceAcceptProb (iidDraftDist 2 p) q β =
      ∑ i : Ω, min (q i) (symmPairOutflow p (kernelToSymmPairFlow p β) i) := by
  rw [importanceAcceptProb_apply, ← symmPairOutflow_kernelToSymmPairFlow hβ]

/-- Every symmetric pairwise flow `α` for `p` induces a valid two-draft support-restricted
(importance-weighted) selection kernel `symmPairFlowToKernel p α`. -/
theorem isImportanceWeightedKernel_symmPairFlowToKernel {p : Ω → ℝ} {α : Ω → Ω → ℝ}
    (hα : IsSymmPairFlow p α) : IsImportanceWeightedKernel (symmPairFlowToKernel p α) := by
  rw [isImportanceWeightedKernel_iff, isSelectionKernel_iff]
  refine ⟨fun x ↦ isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩, fun x y hy ↦ ?_⟩
  · rw [symmPairFlowToKernel_apply]; by_cases h01 : x 0 = x 1
    · rw [ite_eq_left h01]; split_ifs <;> norm_num
    · rw [ite_eq_right h01]
      have h2p : 0 ≤ 2 * p (x 0) * p (x 1) := by
        linarith [hα.1 (x 0) (x 1), hα.1 (x 1) (x 0), hα.2 (x 0) (x 1) h01]
      split_ifs
      all_goals first | exact le_rfl | positivity | exact div_nonneg (hα.1 _ _) h2p
  · simp_rw [symmPairFlowToKernel_apply]; split_ifs with h01 hp0
    · simp
    · rw [sum_univ_eq_add_pair h01 _ fun z hz0 hz1 ↦ by rw [ite_eq_right hz0, ite_eq_right hz1],
        ite_eq_left rfl, ite_eq_right (Ne.symm h01), ite_eq_left rfl]; norm_num
    · rw [sum_univ_eq_add_pair h01 _ fun z hz0 hz1 ↦ by rw [ite_eq_right hz0, ite_eq_right hz1],
        ite_eq_left rfl, ite_eq_right (Ne.symm h01), ite_eq_left rfl, ← add_div,
        hα.2 (x 0) (x 1) h01, div_self (fun h ↦ hp0 (by linarith))]
  · have hy0 : y ≠ x 0 := fun h ↦ hy (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ 0))
    have hy1 : y ≠ x 1 := fun h ↦ hy (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ 1))
    simp only [symmPairFlowToKernel_apply, hy0, hy1, ↓reduceIte, ite_self]

/-- Under two i.i.d. drafts `iidDraftDist 2 p`, the intermediate marginal distribution induced by
`symmPairFlowToKernel p α` coincides with `symmPairOutflow p α`. -/
theorem importanceMarginal_symmPairFlowToKernel {p : Ω → ℝ} {α : Ω → Ω → ℝ}
    (hα : IsSymmPairFlow p α) :
    importanceMarginal (iidDraftDist 2 p) (symmPairFlowToKernel p α) = symmPairOutflow p α := by
  rw [← symmPairOutflow_kernelToSymmPairFlow (isImportanceWeightedKernel_symmPairFlowToKernel hα)]
  ext i; simp only [symmPairOutflow_apply]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [kernelToSymmPairFlow_apply, ite_eq_right hij]
  by_cases hpij : p i * p j = 0
  · have hpji : p j * p i = 0 := by rw [mul_comm, hpij]
    have hsum := hα.2 i j hij; rw [mul_assoc, hpij, mul_zero] at hsum
    simp only [symmPairFlowToKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hij, hij.symm, hpij, hpji, ↓reduceIte, mul_assoc, mul_zero]; linarith [hα.1 i j, hα.1 j i]
  · have hpji : p j * p i ≠ 0 := by rwa [mul_comm]
    have hc : 2 * p j * p i = 2 * p i * p j := by ring
    simp only [symmPairFlowToKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hij, hij.symm, hpij, hpji, ↓reduceIte, hc]
    exact (by ring : (α i j / (2 * p i * p j) + α i j / (2 * p i * p j)) * p i * p j =
      (2 * p i * p j) * α i j / (2 * p i * p j)).trans
      (mul_div_cancel_left₀ _ fun h ↦ hpij (by linarith))

/-- For any symmetric pairwise flow `α` for `p`, the two-step speculative acceptance functional of
`symmPairFlowToKernel p α` equals `∑ i, min (q i) (symmPairOutflow p α i)`. -/
theorem importanceAcceptProb_symmPairFlowToKernel {p q : Ω → ℝ} {α : Ω → Ω → ℝ}
    (hα : IsSymmPairFlow p α) : importanceAcceptProb (iidDraftDist 2 p) q
      (symmPairFlowToKernel p α) = ∑ i : Ω, min (q i) (symmPairOutflow p α i) := by
  rw [importanceAcceptProb_apply, importanceMarginal_symmPairFlowToKernel hα]

/-- A distribution `q` equals `importanceMarginal (iidDraftDist 2 p) β` for some two-draft
importance-weighted kernel `β` if and only if `q = symmPairOutflow p α` for some symmetric pairwise
flow `α` for `p`. -/
theorem exists_isImportanceWeightedKernel_marginal_eq_iff {p q : Ω → ℝ} (hp : IsProbDist p) :
    (∃ β : (Fin 2 → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel β ∧ importanceMarginal (iidDraftDist 2 p) β = q) ↔
      ∃ α : Ω → Ω → ℝ, IsSymmPairFlow p α ∧ symmPairOutflow p α = q :=
  ⟨fun ⟨β, hβ, hq⟩ ↦ ⟨kernelToSymmPairFlow p β, isSymmPairFlow_kernelToSymmPairFlow hp hβ,
      (symmPairOutflow_kernelToSymmPairFlow hβ).trans hq⟩,
   fun ⟨α, hα, hq⟩ ↦ ⟨symmPairFlowToKernel p α, isImportanceWeightedKernel_symmPairFlowToKernel hα,
      (importanceMarginal_symmPairFlowToKernel hα).trans hq⟩⟩

/-- For probability distributions `p` and `q` and a symmetric pairwise flow `α` for `p`, exact
matching `∀ i, symmPairOutflow p α i = q i` is equivalent to `∀ i, q i ≤ symmPairOutflow p α i`. -/
theorem symmPairOutflow_eq_iff_ge {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {α : Ω → Ω → ℝ} (hα : IsSymmPairFlow p α) :
    (∀ i : Ω, symmPairOutflow p α i = q i) ↔ ∀ i : Ω, q i ≤ symmPairOutflow p α i := by
  simpa only [eq_comm] using probDist_forall_eq_iff_le hq (isProbDist_symmPairOutflow hp hα)

/-- For probability distributions `p` and `q` and a symmetric pairwise flow `α` for `p`, exact
matching `∀ i, symmPairOutflow p α i = q i` is equivalent to `∀ i, symmPairOutflow p α i ≤ q i`. -/
theorem symmPairOutflow_eq_iff_le {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {α : Ω → Ω → ℝ} (hα : IsSymmPairFlow p α) :
    (∀ i : Ω, symmPairOutflow p α i = q i) ↔ ∀ i : Ω, symmPairOutflow p α i ≤ q i :=
  probDist_forall_eq_iff_le (isProbDist_symmPairOutflow hp hα) hq

private lemma compl_singleton_eq_erase (i : Ω) : ({i} : Finset Ω)ᶜ = Finset.univ.erase i := by
  ext j; simp [Finset.mem_erase, and_comm]

/-- For any symmetric pairwise flow `α` for `p` and vector `t : Ω → ℝ`, `∀ i, t i ≤
symmPairOutflow p α i` holds if and only if every `S ⊆ Ω` satisfies `∑ i ∈ S, t i ≤
(∑ i ∈ S, p i)^2 + ∑ i ∈ S, ∑ j ∈ Sᶜ, α i j`. -/
theorem forall_le_symmPairOutflow_iff {p t : Ω → ℝ} {α : Ω → Ω → ℝ} (hα : IsSymmPairFlow p α) :
    (∀ i : Ω, t i ≤ symmPairOutflow p α i) ↔
      ∀ S : Finset Ω, ∑ i ∈ S, t i ≤ (∑ i ∈ S, p i) ^ 2 + ∑ i ∈ S, ∑ j ∈ Sᶜ, α i j :=
  ⟨fun h S ↦ (Finset.sum_le_sum fun i _ ↦ h i).trans_eq (sum_symmPairOutflow_subset hα S),
   fun h i ↦ by simpa [symmPairOutflow_apply, compl_singleton_eq_erase] using h {i}⟩

/-- For any symmetric pairwise flow `α` for `p` and target vector `q : Ω → ℝ`, `∀ i,
symmPairOutflow p α i ≤ q i` holds if and only if every `S ⊆ Ω` satisfies `(∑ i ∈ S, p i)^2 +
∑ i ∈ S, ∑ j ∈ Sᶜ, α i j ≤ ∑ i ∈ S, q i`. -/
theorem appendixCLemma1_iff {p q : Ω → ℝ} {α : Ω → Ω → ℝ} (hα : IsSymmPairFlow p α) :
    (∀ i : Ω, symmPairOutflow p α i ≤ q i) ↔
      ∀ S : Finset Ω, (∑ i ∈ S, p i) ^ 2 + ∑ i ∈ S, ∑ j ∈ Sᶜ, α i j ≤ ∑ i ∈ S, q i :=
  ⟨fun h S ↦ (sum_symmPairOutflow_subset hα S).symm.trans_le (Finset.sum_le_sum fun i _ ↦ h i),
   fun h i ↦ by simpa [symmPairOutflow_apply, compl_singleton_eq_erase] using h {i}⟩

end KernelFlowBijection

section PairElimination

private lemma two_mul_sum_mul_sum {ι κ : Type*} (A : Finset ι) (B : Finset κ) (f : ι → ℝ)
    (g : κ → ℝ) : 2 * (∑ s ∈ A, f s) * (∑ u ∈ B, g u) = ∑ s ∈ A, ∑ u ∈ B, 2 * f s * g u := by
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sq_sum_split {Ω : Type*} [DecidableEq Ω] (p : Ω → ℝ) (S₁ S₂ : Finset Ω) :
    (∑ s ∈ S₁, p s) ^ 2 + (∑ s ∈ S₂, p s) ^ 2 = (∑ s ∈ S₁ ∪ S₂, p s) ^ 2 +
      (∑ s ∈ S₁ ∩ S₂, p s) ^ 2 - 2 * (∑ s ∈ S₁ \ S₂, p s) * (∑ u ∈ S₂ \ S₁, p u) := by
  have hd1 : Disjoint (S₁ \ S₂) (S₁ ∩ S₂) :=
    Disjoint.mono_right Finset.inter_subset_right disjoint_sdiff_self_left
  have hd2 : Disjoint (S₂ \ S₁) (S₁ ∩ S₂) :=
    Disjoint.mono_right Finset.inter_subset_left disjoint_sdiff_self_left
  have h1 : ∑ s ∈ S₁, p s = (∑ s ∈ S₁ \ S₂, p s) + ∑ s ∈ S₁ ∩ S₂, p s := by
    rw [← Finset.sum_union hd1, Finset.sdiff_union_inter]
  have h2 : ∑ s ∈ S₂, p s = (∑ s ∈ S₂ \ S₁, p s) + ∑ s ∈ S₁ ∩ S₂, p s := by
    rw [← Finset.sum_union hd2, Finset.inter_comm, Finset.sdiff_union_inter]
  have h3 : ∑ s ∈ S₁ ∪ S₂, p s = (∑ s ∈ S₁, p s) + ∑ s ∈ S₂ \ S₁, p s := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_self_eq_union]
  rw [h3, h1, h2]; ring

private def setPairFlow {Ω : Type*} [DecidableEq Ω] (p : Ω → ℝ) (i₀ j₀ : Ω) (x : ℝ)
    (α : Ω → Ω → ℝ) (a b : Ω) : ℝ :=
  if (a, b) = (i₀, j₀) then x else if (a, b) = (j₀, i₀) then 2 * p i₀ * p j₀ - x else α a b

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

private def ind (A : Finset Ω) (s : Ω) : ℝ := if s ∈ A then 1 else 0

private lemma sum_ind_pair (A B : Finset Ω) (g : Ω → Ω → ℝ) :
    (∑ s ∈ A, ∑ u ∈ B, g s u) = ∑ s : Ω, ∑ u : Ω, ind A s * ind B u * g s u := by
  have h1 (C : Finset Ω) (f : Ω → ℝ) : (∑ x ∈ C, f x) = ∑ x : Ω, ind C x * f x := by simp [ind]
  simp_rw [h1 B, h1 A, Finset.mul_sum, ← mul_assoc]

private lemma cross_sum_split {S₁ S₂ : Finset Ω} (g : Ω → Ω → ℝ) :
    (∑ s ∈ S₁, ∑ u ∈ S₁ᶜ, g s u) + (∑ s ∈ S₂, ∑ u ∈ S₂ᶜ, g s u) =
      (∑ s ∈ S₁ ∪ S₂, ∑ u ∈ (S₁ ∪ S₂)ᶜ, g s u) + (∑ s ∈ S₁ ∩ S₂, ∑ u ∈ (S₁ ∩ S₂)ᶜ, g s u) +
        ∑ s ∈ S₁ \ S₂, ∑ u ∈ S₂ \ S₁, (g s u + g u s) := by
  have hflip : (∑ s ∈ S₁ \ S₂, ∑ u ∈ S₂ \ S₁, (g s u + g u s)) =
      (∑ s ∈ S₁ \ S₂, ∑ u ∈ S₂ \ S₁, g s u) + ∑ s ∈ S₂ \ S₁, ∑ u ∈ S₁ \ S₂, g s u := by
    simp_rw [Finset.sum_add_distrib]; exact congrArg (_ + ·) Finset.sum_comm
  rw [hflip, sum_ind_pair S₁ S₁ᶜ, sum_ind_pair S₂ S₂ᶜ, sum_ind_pair (S₁ ∪ S₂) (S₁ ∪ S₂)ᶜ,
    sum_ind_pair (S₁ ∩ S₂) (S₁ ∩ S₂)ᶜ, sum_ind_pair (S₁ \ S₂) (S₂ \ S₁),
    sum_ind_pair (S₂ \ S₁) (S₁ \ S₂)]; simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hc (A : Finset Ω) (x : Ω) : ind Aᶜ x = 1 - ind A x := by
    by_cases h : x ∈ A <;> simp [ind, h]
  have hop (A B : Finset Ω) (x : Ω) :
      ind (A ∪ B) x = ind A x + ind B x - ind A x * ind B x ∧
      ind (A ∩ B) x = ind A x * ind B x ∧ ind (A \ B) x = ind A x * (1 - ind B x) := by
    by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [ind, h1, h2]
  rcases hop S₁ S₂ s with ⟨hus, his, hd1s⟩; rcases hop S₂ S₁ s with ⟨_, _, hd2s⟩
  rcases hop S₁ S₂ u with ⟨huu, hiu, hd1u⟩; rcases hop S₂ S₁ u with ⟨_, _, hd2u⟩
  rw [hc, hc, hc, hc, hus, his, hd1s, hd2s, huu, hiu, hd1u, hd2u]; ring

private lemma fourierMotzkin_F_split (p : Ω → ℝ) (V : Finset (Ω × Ω))
    (hV_symm : ∀ a b, (a, b) ∈ V → (b, a) ∈ V) (i₀ j₀ : Ω) (hij : i₀ ≠ j₀) (hijV : (i₀, j₀) ∉ V)
    (α : Ω → Ω → ℝ) (x : ℝ) (S : Finset Ω) :
    (∑ s ∈ S, ∑ u ∈ Sᶜ, if (s, u) ∈ V then 2 * p s * p u else setPairFlow p i₀ j₀ x α s u) =
      (∑ s ∈ S, ∑ u ∈ Sᶜ,
        if (s, u) ∈ insert (j₀, i₀) (insert (i₀, j₀) V) then 2 * p s * p u else α s u) +
        (if i₀ ∈ S ∧ j₀ ∉ S then x - 2 * p i₀ * p j₀ else 0) +
        (if j₀ ∈ S ∧ i₀ ∉ S then -x else 0) := by
  have hne : (i₀, j₀) ≠ (j₀, i₀) := fun h ↦ hij (Prod.mk.inj h).1
  have hterm (s u : Ω) :
      (if (s, u) ∈ V then 2 * p s * p u else setPairFlow p i₀ j₀ x α s u) =
        (if (s, u) ∈ insert (j₀, i₀) (insert (i₀, j₀) V) then 2 * p s * p u else α s u) +
          (if (s, u) = (i₀, j₀) then x - 2 * p i₀ * p j₀ else 0) +
          (if (s, u) = (j₀, i₀) then -x else 0) := by
    rcases eq_or_ne (s, u) (i₀, j₀) with h1 | h1
    · obtain ⟨hs, hu⟩ := Prod.mk.inj h1; rw [hs, hu]
      simp only [setPairFlow, hijV, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        hne, ↓reduceIte]; ring
    · rcases eq_or_ne (s, u) (j₀, i₀) with h2 | h2
      · obtain ⟨hs, hu⟩ := Prod.mk.inj h2; rw [hs, hu]
        simp only [setPairFlow, show (j₀, i₀) ∉ V from fun h ↦ hijV (hV_symm j₀ i₀ h),
          Finset.mem_insert_self, hne.symm, ↓reduceIte]; ring
      · simp only [setPairFlow, Finset.mem_insert, h1, h2, false_or, ↓reduceIte, add_zero]
  have hid (a b : Ω) (c : ℝ) : (∑ s ∈ S, ∑ u ∈ Sᶜ, if (s, u) = (a, b) then c else 0) =
      if a ∈ S ∧ b ∉ S then c else 0 := by
    rw [← Finset.sum_product S Sᶜ (fun e : Ω × Ω ↦ if e = (a, b) then c else 0),
      Finset.sum_ite_eq']; simp
  simp_rw [hterm, Finset.sum_add_distrib, hid]

private lemma fourierMotzkin_pairElim_step {p t : Ω → ℝ} (hp : ∀ i, 0 ≤ p i)
    (V : Finset (Ω × Ω)) (hV_symm : ∀ a b, (a, b) ∈ V → (b, a) ∈ V)
    (i₀ j₀ : Ω) (hij : i₀ ≠ j₀) (hijV : (i₀, j₀) ∉ V) (α : Ω → Ω → ℝ)
    (hα_pair : ∀ a b, a ≠ b → (a, b) ∉ insert (j₀, i₀) (insert (i₀, j₀) V) →
      α a b + α b a = 2 * p a * p b)
    (hinv : ∀ S : Finset Ω, ∑ s ∈ S, t s ≤ (∑ s ∈ S, p s) ^ 2 + ∑ s ∈ S, ∑ u ∈ Sᶜ,
      if (s, u) ∈ insert (j₀, i₀) (insert (i₀, j₀) V) then 2 * p s * p u else α s u) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 2 * p i₀ * p j₀ ∧ ∀ S : Finset Ω, ∑ s ∈ S, t s ≤ (∑ s ∈ S, p s) ^ 2 +
      ∑ s ∈ S, ∑ u ∈ Sᶜ, if (s, u) ∈ V then 2 * p s * p u else setPairFlow p i₀ j₀ x α s u := by
  let V' : Finset (Ω × Ω) := insert (j₀, i₀) (insert (i₀, j₀) V)
  let g : Ω → Ω → ℝ := fun a b ↦ if (a, b) ∈ V' then 2 * p a * p b else α a b
  let F : Finset Ω → ℝ := fun S ↦ ∑ s ∈ S, ∑ u ∈ Sᶜ, g s u
  have hV'symm : ∀ a b, (a, b) ∈ V' → (b, a) ∈ V' := fun a b hab ↦ by
    rcases Finset.mem_insert.1 hab with h | h
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h; rw [ha, hb]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rcases Finset.mem_insert.1 h with h | h
      · obtain ⟨ha, hb⟩ := Prod.mk.inj h; rw [ha, hb]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hV_symm a b h))
  let L : Finset (Finset Ω) := Finset.univ.filter fun S ↦ i₀ ∈ S ∧ j₀ ∉ S
  let U : Finset (Finset Ω) := Finset.univ.filter fun S ↦ j₀ ∈ S ∧ i₀ ∉ S
  let lo : Finset Ω → ℝ := fun S₁ ↦ 2 * p i₀ * p j₀ + (∑ s ∈ S₁, t s) - (∑ s ∈ S₁, p s) ^ 2 - F S₁
  let hi : Finset Ω → ℝ := fun S₂ ↦ (∑ s ∈ S₂, p s) ^ 2 + F S₂ - (∑ s ∈ S₂, t s)
  have hlo_hi : ∀ S₁ ∈ L, ∀ S₂ ∈ U, lo S₁ ≤ hi S₂ := fun S₁ hL₁ S₂ hU₂ ↦ by
    obtain ⟨hS₁, hS₂⟩ := And.intro (Finset.mem_filter.1 hL₁).2 (Finset.mem_filter.1 hU₂).2
    have hnn : ∀ s ∈ S₁ \ S₂, ∀ u ∈ S₂ \ S₁, 0 ≤ (g s u + g u s) - 2 * p s * p u := by
      intro s hs u hu; dsimp only [g]
      have hsu : s ≠ u := fun h ↦ (Finset.mem_sdiff.1 hu).2 (h ▸ (Finset.mem_sdiff.1 hs).1)
      by_cases hV1 : (s, u) ∈ V'
      · rw [ite_eq_left hV1, ite_eq_left (hV'symm s u hV1)]
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hp s)) (hp u)]
      · rw [ite_eq_right hV1, ite_eq_right (fun h ↦ hV1 (hV'symm u s h)),
          hα_pair s u hsu hV1, sub_self]
    have hsingle := (Finset.single_le_sum
      (fun u hu ↦ hnn i₀ (Finset.mem_sdiff.2 ⟨hS₁.1, hS₂.2⟩) u hu)
      (Finset.mem_sdiff.2 ⟨hS₂.1, hS₁.2⟩)).trans
      (Finset.single_le_sum (fun s hs ↦ Finset.sum_nonneg fun u hu ↦ hnn s hs u hu)
        (Finset.mem_sdiff.2 ⟨hS₁.1, hS₂.2⟩))
    have hgij : g i₀ j₀ = 2 * p i₀ * p j₀ :=
      ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hgji : g j₀ i₀ = 2 * p j₀ * p i₀ := ite_eq_left (Finset.mem_insert_self _ _)
    simp_rw [Finset.sum_sub_distrib, ← two_mul_sum_mul_sum (S₁ \ S₂) (S₂ \ S₁) p p] at hsingle
    have hcross : F S₁ + F S₂ = F (S₁ ∪ S₂) + F (S₁ ∩ S₂) +
        ∑ s ∈ S₁ \ S₂, ∑ u ∈ S₂ \ S₁, (g s u + g u s) := cross_sum_split g
    dsimp only [lo, hi]; linarith [hinv (S₁ ∪ S₂), hinv (S₁ ∩ S₂),
      Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := t), sq_sum_split p S₁ S₂]
  have hab : 0 ≤ 2 * p i₀ * p j₀ := mul_nonneg (mul_nonneg (by norm_num) (hp i₀)) (hp j₀)
  have ha : ∀ S₂ ∈ U, 0 ≤ hi S₂ := fun S₂ _ ↦ by dsimp only [hi, F, g, V']; linarith [hinv S₂]
  have hb : ∀ S₁ ∈ L, lo S₁ ≤ 2 * p i₀ * p j₀ := fun S₁ _ ↦ by
    dsimp only [lo, F, g, V']; linarith [hinv S₁]
  obtain ⟨x, hx0, hx2, hxL, hxU⟩ :
      ∃ x : ℝ, 0 ≤ x ∧ x ≤ 2 * p i₀ * p j₀ ∧ (∀ S₁ ∈ L, lo S₁ ≤ x) ∧ ∀ S₂ ∈ U, x ≤ hi S₂ :=
    if hL : L.Nonempty then
      ⟨max 0 (L.sup' hL lo), le_max_left _ _, max_le hab ((Finset.sup'_le hL lo) hb),
        fun S₁ h1 ↦ (Finset.le_sup' lo h1).trans (le_max_right _ _),
        fun S₂ h2 ↦ max_le (ha S₂ h2) ((Finset.sup'_le hL lo) fun S₁ h1 ↦ hlo_hi S₁ h1 S₂ h2)⟩
    else ⟨0, le_rfl, hab, fun _ h ↦ False.elim (hL ⟨_, h⟩), ha⟩
  refine ⟨x, hx0, hx2, fun S ↦ ?_⟩
  have hsplit := fourierMotzkin_F_split p V hV_symm i₀ j₀ hij hijV α x S
  by_cases h1 : i₀ ∈ S ∧ j₀ ∉ S
  · have hle := hxL S (Finset.mem_filter.2 ⟨Finset.mem_univ S, h1⟩)
    rw [ite_eq_left h1, ite_eq_right (fun h ↦ h1.2 h.1), add_zero] at hsplit
    dsimp only [lo, F, g, V'] at hle; linarith
  · by_cases h2 : j₀ ∈ S ∧ i₀ ∉ S
    · have hle := hxU S (Finset.mem_filter.2 ⟨Finset.mem_univ S, h2⟩)
      rw [ite_eq_right h1, ite_eq_left h2, add_zero] at hsplit
      dsimp only [hi, F, g, V'] at hle; linarith
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero, add_zero] at hsplit; linarith [hinv S]

/-- Given nonnegative draft weights `p`, a symmetric irreflexive off-diagonal pair set `V`, and a
partial flow `α₀` satisfying nonnegativity and pairwise conservation outside `V`, there exists a
full symmetric pairwise flow `α` extending `α₀` outside `V` such that
`∀ i, t i ≤ symmPairOutflow p α i` if and only if every subset `S ⊆ Ω` obeys `∑ i ∈ S, t i ≤
(∑ i ∈ S, p i)^2 + ∑ i ∈ S, ∑ j ∈ Sᶜ, if (i, j) ∈ V then 2 * p i * p j else α₀ i j`. -/
theorem exists_symmPairFlow_extending_iff {p t : Ω → ℝ} (hp : ∀ i : Ω, 0 ≤ p i)
    {V : Finset (Ω × Ω)} (hV : IsSymmIrreflPairSet V)
    {α₀ : Ω → Ω → ℝ} (hα₀_nonneg : ∀ i j : Ω, (i, j) ∉ V → 0 ≤ α₀ i j)
    (hα₀_pair : ∀ i j : Ω, i ≠ j → (i, j) ∉ V → α₀ i j + α₀ j i = 2 * p i * p j) :
    (∃ α : Ω → Ω → ℝ, IsSymmPairFlow p α ∧
      (∀ i j : Ω, (i, j) ∉ V → α i j = α₀ i j) ∧ ∀ i : Ω, t i ≤ symmPairOutflow p α i) ↔
      ∀ S : Finset Ω, ∑ i ∈ S, t i ≤ (∑ i ∈ S, p i) ^ 2 +
        ∑ i ∈ S, ∑ j ∈ Sᶜ, if (i, j) ∈ V then 2 * p i * p j else α₀ i j := by
  refine ⟨fun ⟨α, hα, hagree, hle⟩ S ↦ ?_, fun hinv ↦ ?_⟩
  · refine ((forall_le_symmPairOutflow_iff hα).1 hle S).trans (add_le_add le_rfl ?_)
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    split_ifs with hijV
    · linarith [hα.2 i j fun h ↦ Finset.mem_compl.1 hj (h ▸ hi), hα.1 j i]
    · exact (hagree i j hijV).le
  · induction V using Finset.strongInduction generalizing α₀ with
    | H W ih =>
      by_cases hW0 : W = ∅
      · subst hW0
        have hα₀ : IsSymmPairFlow p α₀ := ⟨fun i j ↦ hα₀_nonneg i j (Finset.notMem_empty _),
          fun i j hij ↦ hα₀_pair i j hij (Finset.notMem_empty _)⟩
        exact ⟨α₀, hα₀, fun _ _ _ ↦ rfl,
          (forall_le_symmPairOutflow_iff hα₀).2 fun S ↦ by simpa using hinv S⟩
      · obtain ⟨⟨i₀, j₀⟩, hijW⟩ := Finset.nonempty_iff_ne_empty.2 hW0
        have hij : i₀ ≠ j₀ := hV.1 _ hijW
        have hjiW : (j₀, i₀) ∈ W := hV.2 i₀ j₀ hijW
        have hne : (i₀, j₀) ≠ (j₀, i₀) := fun h ↦ hij (Prod.mk.inj h).1
        let W₀ : Finset (Ω × Ω) := (W.erase (i₀, j₀)).erase (j₀, i₀)
        have hijW₀ : (i₀, j₀) ∉ W₀ := fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl
        have hWeq : W = insert (j₀, i₀) (insert (i₀, j₀) W₀) := by
          rw [Finset.insert_comm, Finset.insert_erase
            (Finset.mem_erase.2 ⟨hne.symm, hjiW⟩), Finset.insert_erase hijW]
        have hW₀s : W₀ ⊂ W := (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hijW)
        have hswap {a b c d : Ω} (h : (a, b) = (c, d)) : (b, a) = (d, c) :=
          Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        have hW₀ : IsSymmIrreflPairSet W₀ := ⟨fun uv h ↦ hV.1 uv (hW₀s.subset h), fun a b h ↦ by
          simp only [W₀, Finset.mem_erase] at h ⊢
          exact ⟨mt hswap h.2.1, mt hswap h.1, hV.2 a b h.2.2⟩⟩
        obtain ⟨x, hx0, hx2, hinv₀⟩ := fourierMotzkin_pairElim_step hp W₀ hW₀.2 i₀ j₀ hij hijW₀ α₀
          (hWeq ▸ hα₀_pair) (hWeq ▸ hinv)
        have hnotW {a b : Ω} (h1 : (a, b) ≠ (i₀, j₀)) (h2 : (a, b) ≠ (j₀, i₀))
            (habW₀ : (a, b) ∉ W₀) : (a, b) ∉ W := by rw [hWeq]; simp [h1, h2, habW₀]
        have hα₁_nn : ∀ a b : Ω, (a, b) ∉ W₀ → 0 ≤ setPairFlow p i₀ j₀ x α₀ a b := by
          intro a b habW₀; unfold setPairFlow; split_ifs with h1 h2
          · exact hx0
          · exact sub_nonneg.2 hx2
          · exact hα₀_nonneg a b (hnotW h1 h2 habW₀)
        have hα₁_eq : ∀ a b : Ω, a ≠ b → (a, b) ∉ W₀ →
            setPairFlow p i₀ j₀ x α₀ a b + setPairFlow p i₀ j₀ x α₀ b a = 2 * p a * p b := by
          intro a b hab habW₀
          rcases eq_or_ne (a, b) (i₀, j₀) with h1 | h1
          · obtain ⟨ha, hb⟩ := Prod.mk.inj h1; rw [ha, hb]
            simp only [setPairFlow, hne.symm, ↓reduceIte]; ring
          · rcases eq_or_ne (a, b) (j₀, i₀) with h2 | h2
            · obtain ⟨ha, hb⟩ := Prod.mk.inj h2; rw [ha, hb]
              simp only [setPairFlow, hne.symm, ↓reduceIte]; ring
            · simp only [setPairFlow, h1, h2, mt hswap h2, mt hswap h1, ↓reduceIte]
              exact hα₀_pair a b hab (hnotW h1 h2 habW₀)
        obtain ⟨α, hα, hagree, hle⟩ := ih W₀ hW₀s hW₀ hα₁_nn hα₁_eq hinv₀
        refine ⟨α, hα, fun a b habW ↦ ?_, hle⟩
        rw [hagree a b (fun h ↦ habW (hW₀s.subset h))]; unfold setPairFlow
        rw [ite_eq_right (fun h : (a, b) = (i₀, j₀) ↦ habW (h ▸ hijW)),
          ite_eq_right (fun h : (a, b) = (j₀, i₀) ↦ habW (h ▸ hjiW))]

/-- For nonnegative draft weights `p` and any vector `t : Ω → ℝ`, there exists a symmetric pairwise
flow `α` for `p` satisfying `∀ i, t i ≤ symmPairOutflow p α i` if and only if every subset `S ⊆ Ω`
satisfies `∑ i ∈ S, t i ≤ (∑ i ∈ S, p i)^2 + 2 * (∑ i ∈ S, p i) * (∑ j ∈ Sᶜ, p j)`. -/
theorem exists_isSymmPairFlow_le_iff {p : Ω → ℝ} (hp : ∀ i : Ω, 0 ≤ p i) (t : Ω → ℝ) :
    (∃ α : Ω → Ω → ℝ, IsSymmPairFlow p α ∧ ∀ i : Ω, t i ≤ symmPairOutflow p α i) ↔
      ∀ S : Finset Ω, ∑ i ∈ S, t i ≤ (∑ i ∈ S, p i) ^ 2 + 2 * (∑ i ∈ S, p i) * (∑ j ∈ Sᶜ, p j) := by
  refine ⟨fun ⟨α, hα, hle⟩ S ↦ ?_, fun hS ↦ ?_⟩
  · refine ((forall_le_symmPairOutflow_iff hα).1 hle S).trans (add_le_add le_rfl ?_)
    rw [two_mul_sum_mul_sum S Sᶜ p p]
    exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ by
      linarith [hα.2 i j fun h ↦ Finset.mem_compl.1 hj (h ▸ hi), hα.1 j i]
  · let allOff : Finset (Ω × Ω) := (Finset.univ : Finset Ω).offDiag
    have hallOff : IsSymmIrreflPairSet allOff := ⟨fun _ h ↦ (Finset.mem_offDiag.1 h).2.2,
      fun _ _ h ↦ Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
        (Finset.mem_offDiag.1 h).2.2.symm⟩⟩
    obtain ⟨α, hα, _, hle⟩ := (exists_symmPairFlow_extending_iff hp hallOff (α₀ := fun _ _ ↦ 0)
      (fun _ _ _ ↦ le_rfl) fun i j hij hnot ↦
        False.elim (hnot (Finset.mem_offDiag.2 ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩))).2
      fun S ↦ (hS S).trans_eq <| congrArg ((∑ i ∈ S, p i) ^ 2 + ·) <|
        (two_mul_sum_mul_sum S Sᶜ p p).trans <| Finset.sum_congr rfl fun i hi ↦
          Finset.sum_congr rfl fun j hj ↦ (ite_eq_left (Finset.mem_offDiag.2 ⟨Finset.mem_univ i,
            Finset.mem_univ j, fun h : i = j ↦ Finset.mem_compl.1 hj (h ▸ hi)⟩)).symm
    exact ⟨α, hα, hle⟩

private lemma sq_add_two_mul_compl {p : Ω → ℝ} (hp1 : ∑ i : Ω, p i = 1) (S : Finset Ω) :
    (∑ i ∈ S, p i) ^ 2 + 2 * (∑ i ∈ S, p i) * (∑ j ∈ Sᶜ, p j) = 1 - (∑ j ∈ Sᶜ, p j) ^ 2 := by
  have hc : ∑ j ∈ Sᶜ, p j = 1 - ∑ i ∈ S, p i :=
    eq_sub_of_add_eq' ((Finset.sum_add_sum_compl S p).trans hp1)
  rw [hc]; ring

/-- For probability distributions `p` and `q` on `Ω`, the lower-bound system
`∀ S, (∑ i ∈ S, p i)^2 ≤ ∑ i ∈ S, q i` holds if and only if the complementary upper-bound system
`∀ S, ∑ i ∈ S, q i ≤ (∑ i ∈ S, p i)^2 + 2 * (∑ i ∈ S, p i) * (∑ j ∈ Sᶜ, p j)` holds. -/
theorem subset_sq_le_iff_compl_sum_le {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    (∀ S : Finset Ω, (∑ i ∈ S, p i) ^ 2 ≤ ∑ i ∈ S, q i) ↔
      ∀ S : Finset Ω, ∑ i ∈ S, q i ≤ (∑ i ∈ S, p i) ^ 2 + 2 * (∑ i ∈ S, p i) * (∑ j ∈ Sᶜ, p j) := by
  refine ⟨fun h S ↦ ?_, fun h S ↦ ?_⟩
  · linarith [h Sᶜ, (Finset.sum_add_sum_compl S q).trans hq.sum_eq_one,
      sq_add_two_mul_compl hp.sum_eq_one S]
  · have hSc := h Sᶜ; have hpSc := sq_add_two_mul_compl hp.sum_eq_one Sᶜ
    rw [compl_compl] at hSc hpSc; linarith [(Finset.sum_add_sum_compl S q).trans hq.sum_eq_one]

/-- For probability distributions `p` and `q` on `Ω`, a symmetric irreflexive off-diagonal pair set
`V`, and a partial flow `α₀` nonnegative and pairwise conservative outside `V`, there exists a
symmetric pairwise flow `α` agreeing with `α₀` outside `V` and satisfying
`∀ i, symmPairOutflow p α i ≤ q i` if and only if every subset `S ⊆ Ω` obeys
`(∑ i ∈ S, p i)^2 + ∑ i ∈ S, ∑ j ∈ Sᶜ, (if (i, j) ∈ V then 0 else α₀ i j) ≤ ∑ i ∈ S, q i`. -/
theorem appendixCLemma2_invariant_iff {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {V : Finset (Ω × Ω)} (hV : IsSymmIrreflPairSet V)
    {α₀ : Ω → Ω → ℝ} (hα₀_nonneg : ∀ i j : Ω, (i, j) ∉ V → 0 ≤ α₀ i j)
    (hα₀_pair : ∀ i j : Ω, i ≠ j → (i, j) ∉ V → α₀ i j + α₀ j i = 2 * p i * p j) :
    (∃ α : Ω → Ω → ℝ, IsSymmPairFlow p α ∧
      (∀ i j : Ω, (i, j) ∉ V → α i j = α₀ i j) ∧ ∀ i : Ω, symmPairOutflow p α i ≤ q i) ↔
      ∀ S : Finset Ω, (∑ i ∈ S, p i) ^ 2 +
        (∑ i ∈ S, ∑ j ∈ Sᶜ, if (i, j) ∈ V then 0 else α₀ i j) ≤ ∑ i ∈ S, q i := by
  have hlhs : (∃ α : Ω → Ω → ℝ, IsSymmPairFlow p α ∧
      (∀ i j : Ω, (i, j) ∉ V → α i j = α₀ i j) ∧ ∀ i : Ω, symmPairOutflow p α i ≤ q i) ↔
      ∃ α : Ω → Ω → ℝ, IsSymmPairFlow p α ∧
        (∀ i j : Ω, (i, j) ∉ V → α i j = α₀ i j) ∧ ∀ i : Ω, q i ≤ symmPairOutflow p α i :=
    exists_congr fun α ↦ and_congr_right fun hα ↦ and_congr_right fun _ ↦
      (symmPairOutflow_eq_iff_le hp hq hα).symm.trans (symmPairOutflow_eq_iff_ge hp hq hα)
  rw [hlhs, exists_symmPairFlow_extending_iff hp.nonneg hV hα₀_nonneg hα₀_pair]
  have hdual (S : Finset Ω) :
      ((∑ u ∈ Sᶜ, p u) ^ 2 +
        ∑ u ∈ Sᶜ, ∑ s ∈ (Sᶜ)ᶜ, if (u, s) ∈ V then 2 * p u * p s else α₀ u s) +
      ((∑ s ∈ S, p s) ^ 2 + ∑ s ∈ S, ∑ u ∈ Sᶜ, if (s, u) ∈ V then 0 else α₀ s u) = 1 := by
    rw [compl_compl]
    have hcomm : (∑ s ∈ S, ∑ u ∈ Sᶜ, if (s, u) ∈ V then 0 else α₀ s u) =
        ∑ u ∈ Sᶜ, ∑ s ∈ S, if (s, u) ∈ V then 0 else α₀ s u := Finset.sum_comm
    have hcross : (∑ u ∈ Sᶜ, ∑ s ∈ S, if (u, s) ∈ V then 2 * p u * p s else α₀ u s) +
        (∑ u ∈ Sᶜ, ∑ s ∈ S, if (s, u) ∈ V then 0 else α₀ s u) =
        2 * (∑ u ∈ Sᶜ, p u) * (∑ s ∈ S, p s) := by
      rw [← Finset.sum_add_distrib, two_mul_sum_mul_sum Sᶜ S p p]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      by_cases huv : (u, s) ∈ V
      · rw [ite_eq_left huv, ite_eq_left (hV.2 u s huv), add_zero]
      · rw [ite_eq_right huv, ite_eq_right (fun h ↦ huv (hV.2 s u h)),
          hα₀_pair u s (fun h ↦ Finset.mem_compl.1 hu (h ▸ hs)) huv]
    have hpSc := sq_add_two_mul_compl hp.sum_eq_one Sᶜ; rw [compl_compl] at hpSc; linarith
  refine ⟨fun h S ↦ ?_, fun h S ↦ ?_⟩
  · linarith [h Sᶜ, (Finset.sum_add_sum_compl S q).trans hq.sum_eq_one, hdual S]
  · have hSc := h Sᶜ; have hd := hdual Sᶜ; rw [compl_compl] at hSc hd
    linarith [(Finset.sum_add_sum_compl S q).trans hq.sum_eq_one]

/-- For probability distributions `p` and `q` on `Ω`, there exists a symmetric pairwise flow `α`
for `p` achieving exact outflow `symmPairOutflow p α = q` if and only if `(∑ i ∈ S, p i)^2 ≤
∑ i ∈ S, q i` holds for every subset `S ⊆ Ω`. -/
theorem appendixCLemma2_iff {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    (∃ α : Ω → Ω → ℝ, IsSymmPairFlow p α ∧ symmPairOutflow p α = q) ↔
      ∀ S : Finset Ω, (∑ i ∈ S, p i) ^ 2 ≤ ∑ i ∈ S, q i := by
  rw [subset_sq_le_iff_compl_sum_le hp hq, ← exists_isSymmPairFlow_le_iff hp.nonneg q]
  refine exists_congr fun α ↦ and_congr_right fun hα ↦ ?_
  rw [funext_iff, symmPairOutflow_eq_iff_ge hp hq hα]

/-- Under a probability distribution `p` on `Ω`, `z ≤ importanceAcceptProb (iidDraftDist 2 p) q β`
holds for some two-draft importance-weighted kernel `β` if and only if there exist `t : Ω → ℝ` and a
symmetric pairwise flow `α` for `p` with `z ≤ ∑ i, t i`, `∀ i, t i ≤ q i`, and
`∀ i, t i ≤ symmPairOutflow p α i`. -/
theorem appendixELemma1_iff {p q : Ω → ℝ} (hp : IsProbDist p) (z : ℝ) :
    (∃ β : (Fin 2 → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel β ∧ z ≤ importanceAcceptProb (iidDraftDist 2 p) q β) ↔
      ∃ (t : Ω → ℝ) (α : Ω → Ω → ℝ), IsSymmPairFlow p α ∧ z ≤ ∑ i : Ω, t i ∧
        (∀ i : Ω, t i ≤ q i) ∧ ∀ i : Ω, t i ≤ symmPairOutflow p α i := by
  refine ⟨fun ⟨β, hβ, hz⟩ ↦ ⟨fun i ↦ min (q i) (symmPairOutflow p (kernelToSymmPairFlow p β) i),
    kernelToSymmPairFlow p β, isSymmPairFlow_kernelToSymmPairFlow hp hβ, ?_,
    fun _ ↦ min_le_left _ _, fun _ ↦ min_le_right _ _⟩, fun ⟨t, α, hα, hz, htq, htα⟩ ↦
    ⟨symmPairFlowToKernel p α, isImportanceWeightedKernel_symmPairFlowToKernel hα, ?_⟩⟩
  · rwa [importanceAcceptProb_eq_sum_min_symmPairOutflow hβ] at hz
  · rw [importanceAcceptProb_symmPairFlowToKernel hα]
    exact hz.trans (Finset.sum_le_sum fun i _ ↦ le_min (htq i) (htα i))

/-- Under a probability distribution `p` on `Ω`, `z ≤ importanceAcceptProb (iidDraftDist 2 p) q β`
holds for some importance-weighted kernel `β` if and only if there exists `t : Ω → ℝ` with
`z ≤ ∑ i, t i`, `∀ i, t i ≤ q i`, and `∀ S, ∑ i ∈ S, t i ≤ (∑ i ∈ S, p i)^2 +
2 * (∑ i ∈ S, p i) * (∑ j ∈ Sᶜ, p j)`. -/
theorem exists_isImportanceWeightedKernel_le_acceptProb_iff {p q : Ω → ℝ} (hp : IsProbDist p)
    (z : ℝ) : (∃ β : (Fin 2 → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel β ∧ z ≤ importanceAcceptProb (iidDraftDist 2 p) q β) ↔
      ∃ t : Ω → ℝ, z ≤ ∑ i : Ω, t i ∧ (∀ i : Ω, t i ≤ q i) ∧ ∀ S : Finset Ω,
        ∑ i ∈ S, t i ≤ (∑ i ∈ S, p i) ^ 2 + 2 * (∑ i ∈ S, p i) * (∑ j ∈ Sᶜ, p j) := by
  rw [appendixELemma1_iff hp z]
  exact exists_congr fun t ↦ ⟨fun ⟨α, hα, hz, htq, htα⟩ ↦
      ⟨hz, htq, (exists_isSymmPairFlow_le_iff hp.nonneg t).1 ⟨α, hα, htα⟩⟩,
    fun ⟨hz, htq, htS⟩ ↦ let ⟨α, hα, htα⟩ := (exists_isSymmPairFlow_le_iff hp.nonneg t).2 htS
      ⟨α, hα, hz, htq, htα⟩⟩

end PairElimination
end Papers.arxiv_2410_18234
