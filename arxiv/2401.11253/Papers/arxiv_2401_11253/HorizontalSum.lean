module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_11253.Likelihood

/-!
# Horizontal Sums of Classical and Quantum Models

This module formalizes Sections 5 and 8 of Mirko Navara and Jan Ševic,
*"Maximum Likelihood Estimators of Quantum Probabilities"* (`arXiv:2401.11253v1`):

1. **Horizontal sums of hypergraphs** (`horizontalSum`): outcome set $\bigcup_{i \in s} V(H_i)$ and
   operation set $\bigcup_{i \in s} E(H_i)$, outcome-hypergraph closure, reindexing invariance, and
   probability characterization `isProb_horizontalSum_iff`.
2. **Subset counts and likelihood factorization** (`subsetCount`, `likelihood_horizontalSum`,
   `logLikelihood_horizontalSum`): factorization $L(p) = \prod_{i \in s} L_{H_i}(p)$ and additive
   log-likelihood $\ell(p) = \sum_{i \in s} \ell_{H_i}(p)$ across vertex-disjoint summands.
3. **Horizontal-sum MLE decomposition** (`isMLE_horizontalSum_of_forall`, `isMLE_horizontalSum_iff`,
   `isMLE_horizontalSum_classical_iff`, `div_eq_blockCount_of_isMLE_horizontalSum_classical`):
   global MLE reduces independently to each summand, and for horizontal sums of classical models
   yields the closed-form empirical estimator and blockwise constant ratio $n(x)/p(x) = n(A_i)$.

## Main declarations

- `horizontalSum`, `isOutcomeHypergraph_horizontalSum`, `isProb_horizontalSum_iff`:
  horizontal sum hypergraph construction and probability assignment characterization.
- `subsetCount`, `likelihood_horizontalSum`, `logLikelihood_horizontalSum`:
  subset frequency sums and horizontal-sum likelihood/log-likelihood factorization.
- `isMLE_horizontalSum_iff`, `isMLE_horizontalSum_classical_iff`,
  `div_eq_blockCount_of_isMLE_horizontalSum_classical`: MLE decomposition for horizontal sums of
  quantum and classical models.

## Source correspondence

- Section 5 (`\label{s:horizontal_BAs}`, lines 375–415):
  `subsetCount`, `logLikelihood_horizontalSum`, `isMLE_horizontalSum_classical_iff`,
  `div_eq_blockCount_of_isMLE_horizontalSum_classical`.
- Section 8 (`\label{s:horizontal}`, lines 609–626): `horizontalSum`,
  `isOutcomeHypergraph_horizontalSum`, `isProb_horizontalSum_iff`, `likelihood_horizontalSum`,
  `isMLE_horizontalSum_of_forall`, `isMLE_horizontalSum_iff`.

## Formalization Notes

None for finite vertex-disjoint horizontal sums under positive summand counts and positive-state
existence on each summand.
-/

public section

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph

section SubsetCounts

variable {α : Type*}

/-- Total outcome count $n(S) = \sum_{x \in S} n(x)$ on an outcome subset `S : Set α`
(Sections 5–7 & 10). -/
noncomputable def subsetCount (S : Set α) (n : α → ℕ) : ℕ :=
  ∑ᶠ x ∈ S, n x

/-- Definitional unfolding of `subsetCount`. -/
lemma subsetCount_def (S : Set α) (n : α → ℕ) :
    subsetCount S n = ∑ᶠ x ∈ S, n x := by rfl

@[simp, grind =]
theorem subsetCount_eq_sum_toFinset {S : Set α} (hS : S.Finite) (n : α → ℕ) :
    subsetCount S n = ∑ x ∈ hS.toFinset, n x := by
  rw [subsetCount_def, finsum_mem_eq_finite_toFinset_sum n hS]

/-- Coercion to `ℝ` of `subsetCount` over a finite outcome subset `S`. -/
theorem subsetCount_cast_eq_sum_toFinset {S : Set α} (hS : S.Finite) (n : α → ℕ) :
    (subsetCount S n : ℝ) = ∑ x ∈ hS.toFinset, (n x : ℝ) := by
  rw [subsetCount_eq_sum_toFinset hS, Nat.cast_sum]

/-- `0 < subsetCount S n` iff there exists an outcome `x ∈ S` with `0 < n x`. -/
theorem subsetCount_pos_iff {S : Set α} (hS : S.Finite) {n : α → ℕ} :
    0 < subsetCount S n ↔ ∃ x ∈ S, 0 < n x := by
  rw [subsetCount_eq_sum_toFinset hS, Finset.sum_pos_iff]
  refine ⟨fun ⟨x, hx, hnx⟩ ↦ ⟨x, hS.mem_toFinset.mp hx, hnx⟩,
    fun ⟨x, hx, hnx⟩ ↦ ⟨x, hS.mem_toFinset.mpr hx, hnx⟩⟩

end SubsetCounts

section HorizontalSum

variable {ι α : Type*}

/-- The *horizontal sum* of a finite family of hypergraphs `(H i)_{i ∈ s}` (Section 8
`\label{s:horizontal}`, lines 611–614): outcome set $\bigcup_{i \in s} V(H_i)$ and operation set
$\bigcup_{i \in s} E(H_i)$. -/
def horizontalSum (s : Finset ι) (H : ι → Hypergraph α) : Hypergraph α where
  vertexSet := ⋃ i ∈ s, V(H i)
  edgeSet := ⋃ i ∈ s, E(H i)
  subset_vertexSet_of_mem_edgeSet' B hB := by
    rcases Set.mem_iUnion₂.mp hB with ⟨i, hi, hBi⟩
    exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨i, hi, (H i).mem_vertexSet_of_mem_edgeSet hBi hx⟩

/-- Definitional unfolding of `horizontalSum`. -/
lemma horizontalSum_def (s : Finset ι) (H : ι → Hypergraph α) :
    V(horizontalSum s H) = (⋃ i ∈ s, V(H i)) ∧ E(horizontalSum s H) = ⋃ i ∈ s, E(H i) :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem horizontalSum_vertexSet (s : Finset ι) (H : ι → Hypergraph α) :
    V(horizontalSum s H) = ⋃ i ∈ s, V(H i) := by rfl

@[simp, grind =]
theorem horizontalSum_edgeSet (s : Finset ι) (H : ι → Hypergraph α) :
    E(horizontalSum s H) = ⋃ i ∈ s, E(H i) := by rfl

/-- A horizontal sum of a non-empty finite family of outcome hypergraphs is an outcome
hypergraph. -/
theorem isOutcomeHypergraph_horizontalSum {s : Finset ι} (hs : s.Nonempty)
    {H : ι → Hypergraph α} (hH : ∀ i ∈ s, IsOutcomeHypergraph (H i)) :
    IsOutcomeHypergraph (horizontalSum s H) := by
  rw [isOutcomeHypergraph_iff]
  refine ⟨s.finite_toSet.biUnion fun i hi ↦ (hH i hi).vertexSet_finite, ?_, ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hs
    obtain ⟨x, hx⟩ := (hH i₀ hi₀).vertexSet_nonempty
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨i₀, hi₀, hx⟩⟩
  · rintro B hB
    rcases Set.mem_iUnion₂.mp hB with ⟨i, hi, hBi⟩
    exact (hH i hi).nonempty_of_mem_edgeSet hBi
  · ext x
    simp only [horizontalSum_edgeSet, horizontalSum_vertexSet, Set.mem_sUnion, Set.mem_iUnion]
    exact ⟨fun ⟨B, ⟨i, hi, hBi⟩, hxB⟩ ↦ ⟨i, hi, (H i).mem_vertexSet_of_mem_edgeSet hBi hxB⟩,
      fun ⟨i, hi, hxi⟩ ↦
        let ⟨B, hBi, hxB⟩ := (hH i hi).exists_mem_edgeSet_of_mem_vertexSet hxi
        ⟨B, ⟨i, hi, hBi⟩, hxB⟩⟩

/-- Reindexing invariance of `horizontalSum` along an equivalence `e : Fin k ≃ s`. -/
theorem horizontalSum_equiv {s : Finset ι} {k : ℕ} (e : Fin k ≃ s) (H : ι → Hypergraph α) :
    horizontalSum Finset.univ (fun i : Fin k ↦ H (e i)) = horizontalSum s H := by
  ext x
  · simp only [horizontalSum_vertexSet, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨fun ⟨i, hx⟩ ↦ ⟨e i, (e i).2, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨e.symm ⟨j, hj⟩, by simpa using hx⟩⟩
  · simp only [horizontalSum_edgeSet, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨fun ⟨i, hx⟩ ↦ ⟨e i, (e i).2, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨e.symm ⟨j, hj⟩, by simpa using hx⟩⟩

/-- Characterization of `IsProb` on a horizontal sum (Section 8, line 617):
`p` is a probability assignment on `horizontalSum s H` iff `IsProb (H i) p` for all `i ∈ s`. -/
theorem isProb_horizontalSum_iff {s : Finset ι} (H : ι → Hypergraph α) {p : α → ℝ} :
    IsProb (horizontalSum s H) p ↔ ∀ i ∈ s, IsProb (H i) p := by
  simp only [isProb_iff, horizontalSum_vertexSet, horizontalSum_edgeSet, Set.mem_iUnion]
  constructor
  · rintro ⟨hv, he⟩ i hi
    exact ⟨fun x hx ↦ hv x ⟨i, hi, hx⟩, fun B hB ↦ he B ⟨i, hi, hB⟩⟩
  · intro hall
    refine ⟨?_, ?_⟩
    · rintro x ⟨i, hi, hxi⟩
      exact (hall i hi).1 x hxi
    · rintro B ⟨i, hi, hBi⟩
      exact (hall i hi).2 B hBi

private lemma biUnion_attach_toFinset_eq [DecidableEq α] {s : Finset ι}
    {S : ι → Set α} {U : Set α} (hU : U = ⋃ i ∈ s, S i)
    (hUf : U.Finite) (hSf : ∀ i ∈ s, (S i).Finite) :
    hUf.toFinset = s.attach.biUnion (fun i ↦ (hSf i.1 i.2).toFinset) := by
  ext x
  simp only [Set.Finite.mem_toFinset, hU, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_attach,
    true_and, Subtype.exists]

private lemma pairwiseDisjoint_attach_toFinset {s : Finset ι} {S : ι → Set α}
    (hdisj : (s : Set ι).PairwiseDisjoint S) (hSf : ∀ i ∈ s, (S i).Finite) :
    (s.attach : Set {i // i ∈ s}).PairwiseDisjoint (fun i ↦ (hSf i.1 i.2).toFinset) := by
  intro i _ j _ hij
  simp only [Function.onFun, Finset.disjoint_left, Set.Finite.mem_toFinset]
  intro x hxi hxj
  exact Set.disjoint_left.mp (hdisj i.2 j.2 fun h ↦ hij (Subtype.ext h)) hxi hxj

/-- **Likelihood factorization on a vertex-disjoint horizontal sum** (Section 8, lines 615–625):
$L(p) = \prod_{i \in s} L_{H_i}(p)$. -/
theorem likelihood_horizontalSum {s : Finset ι} {H : ι → Hypergraph α}
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ V(H i)))
    (hVi : ∀ i ∈ s, V(H i).Finite) (n : α → ℕ) (p : α → ℝ) :
    likelihood (horizontalSum s H) n p = ∏ i ∈ s, likelihood (H i) n p := by
  classical
  have hV_sum : V(horizontalSum s H).Finite := by
    rw [horizontalSum_vertexSet]
    exact s.finite_toSet.biUnion fun i hi ↦ hVi i hi
  rw [likelihood_eq_prod_toFinset hV_sum,
    biUnion_attach_toFinset_eq (horizontalSum_vertexSet s H) hV_sum hVi,
    Finset.prod_biUnion (pairwiseDisjoint_attach_toFinset hdisj hVi)]
  refine Finset.prod_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩) fun i _ ↦ ?_
  exact (likelihood_eq_prod_toFinset (hVi i.1 i.2) n p).symm

/-- **Log-likelihood decomposition on a vertex-disjoint horizontal sum**
(Section 5 `\label{log-likelihood_horizontal}` & Section 8, lines 388–394, 624):
$\ell(p) = \sum_{i \in s} \ell_{H_i}(p)$. -/
theorem logLikelihood_horizontalSum {s : Finset ι} {H : ι → Hypergraph α}
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ V(H i)))
    (hVi : ∀ i ∈ s, V(H i).Finite) (n : α → ℕ) (p : α → ℝ) :
    logLikelihood (horizontalSum s H) n p = ∑ i ∈ s, logLikelihood (H i) n p := by
  classical
  have hV_sum : V(horizontalSum s H).Finite := by
    rw [horizontalSum_vertexSet]
    exact s.finite_toSet.biUnion fun i hi ↦ hVi i hi
  rw [logLikelihood_eq_sum_toFinset hV_sum,
    biUnion_attach_toFinset_eq (horizontalSum_vertexSet s H) hV_sum hVi,
    Finset.sum_biUnion (pairwiseDisjoint_attach_toFinset hdisj hVi)]
  refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩) fun i _ ↦ ?_
  exact (logLikelihood_eq_sum_toFinset (hVi i.1 i.2) n p).symm

/-- Sufficient condition for horizontal-sum MLE: if `IsMLE (H i) n p` for every `i ∈ s`, then
`IsMLE (horizontalSum s H) n p` (Section 8, lines 617–625). -/
theorem isMLE_horizontalSum_of_forall {s : Finset ι} {H : ι → Hypergraph α}
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ V(H i)))
    (hVi : ∀ i ∈ s, V(H i).Finite) {n : α → ℕ} {p : α → ℝ}
    (hall : ∀ i ∈ s, IsMLE (H i) n p) :
    IsMLE (horizontalSum s H) n p := by
  rw [isMLE_iff]
  refine ⟨(isProb_horizontalSum_iff H).mpr fun i hi ↦ (hall i hi).isProb, fun q hq ↦ ?_⟩
  have hq_i := (isProb_horizontalSum_iff H).mp hq
  rw [likelihood_horizontalSum hdisj hVi, likelihood_horizontalSum hdisj hVi]
  refine Finset.prod_le_prod₀ (fun i hi ↦ likelihood_nonneg_of_isProb (hVi i hi) n (hq_i i hi))
    (fun i hi ↦ (hall i hi).le (hq_i i hi))

/-- **MLE decomposition for horizontal sums of quantum models** (Section 8 `\label{s:horizontal}`,
lines 615–626): when the summands are vertex-disjoint with finite vertex sets and each summand
admits a probability state strictly positive on its observed outcomes, `p` is an MLE on
`horizontalSum s H` if and only if `p` is an MLE on every summand `H i` (`i ∈ s`). -/
theorem isMLE_horizontalSum_iff {s : Finset ι} {H : ι → Hypergraph α}
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ V(H i)))
    (hVi : ∀ i ∈ s, V(H i).Finite) {n : α → ℕ}
    (hex : ∀ i ∈ s, ∃ p₀ : α → ℝ, IsProb (H i) p₀ ∧ ∀ x ∈ V(H i), 0 < n x → 0 < p₀ x)
    {p : α → ℝ} :
    IsMLE (horizontalSum s H) n p ↔ ∀ i ∈ s, IsMLE (H i) n p := by
  classical
  refine ⟨fun hmle i₀ hi₀ ↦ ?_, isMLE_horizontalSum_of_forall hdisj hVi⟩
  have hp_i := (isProb_horizontalSum_iff H).mp hmle.isProb
  let w : ι → α → ℝ := fun i ↦ if hi : i ∈ s then (hex i hi).choose else fun _ ↦ 0
  have hw_spec : ∀ i ∈ s, IsProb (H i) (w i) ∧ ∀ x ∈ V(H i), 0 < n x → 0 < w i x := by
    intro i hi
    simpa only [w, hi, ↓reduceDIte] using (hex i hi).choose_spec
  let P₀ : α → ℝ := fun x ↦
    if hx : ∃ i ∈ s, x ∈ V(H i) then w hx.choose x else 0
  have hP₀_eq : ∀ i ∈ s, Set.EqOn P₀ (w i) V(H i) := by
    intro i hi x hx
    have hex_i : ∃ j ∈ s, x ∈ V(H j) := ⟨i, hi, hx⟩
    have hj : hex_i.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hex_i.choose_spec.1 hi hne) hex_i.choose_spec.2 hx
    simp only [P₀, hex_i, ↓reduceDIte]
    rw [hj]
  have hP₀_prob : IsProb (horizontalSum s H) P₀ := by
    rw [isProb_horizontalSum_iff]
    intro i hi
    exact (IsProb.congr (hP₀_eq i hi)).mpr (hw_spec i hi).1
  have hP₀_pos : 0 < likelihood (horizontalSum s H) n P₀ := by
    rw [likelihood_horizontalSum hdisj hVi]
    refine Finset.prod_pos fun i hi ↦ ?_
    rw [likelihood_congr (hP₀_eq i hi)]
    exact (likelihood_pos_iff_of_isProb (hVi i hi) (hw_spec i hi).1).mpr (hw_spec i hi).2
  have hp_pos_all : ∀ i ∈ s, 0 < likelihood (H i) n p := by
    have hprod_pos : 0 < ∏ i ∈ s, likelihood (H i) n p := by
      rw [← likelihood_horizontalSum hdisj hVi]
      exact lt_of_lt_of_le hP₀_pos (hmle.le hP₀_prob)
    intro i hi
    by_contra hnot
    have hp0 : likelihood (H i) n p = 0 :=
      le_antisymm (not_lt.mp hnot) (likelihood_nonneg_of_isProb (hVi i hi) n (hp_i i hi))
    have hprod0 : ∏ j ∈ s, likelihood (H j) n p = 0 := Finset.prod_eq_zero hi hp0
    linarith
  rw [isMLE_iff]
  refine ⟨hp_i i₀ hi₀, fun q₀ hq₀ ↦ ?_⟩
  let q : α → ℝ := fun x ↦ if x ∈ V(H i₀) then q₀ x else p x
  have hq_prob : IsProb (horizontalSum s H) q := by
    rw [isProb_horizontalSum_iff]
    intro i hi
    by_cases hii₀ : i = i₀
    · subst hii₀
      exact (IsProb.congr fun x hx ↦ by simp [q, hx]).mp hq₀
    · have hEq : Set.EqOn q p V(H i) := fun x hx ↦ by
        have hxnot : x ∉ V(H i₀) := Set.disjoint_left.mp (hdisj hi hi₀ hii₀) hx
        simp [q, hxnot]
      exact (IsProb.congr hEq).mpr (hp_i i hi)
  have hle := hmle.le hq_prob
  rw [likelihood_horizontalSum hdisj hVi, likelihood_horizontalSum hdisj hVi] at hle
  have hprod_other :
      ∏ i ∈ s.erase i₀, likelihood (H i) n q = ∏ i ∈ s.erase i₀, likelihood (H i) n p := by
    refine Finset.prod_congr rfl fun i hi ↦ likelihood_congr fun x hx ↦ ?_
    have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hxnot : x ∉ V(H i₀) :=
      Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hi).2 hi₀ hine) hx
    simp [q, hxnot]
  have hq_i₀ : likelihood (H i₀) n q = likelihood (H i₀) n q₀ :=
    likelihood_congr fun x hx ↦ by simp [q, hx]
  rw [← Finset.mul_prod_erase s _ hi₀, ← Finset.mul_prod_erase s _ hi₀, hq_i₀, hprod_other] at hle
  have hprod_pos : 0 < ∏ i ∈ s.erase i₀, likelihood (H i) n p :=
    Finset.prod_pos fun i hi ↦ hp_pos_all i (Finset.mem_erase.mp hi).2
  exact le_of_mul_le_mul_right hle hprod_pos

/-- **Closed-form MLE for a horizontal sum of classical models**
(Section 5 `\label{s:horizontal_BAs}`, equation `\label{s:horizontal_BAs_max}`, lines 375–407):
for mutually disjoint finite classical operations `A i` (`i ∈ s`), each with at least one observed
outcome, `p` is an MLE on `horizontalSum s (fun i ↦ classicalHypergraph (A i))` iff
$p(x) = n(x) / n(A_i)$ for all `i ∈ s` and `x ∈ A i`. -/
theorem isMLE_horizontalSum_classical_iff {s : Finset ι} {A : ι → Set α}
    (hdisj : (s : Set ι).PairwiseDisjoint A) (hAf : ∀ i ∈ s, (A i).Finite)
    {n : α → ℕ} (hn : ∀ i ∈ s, ∃ y ∈ A i, 0 < n y) {p : α → ℝ} :
    IsMLE (horizontalSum s (fun i ↦ classicalHypergraph (A i))) n p ↔
      ∀ i (hi : i ∈ s), ∀ x ∈ A i, p x = (n x : ℝ) / ∑ y ∈ (hAf i hi).toFinset, (n y : ℝ) := by
  have hdisj' : (s : Set ι).PairwiseDisjoint (fun i ↦ V(classicalHypergraph (A i))) := by
    intro i hi j hj hij
    simpa only [Function.onFun, classicalHypergraph_vertexSet] using hdisj hi hj hij
  have hVi : ∀ i ∈ s, V(classicalHypergraph (A i)).Finite := fun i hi ↦ by
    rw [classicalHypergraph_vertexSet]; exact hAf i hi
  have hex : ∀ i ∈ s, ∃ p₀ : α → ℝ,
      IsProb (classicalHypergraph (A i)) p₀ ∧
        ∀ x ∈ V(classicalHypergraph (A i)), 0 < n x → 0 < p₀ x := by
    intro i hi
    refine ⟨fun x ↦ (n x : ℝ) / ∑ y ∈ (hAf i hi).toFinset, (n y : ℝ),
      isProb_classical_empirical (hAf i hi) (hn i hi), fun x _ hnx ↦ ?_⟩
    obtain ⟨y₀, hy₀, hny₀⟩ := hn i hi
    have hsum_pos : 0 < ∑ y ∈ (hAf i hi).toFinset, (n y : ℝ) :=
      Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
        ⟨y₀, (hAf i hi).mem_toFinset.mpr hy₀, by exact_mod_cast hny₀⟩
    exact div_pos (by exact_mod_cast hnx) hsum_pos
  rw [isMLE_horizontalSum_iff hdisj' hVi hex]
  exact forall₂_congr fun i hi ↦ isMLE_classical_iff (hAf i hi) (hn i hi)

/-- **Constant-ratio property for horizontal sums of classical models**
(Section 5 `\label{s:horizontal_BAs_ratio}`, lines 408–412): at the MLE on a horizontal sum of
classical operations, for each `i ∈ s` and `x ∈ A i` with `0 < n x`, the ratio `n x / p x` depends
only on `i` and equals $n(A_i) = \sum_{y \in A_i} n(y)$. -/
theorem div_eq_blockCount_of_isMLE_horizontalSum_classical {s : Finset ι} {A : ι → Set α}
    (hdisj : (s : Set ι).PairwiseDisjoint A) (hAf : ∀ i ∈ s, (A i).Finite)
    {n : α → ℕ} (hn : ∀ i ∈ s, ∃ y ∈ A i, 0 < n y) {p : α → ℝ}
    (hmle : IsMLE (horizontalSum s (fun i ↦ classicalHypergraph (A i))) n p)
    {i : ι} (hi : i ∈ s) {x : α} (hx : x ∈ A i) (hnx : 0 < n x) :
    (n x : ℝ) / p x = (subsetCount (A i) n : ℝ) := by
  have hpx := (isMLE_horizontalSum_classical_iff hdisj hAf hn).mp hmle i hi x hx
  have hsum_pos : (∑ y ∈ (hAf i hi).toFinset, (n y : ℝ)) ≠ 0 := by
    obtain ⟨y₀, hy₀, hny₀⟩ := hn i hi
    exact (Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
      ⟨y₀, (hAf i hi).mem_toFinset.mpr hy₀, by exact_mod_cast hny₀⟩).ne'
  have hnx_ne : (n x : ℝ) ≠ 0 := by exact_mod_cast hnx.ne'
  rw [subsetCount_cast_eq_sum_toFinset (hAf i hi), hpx, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ hnx_ne]

end HorizontalSum

end Papers.arxiv_2401_11253
