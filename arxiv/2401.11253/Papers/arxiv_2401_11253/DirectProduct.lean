module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_11253.HorizontalSum
import Mathlib.Algebra.BigOperators.Field

/-!
# Direct Products of Quantum Probability Models

This module formalizes Section 7 of Mirko Navara and Jan Ševic,
*"Maximum Likelihood Estimators of Quantum Probabilities"* (`arXiv:2401.11253v1`):

1. **Direct product hypergraphs** (`directProd`, `isOutcomeHypergraph_directProd`,
   `directProd_equiv`): vertex set $\bigcup_{j \in s} V(H_j)$ and edge set
   $\{\bigcup_{j \in s} C_j \mid \forall j \in s, C_j \in E(H_j)\}$.
2. **Factor and conditional probabilities** (`finsum_edge_eq_of_isProb_directProd`, `factorProb`,
   `sum_factorProb_eq_one`, `condProb`, `isProb_condProb`, `isProb_directProd_glue`): proof of
   `\label{eq:C_1}` showing $\sum_{x \in C} p(x)$ is independent of $C \in E(H_i)$, conditional
   probability assignments $p(x \mid B_i) = p(x)/p(B_i)$, and gluing of factor states.
3. **Two-step product MLE decomposition** (`likelihood_directProd_eq`,
   `logLikelihood_directProd_eq`, `isMLE_directProd_iff`, `isMLE_directProd_iff_eq_mul`):
   factorization of likelihood and log-likelihood across factor weights and conditional
   distributions, and reduction of global MLE on `directProd s H` to empirical factor weights
   `\label{eq.product}` plus factorwise MLEs.

## Main declarations

- `directProd`, `isOutcomeHypergraph_directProd`, `directProd_equiv`:
  direct product of finite outcome hypergraphs.
- `finsum_edge_eq_of_isProb_directProd`, `factorProb`, `sum_factorProb_eq_one`, `condProb`,
  `isProb_condProb`, `isProb_directProd_glue`: factor and conditional probability API.
- `likelihood_directProd_eq`, `logLikelihood_directProd_eq`, `isMLE_directProd_iff`,
  `isMLE_directProd_iff_eq_mul`: two-step MLE decomposition for direct products.

## Source correspondence

- Section 7 (`\label{s:products}`, lines 523–604):
  all declarations in this module.

## Formalization Notes

None for finite vertex-disjoint outcome hypergraphs with positive factor counts and positive
factor states.
-/

public section

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph

section DirectProduct

variable {ι α : Type*}

/-- The *direct product* (Section 7 `\label{s:products}`, lines 527–532) of a finite family of
hypergraphs `(H j)_{j ∈ s}`: outcome set $\bigcup_{j \in s} V(H_j)$ and operation set
$\bigl\{\bigcup_{j \in s} C_j \;\big|\; \forall j \in s,\, C_j \in E(H_j)\bigr\}$. -/
def directProd (s : Finset ι) (H : ι → Hypergraph α) : Hypergraph α where
  vertexSet := ⋃ j ∈ s, V(H j)
  edgeSet := {B : Set α | ∃ C : ι → Set α, (∀ j ∈ s, C j ∈ E(H j)) ∧ B = ⋃ j ∈ s, C j}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨C, hC, rfl⟩
    exact Set.iUnion₂_mono fun j hj ↦ (H j).subset_vertexSet_of_mem_edgeSet (hC j hj)

/-- Definitional unfolding of `directProd`. -/
lemma directProd_def (s : Finset ι) (H : ι → Hypergraph α) :
    V(directProd s H) = (⋃ j ∈ s, V(H j)) ∧
      E(directProd s H) =
        {B : Set α | ∃ C : ι → Set α, (∀ j ∈ s, C j ∈ E(H j)) ∧ B = ⋃ j ∈ s, C j} :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem directProd_vertexSet (s : Finset ι) (H : ι → Hypergraph α) :
    V(directProd s H) = ⋃ j ∈ s, V(H j) := by rfl

@[simp, grind =]
theorem directProd_edgeSet (s : Finset ι) (H : ι → Hypergraph α) :
    E(directProd s H) =
      {B : Set α | ∃ C : ι → Set α, (∀ j ∈ s, C j ∈ E(H j)) ∧ B = ⋃ j ∈ s, C j} := by rfl

@[grind =]
theorem mem_directProd_edgeSet_iff {s : Finset ι} {H : ι → Hypergraph α} {B : Set α} :
    B ∈ E(directProd s H) ↔
      ∃ C : ι → Set α, (∀ j ∈ s, C j ∈ E(H j)) ∧ B = ⋃ j ∈ s, C j := by rfl

/-- A direct product of a non-empty finite family of outcome hypergraphs is an outcome
hypergraph. -/
theorem isOutcomeHypergraph_directProd {s : Finset ι} (hs : s.Nonempty) {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j)) :
    IsOutcomeHypergraph (directProd s H) := by
  classical
  rw [isOutcomeHypergraph_iff]
  obtain ⟨j₀, hj₀⟩ := hs
  refine ⟨s.finite_toSet.biUnion fun j hj ↦ (hH j hj).vertexSet_finite, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (hH j₀ hj₀).vertexSet_nonempty
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨j₀, hj₀, hx⟩⟩
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨x, hx⟩ := (hH j₀ hj₀).nonempty_of_mem_edgeSet (hC j₀ hj₀)
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨j₀, hj₀, hx⟩⟩
  · refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rcases Set.mem_sUnion.mp hx with ⟨B, hB, hxB⟩
      exact (directProd s H).mem_vertexSet_of_mem_edgeSet hB hxB
    · rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
      obtain ⟨B₀, hB₀, hxB₀⟩ := (hH i hi).exists_mem_edgeSet_of_mem_vertexSet hxi
      let C : ι → Set α := fun j ↦
        if hj : j = i then B₀
        else if hjs : j ∈ s then ((hH j hjs).edgeSet_nonempty).choose
        else ∅
      have hC : ∀ j ∈ s, C j ∈ E(H j) := fun j hjs ↦ by
        by_cases hj : j = i
        · subst hj; simpa [C] using hB₀
        · simp only [C, hj, hjs, ↓reduceDIte]
          exact ((hH j hjs).edgeSet_nonempty).choose_spec
      refine Set.mem_sUnion.mpr ⟨⋃ j ∈ s, C j, ⟨C, hC, rfl⟩, Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩⟩
      simpa [C] using hxB₀

/-- Reindexing invariance of `directProd` along an equivalence `e : Fin k ≃ s`. -/
theorem directProd_equiv {s : Finset ι} {k : ℕ} (e : Fin k ≃ s) (H : ι → Hypergraph α) :
    directProd Finset.univ (fun i : Fin k ↦ H (e i)) = directProd s H := by
  classical
  ext x
  · simp only [directProd_vertexSet, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨fun ⟨i, hx⟩ ↦ ⟨e i, (e i).2, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨e.symm ⟨j, hj⟩, by simpa using hx⟩⟩
  · simp only [mem_directProd_edgeSet_iff, Finset.mem_univ, Set.iUnion_true, true_imp_iff]
    constructor
    · rintro ⟨C, hC, rfl⟩
      refine ⟨fun j ↦ if hj : j ∈ s then C (e.symm ⟨j, hj⟩) else ∅,
        fun j hj ↦ by simp only [hj, ↓reduceDIte]; simpa using hC (e.symm ⟨j, hj⟩), ?_⟩
      ext y
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hy⟩ ↦ ⟨e i, (e i).2, by simpa [(e i).2] using hy⟩,
        fun ⟨j, hj, hy⟩ ↦ ⟨e.symm ⟨j, hj⟩, by simpa [hj] using hy⟩⟩
    · rintro ⟨C, hC, rfl⟩
      refine ⟨fun i ↦ C (e i), fun i ↦ hC (e i) (e i).2, ?_⟩
      ext y
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨j, hj, hy⟩ ↦ ⟨e.symm ⟨j, hj⟩, by simpa using hy⟩,
        fun ⟨i, hy⟩ ↦ ⟨e i, (e i).2, hy⟩⟩

private lemma finsum_biUnion_of_pairwiseDisjoint {t : Finset ι}
    {C : ι → Set α} (hCf : ∀ j ∈ t, (C j).Finite)
    (hdisj : (t : Set ι).PairwiseDisjoint C) (f : α → ℝ) :
    (∑ᶠ x ∈ (⋃ j ∈ t, C j), f x) = ∑ j ∈ t, ∑ᶠ x ∈ C j, f x := by
  classical
  have hUf : (⋃ j ∈ t, C j).Finite := t.finite_toSet.biUnion hCf
  rw [finsum_mem_eq_finite_toFinset_sum f hUf]
  have heq : hUf.toFinset = t.attach.biUnion (fun j ↦ (hCf j.1 j.2).toFinset) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Subtype.exists]
  have hdisjFin :
      (t.attach : Set {j // j ∈ t}).PairwiseDisjoint (fun j ↦ (hCf j.1 j.2).toFinset) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left, Set.Finite.mem_toFinset]
    intro x hxi hxj
    exact Set.disjoint_left.mp (hdisj i.2 j.2 fun h ↦ hij (Subtype.ext h)) hxi hxj
  rw [heq, Finset.sum_biUnion hdisjFin]
  refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩) fun j _ ↦ ?_
  exact (finsum_mem_eq_finite_toFinset_sum f (hCf j.1 j.2)).symm

/-- **Independence of factor edge sums** (Section 7, equation `(9)` / `\label{eq:C_1}`,
lines 539–545): for any probability assignment `p` on `directProd s H` of vertex-disjoint outcome
hypergraphs, the sum $\sum_{x \in C} p(x)$ is independent of the choice of operation `C ∈ E(H i)`.
-/
theorem finsum_edge_eq_of_isProb_directProd {s : Finset ι} {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    {p : α → ℝ} (hp : IsProb (directProd s H) p) {i : ι} (hi : i ∈ s)
    {C₁ C₂ : Set α} (hC₁ : C₁ ∈ E(H i)) (hC₂ : C₂ ∈ E(H i)) :
    (∑ᶠ x ∈ C₁, p x) = ∑ᶠ x ∈ C₂, p x := by
  classical
  let C₀ : ι → Set α := fun j ↦
    if hj : j ∈ s then ((hH j hj).edgeSet_nonempty).choose else ∅
  have hC₀ : ∀ j ∈ s, C₀ j ∈ E(H j) := fun j hj ↦ by
    simp only [C₀, hj, ↓reduceDIte]
    exact ((hH j hj).edgeSet_nonempty).choose_spec
  let D₁ : ι → Set α := fun j ↦ if j = i then C₁ else C₀ j
  let D₂ : ι → Set α := fun j ↦ if j = i then C₂ else C₀ j
  have hD₁_mem : (⋃ j ∈ s, D₁ j) ∈ E(directProd s H) :=
    ⟨D₁, fun j hj ↦ by by_cases hji : j = i <;> simp [D₁, hji, hC₁, hC₀ j hj], rfl⟩
  have hD₂_mem : (⋃ j ∈ s, D₂ j) ∈ E(directProd s H) :=
    ⟨D₂, fun j hj ↦ by by_cases hji : j = i <;> simp [D₂, hji, hC₂, hC₀ j hj], rfl⟩
  have hD₁_fin : ∀ j ∈ s, (D₁ j).Finite := fun j hj ↦ by
    by_cases hji : j = i
    · subst hji; simpa [D₁] using (hH j hj).finite_of_mem_edgeSet hC₁
    · simpa [D₁, hji] using (hH j hj).finite_of_mem_edgeSet (hC₀ j hj)
  have hD₂_fin : ∀ j ∈ s, (D₂ j).Finite := fun j hj ↦ by
    by_cases hji : j = i
    · subst hji; simpa [D₂] using (hH j hj).finite_of_mem_edgeSet hC₂
    · simpa [D₂, hji] using (hH j hj).finite_of_mem_edgeSet (hC₀ j hj)
  have hD₁_disj : (s : Set ι).PairwiseDisjoint D₁ := fun j₁ hj₁ j₂ hj₂ hne ↦ by
    refine (hdisj hj₁ hj₂ hne).mono ?_ ?_
    · by_cases h1 : j₁ = i
      · subst h1; simpa [D₁] using (H j₁).subset_vertexSet_of_mem_edgeSet hC₁
      · simpa [D₁, h1] using (H j₁).subset_vertexSet_of_mem_edgeSet (hC₀ j₁ hj₁)
    · by_cases h2 : j₂ = i
      · subst h2; simpa [D₁] using (H j₂).subset_vertexSet_of_mem_edgeSet hC₁
      · simpa [D₁, h2] using (H j₂).subset_vertexSet_of_mem_edgeSet (hC₀ j₂ hj₂)
  have hD₂_disj : (s : Set ι).PairwiseDisjoint D₂ := fun j₁ hj₁ j₂ hj₂ hne ↦ by
    refine (hdisj hj₁ hj₂ hne).mono ?_ ?_
    · by_cases h1 : j₁ = i
      · subst h1; simpa [D₂] using (H j₁).subset_vertexSet_of_mem_edgeSet hC₂
      · simpa [D₂, h1] using (H j₁).subset_vertexSet_of_mem_edgeSet (hC₀ j₁ hj₁)
    · by_cases h2 : j₂ = i
      · subst h2; simpa [D₂] using (H j₂).subset_vertexSet_of_mem_edgeSet hC₂
      · simpa [D₂, h2] using (H j₂).subset_vertexSet_of_mem_edgeSet (hC₀ j₂ hj₂)
  have h1 := hp.finsum_eq_one hD₁_mem
  have h2 := hp.finsum_eq_one hD₂_mem
  rw [finsum_biUnion_of_pairwiseDisjoint hD₁_fin hD₁_disj, ← Finset.add_sum_erase s _ hi] at h1
  rw [finsum_biUnion_of_pairwiseDisjoint hD₂_fin hD₂_disj, ← Finset.add_sum_erase s _ hi] at h2
  have htail :
      ∑ j ∈ s.erase i, ∑ᶠ x ∈ D₁ j, p x = ∑ j ∈ s.erase i, ∑ᶠ x ∈ D₂ j, p x := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [D₁, D₂, hji]
  have hD₁i : D₁ i = C₁ := by simp [D₁]
  have hD₂i : D₂ i = C₂ := by simp [D₂]
  linarith [hD₁i ▸ h1, hD₂i ▸ h2]

/-- The *factor probability* $p(B_i)$ of a product component `H i` under `p : α → ℝ`
(Section 7, lines 547–556): $\sum_{x \in C} p(x)$ for an arbitrary operation `C ∈ E(H i)`. -/
noncomputable def factorProb (H : ι → Hypergraph α) (p : α → ℝ) (i : ι) : ℝ :=
  have := Classical.propDecidable E(H i).Nonempty
  if hE : E(H i).Nonempty then ∑ᶠ x ∈ hE.choose, p x else 0

/-- Definitional unfolding of `factorProb`. -/
lemma factorProb_def (H : ι → Hypergraph α) (p : α → ℝ) (i : ι) :
    factorProb H p i =
      (have := Classical.propDecidable E(H i).Nonempty
        if hE : E(H i).Nonempty then ∑ᶠ x ∈ hE.choose, p x else 0) := by
  rfl

/-- Under `IsProb (directProd s H) p`, `factorProb H p i` equals $\sum_{x \in C} p(x)$ for every
operation `C ∈ E(H i)`. -/
theorem factorProb_eq_finsum {s : Finset ι} {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    {p : α → ℝ} (hp : IsProb (directProd s H) p) {i : ι} (hi : i ∈ s)
    {C : Set α} (hC : C ∈ E(H i)) :
    factorProb H p i = ∑ᶠ x ∈ C, p x := by
  classical
  have hE : E(H i).Nonempty := ⟨C, hC⟩
  simp only [factorProb_def, hE, ↓reduceDIte]
  exact finsum_edge_eq_of_isProb_directProd hH hdisj hp hi hE.choose_spec hC

/-- For any `IsProb (directProd s H) p`, the factor probabilities are non-negative. -/
theorem factorProb_nonneg {s : Finset ι} {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    {p : α → ℝ} (hp : IsProb (directProd s H) p) {i : ι} (hi : i ∈ s) :
    0 ≤ factorProb H p i := by
  obtain ⟨C, hC⟩ := (hH i hi).edgeSet_nonempty
  have hCf := (hH i hi).finite_of_mem_edgeSet hC
  rw [factorProb_eq_finsum hH hdisj hp hi hC, finsum_mem_eq_finite_toFinset_sum _ hCf]
  exact Finset.sum_nonneg fun x hx ↦ hp.nonneg (Set.mem_iUnion₂.mpr
    ⟨i, hi, (H i).mem_vertexSet_of_mem_edgeSet hC (hCf.mem_toFinset.mp hx)⟩)

/-- Every outcome `x ∈ V(H i)` has probability bounded above by `factorProb H p i`. -/
theorem le_factorProb_of_mem {s : Finset ι} {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    {p : α → ℝ} (hp : IsProb (directProd s H) p) {i : ι} (hi : i ∈ s)
    {x : α} (hx : x ∈ V(H i)) :
    p x ≤ factorProb H p i := by
  obtain ⟨C, hC, hxC⟩ := (hH i hi).exists_mem_edgeSet_of_mem_vertexSet hx
  have hCf := (hH i hi).finite_of_mem_edgeSet hC
  rw [factorProb_eq_finsum hH hdisj hp hi hC, finsum_mem_eq_finite_toFinset_sum _ hCf]
  exact Finset.single_le_sum (fun y hy ↦ hp.nonneg (Set.mem_iUnion₂.mpr
    ⟨i, hi, (H i).mem_vertexSet_of_mem_edgeSet hC (hCf.mem_toFinset.mp hy)⟩))
    (hCf.mem_toFinset.mpr hxC)

/-- The factor probabilities on a direct product sum to `1`: `∑ i ∈ s, factorProb H p i = 1`. -/
theorem sum_factorProb_eq_one {s : Finset ι} {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    {p : α → ℝ} (hp : IsProb (directProd s H) p) :
    ∑ i ∈ s, factorProb H p i = 1 := by
  classical
  let C : ι → Set α := fun j ↦
    if hj : j ∈ s then ((hH j hj).edgeSet_nonempty).choose else ∅
  have hC : ∀ j ∈ s, C j ∈ E(H j) := fun j hj ↦ by
    simp only [C, hj, ↓reduceDIte]
    exact ((hH j hj).edgeSet_nonempty).choose_spec
  have hCf : ∀ j ∈ s, (C j).Finite := fun j hj ↦ (hH j hj).finite_of_mem_edgeSet (hC j hj)
  have hCdisj : (s : Set ι).PairwiseDisjoint C := fun j₁ hj₁ j₂ hj₂ hne ↦
    (hdisj hj₁ hj₂ hne).mono ((H j₁).subset_vertexSet_of_mem_edgeSet (hC j₁ hj₁))
      ((H j₂).subset_vertexSet_of_mem_edgeSet (hC j₂ hj₂))
  have hBmem : (⋃ j ∈ s, C j) ∈ E(directProd s H) := ⟨C, hC, rfl⟩
  have hsum := hp.finsum_eq_one hBmem
  rw [finsum_biUnion_of_pairwiseDisjoint hCf hCdisj] at hsum
  calc ∑ i ∈ s, factorProb H p i
      = ∑ i ∈ s, ∑ᶠ x ∈ C i, p x :=
        Finset.sum_congr rfl fun i hi ↦ factorProb_eq_finsum hH hdisj hp hi (hC i hi)
    _ = 1 := hsum

/-- Conditional factor probability $p(x \mid B_i) = p(x) / p(B_i)$ (Section 7, line 560). -/
noncomputable def condProb (H : ι → Hypergraph α) (p : α → ℝ) (i : ι) (x : α) : ℝ :=
  p x / factorProb H p i

/-- Definitional unfolding of `condProb`. -/
lemma condProb_def (H : ι → Hypergraph α) (p : α → ℝ) (i : ι) (x : α) :
    condProb H p i x = p x / factorProb H p i := by rfl

/-- When `0 < factorProb H p i`, the conditional probability `condProb H p i` satisfies
`IsProb (H i)` (Section 7, lines 558–562). -/
theorem isProb_condProb {s : Finset ι} {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    {p : α → ℝ} (hp : IsProb (directProd s H) p) {i : ι} (hi : i ∈ s)
    (hpos : 0 < factorProb H p i) :
    IsProb (H i) (condProb H p i) := by
  rw [isProb_iff]
  refine ⟨fun x hx ↦ ⟨div_nonneg (hp.nonneg (Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩)) hpos.le,
      (div_le_one hpos).mpr (le_factorProb_of_mem hH hdisj hp hi hx)⟩, fun C hC ↦ ?_⟩
  have hCf := (hH i hi).finite_of_mem_edgeSet hC
  rw [finsum_mem_eq_finite_toFinset_sum _ hCf]
  simp only [condProb_def, ← Finset.sum_div]
  rw [← finsum_mem_eq_finite_toFinset_sum _ hCf, ← factorProb_eq_finsum hH hdisj hp hi hC,
    div_self hpos.ne']

/-- Gluing probability assignments `q i` (`IsProb (H i) (q i)`) with factor weights `w i ≥ 0`
summing to `1` yields a valid probability assignment on `directProd s H` with `factorProb = w`. -/
theorem isProb_directProd_glue {s : Finset ι} {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    {w : ι → ℝ} (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {q : ι → α → ℝ} (hq : ∀ i ∈ s, IsProb (H i) (q i)) :
    let p : α → ℝ := fun x ↦
      have := Classical.propDecidable
      if hx : ∃ i ∈ s, x ∈ V(H i) then w hx.choose * q hx.choose x else 0
    IsProb (directProd s H) p ∧
      (∀ i ∈ s, factorProb H p i = w i) ∧
      (∀ i ∈ s, ∀ x ∈ V(H i), p x = w i * q i x) := by
  classical
  intro p
  have hp_eq : ∀ i ∈ s, ∀ x ∈ V(H i), p x = w i * q i x := by
    intro i hi x hx
    have hex : ∃ j ∈ s, x ∈ V(H j) := ⟨i, hi, hx⟩
    have hj : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hex.choose_spec.1 hi hne) hex.choose_spec.2 hx
    simp only [p, hex, ↓reduceDIte]
    rw [hj]
  have hw_le_one : ∀ i ∈ s, w i ≤ 1 := fun i hi ↦ by
    rw [← hw_sum]
    exact Finset.single_le_sum hw_nonneg hi
  have hp_prob : IsProb (directProd s H) p := by
    rw [isProb_iff]
    refine ⟨?_, ?_⟩
    · rintro x hx
      rw [directProd_vertexSet, Set.mem_iUnion₂] at hx
      rcases hx with ⟨i, hi, hxi⟩
      rw [hp_eq i hi x hxi]
      exact ⟨mul_nonneg (hw_nonneg i hi) ((hq i hi).nonneg hxi),
        (mul_le_mul (hw_le_one i hi) ((hq i hi).le_one hxi) ((hq i hi).nonneg hxi)
          zero_le_one).trans_eq (mul_one _)⟩
    · rintro B ⟨C, hC, rfl⟩
      have hCf : ∀ j ∈ s, (C j).Finite := fun j hj ↦ (hH j hj).finite_of_mem_edgeSet (hC j hj)
      have hCdisj : (s : Set ι).PairwiseDisjoint C := fun j₁ hj₁ j₂ hj₂ hne ↦
        (hdisj hj₁ hj₂ hne).mono ((H j₁).subset_vertexSet_of_mem_edgeSet (hC j₁ hj₁))
          ((H j₂).subset_vertexSet_of_mem_edgeSet (hC j₂ hj₂))
      rw [finsum_biUnion_of_pairwiseDisjoint hCf hCdisj]
      calc ∑ j ∈ s, ∑ᶠ x ∈ C j, p x
          = ∑ j ∈ s, w j * ∑ᶠ x ∈ C j, q j x := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [finsum_mem_eq_finite_toFinset_sum _ (hCf j hj),
              finsum_mem_eq_finite_toFinset_sum _ (hCf j hj), Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            exact hp_eq j hj x ((H j).mem_vertexSet_of_mem_edgeSet (hC j hj)
              ((hCf j hj).mem_toFinset.mp hx))
        _ = ∑ j ∈ s, w j := by
            refine Finset.sum_congr rfl fun j hj ↦ by
              rw [(hq j hj).finsum_eq_one (hC j hj), mul_one]
        _ = 1 := hw_sum
  refine ⟨hp_prob, fun i hi ↦ ?_, hp_eq⟩
  obtain ⟨C, hC⟩ := (hH i hi).edgeSet_nonempty
  have hCf := (hH i hi).finite_of_mem_edgeSet hC
  rw [factorProb_eq_finsum hH hdisj hp_prob hi hC,
    finsum_mem_eq_finite_toFinset_sum _ hCf]
  calc ∑ x ∈ hCf.toFinset, p x
      = ∑ x ∈ hCf.toFinset, w i * q i x :=
        Finset.sum_congr rfl fun x hx ↦
          hp_eq i hi x ((H i).mem_vertexSet_of_mem_edgeSet hC (hCf.mem_toFinset.mp hx))
    _ = w i * ∑ x ∈ hCf.toFinset, q i x := (Finset.mul_sum _ _ _).symm
    _ = w i := by
        rw [← finsum_mem_eq_finite_toFinset_sum _ hCf, (hq i hi).finsum_eq_one hC, mul_one]

private lemma biUnion_attach_vertexFinset_eq [DecidableEq α] {s : Finset ι}
    {H : ι → Hypergraph α} {U : Set α} (hU : U = ⋃ j ∈ s, V(H j))
    (hUf : U.Finite) (hVi : ∀ j ∈ s, V(H j).Finite) :
    hUf.toFinset = s.attach.biUnion (fun j ↦ (hVi j.1 j.2).toFinset) := by
  ext x
  simp only [Set.Finite.mem_toFinset, hU, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_attach,
    true_and, Subtype.exists]

private lemma pairwiseDisjoint_attach_vertexFinsets {s : Finset ι} {H : ι → Hypergraph α}
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    (hVi : ∀ j ∈ s, V(H j).Finite) :
    (s.attach : Set {j // j ∈ s}).PairwiseDisjoint (fun j ↦ (hVi j.1 j.2).toFinset) := by
  intro i _ j _ hij
  simp only [Function.onFun, Finset.disjoint_left, Set.Finite.mem_toFinset]
  intro x hxi hxj
  exact Set.disjoint_left.mp (hdisj i.2 j.2 fun h ↦ hij (Subtype.ext h)) hxi hxj

private lemma likelihood_directProd_eq_prod {s : Finset ι} {H : ι → Hypergraph α}
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    (hVi : ∀ j ∈ s, V(H j).Finite) (n : α → ℕ) (f : α → ℝ) :
    likelihood (directProd s H) n f = ∏ j ∈ s, likelihood (H j) n f := by
  classical
  have hV_prod : V(directProd s H).Finite := by
    rw [directProd_vertexSet]
    exact s.finite_toSet.biUnion fun j hj ↦ hVi j hj
  rw [likelihood_eq_prod_toFinset hV_prod,
    biUnion_attach_vertexFinset_eq (directProd_vertexSet s H) hV_prod hVi,
    Finset.prod_biUnion (pairwiseDisjoint_attach_vertexFinsets hdisj hVi)]
  refine Finset.prod_bij (fun j _ ↦ j.1) (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩) fun j _ ↦ ?_
  exact (likelihood_eq_prod_toFinset (hVi j.1 j.2) n f).symm

private lemma logLikelihood_directProd_eq_sum {s : Finset ι} {H : ι → Hypergraph α}
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    (hVi : ∀ j ∈ s, V(H j).Finite) (n : α → ℕ) (f : α → ℝ) :
    logLikelihood (directProd s H) n f = ∑ j ∈ s, logLikelihood (H j) n f := by
  classical
  have hV_prod : V(directProd s H).Finite := by
    rw [directProd_vertexSet]
    exact s.finite_toSet.biUnion fun j hj ↦ hVi j hj
  rw [logLikelihood_eq_sum_toFinset hV_prod,
    biUnion_attach_vertexFinset_eq (directProd_vertexSet s H) hV_prod hVi,
    Finset.sum_biUnion (pairwiseDisjoint_attach_vertexFinsets hdisj hVi)]
  refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩) fun j _ ↦ ?_
  exact (logLikelihood_eq_sum_toFinset (hVi j.1 j.2) n f).symm

/-- **Likelihood factorization on a direct product** (Section 7, lines 564–586):
when `0 < factorProb H p j` for all `j ∈ s`,
$L(p) = \bigl(\prod_{j \in s} p(B_j)^{n(B_j)}\bigr) \prod_{j \in s} L_{H_j}(p(\cdot \mid B_j))$. -/
theorem likelihood_directProd_eq {s : Finset ι} {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    (n : α → ℕ) {p : α → ℝ}
    (hpos : ∀ j ∈ s, 0 < factorProb H p j) :
    likelihood (directProd s H) n p =
      (∏ j ∈ s, factorProb H p j ^ subsetCount V(H j) n) *
        ∏ j ∈ s, likelihood (H j) n (condProb H p j) := by
  have hVi : ∀ j ∈ s, V(H j).Finite := fun j hj ↦ (hH j hj).vertexSet_finite
  rw [likelihood_directProd_eq_prod hdisj hVi n p, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hVj := hVi j hj
  rw [likelihood_eq_prod_toFinset hVj, likelihood_eq_prod_toFinset hVj,
    subsetCount_eq_sum_toFinset hVj, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← mul_pow, condProb_def, mul_div_cancel₀ _ (hpos j hj).ne']

/-- **Log-likelihood decomposition on a direct product** (Section 7, lines 564–581):
when `0 < factorProb H p j` for all `j ∈ s` and `0 < p x` on all observed outcomes
`x ∈ V(directProd s H)`,
$\ell(p) = \sum_{j \in s} \ell_{H_j}(p(\cdot \mid B_j)) + \sum_{j \in s} n(B_j) \ln p(B_j)$. -/
theorem logLikelihood_directProd_eq {s : Finset ι} {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    {n : α → ℕ} {p : α → ℝ}
    (hpos_f : ∀ j ∈ s, 0 < factorProb H p j)
    (hpos_p : ∀ x ∈ V(directProd s H), 0 < n x → 0 < p x) :
    logLikelihood (directProd s H) n p =
      (∑ j ∈ s, logLikelihood (H j) n (condProb H p j)) +
        ∑ j ∈ s, (subsetCount V(H j) n : ℝ) * Real.log (factorProb H p j) := by
  have hVi : ∀ j ∈ s, V(H j).Finite := fun j hj ↦ (hH j hj).vertexSet_finite
  rw [logLikelihood_directProd_eq_sum hdisj hVi n p, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hVj := hVi j hj
  rw [logLikelihood_eq_sum_toFinset hVj, logLikelihood_eq_sum_toFinset hVj,
    subsetCount_cast_eq_sum_toFinset hVj, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rcases Nat.eq_zero_or_pos (n x) with hnx0 | hnx
  · simp [hnx0]
  · have hxV : x ∈ V(directProd s H) :=
      Set.mem_iUnion₂.mpr ⟨j, hj, hVj.mem_toFinset.mp hx⟩
    have hpx : 0 < p x := hpos_p x hxV hnx
    have hfj : 0 < factorProb H p j := hpos_f j hj
    rw [condProb_def, Real.log_div hpx.ne' hfj.ne']
    ring

/-- **Two-step MLE decomposition for direct products** (Section 7 `\label{s:products}`,
equation `(10)` / `\label{eq.product}`, lines 586–603):
for a non-empty finite vertex-disjoint family of outcome hypergraphs `(H j)_{j ∈ s}`, each having
at least one observed outcome and admitting a probability assignment positive on its observed
outcomes, `p` is an MLE on `directProd s H` iff `IsProb (directProd s H) p`,
$p(B_j) = n(B_j) / \sum_{i \in s} n(B_i)$ for all $j \in s$, and $p(\cdot \mid B_j)$ is an MLE on
$H_j$ for all $j \in s$. -/
theorem isMLE_directProd_iff {s : Finset ι} (hs : s.Nonempty) {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    {n : α → ℕ} (hn : ∀ j ∈ s, ∃ x ∈ V(H j), 0 < n x)
    (hex : ∀ j ∈ s, ∃ q₀ : α → ℝ, IsProb (H j) q₀ ∧ ∀ x ∈ V(H j), 0 < n x → 0 < q₀ x)
    {p : α → ℝ} :
    IsMLE (directProd s H) n p ↔
      IsProb (directProd s H) p ∧
        (∀ j ∈ s, factorProb H p j =
          (subsetCount V(H j) n : ℝ) / ∑ i ∈ s, (subsetCount V(H i) n : ℝ)) ∧
        ∀ j ∈ s, IsMLE (H j) n (condProb H p j) := by
  classical
  have hVi : ∀ j ∈ s, V(H j).Finite := fun j hj ↦ (hH j hj).vertexSet_finite
  have hN_pos_nat : ∀ j ∈ s, 0 < subsetCount V(H j) n := fun j hj ↦
    (subsetCount_pos_iff (hVi j hj)).mpr (hn j hj)
  have hN_sum_nat : 0 < ∑ j ∈ s, subsetCount V(H j) n :=
    Finset.sum_pos (fun j hj ↦ hN_pos_nat j hj) hs
  have hN_sum_pos : 0 < ∑ j ∈ s, (subsetCount V(H j) n : ℝ) := by
    exact_mod_cast hN_sum_nat
  let wEmp : ι → ℝ := fun j ↦
    (subsetCount V(H j) n : ℝ) / ∑ i ∈ s, (subsetCount V(H i) n : ℝ)
  have hwEmp_nonneg : ∀ j ∈ s, 0 ≤ wEmp j := fun j _ ↦
    div_nonneg (Nat.cast_nonneg _) hN_sum_pos.le
  have hwEmp_pos : ∀ j ∈ s, 0 < wEmp j := fun j hj ↦
    div_pos (by exact_mod_cast hN_pos_nat j hj) hN_sum_pos
  have hwEmp_sum : ∑ j ∈ s, wEmp j = 1 := by
    dsimp [wEmp]
    rw [← Finset.sum_div, div_self hN_sum_pos.ne']
  constructor
  · intro hmle
    have hp : IsProb (directProd s H) p := hmle.isProb
    let witness : ι → α → ℝ := fun j ↦
      if hj : j ∈ s then (hex j hj).choose else fun _ ↦ 0
    have hwit_spec : ∀ j ∈ s,
        IsProb (H j) (witness j) ∧ ∀ x ∈ V(H j), 0 < n x → 0 < witness j x := by
      intro j hj
      simpa only [witness, hj, ↓reduceDIte] using (hex j hj).choose_spec
    let P₀ : α → ℝ := fun x ↦
      have := Classical.propDecidable
      if hx : ∃ i ∈ s, x ∈ V(H i) then wEmp hx.choose * witness hx.choose x else 0
    obtain ⟨hP₀_prob, _, hP₀_eq⟩ :=
      show IsProb (directProd s H) P₀ ∧
          (∀ i ∈ s, factorProb H P₀ i = wEmp i) ∧
          (∀ i ∈ s, ∀ x ∈ V(H i), P₀ x = wEmp i * witness i x) from
        isProb_directProd_glue hH hdisj hwEmp_nonneg hwEmp_sum
          (fun j hj ↦ (hwit_spec j hj).1)
    have hP₀_pos_lik : 0 < likelihood (directProd s H) n P₀ := by
      rw [likelihood_directProd_eq_prod hdisj hVi]
      refine Finset.prod_pos fun j hj ↦ ?_
      have hEq : Set.EqOn P₀ (fun x ↦ wEmp j * witness j x) V(H j) :=
        fun x hx ↦ hP₀_eq j hj x hx
      rw [likelihood_congr hEq, likelihood_eq_prod_toFinset (hVi j hj)]
      refine Finset.prod_pos fun x hx ↦ ?_
      rcases Nat.eq_zero_or_pos (n x) with hnx0 | hnx
      · rw [hnx0, pow_zero]; exact zero_lt_one
      · refine pow_pos (mul_pos (hwEmp_pos j hj) ?_) (n x)
        exact (hwit_spec j hj).2 x ((hVi j hj).mem_toFinset.mp hx) hnx
    have hp_lik_pos : 0 < likelihood (directProd s H) n p :=
      lt_of_lt_of_le hP₀_pos_lik (hmle.le hP₀_prob)
    have hp_lik_nonneg : ∀ j ∈ s, 0 ≤ likelihood (H j) n p := fun j hj ↦ by
      rw [likelihood_eq_prod_toFinset (hVi j hj)]
      exact Finset.prod_nonneg fun x hx ↦
        pow_nonneg (hp.nonneg (Set.mem_iUnion₂.mpr ⟨j, hj, (hVi j hj).mem_toFinset.mp hx⟩)) (n x)
    have hp_lik_j : ∀ j ∈ s, 0 < likelihood (H j) n p := by
      intro j hj
      by_contra hnot
      have hp0 : likelihood (H j) n p = 0 := le_antisymm (not_lt.mp hnot) (hp_lik_nonneg j hj)
      have hprod0 : likelihood (directProd s H) n p = 0 := by
        rw [likelihood_directProd_eq_prod hdisj hVi]
        exact Finset.prod_eq_zero hj hp0
      linarith
    have hp_fac_pos : ∀ j ∈ s, 0 < factorProb H p j := by
      intro j hj
      obtain ⟨x, hxV, hnx⟩ := hn j hj
      have hpx_ne : p x ≠ 0 := by
        intro hpx0
        have hp0 : likelihood (H j) n p = 0 := by
          rw [likelihood_eq_prod_toFinset (hVi j hj)]
          exact Finset.prod_eq_zero ((hVi j hj).mem_toFinset.mpr hxV)
            (by rw [hpx0, zero_pow (Nat.ne_of_gt hnx)])
        exact (hp_lik_j j hj).ne' hp0
      have hpx_pos : 0 < p x :=
        lt_of_le_of_ne (hp.nonneg (Set.mem_iUnion₂.mpr ⟨j, hj, hxV⟩)) hpx_ne.symm
      exact lt_of_lt_of_le hpx_pos (le_factorProb_of_mem hH hdisj hp hj hxV)
    have hp_cond_prob : ∀ j ∈ s, IsProb (H j) (condProb H p j) := fun j hj ↦
      isProb_condProb hH hdisj hp hj (hp_fac_pos j hj)
    have hp_cond_lik_pos : ∀ j ∈ s, 0 < likelihood (H j) n (condProb H p j) := by
      intro j hj
      by_contra hnot
      have hc0 : likelihood (H j) n (condProb H p j) = 0 :=
        le_antisymm (not_lt.mp hnot)
          (likelihood_nonneg_of_isProb (hVi j hj) n (hp_cond_prob j hj))
      have hprod0 : ∏ i ∈ s, likelihood (H i) n (condProb H p i) = 0 :=
        Finset.prod_eq_zero hj hc0
      have hp0 : likelihood (directProd s H) n p = 0 := by
        rw [likelihood_directProd_eq hH hdisj n hp_fac_pos, hprod0, mul_zero]
      linarith
    have hm_cond : ∀ j ∈ s, IsMLE (H j) n (condProb H p j) := by
      intro j₀ hj₀
      rw [isMLE_iff]
      refine ⟨hp_cond_prob j₀ hj₀, fun q₀ hq₀ ↦ ?_⟩
      let qFamily : ι → α → ℝ := fun j ↦ if j = j₀ then q₀ else condProb H p j
      have hqFamily : ∀ j ∈ s, IsProb (H j) (qFamily j) := fun j hj ↦ by
        by_cases hjj₀ : j = j₀
        · subst hjj₀; simpa [qFamily] using hq₀
        · simp only [qFamily, hjj₀, ↓reduceIte]; exact hp_cond_prob j hj
      let Q : α → ℝ := fun x ↦
        have := Classical.propDecidable
        if hx : ∃ i ∈ s, x ∈ V(H i) then
          factorProb H p hx.choose * qFamily hx.choose x
        else 0
      obtain ⟨hQ_prob, hQ_fac, hQ_eq⟩ :=
        show IsProb (directProd s H) Q ∧
            (∀ i ∈ s, factorProb H Q i = factorProb H p i) ∧
            (∀ i ∈ s, ∀ x ∈ V(H i), Q x = factorProb H p i * qFamily i x) from
          isProb_directProd_glue hH hdisj (fun j hj ↦ factorProb_nonneg hH hdisj hp hj)
            (sum_factorProb_eq_one hH hdisj hp) hqFamily
      have hQ_fac_pos : ∀ j ∈ s, 0 < factorProb H Q j := fun j hj ↦ by
        rw [hQ_fac j hj]; exact hp_fac_pos j hj
      have hQ_cond_eq : ∀ j ∈ s, Set.EqOn (condProb H Q j) (qFamily j) V(H j) := by
        intro j hj x hx
        rw [condProb_def, hQ_eq j hj x hx, hQ_fac j hj,
          mul_div_cancel_left₀ _ (hp_fac_pos j hj).ne']
      have hle := hmle.le hQ_prob
      rw [likelihood_directProd_eq hH hdisj n hQ_fac_pos,
        likelihood_directProd_eq hH hdisj n hp_fac_pos] at hle
      have hfac_prod_eq :
          ∏ j ∈ s, factorProb H Q j ^ subsetCount V(H j) n =
            ∏ j ∈ s, factorProb H p j ^ subsetCount V(H j) n :=
        Finset.prod_congr rfl fun j hj ↦ by rw [hQ_fac j hj]
      have hfac_prod_pos : 0 < ∏ j ∈ s, factorProb H p j ^ subsetCount V(H j) n :=
        Finset.prod_pos fun j hj ↦ pow_pos (hp_fac_pos j hj) _
      rw [hfac_prod_eq] at hle
      have hle_cond :
          ∏ j ∈ s, likelihood (H j) n (condProb H Q j) ≤
            ∏ j ∈ s, likelihood (H j) n (condProb H p j) :=
        le_of_mul_le_mul_left hle hfac_prod_pos
      have hcond_congr :
          ∏ j ∈ s, likelihood (H j) n (condProb H Q j) =
            ∏ j ∈ s, likelihood (H j) n (qFamily j) :=
        Finset.prod_congr rfl fun j hj ↦ likelihood_congr (hQ_cond_eq j hj)
      rw [hcond_congr, ← Finset.mul_prod_erase s _ hj₀,
        ← Finset.mul_prod_erase s (fun j ↦ likelihood (H j) n (condProb H p j)) hj₀] at hle_cond
      have htail_eq :
          ∏ j ∈ s.erase j₀, likelihood (H j) n (qFamily j) =
            ∏ j ∈ s.erase j₀, likelihood (H j) n (condProb H p j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp only [qFamily, hne, ↓reduceIte]
      have htail_pos : 0 < ∏ j ∈ s.erase j₀, likelihood (H j) n (condProb H p j) :=
        Finset.prod_pos fun j hj ↦ hp_cond_lik_pos j (Finset.mem_erase.mp hj).2
      rw [htail_eq] at hle_cond
      have hq₀_eq : likelihood (H j₀) n (qFamily j₀) = likelihood (H j₀) n q₀ := by
        simp [qFamily]
      rw [hq₀_eq] at hle_cond
      exact le_of_mul_le_mul_right hle_cond htail_pos
    refine ⟨hp, ?_, hm_cond⟩
    let R : α → ℝ := fun x ↦
      have := Classical.propDecidable
      if hx : ∃ i ∈ s, x ∈ V(H i) then wEmp hx.choose * condProb H p hx.choose x else 0
    obtain ⟨hR_prob, hR_fac, hR_eq⟩ :=
      show IsProb (directProd s H) R ∧
          (∀ i ∈ s, factorProb H R i = wEmp i) ∧
          (∀ i ∈ s, ∀ x ∈ V(H i), R x = wEmp i * condProb H p i x) from
        isProb_directProd_glue hH hdisj hwEmp_nonneg hwEmp_sum hp_cond_prob
    have hR_fac_pos : ∀ j ∈ s, 0 < factorProb H R j := fun j hj ↦ by
      rw [hR_fac j hj]; exact hwEmp_pos j hj
    have hR_cond_eq : ∀ j ∈ s, Set.EqOn (condProb H R j) (condProb H p j) V(H j) := by
      intro j hj x hx
      rw [condProb_def, hR_eq j hj x hx, hR_fac j hj, mul_div_cancel_left₀ _ (hwEmp_pos j hj).ne']
    have hle := hmle.le hR_prob
    rw [likelihood_directProd_eq hH hdisj n hR_fac_pos,
      likelihood_directProd_eq hH hdisj n hp_fac_pos] at hle
    have hcond_prod_eq :
        ∏ j ∈ s, likelihood (H j) n (condProb H R j) =
          ∏ j ∈ s, likelihood (H j) n (condProb H p j) :=
      Finset.prod_congr rfl fun j hj ↦ likelihood_congr (hR_cond_eq j hj)
    have hcond_prod_pos : 0 < ∏ j ∈ s, likelihood (H j) n (condProb H p j) :=
      Finset.prod_pos fun j hj ↦ hp_cond_lik_pos j hj
    rw [hcond_prod_eq] at hle
    have hle_fac :
        ∏ j ∈ s, factorProb H R j ^ subsetCount V(H j) n ≤
          ∏ j ∈ s, factorProb H p j ^ subsetCount V(H j) n :=
      le_of_mul_le_mul_right hle hcond_prod_pos
    have hR_fac_prod :
        ∏ j ∈ s, factorProb H R j ^ subsetCount V(H j) n =
          ∏ j ∈ s, wEmp j ^ subsetCount V(H j) n :=
      Finset.prod_congr rfl fun j hj ↦ by rw [hR_fac j hj]
    rw [hR_fac_prod] at hle_fac
    have hle_emp := prod_pow_le_empirical (s := s) (n := fun j ↦ subsetCount V(H j) n) hN_sum_nat
      (fun j hj ↦ factorProb_nonneg hH hdisj hp hj) (sum_factorProb_eq_one hH hdisj hp)
    have heq_fac :
        ∏ j ∈ s, factorProb H p j ^ subsetCount V(H j) n =
          ∏ j ∈ s, wEmp j ^ subsetCount V(H j) n :=
      le_antisymm hle_emp hle_fac
    exact (prod_pow_eq_empirical_iff (s := s) (n := fun j ↦ subsetCount V(H j) n) hN_sum_nat
      (fun j hj ↦ factorProb_nonneg hH hdisj hp hj) (sum_factorProb_eq_one hH hdisj hp)).mp
      heq_fac
  · rintro ⟨hp, hw, hm⟩
    have hp_fac_pos : ∀ j ∈ s, 0 < factorProb H p j := fun j hj ↦ by
      rw [hw j hj]; exact hwEmp_pos j hj
    rw [isMLE_iff]
    refine ⟨hp, fun q hq ↦ ?_⟩
    by_cases hq_pos : ∀ j ∈ s, 0 < factorProb H q j
    · rw [likelihood_directProd_eq hH hdisj n hq_pos,
        likelihood_directProd_eq hH hdisj n hp_fac_pos]
      have h1 :
          ∏ j ∈ s, factorProb H q j ^ subsetCount V(H j) n ≤
            ∏ j ∈ s, factorProb H p j ^ subsetCount V(H j) n := by
        have hle := prod_pow_le_empirical (s := s) (n := fun j ↦ subsetCount V(H j) n) hN_sum_nat
          (fun j hj ↦ factorProb_nonneg hH hdisj hq hj) (sum_factorProb_eq_one hH hdisj hq)
        have heq :
            ∏ j ∈ s, wEmp j ^ subsetCount V(H j) n =
              ∏ j ∈ s, factorProb H p j ^ subsetCount V(H j) n :=
          Finset.prod_congr rfl fun j hj ↦ by rw [hw j hj]
        exact hle.trans_eq heq
      have h2 :
          ∏ j ∈ s, likelihood (H j) n (condProb H q j) ≤
            ∏ j ∈ s, likelihood (H j) n (condProb H p j) :=
        Finset.prod_le_prod₀
          (fun j hj ↦ likelihood_nonneg_of_isProb (hVi j hj) n
            (isProb_condProb hH hdisj hq hj (hq_pos j hj)))
          (fun j hj ↦ (hm j hj).le (isProb_condProb hH hdisj hq hj (hq_pos j hj)))
      have h1_nn : 0 ≤ ∏ j ∈ s, factorProb H q j ^ subsetCount V(H j) n :=
        Finset.prod_nonneg fun j hj ↦ pow_nonneg (factorProb_nonneg hH hdisj hq hj) _
      have h2_nn : 0 ≤ ∏ j ∈ s, likelihood (H j) n (condProb H q j) :=
        Finset.prod_nonneg fun j hj ↦
          likelihood_nonneg_of_isProb (hVi j hj) n (isProb_condProb hH hdisj hq hj (hq_pos j hj))
      exact mul_le_mul h1 h2 h2_nn (h1_nn.trans h1)
    · push Not at hq_pos
      obtain ⟨j₀, hj₀, hq0⟩ := hq_pos
      have hfac0 : factorProb H q j₀ = 0 :=
        le_antisymm hq0 (factorProb_nonneg hH hdisj hq hj₀)
      obtain ⟨x₀, hx₀V, hnx₀⟩ := hn j₀ hj₀
      have hqx₀_le : q x₀ ≤ 0 := hfac0 ▸ le_factorProb_of_mem hH hdisj hq hj₀ hx₀V
      have hqx₀_eq : q x₀ = 0 :=
        le_antisymm hqx₀_le (hq.nonneg (Set.mem_iUnion₂.mpr ⟨j₀, hj₀, hx₀V⟩))
      have hq_lik0 : likelihood (directProd s H) n q = 0 := by
        rw [likelihood_directProd_eq_prod hdisj hVi]
        refine Finset.prod_eq_zero hj₀ ?_
        rw [likelihood_eq_prod_toFinset (hVi j₀ hj₀)]
        exact Finset.prod_eq_zero ((hVi j₀ hj₀).mem_toFinset.mpr hx₀V)
          (by rw [hqx₀_eq, zero_pow (Nat.ne_of_gt hnx₀)])
      have hV_prod : V(directProd s H).Finite := by
        rw [directProd_vertexSet]
        exact s.finite_toSet.biUnion fun j hj ↦ hVi j hj
      rw [hq_lik0]
      exact likelihood_nonneg_of_isProb hV_prod n hp

/-- **Explicit multiplicative form of the two-step direct-product MLE** (Section 7, lines 599–603):
under the hypotheses of `isMLE_directProd_iff`, `p` is an MLE on `directProd s H` iff there exist
factor MLEs `q j` (`IsMLE (H j) n (q j)`) such that
$p(x) = \bigl(n(V(H_j)) / \sum_{i \in s} n(V(H_i))\bigr) \cdot q_j(x)$ for every `j ∈ s` and
`x ∈ V(H j)`. -/
theorem isMLE_directProd_iff_eq_mul {s : Finset ι} (hs : s.Nonempty) {H : ι → Hypergraph α}
    (hH : ∀ j ∈ s, IsOutcomeHypergraph (H j))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ V(H j)))
    {n : α → ℕ} (hn : ∀ j ∈ s, ∃ x ∈ V(H j), 0 < n x)
    (hex : ∀ j ∈ s, ∃ q₀ : α → ℝ, IsProb (H j) q₀ ∧ ∀ x ∈ V(H j), 0 < n x → 0 < q₀ x)
    {p : α → ℝ} :
    IsMLE (directProd s H) n p ↔
      ∃ q : ι → α → ℝ, (∀ j ∈ s, IsMLE (H j) n (q j)) ∧
        ∀ j ∈ s, ∀ x ∈ V(H j),
          p x = ((subsetCount V(H j) n : ℝ) / ∑ i ∈ s, (subsetCount V(H i) n : ℝ)) * q j x := by
  classical
  have hVi : ∀ j ∈ s, V(H j).Finite := fun j hj ↦ (hH j hj).vertexSet_finite
  have hN_pos : ∀ j ∈ s, 0 < subsetCount V(H j) n :=
    fun j hj ↦ (subsetCount_pos_iff (hVi j hj)).mpr (hn j hj)
  have hN_sum_pos : 0 < ∑ j ∈ s, (subsetCount V(H j) n : ℝ) := by
    exact_mod_cast Finset.sum_pos hN_pos hs
  let wEmp : ι → ℝ := fun j ↦
    (subsetCount V(H j) n : ℝ) / ∑ i ∈ s, (subsetCount V(H i) n : ℝ)
  have hw_pos : ∀ j ∈ s, 0 < wEmp j := fun j hj ↦
    div_pos (by exact_mod_cast hN_pos j hj) hN_sum_pos
  constructor
  · intro hmle
    rw [isMLE_directProd_iff hs hH hdisj hn hex] at hmle
    rcases hmle with ⟨_, hw, hm⟩
    exact ⟨condProb H p, hm, fun j hj x _ ↦ by
      rw [condProb_def, hw j hj, mul_div_cancel₀ _ (hw_pos j hj).ne']⟩
  · rintro ⟨q, hq, hp_eq⟩
    let P : α → ℝ := fun x ↦
      have := Classical.propDecidable
      if hx : ∃ i ∈ s, x ∈ V(H i) then wEmp hx.choose * q hx.choose x else 0
    obtain ⟨hP_prob, hP_fac, hP_eq⟩ :=
      show IsProb (directProd s H) P ∧ (∀ i ∈ s, factorProb H P i = wEmp i) ∧
          (∀ i ∈ s, ∀ x ∈ V(H i), P x = wEmp i * q i x) from
        isProb_directProd_glue hH hdisj (fun j hj ↦ (hw_pos j hj).le)
          (by dsimp [wEmp]; rw [← Finset.sum_div, div_self hN_sum_pos.ne'])
          fun j hj ↦ (hq j hj).isProb
    have hEq : Set.EqOn p P V(directProd s H) := fun x hx ↦ by
      rw [directProd_vertexSet, Set.mem_iUnion₂] at hx
      rcases hx with ⟨j, hj, hxj⟩
      rw [hp_eq j hj x hxj, hP_eq j hj x hxj]
    rw [IsMLE.congr hEq, isMLE_directProd_iff hs hH hdisj hn hex]
    refine ⟨hP_prob, hP_fac, fun j hj ↦ ?_⟩
    have hcond_eq : Set.EqOn (condProb H P j) (q j) V(H j) := fun x hx ↦ by
      rw [condProb_def, hP_eq j hj x hx, hP_fac j hj, mul_div_cancel_left₀ _ (hw_pos j hj).ne']
    exact (IsMLE.congr hcond_eq).mpr (hq j hj)

end DirectProduct

end Papers.arxiv_2401_11253
