module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.arxiv_2401_07266.Templates

/-!
# Common Features of Spectral Extremal Graphs: Initial Spectral, Eigenweight, and Degree Bounds

First part of Section 2.2 ("Common features of the spectral extremal graphs") of Byrne, Desai,
and Tait (`arXiv:2401.07266`, `main2.tex`, lines 244–307):

1. **Parameter choices and max-normalized Perron eigenvectors**: `exists_common_constants`
   verifying simultaneous satisfiability of inequalities (i)–(viii), `distTwoFinset` (`N₂(v)`),
   `exists_maxNorm_eigenvector_adjSpectralRadius`, `sum_neighborFinset_eq_mul_of_eigenvector`, and
   induced/bipartite `interedges` linear Turán bounds.
2. **Lemma 2.3 (`\label{initial lambda estimate}`)**: `initial_lambda_estimate` proving
   `√(k(n - k)) ≤ λ₁(G) ≤ √(2 C n)`.
3. **Lemma 2.4 (`\label{initial L estimate}`)**: `initial_large_eigenweight_card_le` bounding
   `|L|` and `|M|`.
4. **Lemma 2.5 (`\label{initial degree estimate}`)**: `initial_degree_estimate` proving
   `d(v) ≥ (σ k / (4 (1 + 3 C))) n` for `v ∈ L` and `n` sufficiently large.
5. **Lemma 2.6**: `large_eigenweight_card_bdd` proving the uniform constant bound
   `|L| ≤ 8 C (1 + 3 C) / (σ k)`.

## Main declarations

- `Papers.«arxiv-2401.07266».exists_common_constants`
- `Papers.«arxiv-2401.07266».distTwoFinset`, `Papers.«arxiv-2401.07266».mem_distTwoFinset`
- `Papers.«arxiv-2401.07266».exists_maxNorm_eigenvector_adjSpectralRadius`
- `Papers.«arxiv-2401.07266».sum_neighborFinset_eq_mul_of_eigenvector`
- `Papers.«arxiv-2401.07266».initial_lambda_estimate`
- `Papers.«arxiv-2401.07266».initial_large_eigenweight_card_le`
- `Papers.«arxiv-2401.07266».initial_degree_estimate`
- `Papers.«arxiv-2401.07266».large_eigenweight_card_bdd`

## Source correspondence

Corresponds to `main2.tex`, Section 2.2
(`\label{subsection common 2}`, lines 244–307): parameter inequalities (i)–(viii), Lemma 2.3
(`\label{initial lambda estimate}`), Lemma 2.4 (`\label{initial L estimate}`), Lemma 2.5
(`\label{initial degree estimate}`), and Lemma 2.6.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Constants (i)–(viii), Max-Normalized Perron Vectors, and Neighborhood Helpers -/

/-- Simultaneous existence of positive constants `η, ε, σ, β` satisfying inequalities (i)–(viii)
of Section 2.2 (`main2.tex`, lines 247–256). -/
theorem exists_common_constants {k : ℕ} (hk : 1 ≤ k) {C : ℝ} (hC : 0 < C) (m : ℕ) :
    ∃ η ε σ β : ℝ,
      0 < η ∧ 0 < ε ∧ 0 < σ ∧ 0 < β ∧
      β < (k : ℝ) / (2 * C) ∧
      10 * C * σ < ε ^ 2 ∧
      ε < η ∧ η ≤ C ∧
      σ < ε ^ 2 / (30 * (k : ℝ)) ∧
      (8 * (k : ℝ) ^ 3 + 2) * ε < η ∧
      ε < (2 / 5 - 1 / 4) / (k : ℝ) ^ 3 ∧
      ((k : ℝ) + ε) * η + ε ^ 2 / 2 < 1 / 2 ∧
      (2 * C + (m : ℝ)) * η < 1 - 1 / (4 * (k : ℝ) ^ 3) := by
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_r
  have hk3_ge : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_r
  have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 3 := lt_of_lt_of_le zero_lt_one hk3_ge
  have h1_sub : (3 / 4 : ℝ) ≤ 1 - 1 / (4 * (k : ℝ) ^ 3) := by
    have h4 : (1 : ℝ) / (4 * (k : ℝ) ^ 3) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  have hden_pos : 0 < 2 * C + (m : ℝ) + 1 := by positivity
  let η : ℝ := min C (min (1 / (4 * ((k : ℝ) + 1))) ((3 / 8) / (2 * C + (m : ℝ) + 1)))
  have hη_pos : 0 < η := lt_min hC (lt_min (by positivity) (by positivity))
  have hη_C : η ≤ C := min_le_left _ _
  have hη_k : η ≤ 1 / (4 * ((k : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hη_m : η ≤ (3 / 8) / (2 * C + (m : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let ε : ℝ := (1 / 2) * min 1 (min (η / (8 * (k : ℝ) ^ 3 + 2)) ((3 / 20) / (k : ℝ) ^ 3))
  have hε_pos : 0 < ε := mul_pos (by norm_num)
    (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  have hε_half : ε ≤ 1 / 2 := by
    have h1 : min (1 : ℝ) (min (η / (8 * (k : ℝ) ^ 3 + 2)) ((3 / 20) / (k : ℝ) ^ 3)) ≤ 1 :=
      min_le_left _ _
    dsimp only [ε]; linarith
  have hε_v : (8 * (k : ℝ) ^ 3 + 2) * ε < η := by
    have hle : ε ≤ (1 / 2) * (η / (8 * (k : ℝ) ^ 3 + 2)) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have hpos8 : 0 < 8 * (k : ℝ) ^ 3 + 2 := by positivity
    calc (8 * (k : ℝ) ^ 3 + 2) * ε
        ≤ (8 * (k : ℝ) ^ 3 + 2) * ((1 / 2) * (η / (8 * (k : ℝ) ^ 3 + 2))) :=
          mul_le_mul_of_nonneg_left hle hpos8.le
      _ = η / 2 := by field_simp
      _ < η := by linarith
  have hε_η : ε < η := by nlinarith
  have hε_vi : ε < (2 / 5 - 1 / 4) / (k : ℝ) ^ 3 := by
    have hle : ε ≤ (1 / 2) * ((3 / 20) / (k : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    have hpos320 : 0 < (3 / 20 : ℝ) / (k : ℝ) ^ 3 := by positivity
    have heq : (2 / 5 - 1 / 4 : ℝ) / (k : ℝ) ^ 3 = (3 / 20) / (k : ℝ) ^ 3 := by ring
    rw [heq]; linarith
  have hvii : ((k : ℝ) + ε) * η + ε ^ 2 / 2 < 1 / 2 := by
    have hkε : ((k : ℝ) + ε) * η ≤ ((k : ℝ) + 1) * (1 / (4 * ((k : ℝ) + 1))) :=
      mul_le_mul (by linarith) hη_k hη_pos.le (by positivity)
    have hkε' : ((k : ℝ) + 1) * (1 / (4 * ((k : ℝ) + 1))) = 1 / 4 := by field_simp
    have hsq : ε ^ 2 / 2 ≤ 1 / 8 := by nlinarith
    linarith
  have hviii : (2 * C + (m : ℝ)) * η < 1 - 1 / (4 * (k : ℝ) ^ 3) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hlt1 : (2 * C + (m : ℝ)) * η < (2 * C + (m : ℝ) + 1) * η := by nlinarith
    have hle2 : (2 * C + (m : ℝ) + 1) * η ≤ 3 / 8 := by
      calc (2 * C + (m : ℝ) + 1) * η
          ≤ (2 * C + (m : ℝ) + 1) * ((3 / 8) / (2 * C + (m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hη_m hden_pos.le
        _ = 3 / 8 := mul_div_cancel₀ _ hden_pos.ne'
    linarith
  let σ : ℝ := (1 / 2) * min (ε ^ 2 / (10 * C)) (ε ^ 2 / (30 * (k : ℝ)))
  have hσ_pos : 0 < σ := mul_pos (by norm_num) (lt_min (by positivity) (by positivity))
  have hii : 10 * C * σ < ε ^ 2 := by
    have hle : σ ≤ (1 / 2) * (ε ^ 2 / (10 * C)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    calc 10 * C * σ ≤ 10 * C * ((1 / 2) * (ε ^ 2 / (10 * C))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε ^ 2 / 2 := by field_simp
      _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε_pos]
  have hiv : σ < ε ^ 2 / (30 * (k : ℝ)) := by
    have hle : σ ≤ (1 / 2) * (ε ^ 2 / (30 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have hpos30 : 0 < ε ^ 2 / (30 * (k : ℝ)) := by positivity
    linarith
  let β : ℝ := (k : ℝ) / (4 * C)
  have hβ_pos : 0 < β := by positivity
  have hi : β < (k : ℝ) / (2 * C) := by
    dsimp only [β]
    exact div_lt_div_of_pos_left hk_pos (by positivity) (by linarith)
  exact ⟨η, ε, σ, β, hη_pos, hε_pos, hσ_pos, hβ_pos, hi, hii, hε_η, hη_C, hiv, hε_v, hε_vi,
    hvii, hviii⟩

/-- Finite set `N₂(v)` of vertices at distance `2` from `v` in `G` (`main2.tex`, Section 1.1). -/
def distTwoFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Finset V :=
  (Finset.univ \ insert v (G.neighborFinset v)).filter fun w ↦
    (G.neighborFinset v ∩ G.neighborFinset w).Nonempty

theorem distTwoFinset_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    distTwoFinset G v = (Finset.univ \ insert v (G.neighborFinset v)).filter fun w ↦
      (G.neighborFinset v ∩ G.neighborFinset w).Nonempty := by rfl

@[simp, grind =] theorem mem_distTwoFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ distTwoFinset G v ↔ w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u : V, G.Adj v u ∧ G.Adj u w := by
  simp only [distTwoFinset_def, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_insert, mem_neighborFinset, not_or, Finset.Nonempty, Finset.mem_inter]
  rw [and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun u ↦
    and_congr_right fun _ ↦ adj_comm G w u

/-- Every nonempty finite simple graph admits a nonnegative eigenvector `x` for
`G.adjSpectralRadius` scaled so that `∀ v, x v ≤ 1` and `x z = 1` at some vertex `z`. -/
theorem exists_maxNorm_eigenvector_adjSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (x : V → ℝ) (z : V),
      (∀ v, 0 ≤ x v) ∧ (∀ v, x v ≤ 1) ∧ x z = 1 ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
  obtain ⟨w, hw_nn, hw1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  obtain ⟨z, _, hz_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  have hle_sup : ∀ v : V, w v ≤ w z := fun v ↦
    hz_max ▸ Finset.le_sup' w (Finset.mem_univ v)
  have hwz_pos : 0 < w z := lt_of_lt_of_le ((hw_nn i₀).lt_of_ne' hi₀) (hle_sup i₀)
  refine ⟨(w z)⁻¹ • w, z, fun v ↦ mul_nonneg (inv_nonneg.mpr hwz_pos.le) (hw_nn v),
    fun v ↦ ?_, inv_mul_cancel₀ hwz_pos.ne', ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact (inv_mul_le_iff₀ hwz_pos).mpr (by linarith [hle_sup v])
  · rw [Matrix.mulVec_smul, heig, smul_comm]

/-- Eigenvector row equation `∑ u ∈ N(v), x u = λ₁(G) * x v`. -/
theorem sum_neighborFinset_eq_mul_of_eigenvector {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} {r : ℝ} (heig : G.adjMatrix ℝ *ᵥ x = r • x) (v : V) :
    ∑ u ∈ G.neighborFinset v, x u = r * x v := by
  simpa [adjMatrix_mulVec_apply] using congrFun heig v

/-- Squared-eigenvalue two-step walk expansion `λ₁(G)^2 * x v = ∑ u ∈ N(v), ∑ w ∈ N(u), x w`. -/
theorem sq_mul_eq_sum_neighborFinset_sum_of_eigenvector {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} {r : ℝ} (heig : G.adjMatrix ℝ *ᵥ x = r • x) (v : V) :
    r ^ 2 * x v = ∑ u ∈ G.neighborFinset v, ∑ w ∈ G.neighborFinset u, x w := by
  calc r ^ 2 * x v = r * (r * x v) := by ring
    _ = r * ∑ u ∈ G.neighborFinset v, x u := by
          rw [sum_neighborFinset_eq_mul_of_eigenvector heig v]
    _ = ∑ u ∈ G.neighborFinset v, r * x u := Finset.mul_sum _ _ _
    _ = ∑ u ∈ G.neighborFinset v, ∑ w ∈ G.neighborFinset u, x w :=
          Finset.sum_congr rfl fun u _ ↦ (sum_neighborFinset_eq_mul_of_eigenvector heig u).symm

/-- Number of ordered adjacent pairs inside `U` equals twice the edge count of `G.induce U`. -/
theorem card_interedges_self_eq_two_mul_induce {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) [DecidableRel (G.induce (U : Set V)).Adj] :
    (G.interedges U U).card = 2 * (G.induce (U : Set V)).edgeFinset.card := by
  classical
  have h1 : (G.interedges U U).card = ∑ u ∈ U, (U.filter (G.Adj u)).card := by
    rw [interedges_def, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.card_filter _ _).symm
  rw [h1, ← (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges,
    Finset.univ_eq_attach, ← Finset.sum_attach U]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← (G.induce (U : Set V)).card_neighborFinset_eq_degree u]
  apply Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).1⟩)
  · intro w hw
    rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro y hy
    exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, (mem_neighborFinset _ u y).mp hy⟩, Subtype.ext rfl⟩

/-- Linear Turán upper bound `(G.interedges U U).card ≤ 2 * C * U.card` for `ℱ`-free `G`. -/
theorem card_interedges_self_le_two_mul_linear {V : Type*}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : FamilyFree ℱ G) {C : ℝ} (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ))
    (U : Finset V) :
    ((G.interedges U U).card : ℝ) ≤ 2 * C * (U.card : ℝ) := by
  classical
  rw [card_interedges_self_eq_two_mul_induce, Nat.cast_mul, Nat.cast_ofNat]
  have hind : ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤ C * (U.card : ℝ) := by
    have h1 : (G.induce (U : Set V)).edgeFinset.card ≤
        exFamily (Fintype.card (U : Set V)) ℱ :=
      card_edgeFinset_le_exFamily_of_fintype (hG.induce (U : Set V))
    have hcard : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
    rw [hcard] at h1
    exact (Nat.cast_le (α := ℝ).mpr h1).trans (hC_ex U.card)
  linarith

/-- Linear Turán upper bound `(G.interedges A B).card ≤ C * (A.card + B.card)` for disjoint `A, B`
in an `ℱ`-free graph `G`. -/
theorem card_interedges_disjoint_le_linear {V : Type*}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : FamilyFree ℱ G) {C : ℝ} (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ))
    {A B : Finset V} (hdisj : Disjoint A B) :
    ((G.interedges A B).card : ℝ) ≤ C * ((A.card : ℝ) + (B.card : ℝ)) := by
  classical
  have hsub1 : G.interedges A B ⊆ G.interedges (A ∪ B) (A ∪ B) :=
    G.interedges_mono Finset.subset_union_left Finset.subset_union_right
  have hsub2 : G.interedges B A ⊆ G.interedges (A ∪ B) (A ∪ B) :=
    G.interedges_mono Finset.subset_union_right Finset.subset_union_left
  have hd : Disjoint (G.interedges A B) (G.interedges B A) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp hdisj (G.mem_interedges_iff.mp hp1).1
      (G.mem_interedges_iff.mp hp2).1
  have hcard2 : 2 * (G.interedges A B).card ≤ (G.interedges (A ∪ B) (A ∪ B)).card := by
    have : Std.Symm G.Adj := G.symm
    have hcomm : (G.interedges B A).card = (G.interedges A B).card :=
      Rel.card_interedges_comm (r := G.Adj) B A
    have hun := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hd, hcomm] at hun
    omega
  have hub := card_interedges_self_le_two_mul_linear hG hC_ex (A ∪ B)
  rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add] at hub
  have hcast : (2 : ℝ) * ((G.interedges A B).card : ℝ) ≤
      ((G.interedges (A ∪ B) (A ∪ B)).card : ℝ) := by exact_mod_cast hcard2
  linarith

/-- Global edge bound `(G.interedges A B).card ≤ G.edgeFinset.card` for disjoint `A, B`. -/
theorem card_interedges_disjoint_le_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B) :
    (G.interedges A B).card ≤ G.edgeFinset.card := by
  classical
  have hsub1 : G.interedges A B ⊆ G.interedges Finset.univ Finset.univ :=
    G.interedges_mono (Finset.subset_univ _) (Finset.subset_univ _)
  have hsub2 : G.interedges B A ⊆ G.interedges Finset.univ Finset.univ :=
    G.interedges_mono (Finset.subset_univ _) (Finset.subset_univ _)
  have hd : Disjoint (G.interedges A B) (G.interedges B A) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp hdisj (G.mem_interedges_iff.mp hp1).1
      (G.mem_interedges_iff.mp hp2).1
  have : Std.Symm G.Adj := G.symm
  have hcomm : (G.interedges B A).card = (G.interedges A B).card :=
    Rel.card_interedges_comm (r := G.Adj) B A
  have hun := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  rw [Finset.card_union_of_disjoint hd, hcomm] at hun
  have huniv : (G.interedges Finset.univ Finset.univ).card = 2 * G.edgeFinset.card := by
    rw [interedges_def, Finset.card_filter, Finset.sum_product,
      ← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← G.card_neighborFinset_eq_degree u, neighborFinset_eq_filter, Finset.card_filter]
  omega

/-! ### 2. Lemma 2.3 and Lemma 2.4 -/

/-- **Lemma 2.3 (`\label{initial lambda estimate}`, `main2.tex` lines 269–277)**: if `G` is in
`SPEX(n, ℱ)` with `k ≤ n`, `ex(m, ℱ) ≤ C m`, and `K_{k, n - k}` is `ℱ`-free, then
`√(k (n - k)) ≤ λ₁(G) ≤ √(2 C n)`. -/
theorem initial_lambda_estimate {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hkn : k ≤ Fintype.card V) {C : ℝ}
    (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ))
    (hfree_bip : FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))))
    (hG : IsGraphInSPEX ℱ G) :
    Real.sqrt ((k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ))) ≤ G.adjSpectralRadius ∧
      G.adjSpectralRadius ≤ Real.sqrt (2 * C * (Fintype.card V : ℝ)) := by
  classical
  set n := Fintype.card V
  obtain ⟨hG_free, hG_max⟩ := isGraphInSPEX_iff_forall_le.mp hG
  constructor
  · have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    let eqv : V ≃ Fin k ⊕ Fin (n - k) := Fintype.equivOfCardEq hcard.symm
    let K : SimpleGraph V := (completeBipartiteGraph (Fin k) (Fin (n - k))).comap eqv
    have hiso : K ≃g completeBipartiteGraph (Fin k) (Fin (n - k)) :=
      Iso.comap eqv (completeBipartiteGraph (Fin k) (Fin (n - k)))
    have hK_free : FamilyFree ℱ K := (hiso.familyFree_iff).mpr hfree_bip
    have hle := hG_max hK_free
    rw [hiso.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph_fin,
      Nat.cast_sub hkn] at hle
    exact hle
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [adjSpectralRadius_isEmpty]; exact Real.sqrt_nonneg _
    · obtain ⟨x, z, _, hx_le, hxz, heig⟩ := exists_maxNorm_eigenvector_adjSpectralRadius G
      have hsq : G.adjSpectralRadius ^ 2 ≤ 2 * C * (n : ℝ) := by
        calc G.adjSpectralRadius ^ 2
            = G.adjSpectralRadius ^ 2 * x z := by rw [hxz, mul_one]
          _ = ∑ u ∈ G.neighborFinset z, ∑ w ∈ G.neighborFinset u, x w :=
              sq_mul_eq_sum_neighborFinset_sum_of_eigenvector heig z
          _ ≤ ∑ u ∈ G.neighborFinset z, (G.degree u : ℝ) := Finset.sum_le_sum fun u _ ↦ by
              calc ∑ w ∈ G.neighborFinset u, x w
                  ≤ ∑ _w ∈ G.neighborFinset u, (1 : ℝ) :=
                    Finset.sum_le_sum fun w _ ↦ hx_le w
                _ = (G.degree u : ℝ) := by
                    rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
          _ ≤ ∑ u : V, (G.degree u : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
          _ = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
          _ ≤ 2 * (exFamily n ℱ : ℝ) :=
              mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
                (card_edgeFinset_le_exFamily_of_fintype hG_free)) zero_le_two
          _ ≤ 2 * (C * (n : ℝ)) := mul_le_mul_of_nonneg_left (hC_ex n) zero_le_two
          _ = 2 * C * (n : ℝ) := by ring
      exact Real.le_sqrt_of_sq_le hsq

private lemma filter_eigenweight_card_le {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V) {C τ : ℝ} (hτ : 0 < τ)
    (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ))
    (hfree_bip : FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))))
    (hG : IsGraphInSPEX ℱ G) {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    ((Finset.univ.filter fun v : V ↦ τ ≤ x v).card : ℝ) ≤
      2 * C * (Fintype.card V : ℝ) /
        (τ * Real.sqrt ((k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)))) := by
  set n := Fintype.card V
  set W := Finset.univ.filter fun v : V ↦ τ ≤ x v
  have hG_free : FamilyFree ℱ G := (isGraphInSPEX_iff.mp hG).1
  have hlam := (initial_lambda_estimate hkn.le hC_ex hfree_bip hG).1
  have hρ_nn : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) := by
    apply Real.sqrt_pos.mpr
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkn)
    exact mul_pos hk_pos hnk_pos
  have hprod_le : (W.card : ℝ) * (τ * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) ≤
      2 * C * (n : ℝ) := by
    calc (W.card : ℝ) * (τ * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))))
        ≤ (W.card : ℝ) * (τ * G.adjSpectralRadius) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam hτ.le) (Nat.cast_nonneg _)
      _ = ∑ _v ∈ W, G.adjSpectralRadius * τ := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ W, G.adjSpectralRadius * x v := Finset.sum_le_sum fun v hv ↦
          mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hv).2 hρ_nn
      _ ≤ ∑ v : V, G.adjSpectralRadius * x v :=
          Finset.sum_le_univ_sum_of_nonneg fun v ↦ mul_nonneg hρ_nn (hx_nn v)
      _ = ∑ v : V, ∑ u ∈ G.neighborFinset v, x u := Finset.sum_congr rfl fun v _ ↦
          (sum_neighborFinset_eq_mul_of_eigenvector heig v).symm
      _ ≤ ∑ v : V, (G.degree v : ℝ) := Finset.sum_le_sum fun v _ ↦ by
          calc ∑ u ∈ G.neighborFinset v, x u
              ≤ ∑ _u ∈ G.neighborFinset v, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hx_le u
            _ = (G.degree v : ℝ) := by
                rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
      _ = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
      _ ≤ 2 * (exFamily n ℱ : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
            (card_edgeFinset_le_exFamily_of_fintype hG_free)) zero_le_two
      _ ≤ 2 * C * (n : ℝ) := by linarith [hC_ex n]
  exact (le_div_iff₀ (mul_pos hτ hsqrt_pos)).mpr hprod_le

/-- **Lemma 2.4 (`\label{initial L estimate}`, `main2.tex` lines 279–286)**: upper bounds on the
cardinalities of `L = {v | σ ≤ x v}` and `M = {v | β σ ≤ x v}`. -/
theorem initial_large_eigenweight_card_le {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V) {C σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ))
    (hfree_bip : FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))))
    (hG : IsGraphInSPEX ℱ G) {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    ((Finset.univ.filter fun v : V ↦ σ ≤ x v).card : ℝ) ≤
        2 * C * (Fintype.card V : ℝ) /
          (σ * Real.sqrt ((k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)))) ∧
      ((Finset.univ.filter fun v : V ↦ β * σ ≤ x v).card : ℝ) ≤
        2 * C * (Fintype.card V : ℝ) /
          (σ * β * Real.sqrt ((k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)))) := by
  refine ⟨filter_eigenweight_card_le hk hkn hσ hC_ex hfree_bip hG hx_nn hx_le heig, ?_⟩
  have hM := filter_eigenweight_card_le hk hkn (mul_pos hβ hσ) hC_ex hfree_bip hG hx_nn hx_le heig
  rwa [show β * σ * Real.sqrt ((k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ))) =
    σ * β * Real.sqrt ((k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ))) by ring] at hM

/-! ### 3. Lemma 2.5 and Lemma 2.6 -/

private lemma sum_insert_le_of_nonneg {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (a : α) (s : Finset α) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; linarith [hf a]
  · rw [Finset.sum_insert ha]

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (s t : Finset α) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

/-- **Lemma 2.5 (`\label{initial degree estimate}`, `main2.tex` lines 288–298)**: for sufficiently
large `n = Fintype.card V`, every vertex `v ∈ L = {v | σ ≤ x v}` has degree at least
`(σ k / (4 (1 + 3 C))) n`. -/
theorem initial_degree_estimate {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k) {C σ β : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hβ : 0 < β)
    (hi : β < (k : ℝ) / (2 * C)) (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))) →
      IsGraphInSPEX ℱ G →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        ∀ v : V, σ ≤ x v →
          (σ * (k : ℝ) / (4 * (1 + 3 * C))) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ) := by
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_r
  have hβC : σ * β * C < σ * (k : ℝ) / 2 := by
    have h1 : β * C < (k : ℝ) / 2 := by
      have := (lt_div_iff₀ (mul_pos two_pos hC)).mp hi
      linarith
    nlinarith
  let A : ℝ := 2 * C ^ 2 / (σ * β)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt
    (max (2 * (k : ℝ)) (max (8 * (k : ℝ)) (128 * A ^ 2 / (σ ^ 2 * (k : ℝ) ^ 3))))
  refine ⟨N₀ + 1, fun {V} _ G _ hn hfree_bip hG {x} hx_nn hx_le heig v hv ↦ ?_⟩
  classical
  set n := Fintype.card V
  have hG_free : FamilyFree ℱ G := (isGraphInSPEX_iff.mp hG).1
  have hn_gt : max (2 * (k : ℝ)) (max (8 * (k : ℝ)) (128 * A ^ 2 / (σ ^ 2 * (k : ℝ) ^ 3))) <
      (n : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((Nat.le_add_right N₀ 1).trans hn))
  have hn_2k : 2 * (k : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hkn : k < n := by exact_mod_cast (by linarith : (k : ℝ) < (n : ℝ))
  have hn_8k : 8 * (k : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn_gt
  have hn_A : 128 * A ^ 2 / (σ ^ 2 * (k : ℝ) ^ 3) < (n : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn_gt
  let N₁ : Finset V := G.neighborFinset v
  let N₂ : Finset V := distTwoFinset G v
  let M : Finset V := Finset.univ.filter fun u : V ↦ β * σ ≤ x u
  let M₂ : Finset V := M ∩ N₂
  have hM_card := (initial_large_eigenweight_card_le hk hkn hσ hβ hC_ex hfree_bip hG
    hx_nn hx_le heig).2
  have hlam := (initial_lambda_estimate hkn.le hC_ex hfree_bip hG).1
  have hlam_sq : (k : ℝ) * ((n : ℝ) - (k : ℝ)) ≤ G.adjSpectralRadius ^ 2 := by
    have hnn : 0 ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by nlinarith
    calc (k : ℝ) * ((n : ℝ) - (k : ℝ))
        = Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ G.adjSpectralRadius ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hlam 2
  have hstep_u : ∀ u ∈ N₁, ∑ w ∈ G.neighborFinset u, x w ≤
      1 + ((G.neighborFinset u ∩ N₁).card : ℝ) + ((G.neighborFinset u ∩ M₂).card : ℝ) +
        (β * σ) * ((G.neighborFinset u ∩ (N₂ \ M₂)).card : ℝ) := fun u hu ↦ by
    have huv : G.Adj v u := (mem_neighborFinset G v u).mp hu
    have hsub : G.neighborFinset u ⊆
        insert v ((G.neighborFinset u ∩ N₁) ∪ ((G.neighborFinset u ∩ M₂) ∪
          (G.neighborFinset u ∩ (N₂ \ M₂)))) := fun w hw ↦ by
      by_cases hwv : w = v
      · subst hwv; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        by_cases hw1 : w ∈ N₁
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hw1⟩)
        · refine Finset.mem_union_right _ ?_
          have hw2 : w ∈ N₂ := mem_distTwoFinset.mpr
            ⟨hwv, fun hvw ↦ hw1 ((mem_neighborFinset G v w).mpr hvw),
              u, huv, (mem_neighborFinset G u w).mp hw⟩
          by_cases hwM : w ∈ M
          · exact Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hw, Finset.mem_inter.mpr ⟨hwM, hw2⟩⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hw2,
                fun h ↦ hwM (Finset.mem_inter.mp h).1⟩⟩)
    calc ∑ w ∈ G.neighborFinset u, x w
        ≤ ∑ w ∈ insert v ((G.neighborFinset u ∩ N₁) ∪ ((G.neighborFinset u ∩ M₂) ∪
            (G.neighborFinset u ∩ (N₂ \ M₂)))), x w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ hx_nn w
      _ ≤ x v + ∑ w ∈ G.neighborFinset u ∩ N₁, x w +
            (∑ w ∈ G.neighborFinset u ∩ M₂, x w +
              ∑ w ∈ G.neighborFinset u ∩ (N₂ \ M₂), x w) := by
          have s1 := sum_insert_le_of_nonneg hx_nn v ((G.neighborFinset u ∩ N₁) ∪
            ((G.neighborFinset u ∩ M₂) ∪ (G.neighborFinset u ∩ (N₂ \ M₂))))
          have s2 := sum_union_le_of_nonneg hx_nn (G.neighborFinset u ∩ N₁)
            ((G.neighborFinset u ∩ M₂) ∪ (G.neighborFinset u ∩ (N₂ \ M₂)))
          have s3 := sum_union_le_of_nonneg hx_nn (G.neighborFinset u ∩ M₂)
            (G.neighborFinset u ∩ (N₂ \ M₂))
          linarith
      _ ≤ 1 + ((G.neighborFinset u ∩ N₁).card : ℝ) + ((G.neighborFinset u ∩ M₂).card : ℝ) +
            (β * σ) * ((G.neighborFinset u ∩ (N₂ \ M₂)).card : ℝ) := by
          have b1 : ∑ w ∈ G.neighborFinset u ∩ N₁, x w ≤
              ((G.neighborFinset u ∩ N₁).card : ℝ) := by
            simpa using Finset.sum_le_sum fun w (_ : w ∈ G.neighborFinset u ∩ N₁) ↦ hx_le w
          have b2 : ∑ w ∈ G.neighborFinset u ∩ M₂, x w ≤
              ((G.neighborFinset u ∩ M₂).card : ℝ) := by
            simpa using Finset.sum_le_sum fun w (_ : w ∈ G.neighborFinset u ∩ M₂) ↦ hx_le w
          have b3 : ∑ w ∈ G.neighborFinset u ∩ (N₂ \ M₂), x w ≤
              (β * σ) * ((G.neighborFinset u ∩ (N₂ \ M₂)).card : ℝ) := by
            calc ∑ w ∈ G.neighborFinset u ∩ (N₂ \ M₂), x w
                ≤ ∑ _w ∈ G.neighborFinset u ∩ (N₂ \ M₂), (β * σ) :=
                  Finset.sum_le_sum fun w hw ↦ by
                    have hw_notM2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).2
                    have hw_N2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).1
                    have hw_notM : w ∉ M := fun h ↦ hw_notM2 (Finset.mem_inter.mpr ⟨h, hw_N2⟩)
                    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw_notM
                    exact hw_notM.le
              _ = (β * σ) * ((G.neighborFinset u ∩ (N₂ \ M₂)).card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          linarith [hx_le v]
  have hsum_inter : ∀ T : Finset V,
      (∑ u ∈ N₁, ((G.neighborFinset u ∩ T).card : ℝ)) =
        ((G.interedges N₁ T).card : ℝ) := fun T ↦ by
    norm_cast
    rw [interedges_def, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.card_filter]; congr 1; ext w
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]
    exact and_comm
  have hdisj_N₁_N₂ : Disjoint N₁ N₂ := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (mem_distTwoFinset.mp hu2).2.1 ((mem_neighborFinset G v u).mp hu1)
  have hdisj_N₁_M₂ : Disjoint N₁ M₂ :=
    hdisj_N₁_N₂.mono_right Finset.inter_subset_right
  have hdisj_N₁_diff : Disjoint N₁ (N₂ \ M₂) :=
    hdisj_N₁_N₂.mono_right Finset.sdiff_subset
  have hN₁_card : (N₁.card : ℝ) = (G.degree v : ℝ) := by
    exact_mod_cast G.card_neighborFinset_eq_degree v
  have heN₁ : ((G.interedges N₁ N₁).card : ℝ) ≤ 2 * C * (G.degree v : ℝ) := by
    rw [← hN₁_card]; exact card_interedges_self_le_two_mul_linear hG_free hC_ex N₁
  have heN₁M₂ : ((G.interedges N₁ M₂).card : ℝ) ≤
      C * ((G.degree v : ℝ) + 2 * C * (n : ℝ) /
        (σ * β * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))))) := by
    have h1 := card_interedges_disjoint_le_linear hG_free hC_ex hdisj_N₁_M₂
    have h2 : (M₂.card : ℝ) ≤ (M.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    rw [hN₁_card] at h1
    nlinarith [hM_card]
  have hB : (β * σ) * ((G.interedges N₁ (N₂ \ M₂)).card : ℝ) ≤ σ * β * C * (n : ℝ) := by
    have h1 : (G.interedges N₁ (N₂ \ M₂)).card ≤ exFamily n ℱ :=
      (card_interedges_disjoint_le_card_edgeFinset G hdisj_N₁_diff).trans
        (card_edgeFinset_le_exFamily_of_fintype hG_free)
    have h2 : ((G.interedges N₁ (N₂ \ M₂)).card : ℝ) ≤ C * (n : ℝ) :=
      (Nat.cast_le (α := ℝ).mpr h1).trans (hC_ex n)
    have hpos : 0 ≤ β * σ := mul_nonneg hβ.le hσ.le
    calc (β * σ) * ((G.interedges N₁ (N₂ \ M₂)).card : ℝ)
        ≤ (β * σ) * (C * (n : ℝ)) := mul_le_mul_of_nonneg_left h2 hpos
      _ = σ * β * C * (n : ℝ) := by ring
  have hmain : σ * ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≤
      (1 + 3 * C) * (G.degree v : ℝ) +
        A * (n : ℝ) / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) + σ * β * C * (n : ℝ) := by
    have h1 : σ * ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≤ G.adjSpectralRadius ^ 2 * x v := by
      have hm := mul_le_mul hlam_sq hv (by positivity) (sq_nonneg G.adjSpectralRadius)
      linarith
    calc σ * ((k : ℝ) * ((n : ℝ) - (k : ℝ)))
        ≤ G.adjSpectralRadius ^ 2 * x v := h1
      _ = ∑ u ∈ N₁, ∑ w ∈ G.neighborFinset u, x w :=
          sq_mul_eq_sum_neighborFinset_sum_of_eigenvector heig v
      _ ≤ ∑ u ∈ N₁, (1 + ((G.neighborFinset u ∩ N₁).card : ℝ) +
            ((G.neighborFinset u ∩ M₂).card : ℝ) +
            (β * σ) * ((G.neighborFinset u ∩ (N₂ \ M₂)).card : ℝ)) :=
          Finset.sum_le_sum hstep_u
      _ = (N₁.card : ℝ) + ((G.interedges N₁ N₁).card : ℝ) + ((G.interedges N₁ M₂).card : ℝ) +
            (β * σ) * ((G.interedges N₁ (N₂ \ M₂)).card : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum, hsum_inter]
      _ ≤ (1 + 3 * C) * (G.degree v : ℝ) +
            A * (n : ℝ) / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) + σ * β * C * (n : ℝ) := by
          have heqA : C * (2 * C * (n : ℝ) /
              (σ * β * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))))) =
              A * (n : ℝ) / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) := by
            dsimp only [A]; ring
          linarith [hN₁_card, heN₁, heN₁M₂, hB, heqA]
  have hsqrt_ge : Real.sqrt ((k : ℝ) * (n : ℝ) / 2) ≤
      Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) * (n : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have herr1 : A * (n : ℝ) / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≤
      (σ * (k : ℝ) / 8) * (n : ℝ) := by
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    have hdiv1 : A * (n : ℝ) / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≤
        A * (n : ℝ) / Real.sqrt ((k : ℝ) * (n : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_ge
    have hle_sqrt : 8 * A / (σ * (k : ℝ)) ≤ Real.sqrt ((k : ℝ) * (n : ℝ) / 2) := by
      apply Real.le_sqrt_of_sq_le
      have hmul := (div_lt_iff₀ (by positivity : 0 < σ ^ 2 * (k : ℝ) ^ 3)).mp hn_A
      rw [div_pow, mul_pow, mul_pow]
      rw [div_le_iff₀ (by positivity : 0 < (σ ^ 2 * (k : ℝ) ^ 2))]
      have hring : ((k : ℝ) * (n : ℝ) / 2) * (σ ^ 2 * (k : ℝ) ^ 2) =
          (n : ℝ) * (σ ^ 2 * (k : ℝ) ^ 3) / 2 := by ring
      rw [hring]
      have h64 : (8 * A) ^ 2 = 64 * A ^ 2 := by ring
      linarith
    have hle_mul : 8 * A ≤ σ * (k : ℝ) * Real.sqrt ((k : ℝ) * (n : ℝ) / 2) := by
      have := (div_le_iff₀ (mul_pos hσ hk_pos)).mp hle_sqrt
      linarith
    have hdiv2 : A * (n : ℝ) / Real.sqrt ((k : ℝ) * (n : ℝ) / 2) ≤
        (σ * (k : ℝ) / 8) * (n : ℝ) := by
      rw [div_le_iff₀ hsqrt_pos]
      have h1 := mul_le_mul_of_nonneg_right hle_mul hn_pos.le
      linarith
    exact hdiv1.trans hdiv2
  have herr2 : σ * (k : ℝ) ^ 2 ≤ (σ * (k : ℝ) / 8) * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hn_8k.le (mul_pos hσ hk_pos).le
    linarith
  have hd_mul : (σ * (k : ℝ) / 4) * (n : ℝ) ≤ (1 + 3 * C) * (G.degree v : ℝ) := by
    have h1 : (σ * (k : ℝ) - σ * β * C) * (n : ℝ) > (σ * (k : ℝ) / 2) * (n : ℝ) := by
      have hd : σ * (k : ℝ) / 2 < σ * (k : ℝ) - σ * β * C := by linarith
      exact mul_lt_mul_of_pos_right hd hn_pos
    have h2 : σ * ((k : ℝ) * ((n : ℝ) - (k : ℝ))) =
        σ * (k : ℝ) * (n : ℝ) - σ * (k : ℝ) ^ 2 := by ring
    linarith
  have h13C : 0 < 1 + 3 * C := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) h13C)]
  linarith

/-- **Lemma 2.6 (`main2.tex` lines 300–307)**: for sufficiently large `n = Fintype.card V`, the
set `L = {v | σ ≤ x v}` has bounded cardinality `|L| ≤ 8 C (1 + 3 C) / (σ k)`. -/
theorem large_eigenweight_card_bdd {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k) {C σ β : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hβ : 0 < β)
    (hi : β < (k : ℝ) / (2 * C)) (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))) →
      IsGraphInSPEX ℱ G →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        ((Finset.univ.filter fun v : V ↦ σ ≤ x v).card : ℝ) ≤
          8 * C * (1 + 3 * C) / (σ * (k : ℝ)) := by
  obtain ⟨N₀, hN₀⟩ := initial_degree_estimate hk hC hσ hβ hi hC_ex
  refine ⟨max 1 N₀, fun {V} _ G _ hn hfree_bip hG {x} hx_nn hx_le heig ↦ ?_⟩
  set n := Fintype.card V
  set L := Finset.univ.filter fun v : V ↦ σ ≤ x v
  have hG_free : FamilyFree ℱ G := (isGraphInSPEX_iff.mp hG).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_left 1 N₀).trans hn))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h13C : 0 < 1 + 3 * C := by positivity
  have hsum : (L.card : ℝ) * ((σ * (k : ℝ) / (4 * (1 + 3 * C))) * (n : ℝ)) ≤
      2 * C * (n : ℝ) := by
    calc (L.card : ℝ) * ((σ * (k : ℝ) / (4 * (1 + 3 * C))) * (n : ℝ))
        = ∑ _v ∈ L, (σ * (k : ℝ) / (4 * (1 + 3 * C))) * (n : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ L, (G.degree v : ℝ) := Finset.sum_le_sum fun v hv ↦
            hN₀ G ((le_max_right 1 N₀).trans hn) hfree_bip hG hx_nn hx_le heig v
              (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : V, (G.degree v : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      _ = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
      _ ≤ 2 * (exFamily n ℱ : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
              (card_edgeFinset_le_exFamily_of_fintype hG_free)) zero_le_two
      _ ≤ 2 * C * (n : ℝ) := by linarith [hC_ex n]
  have hcancel : (L.card : ℝ) * (σ * (k : ℝ) / (4 * (1 + 3 * C))) ≤ 2 * C :=
    le_of_mul_le_mul_right (by linarith :
      ((L.card : ℝ) * (σ * (k : ℝ) / (4 * (1 + 3 * C)))) * (n : ℝ) ≤ (2 * C) * (n : ℝ)) hn_pos
  rw [le_div_iff₀ (mul_pos hσ hk_pos)]
  have h4 : 0 < 4 * (1 + 3 * C) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcancel h4.le
  rw [mul_assoc, div_mul_cancel₀ _ h4.ne'] at hmul
  linarith

end Papers.arxiv_2401_07266
