module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bal, Louis DeBiasio, Ella
   Oren-Dahan, "On the multicolor Ramsey numbers of balanced double stars", arXiv:2403.05677 (v1),
   https://arxiv.org/abs/2403.05677v1, DOI: https://doi.org/10.1016/j.disc.2025.114748. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05677.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Multicolor Ramsey Upper Bounds for Balanced Double Stars

Formalization of the bipartite upper bounds for balanced double stars $S_{n,n}$ from
Bal, DeBiasio, and Oren-Dahan, *On the multicolor Ramsey numbers of balanced double stars*
(`arXiv:2403.05677v1`), under standard Lean axioms.

## Main declarations

- **Vertex-color and important-edge setup**:
  - `Papers.arxiv_2403_05677.bipVertexColors`,
    `Papers.arxiv_2403_05677.bipPartLeft`, `Papers.arxiv_2403_05677.bipPartRight`,
    `Papers.arxiv_2403_05677.bipColorCountLeft`,
    `Papers.arxiv_2403_05677.bipColorCountRight`,
    `Papers.arxiv_2403_05677.bipColorDegCount`,
    `Papers.arxiv_2403_05677.bipHasColorLeft`, `Papers.arxiv_2403_05677.bipHasColorRight`,
    `Papers.arxiv_2403_05677.bipImportantEdges`, `Papers.arxiv_2403_05677.bipSigma`.
  - `Papers.arxiv_2403_05677.bipVertexColors_nonempty`,
    `Papers.arxiv_2403_05677.bipImportant_exclusive`,
    `Papers.arxiv_2403_05677.bipSigma_sq_eq`,
    `Papers.arxiv_2403_05677.bipImportant_nonImportant_eq`,
    `Papers.arxiv_2403_05677.bipImportant_lower_bound`.
- **Structural claims**:
  - `Papers.arxiv_2403_05677.claim_doubles`,
    `Papers.arxiv_2403_05677.claim_XC_YC`,
    `Papers.arxiv_2403_05677.claim_bigC`.
- **Main bipartite upper bounds**:
  - `Papers.arxiv_2403_05677.thm_bipmain_i_bound`,
    `Papers.arxiv_2403_05677.thm_bipmain_i`,
    `Papers.arxiv_2403_05677.thm_bipmain_i_real`,
    `Papers.arxiv_2403_05677.thm_bipmain_i_two`,
    `Papers.arxiv_2403_05677.thm_bipmain_i_asymptotic`.
  - `Papers.arxiv_2403_05677.not_bipartiteRamseyNumber_fin_three_doubleStar_one_le_three`,
    `Papers.arxiv_2403_05677.thm_bipmain_ii_refuted`,
    `Papers.arxiv_2403_05677.thm_bipmain_ii_repaired`,
    `Papers.arxiv_2403_05677.thm_bipmain_ii_repaired_real`.

## Source correspondence

`main.tex` (`arXiv:2403.05677v1`):
- Section 1 (`L308–317`): Theorem 1.9 (`thm:bipmain`) parts (i) and (ii), `r = 2` specialization,
  and asymptotic expansion.
- Section 3 (`L515–530`): vertex-color and important-edge setup, equations `eq:sigma_r` and
  `eq:e*`.
- Section 3 (`L534–596`): Claims 3.2 (`clm:doubles`), 3.3 (`clm:XC_YC`), and 3.4 (`clm:bigC`).
- Section 3 (`L598–680`): proof of Theorem 1.9(i) and (ii).

## Formalization notes

Literal Theorem 1.9(ii) (`main.tex:312`) states $R^{\mathrm{bip}}_3(S_{n,n}) < 3.6678\,n$ without
a $+1$ / ceiling term; at $n = 1$ we have $R^{\mathrm{bip}}_3(S_{1,1}) \ge 4 > 3.6678$. We prove
both the counterexample (`thm_bipmain_ii_refuted`) and the sharp ceiling repair
$R^{\mathrm{bip}}_3(S_{n,n}) \le \lceil 3.6678\,n \rceil$ (`thm_bipmain_ii_repaired`); see
`Papers/arxiv_2403_05677/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2403_05677

open SimpleGraph

/-! ### 1. Setup for `K_{N, N}` Colorings Avoiding `S_{n, n}` -/

section Setup

variable {N r : ℕ} (C : (completeBipartiteGraph (Fin N) (Fin N)).EdgeLabeling (Fin r)) (n : ℕ)

/-- Colors in which a vertex `v` of `K_{N, N}` has monochromatic degree at least `n + 1`. -/
noncomputable def bipVertexColors (v : Fin N ⊕ Fin N) : Finset (Fin r) :=
  Finset.univ.filter fun c ↦ n + 1 ≤ @SimpleGraph.degree _ (C.labelGraph c) v (Fintype.ofFinite _)

lemma bipVertexColors_def (v : Fin N ⊕ Fin N)
    [∀ c : Fin r, Fintype ((C.labelGraph c).neighborSet v)] :
    bipVertexColors C n v = Finset.univ.filter fun c ↦ n + 1 ≤ (C.labelGraph c).degree v := by
  have heq : ∀ c : Fin r,
      @SimpleGraph.degree _ (C.labelGraph c) v (Fintype.ofFinite _) = (C.labelGraph c).degree v :=
    fun c ↦ congrArg _ (Subsingleton.elim _ _)
  simp_rw [bipVertexColors, heq]

@[simp]
lemma mem_bipVertexColors {v : Fin N ⊕ Fin N} {c : Fin r}
    [Fintype ((C.labelGraph c).neighborSet v)] :
    c ∈ bipVertexColors C n v ↔ n + 1 ≤ (C.labelGraph c).degree v := by
  have hsub :
      @SimpleGraph.degree _ (C.labelGraph c) v (Fintype.ofFinite _) = (C.labelGraph c).degree v :=
    congrArg _ (Subsingleton.elim _ _)
  rw [bipVertexColors, Finset.mem_filter]
  simp [hsub]

/-- Left-part vertices whose vertex-color set is exactly `S`. -/
noncomputable def bipPartLeft (S : Finset (Fin r)) : Finset (Fin N) :=
  Finset.univ.filter fun x ↦ bipVertexColors C n (.inl x) = S

lemma bipPartLeft_def (S : Finset (Fin r)) :
    bipPartLeft C n S = Finset.univ.filter fun x ↦ bipVertexColors C n (.inl x) = S := by rfl

@[simp]
lemma mem_bipPartLeft {S : Finset (Fin r)} {x : Fin N} :
    x ∈ bipPartLeft C n S ↔ bipVertexColors C n (.inl x) = S := by simp [bipPartLeft_def]

/-- Right-part vertices whose vertex-color set is exactly `S`. -/
noncomputable def bipPartRight (S : Finset (Fin r)) : Finset (Fin N) :=
  Finset.univ.filter fun y ↦ bipVertexColors C n (.inr y) = S

lemma bipPartRight_def (S : Finset (Fin r)) :
    bipPartRight C n S = Finset.univ.filter fun y ↦ bipVertexColors C n (.inr y) = S := by rfl

@[simp]
lemma mem_bipPartRight {S : Finset (Fin r)} {y : Fin N} :
    y ∈ bipPartRight C n S ↔ bipVertexColors C n (.inr y) = S := by simp [bipPartRight_def]

/-- Number of left-part vertices receiving uniquely color `i`. -/
noncomputable def bipColorCountLeft (i : Fin r) : ℕ := (bipPartLeft C n {i}).card

lemma bipColorCountLeft_def (i : Fin r) :
    bipColorCountLeft C n i = (bipPartLeft C n {i}).card := by rfl

/-- Number of right-part vertices receiving uniquely color `i`. -/
noncomputable def bipColorCountRight (i : Fin r) : ℕ := (bipPartRight C n {i}).card

lemma bipColorCountRight_def (i : Fin r) :
    bipColorCountRight C n i = (bipPartRight C n {i}).card := by rfl

/-- Number of vertices of `K_{N, N}` receiving exactly `k` vertex colors. -/
noncomputable def bipColorDegCount (k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin N ⊕ Fin N ↦ (bipVertexColors C n v).card = k).card

lemma bipColorDegCount_def (k : ℕ) :
    bipColorDegCount C n k =
      (Finset.univ.filter fun v : Fin N ⊕ Fin N ↦ (bipVertexColors C n v).card = k).card := by
  rfl

/-- Left-part vertices receiving color `i` (possibly among others). -/
noncomputable def bipHasColorLeft (i : Fin r) : Finset (Fin N) :=
  Finset.univ.filter fun x ↦ i ∈ bipVertexColors C n (.inl x)

lemma bipHasColorLeft_def (i : Fin r) :
    bipHasColorLeft C n i = Finset.univ.filter fun x ↦ i ∈ bipVertexColors C n (.inl x) := by rfl

@[simp]
lemma mem_bipHasColorLeft {i : Fin r} {x : Fin N} :
    x ∈ bipHasColorLeft C n i ↔ i ∈ bipVertexColors C n (.inl x) := by simp [bipHasColorLeft_def]

/-- Right-part vertices receiving color `i` (possibly among others). -/
noncomputable def bipHasColorRight (i : Fin r) : Finset (Fin N) :=
  Finset.univ.filter fun y ↦ i ∈ bipVertexColors C n (.inr y)

lemma bipHasColorRight_def (i : Fin r) :
    bipHasColorRight C n i = Finset.univ.filter fun y ↦ i ∈ bipVertexColors C n (.inr y) := by rfl

@[simp]
lemma mem_bipHasColorRight {i : Fin r} {y : Fin N} :
    y ∈ bipHasColorRight C n i ↔ i ∈ bipVertexColors C n (.inr y) := by simp [bipHasColorRight_def]

/-- The set of important edges `(x, y)` whose color belongs to the vertex-color set of `.inl x`
or `.inr y`. -/
noncomputable def bipImportantEdges : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun xy ↦
    let c := C.get (.inl xy.1) (.inr xy.2) (by simp)
    c ∈ bipVertexColors C n (.inl xy.1) ∨ c ∈ bipVertexColors C n (.inr xy.2)

lemma bipImportantEdges_def :
    bipImportantEdges C n = Finset.univ.filter fun xy ↦
      let c := C.get (.inl xy.1) (.inr xy.2) (by simp)
      c ∈ bipVertexColors C n (.inl xy.1) ∨ c ∈ bipVertexColors C n (.inr xy.2) := by rfl

@[simp]
lemma mem_bipImportantEdges {xy : Fin N × Fin N} :
    xy ∈ bipImportantEdges C n ↔
      C.get (.inl xy.1) (.inr xy.2) (by simp) ∈ bipVertexColors C n (.inl xy.1) ∨
        C.get (.inl xy.1) (.inr xy.2) (by simp) ∈ bipVertexColors C n (.inr xy.2) := by
  simp [bipImportantEdges_def]

/-- The square root `σ` of the proportion of non-important edges in `K_{N, N}`. -/
noncomputable def bipSigma : ℝ :=
  Real.sqrt ((((N ^ 2 - (bipImportantEdges C n).card : ℕ) : ℝ)) / ((N : ℝ) ^ 2))

lemma bipSigma_def :
    bipSigma C n =
      Real.sqrt ((((N ^ 2 - (bipImportantEdges C n).card : ℕ) : ℝ)) / ((N : ℝ) ^ 2)) := by rfl

private lemma labelGraph_adj_inl_inr (c : Fin r) (x y : Fin N) :
    (C.labelGraph c).Adj (.inl x) (.inr y) ↔ C.get (.inl x) (.inr y) (by simp) = c := by
  rw [EdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨H, h⟩ ↦ (EdgeLabeling.get_eq C (.inl x) (.inr y) H).trans h,
    fun h ↦ ⟨by simp, (EdgeLabeling.get_eq C (.inl x) (.inr y) (by simp)).symm.trans h⟩⟩

private lemma labelGraph_adj_inr_inl (c : Fin r) (x y : Fin N) :
    (C.labelGraph c).Adj (.inr y) (.inl x) ↔ C.get (.inl x) (.inr y) (by simp) = c := by
  rw [adj_comm, labelGraph_adj_inl_inr]

private def bipSwapIso (N : ℕ) :
    completeBipartiteGraph (Fin N) (Fin N) ≃g completeBipartiteGraph (Fin N) (Fin N) where
  toEquiv := Equiv.sumComm (Fin N) (Fin N)
  map_rel_iff' := by intro u v; rcases u with a | a <;> rcases v with b | b <;> simp

private def swapColoring :
    (completeBipartiteGraph (Fin N) (Fin N)).EdgeLabeling (Fin r) :=
  C.pullback (bipSwapIso N).toEmbedding

private lemma swapColoring_get_inl_inr (y x : Fin N) :
    (swapColoring C).get (.inl y) (.inr x) (by simp) = C.get (.inl x) (.inr y) (by simp) := by
  rw [swapColoring, EdgeLabeling.get_pullback]
  exact C.get_comm (.inl x) (.inr y) (by simp)

private def swapColoring_labelGraph_iso (c : Fin r) :
    (swapColoring C).labelGraph c ≃g C.labelGraph c where
  toEquiv := Equiv.sumComm (Fin N) (Fin N)
  map_rel_iff' := by
    intro u v
    have hiff : (completeBipartiteGraph (Fin N) (Fin N)).Adj u v ↔
        (completeBipartiteGraph (Fin N) (Fin N)).Adj
          (Equiv.sumComm _ _ u) (Equiv.sumComm _ _ v) := by
      rcases u with a | a <;> rcases v with b | b <;> simp
    rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]
    constructor
    · rintro ⟨H, h⟩
      refine ⟨hiff.mpr H, ?_⟩
      have hg : C.get (Equiv.sumComm _ _ u) (Equiv.sumComm _ _ v) H = c :=
        (EdgeLabeling.get_eq C _ _ H).trans h
      have hp : (swapColoring C).get u v (hiff.mpr H) = c := by
        rw [swapColoring, EdgeLabeling.get_pullback]; exact hg
      exact (EdgeLabeling.get_eq _ u v (hiff.mpr H)).symm.trans hp
    · rintro ⟨H, h⟩
      refine ⟨hiff.mp H, ?_⟩
      have hg : (swapColoring C).get u v H = c := (EdgeLabeling.get_eq _ u v H).trans h
      rw [swapColoring, EdgeLabeling.get_pullback] at hg
      exact (EdgeLabeling.get_eq C _ _ (hiff.mp H)).symm.trans hg

private lemma swapColoring_free (hfree : ∀ c : Fin r, ¬ (doubleStar n n ⊑ C.labelGraph c)) :
    ∀ c : Fin r, ¬ (doubleStar n n ⊑ (swapColoring C).labelGraph c) := fun c hc ↦
  hfree c (hc.trans (swapColoring_labelGraph_iso C c).isContained)

private lemma swapColoring_bipVertexColors (v : Fin N ⊕ Fin N) :
    bipVertexColors (swapColoring C) n v = bipVertexColors C n (Equiv.sumComm _ _ v) := by
  classical
  ext c; rw [mem_bipVertexColors, mem_bipVertexColors,
    ← (swapColoring_labelGraph_iso C c).degree_eq v]; rfl

private lemma swapColoring_bipPartLeft (S : Finset (Fin r)) :
    bipPartLeft (swapColoring C) n S = bipPartRight C n S := by
  ext y; simp [swapColoring_bipVertexColors]

private lemma swapColoring_bipColorCountLeft (i : Fin r) :
    bipColorCountLeft (swapColoring C) n i = bipColorCountRight C n i := by
  rw [bipColorCountLeft_def, bipColorCountRight_def, swapColoring_bipPartLeft]

private lemma swapColoring_bipColorDegCount (k : ℕ) :
    bipColorDegCount (swapColoring C) n k = bipColorDegCount C n k := by
  rw [bipColorDegCount_def, bipColorDegCount_def]
  refine Finset.card_bij (fun v _ ↦ Equiv.sumComm _ _ v) ?_
    (fun _ _ _ _ h ↦ (Equiv.sumComm _ _).injective h) ?_
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rwa [← swapColoring_bipVertexColors]
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨Equiv.sumComm _ _ w, by simp [swapColoring_bipVertexColors, hw], by simp⟩

private lemma degree_labelGraph_inl (c : Fin r) (x : Fin N)
    [Fintype ((C.labelGraph c).neighborSet (.inl x))] :
    (C.labelGraph c).degree (.inl x) =
      (Finset.univ.filter fun y : Fin N ↦ C.get (.inl x) (.inr y) (by simp) = c).card := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ match w with | .inr y => y | .inl _ => x) ?_ ?_ ?_
  · intro w hw; have hadj := (mem_neighborFinset _ _ _).mp hw
    rcases w with x' | y
    · exact absurd (C.labelGraph_le hadj) (by simp)
    · simp [(labelGraph_adj_inl_inr C c x y).mp hadj]
  · intro w₁ hw₁ w₂ hw₂ heq
    have h₁ := (mem_neighborFinset _ _ _).mp hw₁; have h₂ := (mem_neighborFinset _ _ _).mp hw₂
    rcases w₁ with x₁ | y₁
    · exact absurd (C.labelGraph_le h₁) (by simp)
    · rcases w₂ with x₂ | y₂
      · exact absurd (C.labelGraph_le h₂) (by simp)
      · exact congrArg Sum.inr heq
  · intro y hy
    exact ⟨.inr y, (mem_neighborFinset _ _ _).mpr
      ((labelGraph_adj_inl_inr C c x y).mpr (Finset.mem_filter.mp hy).2), rfl⟩

private lemma degree_labelGraph_inr (c : Fin r) (y : Fin N)
    [Fintype ((C.labelGraph c).neighborSet (.inr y))] :
    (C.labelGraph c).degree (.inr y) =
      (Finset.univ.filter fun x : Fin N ↦ C.get (.inl x) (.inr y) (by simp) = c).card := by
  classical
  have hdeg : (C.labelGraph c).degree (.inr y) = ((swapColoring C).labelGraph c).degree (.inl y) :=
    (congrArg _ (Subsingleton.elim _ _)).trans
      ((swapColoring_labelGraph_iso C c).degree_eq (.inl y))
  rw [hdeg, degree_labelGraph_inl]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapColoring_get_inl_inr]

private lemma sum_card_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) : ∑ b : β, (Finset.univ.filter fun a : α ↦ f a = b).card = Fintype.card α := by
  classical
  rw [← Finset.card_biUnion]
  · convert Finset.card_univ; ext a; simp
  · intro b₁ _ b₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro a h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

private lemma bipEdgeLabeling_sum_degree (v : Fin N ⊕ Fin N)
    [∀ c : Fin r, Fintype ((C.labelGraph c).neighborSet v)] :
    ∑ c : Fin r, (C.labelGraph c).degree v = N := by
  rcases v with x | y
  · simp_rw [degree_labelGraph_inl]
    simpa [Fintype.card_fin] using
      sum_card_fiber (fun y : Fin N ↦ C.get (.inl x) (.inr y) (by simp))
  · simp_rw [degree_labelGraph_inr]
    simpa [Fintype.card_fin] using
      sum_card_fiber (fun x : Fin N ↦ C.get (.inl x) (.inr y) (by simp))

/-- When `N ≥ r * n + 1`, every vertex receives at least one vertex color. -/
theorem bipVertexColors_nonempty (hN : r * n + 1 ≤ N) (v : Fin N ⊕ Fin N) :
    (bipVertexColors C n v).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hle : ∀ c : Fin r, (C.labelGraph c).degree v ≤ n := fun c ↦ by
    have hnot : c ∉ bipVertexColors C n v := by rw [hemp]; simp
    rw [mem_bipVertexColors] at hnot; omega
  have hsum : ∑ c : Fin r, (C.labelGraph c).degree v ≤ ∑ _c : Fin r, n :=
    Finset.sum_le_sum fun c _ ↦ hle c
  rw [bipEdgeLabeling_sum_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-- In a coloring of `K_{N, N}` avoiding monochromatic `S_{n, n}`, no edge has its color in the
vertex-color sets of both endpoints. -/
theorem bipImportant_exclusive
    (hfree : ∀ c : Fin r, ¬ (doubleStar n n ⊑ C.labelGraph c)) (x y : Fin N) :
    let c := C.get (.inl x) (.inr y) (by simp)
    ¬ (c ∈ bipVertexColors C n (.inl x) ∧ c ∈ bipVertexColors C n (.inr y)) := by
  classical
  intro c ⟨hx, hy⟩
  rw [mem_bipVertexColors] at hx hy
  have hadj : (C.labelGraph c).Adj (.inl x) (.inr y) := (labelGraph_adj_inl_inr C c x y).mpr rfl
  have hdisj : Disjoint ((C.labelGraph c).neighborFinset (.inl x))
      ((C.labelGraph c).neighborFinset (.inr y)) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h₁ := C.labelGraph_le ((mem_neighborFinset _ _ _).mp hw₁)
    have h₂ := C.labelGraph_le ((mem_neighborFinset _ _ _).mp hw₂)
    rcases w with a | b <;> simp at h₁ h₂
  have hcard : n + n + 2 ≤
      ((C.labelGraph c).neighborFinset (.inl x) ∪
        (C.labelGraph c).neighborFinset (.inr y)).card := by
    rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree]
    omega
  exact hfree c (doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
    ⟨.inl x, .inr y, hadj, hx, hy, hcard⟩)

lemma card_bipImportantEdges_le : (bipImportantEdges C n).card ≤ N ^ 2 := by
  calc (bipImportantEdges C n).card
      ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_le_univ _
    _ = N ^ 2 := by simp [sq]

/-- Nonnegativity of `bipSigma`. -/
theorem bipSigma_nonneg : 0 ≤ bipSigma C n := by
  rw [bipSigma_def]; exact Real.sqrt_nonneg _

/-- Exact squared identity for `bipSigma`. -/
theorem bipSigma_sq_eq :
    (bipSigma C n) ^ 2 = ((N : ℝ) ^ 2 - ((bipImportantEdges C n).card : ℝ)) / (N : ℝ) ^ 2 := by
  rw [bipSigma_def, Real.sq_sqrt (by positivity),
    Nat.cast_sub (card_bipImportantEdges_le C n), Nat.cast_pow]

/-- Upper bound `bipSigma C n ≤ 1`. -/
theorem bipSigma_le_one : bipSigma C n ≤ 1 := by
  rw [bipSigma_def]
  refine Real.sqrt_le_one.mpr ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (N ^ 2) (bipImportantEdges C n).card

theorem bipSigma_sq_mul_sq (hN : 1 ≤ N) :
    (bipSigma C n) ^ 2 * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 - ((bipImportantEdges C n).card : ℝ) := by
  rw [bipSigma_sq_eq, div_mul_cancel₀]
  have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  positivity

/-- The non-important edges include all pairs `(x, y) ∈ X_i × Y_i`, giving
`∑_i x_i y_i ≤ σ^2 N^2`. -/
theorem bipImportant_nonImportant_eq (hN : 1 ≤ N)
    (hfree : ∀ c : Fin r, ¬ (doubleStar n n ⊑ C.labelGraph c)) :
    ∑ i : Fin r, (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ) ≤
      (bipSigma C n) ^ 2 * (N : ℝ) ^ 2 := by
  have hnat : ∑ i : Fin r, bipColorCountLeft C n i * bipColorCountRight C n i ≤
      N ^ 2 - (bipImportantEdges C n).card := by
    let S : Fin r → Finset (Fin N × Fin N) :=
      fun i ↦ bipPartLeft C n {i} ×ˢ bipPartRight C n {i}
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r))) S := by
      intro i _ j _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro xy h₁ h₂
      have hx₁ := (mem_bipPartLeft C n).mp (Finset.mem_product.mp h₁).1
      have hx₂ := (mem_bipPartLeft C n).mp (Finset.mem_product.mp h₂).1
      exact hne (Finset.singleton_injective (hx₁.symm.trans hx₂))
    have hsub : Finset.univ.biUnion S ⊆ (bipImportantEdges C n)ᶜ := by
      intro xy hxy
      rcases Finset.mem_biUnion.mp hxy with ⟨i, -, hxyi⟩
      rcases Finset.mem_product.mp hxyi with ⟨hx, hy⟩
      rw [mem_bipPartLeft] at hx; rw [mem_bipPartRight] at hy
      refine Finset.mem_compl.mpr fun himp ↦ ?_
      rw [mem_bipImportantEdges] at himp
      have hexcl := bipImportant_exclusive C n hfree xy.1 xy.2
      rcases himp with hL | hR
      · rw [hx, Finset.mem_singleton] at hL
        exact hexcl ⟨by simp [hx, hL], by simp [hy, hL]⟩
      · rw [hy, Finset.mem_singleton] at hR
        exact hexcl ⟨by simp [hx, hR], by simp [hy, hR]⟩
    calc ∑ i : Fin r, bipColorCountLeft C n i * bipColorCountRight C n i
        = ∑ i : Fin r, (S i).card := Finset.sum_congr rfl fun i _ ↦ by
            rw [bipColorCountLeft_def, bipColorCountRight_def, Finset.card_product]
      _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (bipImportantEdges C n)ᶜ.card := Finset.card_le_card hsub
      _ = N ^ 2 - (bipImportantEdges C n).card := by
          rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, sq]
  rw [bipSigma_sq_mul_sq C n hN]
  have hcast : ((∑ i : Fin r, bipColorCountLeft C n i * bipColorCountRight C n i : ℕ) : ℝ) ≤
      ((N ^ 2 - (bipImportantEdges C n).card : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub (card_bipImportantEdges_le C n), Nat.cast_pow] at hcast
  simpa [Nat.cast_sum, Nat.cast_mul] using hcast

private lemma card_impLeft_eq
    [∀ (c : Fin r) (x : Fin N), Fintype ((C.labelGraph c).neighborSet (.inl x))] :
    (Finset.univ.filter fun xy : Fin N × Fin N ↦
        C.get (.inl xy.1) (.inr xy.2) (by simp) ∈ bipVertexColors C n (.inl xy.1)).card =
      ∑ x : Fin N, ∑ c ∈ bipVertexColors C n (.inl x), (C.labelGraph c).degree (.inl x) := by
  calc (Finset.univ.filter fun xy : Fin N × Fin N ↦
          C.get (.inl xy.1) (.inr xy.2) (by simp) ∈ bipVertexColors C n (.inl xy.1)).card
      = ∑ x : Fin N, (Finset.univ.filter fun y : Fin N ↦
          C.get (.inl x) (.inr y) (by simp) ∈ bipVertexColors C n (.inl x)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun xy _ ↦ ⟨xy.1, xy.2⟩) ?_ ?_ ?_
        · intro xy hxy
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩⟩
        · intro a _ b _ h; cases a; cases b; simpa using h
        · intro p hp
          exact ⟨(p.1, p.2), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, rfl⟩
    _ = ∑ x : Fin N, ∑ c ∈ bipVertexColors C n (.inl x), (C.labelGraph c).degree (.inl x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [degree_labelGraph_inl]
        rw [← Finset.card_biUnion]
        · congr 1; ext y; simp
        · intro c₁ _ c₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro y h₁ h₂
          exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

private lemma card_bipImportantEdges_eq_sum_vertex_deg
    [∀ (c : Fin r) (v : Fin N ⊕ Fin N), Fintype ((C.labelGraph c).neighborSet v)]
    (hfree : ∀ c : Fin r, ¬ (doubleStar n n ⊑ C.labelGraph c)) :
    (bipImportantEdges C n).card =
      ∑ v : Fin N ⊕ Fin N, ∑ c ∈ bipVertexColors C n v, (C.labelGraph c).degree v := by
  classical
  let EL : Finset (Fin N × Fin N) := Finset.univ.filter fun xy ↦
    C.get (.inl xy.1) (.inr xy.2) (by simp) ∈ bipVertexColors C n (.inl xy.1)
  let ER : Finset (Fin N × Fin N) := Finset.univ.filter fun xy ↦
    C.get (.inl xy.1) (.inr xy.2) (by simp) ∈ bipVertexColors C n (.inr xy.2)
  have hunion : bipImportantEdges C n = EL ∪ ER := by ext xy; simp [EL, ER, mem_bipImportantEdges]
  have hdisj : Disjoint EL ER := by
    rw [Finset.disjoint_left]; intro xy hL hR
    exact bipImportant_exclusive C n hfree xy.1 xy.2
      ⟨(Finset.mem_filter.mp hL).2, (Finset.mem_filter.mp hR).2⟩
  have hER : ER.card = ∑ y : Fin N, ∑ c ∈ bipVertexColors C n (.inr y),
      (C.labelGraph c).degree (.inr y) := by
    have hbij : ER.card = (Finset.univ.filter fun xy : Fin N × Fin N ↦
        (swapColoring C).get (.inl xy.1) (.inr xy.2) (by simp) ∈
          bipVertexColors (swapColoring C) n (.inl xy.1)).card := by
      refine Finset.card_bij (fun xy _ ↦ (xy.2, xy.1)) ?_ ?_ ?_
      · intro xy hxy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [swapColoring_get_inl_inr, swapColoring_bipVertexColors]
        exact (Finset.mem_filter.mp hxy).2
      · intro a _ b _ h; cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro xy hxy
        have h := (Finset.mem_filter.mp hxy).2
        rw [swapColoring_get_inl_inr, swapColoring_bipVertexColors] at h
        exact ⟨(xy.2, xy.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    rw [hbij, card_impLeft_eq]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [swapColoring_bipVertexColors]
    exact Finset.sum_congr rfl fun c _ ↦ ((swapColoring_labelGraph_iso C c).degree_eq (.inl y)).symm
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_impLeft_eq, hER, Fintype.sum_sum_type]

/-- Lower bound on the number of important edges in terms of the vertex-color degree counts. -/
theorem bipImportant_lower_bound
    (hfree : ∀ c : Fin r, ¬ (doubleStar n n ⊑ C.labelGraph c)) :
    ∑ k ∈ Finset.Icc 1 r,
        (bipColorDegCount C n k : ℝ) * ((N : ℝ) - ((r - k : ℕ) : ℝ) * (n : ℝ)) ≤
      ((bipImportantEdges C n).card : ℝ) := by
  classical
  let V : ℕ → Finset (Fin N ⊕ Fin N) :=
    fun k ↦ Finset.univ.filter fun v ↦ (bipVertexColors C n v).card = k
  have hvert : ∀ v : Fin N ⊕ Fin N,
      (N : ℝ) - ((r - (bipVertexColors C n v).card : ℕ) : ℝ) * (n : ℝ) ≤
        ((∑ c ∈ bipVertexColors C n v, (C.labelGraph c).degree v : ℕ) : ℝ) := by
    intro v
    have hsplit : ∑ c ∈ bipVertexColors C n v, (C.labelGraph c).degree v +
        ∑ c ∈ (bipVertexColors C n v)ᶜ, (C.labelGraph c).degree v = N := by
      rw [Finset.sum_add_sum_compl, bipEdgeLabeling_sum_degree]
    have hcomp : ∑ c ∈ (bipVertexColors C n v)ᶜ, (C.labelGraph c).degree v ≤
        (r - (bipVertexColors C n v).card) * n := by
      calc ∑ c ∈ (bipVertexColors C n v)ᶜ, (C.labelGraph c).degree v
          ≤ ∑ _c ∈ (bipVertexColors C n v)ᶜ, n := Finset.sum_le_sum fun c hc ↦ by
            have hnot : c ∉ bipVertexColors C n v := Finset.mem_compl.mp hc
            rw [mem_bipVertexColors] at hnot; omega
        _ = (r - (bipVertexColors C n v).card) * n := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin]
    have hnat : N ≤ ∑ c ∈ bipVertexColors C n v, (C.labelGraph c).degree v +
        (r - (bipVertexColors C n v).card) * n := by omega
    have hreal : (N : ℝ) ≤ ((∑ c ∈ bipVertexColors C n v, (C.labelGraph c).degree v : ℕ) : ℝ) +
        ((r - (bipVertexColors C n v).card : ℕ) : ℝ) * (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 r)) V := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v h₁ h₂; exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  calc ∑ k ∈ Finset.Icc 1 r,
          (bipColorDegCount C n k : ℝ) * ((N : ℝ) - ((r - k : ℕ) : ℝ) * (n : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 r,
          ∑ v ∈ V k, ((∑ c ∈ bipVertexColors C n v, (C.labelGraph c).degree v : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [bipColorDegCount_def]
        calc ((V k).card : ℝ) * ((N : ℝ) - ((r - k : ℕ) : ℝ) * (n : ℝ))
            = ∑ _v ∈ V k, ((N : ℝ) - ((r - k : ℕ) : ℝ) * (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ V k, ((∑ c ∈ bipVertexColors C n v, (C.labelGraph c).degree v : ℕ) : ℝ) :=
              Finset.sum_le_sum fun v hv ↦ by rw [← (Finset.mem_filter.mp hv).2]; exact hvert v
    _ = ∑ v ∈ (Finset.Icc 1 r).biUnion V,
          ((∑ c ∈ bipVertexColors C n v, (C.labelGraph c).degree v : ℕ) : ℝ) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ v : Fin N ⊕ Fin N,
          ((∑ c ∈ bipVertexColors C n v, (C.labelGraph c).degree v : ℕ) : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    _ = ((bipImportantEdges C n).card : ℝ) := by
        rw [card_bipImportantEdges_eq_sum_vertex_deg C n hfree, Nat.cast_sum]

/-- When `N ≥ r * n + 1`, the vertex-color degree counts sum to `2 * N`. -/
theorem bipColorDegCount_sum (hN : r * n + 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 r, bipColorDegCount C n k = 2 * N := by
  let V : ℕ → Finset (Fin N ⊕ Fin N) :=
    fun k ↦ Finset.univ.filter fun v ↦ (bipVertexColors C n v).card = k
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 r)) V := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v h₁ h₂; exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have huniv : (Finset.Icc 1 r).biUnion V = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, iff_true]
    exact ⟨(bipVertexColors C n v).card,
      ⟨Finset.card_pos.mpr (bipVertexColors_nonempty C n hN v),
        (Finset.card_le_univ _).trans (by simp)⟩, by simp [V]⟩
  calc ∑ k ∈ Finset.Icc 1 r, bipColorDegCount C n k
      = ∑ k ∈ Finset.Icc 1 r, (V k).card :=
        Finset.sum_congr rfl fun k _ ↦ bipColorDegCount_def C n k
    _ = ((Finset.Icc 1 r).biUnion V).card := (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset (Fin N ⊕ Fin N)).card := by rw [huniv]
    _ = 2 * N := by simp [Fintype.card_sum]; omega

private lemma card_left_deg_one :
    (Finset.univ.filter fun x : Fin N ↦ (bipVertexColors C n (.inl x)).card = 1).card =
      ∑ i : Fin r, bipColorCountLeft C n i := by
  have hpart : (Finset.univ.filter fun x : Fin N ↦ (bipVertexColors C n (.inl x)).card = 1) =
      Finset.univ.biUnion (fun i : Fin r ↦ bipPartLeft C n {i}) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_bipPartLeft, Finset.card_eq_one]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)))
      (fun i ↦ bipPartLeft C n {i}) := fun i _ j _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro x h₁ h₂
    exact hne (Finset.singleton_injective
      (((mem_bipPartLeft C n).mp h₁).symm.trans ((mem_bipPartLeft C n).mp h₂)))
  rw [hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ (bipColorCountLeft_def C n i).symm

/-- Vertices receiving exactly one color are partitioned by side and unique color. -/
theorem bipColorDegCount_one_eq :
    bipColorDegCount C n 1 =
      ∑ i : Fin r, (bipColorCountLeft C n i + bipColorCountRight C n i) := by
  have hsideR : (Finset.univ.filter fun y : Fin N ↦ (bipVertexColors C n (.inr y)).card = 1).card =
      ∑ i : Fin r, bipColorCountRight C n i := by
    simpa [swapColoring_bipVertexColors, swapColoring_bipColorCountLeft] using
      card_left_deg_one (swapColoring C) n
  rw [bipColorDegCount_def, Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter,
    ← Finset.card_filter, card_left_deg_one, hsideR, Finset.sum_add_distrib]

end Setup

/-! ### 2. Structural Claims on Double-Star-Free Colorings of `K_{N, N}` -/

section Claims

variable {N r : ℕ} (C : (completeBipartiteGraph (Fin N) (Fin N)).EdgeLabeling (Fin r)) (n : ℕ)

/-- Upper bound on the number of vertices receiving at least two colors. -/
theorem claim_doubles (hn : 1 ≤ n) (hN : r * n + 1 ≤ N)
    (hfree : ∀ c : Fin r, ¬ (doubleStar n n ⊑ C.labelGraph c)) :
    let α : ℝ := (N : ℝ) / (n : ℝ)
    let σ : ℝ := bipSigma C n
    ∑ k ∈ Finset.Icc 2 r, (bipColorDegCount C n k : ℝ) ≤
      (2 * (r : ℝ) - 2 - α * (1 + σ ^ 2)) * (N : ℝ) := by
  intro α σ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN1 : 1 ≤ N := by omega
  have hlow := bipImportant_lower_bound C n hfree
  have hestar : ((bipImportantEdges C n).card : ℝ) = (1 - σ ^ 2) * (N : ℝ) ^ 2 := by
    have hsq := bipSigma_sq_mul_sq C n hN1
    change σ ^ 2 * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 - ((bipImportantEdges C n).card : ℝ) at hsq
    linarith
  rw [hestar] at hlow
  have hsum_z : ∑ k ∈ Finset.Icc 1 r, (bipColorDegCount C n k : ℝ) = 2 * (N : ℝ) := by
    exact_mod_cast bipColorDegCount_sum C n hN
  have hrew : ∑ k ∈ Finset.Icc 1 r,
      (bipColorDegCount C n k : ℝ) * ((N : ℝ) - ((r - k : ℕ) : ℝ) * (n : ℝ)) =
      (∑ k ∈ Finset.Icc 1 r, (bipColorDegCount C n k : ℝ)) *
        ((N : ℝ) - ((r : ℝ) - 1) * (n : ℝ)) +
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 r, ((k : ℝ) - 1) * (bipColorDegCount C n k : ℝ) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ by rw [Nat.cast_sub (Finset.mem_Icc.mp hk).2]; ring
  rw [hrew, hsum_z] at hlow
  have hweighted : ∑ k ∈ Finset.Icc 1 r, ((k : ℝ) - 1) * (bipColorDegCount C n k : ℝ) ≤
      (2 * (r : ℝ) - 2 - α * (1 + σ ^ 2)) * (N : ℝ) := by
    have hαn : (n : ℝ) * α = (N : ℝ) := mul_div_cancel₀ (N : ℝ) hn_pos.ne'
    have hrhs : (n : ℝ) * ((2 * (r : ℝ) - 2 - α * (1 + σ ^ 2)) * (N : ℝ)) =
        (1 - σ ^ 2) * (N : ℝ) ^ 2 - 2 * (N : ℝ) * ((N : ℝ) - ((r : ℝ) - 1) * (n : ℝ)) := by
      calc (n : ℝ) * ((2 * (r : ℝ) - 2 - α * (1 + σ ^ 2)) * (N : ℝ))
          = 2 * ((r : ℝ) - 1) * (n : ℝ) * (N : ℝ) - ((n : ℝ) * α) * (1 + σ ^ 2) * (N : ℝ) := by
            ring
        _ = 2 * ((r : ℝ) - 1) * (n : ℝ) * (N : ℝ) - (N : ℝ) * (1 + σ ^ 2) * (N : ℝ) := by
            rw [hαn]
        _ = (1 - σ ^ 2) * (N : ℝ) ^ 2 - 2 * (N : ℝ) * ((N : ℝ) - ((r : ℝ) - 1) * (n : ℝ)) := by
            ring
    exact le_of_mul_le_mul_left (by linarith) hn_pos
  have hsub : ∑ k ∈ Finset.Icc 2 r, (bipColorDegCount C n k : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 r, ((k : ℝ) - 1) * (bipColorDegCount C n k : ℝ) := by
    calc ∑ k ∈ Finset.Icc 2 r, (bipColorDegCount C n k : ℝ)
        ≤ ∑ k ∈ Finset.Icc 2 r, ((k : ℝ) - 1) * (bipColorDegCount C n k : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            nlinarith [Nat.cast_nonneg (α := ℝ) (bipColorDegCount C n k)]
      _ ≤ ∑ k ∈ Finset.Icc 1 r, ((k : ℝ) - 1) * (bipColorDegCount C n k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
            fun k hk _ ↦ by
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              nlinarith [Nat.cast_nonneg (α := ℝ) (bipColorDegCount C n k)]
  exact hsub.trans hweighted

private lemma claim_XC (hn : 1 ≤ n) (hN : r * n + 1 ≤ N)
    (hfree : ∀ c : Fin r, ¬ (doubleStar n n ⊑ C.labelGraph c)) (i : Fin r) :
    (bipColorCountLeft C n i : ℝ) ≤ (N : ℝ) / ((N : ℝ) / (n : ℝ) - ((r : ℝ) - 1)) := by
  classical
  have hr : 1 ≤ r := Fin.pos i
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set α : ℝ := (N : ℝ) / (n : ℝ)
  have hden_pos : 0 < α - ((r : ℝ) - 1) := by
    have hN_gt : (r : ℝ) * (n : ℝ) < (N : ℝ) := by
      have : ((r * n + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      push_cast at this; linarith
    linarith [(lt_div_iff₀ hn_pos).mpr hN_gt]
  let Xi := bipPartLeft C n {i}
  let Ei : Finset (Fin N × Fin N) :=
    (Xi ×ˢ Finset.univ).filter fun xy ↦ C.get (.inl xy.1) (.inr xy.2) (by simp) = i
  have hlow : Xi.card * N ≤ Ei.card + Xi.card * ((r - 1) * n) := by
    have hdeg : ∀ x ∈ Xi, N ≤ (C.labelGraph i).degree (.inl x) + (r - 1) * n := by
      intro x hx
      have hcol : bipVertexColors C n (.inl x) = {i} := (mem_bipPartLeft C n).mp hx
      have hsum := bipEdgeLabeling_sum_degree C (.inl x)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
      have hrest : ∑ c ∈ Finset.univ.erase i, (C.labelGraph c).degree (.inl x) ≤ (r - 1) * n := by
        calc ∑ c ∈ Finset.univ.erase i, (C.labelGraph c).degree (.inl x)
            ≤ ∑ _c ∈ Finset.univ.erase i, n := Finset.sum_le_sum fun c hc ↦ by
              have hnot : c ∉ bipVertexColors C n (.inl x) := by
                rw [hcol]; simp [(Finset.mem_erase.mp hc).1]
              rw [mem_bipVertexColors] at hnot; omega
          _ = (r - 1) * n := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin]
      omega
    have hEi : Ei.card = ∑ x ∈ Xi, (C.labelGraph i).degree (.inl x) := by
      calc Ei.card
          = ∑ x ∈ Xi, (Finset.univ.filter fun y : Fin N ↦
              C.get (.inl x) (.inr y) (by simp) = i).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun xy _ ↦ ⟨xy.1, xy.2⟩) ?_ ?_ ?_
            · intro xy hxy
              simp only [Ei, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                and_true] at hxy
              simp [hxy]
            · intro a _ b _ h; cases a; cases b; simpa using h
            · intro p hp
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨(p.1, p.2), by simp [Ei, hp], rfl⟩
        _ = ∑ x ∈ Xi, (C.labelGraph i).degree (.inl x) :=
            Finset.sum_congr rfl fun x _ ↦ (degree_labelGraph_inl C i x).symm
    have hsum_le : ∑ _x ∈ Xi, N ≤
        ∑ x ∈ Xi, ((C.labelGraph i).degree (.inl x) + (r - 1) * n) := Finset.sum_le_sum hdeg
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      ← hEi] at hsum_le
    exact hsum_le
  have hup : Ei.card ≤ N * n := by
    let Y' := (bipHasColorRight C n i)ᶜ
    have hEi_le : Ei.card ≤ ∑ y ∈ Y', (C.labelGraph i).degree (.inr y) := by
      calc Ei.card
          ≤ (Y'.biUnion fun y ↦ (Finset.univ.filter fun x : Fin N ↦
              C.get (.inl x) (.inr y) (by simp) = i).map
                ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩).card := by
            refine Finset.card_le_card fun xy hxy ↦ ?_
            simp only [Ei, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              and_true] at hxy
            have hxcol : i ∈ bipVertexColors C n (.inl xy.1) := by
              rw [(mem_bipPartLeft C n).mp hxy.1]; simp
            have hynot : i ∉ bipVertexColors C n (.inr xy.2) := fun hycol ↦ by
              have hexcl := bipImportant_exclusive C n hfree xy.1 xy.2
              rw [hxy.2] at hexcl; exact hexcl ⟨hxcol, hycol⟩
            refine Finset.mem_biUnion.mpr ⟨xy.2, Finset.mem_compl.mpr (by simpa using hynot), ?_⟩
            exact Finset.mem_map.mpr
              ⟨xy.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.2⟩, rfl⟩
        _ ≤ ∑ y ∈ Y', ((Finset.univ.filter fun x : Fin N ↦
              C.get (.inl x) (.inr y) (by simp) = i).map
                ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩).card := Finset.card_biUnion_le
        _ = ∑ y ∈ Y', (C.labelGraph i).degree (.inr y) := Finset.sum_congr rfl fun y _ ↦ by
            rw [Finset.card_map, ← degree_labelGraph_inr]
    calc Ei.card
        ≤ ∑ y ∈ Y', (C.labelGraph i).degree (.inr y) := hEi_le
      _ ≤ ∑ _y ∈ Y', n := Finset.sum_le_sum fun y hy ↦ by
          have hnot : i ∉ bipVertexColors C n (.inr y) := by simpa using Finset.mem_compl.mp hy
          rw [mem_bipVertexColors] at hnot; omega
      _ = Y'.card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * n := Nat.mul_le_mul_right n ((Finset.card_le_univ _).trans (by simp))
  have hnat : Xi.card * N ≤ N * n + Xi.card * ((r - 1) * n) := by omega
  have hreal : (Xi.card : ℝ) * (N : ℝ) ≤
      (N : ℝ) * (n : ℝ) + (Xi.card : ℝ) * (((r - 1 : ℕ) : ℝ) * (n : ℝ)) := by exact_mod_cast hnat
  rw [Nat.cast_sub hr, Nat.cast_one] at hreal
  rw [bipColorCountLeft_def, le_div_iff₀ hden_pos]
  have hαn : α * (n : ℝ) = (N : ℝ) := div_mul_cancel₀ (N : ℝ) hn_pos.ne'
  exact le_of_mul_le_mul_right (by nlinarith : ((Xi.card : ℝ) * (α - ((r : ℝ) - 1))) * (n : ℝ) ≤
    (N : ℝ) * (n : ℝ)) hn_pos

/-- Upper bound on each individual uniquely-colored class `x_i` and `y_i`. -/
theorem claim_XC_YC (hn : 1 ≤ n) (hN : r * n + 1 ≤ N)
    (hfree : ∀ c : Fin r, ¬ (doubleStar n n ⊑ C.labelGraph c)) :
    let α : ℝ := (N : ℝ) / (n : ℝ)
    ∀ i : Fin r,
      (bipColorCountLeft C n i : ℝ) ≤ (N : ℝ) / (α - ((r : ℝ) - 1)) ∧
        (bipColorCountRight C n i : ℝ) ≤ (N : ℝ) / (α - ((r : ℝ) - 1)) := by
  intro α i
  refine ⟨claim_XC C n hn hN hfree i, ?_⟩
  rw [← swapColoring_bipColorCountLeft]
  exact claim_XC (swapColoring C) n hn hN (swapColoring_free C n hfree) i

/-- Upper bound on the number of vertices receiving exactly one color, parameterized by `C_val > 0`.
-/
theorem claim_bigC (hn : 1 ≤ n) (hN : r * n + 1 ≤ N)
    (hfree : ∀ c : Fin r, ¬ (doubleStar n n ⊑ C.labelGraph c))
    {C_val : ℝ} (hC : 0 < C_val) :
    let α : ℝ := (N : ℝ) / (n : ℝ)
    let σ : ℝ := bipSigma C n
    let T : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦
      σ * (N : ℝ) / C_val ≤ max (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ)
    (bipColorDegCount C n 1 : ℝ) ≤
      (T.card : ℝ) / (α - ((r : ℝ) - 1)) * (N : ℝ) +
        ((r - T.card : ℕ) : ℝ) * (σ / C_val) * (N : ℝ) + C_val * σ * (N : ℝ) := by
  intro α σ T
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hXY := claim_XC_YC C n hn hN hfree
  have hprod := bipImportant_nonImportant_eq C n hN1 hfree
  have hz1 : (bipColorDegCount C n 1 : ℝ) =
      ∑ i : Fin r, ((bipColorCountLeft C n i : ℝ) + (bipColorCountRight C n i : ℝ)) := by
    exact_mod_cast bipColorDegCount_one_eq C n
  rw [hz1]
  rcases eq_or_lt_of_le (bipSigma_nonneg C n) with hσ0 | hσ_pos
  · have hσ_eq : σ = 0 := hσ0.symm
    have hT_card : T.card = r := by
      have hTu : T = Finset.univ := by
        ext i; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hσ_eq,
          zero_mul, zero_div]
        exact le_max_of_le_left (Nat.cast_nonneg _)
      rw [hTu, Finset.card_univ, Fintype.card_fin]
    have hzero : ∀ i : Fin r,
        (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ) = 0 := by
      have hsum0 : ∑ i : Fin r,
          (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ) = 0 :=
        le_antisymm (by simpa [← hσ0] using hprod) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hsum0 i
        (Finset.mem_univ i)
    have hsum_le : ∑ i : Fin r,
        ((bipColorCountLeft C n i : ℝ) + (bipColorCountRight C n i : ℝ)) ≤
        (r : ℝ) * ((N : ℝ) / (α - ((r : ℝ) - 1))) := by
      calc ∑ i : Fin r, ((bipColorCountLeft C n i : ℝ) + (bipColorCountRight C n i : ℝ))
          ≤ ∑ _i : Fin r, (N : ℝ) / (α - ((r : ℝ) - 1)) := Finset.sum_le_sum fun i _ ↦ by
            rcases mul_eq_zero.mp (hzero i) with hx0 | hy0
            · rw [hx0, zero_add]; exact (hXY i).2
            · rw [hy0, add_zero]; exact (hXY i).1
        _ = (r : ℝ) * ((N : ℝ) / (α - ((r : ℝ) - 1))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hT_card, Nat.sub_self, Nat.cast_zero, hσ_eq]
    have hrhs : (r : ℝ) / (α - ((r : ℝ) - 1)) * (N : ℝ) + 0 * (0 / C_val) * (N : ℝ) +
        C_val * 0 * (N : ℝ) = (r : ℝ) * ((N : ℝ) / (α - ((r : ℝ) - 1))) := by ring
    linarith
  · have hσ_pos' : 0 < σ := hσ_pos
    set M : ℝ := σ * (N : ℝ) / C_val
    have hM_pos : 0 < M := by positivity
    have hT_le : ∑ i ∈ T,
        ((bipColorCountLeft C n i : ℝ) + (bipColorCountRight C n i : ℝ)) ≤
        ∑ i ∈ T, ((N : ℝ) / (α - ((r : ℝ) - 1)) +
          ((bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiM : M ≤ max (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ) :=
        (Finset.mem_filter.mp hi).2
      have hmax_le := max_le (hXY i).1 (hXY i).2
      have hmin_le : min (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ) ≤
          ((bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M := by
        rw [le_div_iff₀ hM_pos]
        have hmm := min_mul_max (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ)
        have hmin_nn : 0 ≤ min (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ) :=
          le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        nlinarith
      linarith [min_add_max (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ)]
    have hTc_le : ∑ i ∈ Tᶜ,
        ((bipColorCountLeft C n i : ℝ) + (bipColorCountRight C n i : ℝ)) ≤
        ∑ i ∈ Tᶜ, (M + ((bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiM : max (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ) < M := by
        have hnot : i ∉ T := Finset.mem_compl.mp hi
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact lt_of_not_ge hnot
      have hxM : (bipColorCountLeft C n i : ℝ) ≤ M := (le_max_left _ _).trans hiM.le
      have hyM : (bipColorCountRight C n i : ℝ) ≤ M := (le_max_right _ _).trans hiM.le
      have hquad : 0 ≤ (M - (bipColorCountLeft C n i : ℝ)) *
          (M - (bipColorCountRight C n i : ℝ)) := mul_nonneg (by linarith) (by linarith)
      have hrhs : (M + (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ) / M) * M =
          M ^ 2 + (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ hM_pos.ne']; ring
      exact le_of_mul_le_mul_right (by nlinarith) hM_pos
    have hsum_div : ∑ i : Fin r,
        ((bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M =
        (∑ i : Fin r, (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hcomb : ∑ i : Fin r,
        ((bipColorCountLeft C n i : ℝ) + (bipColorCountRight C n i : ℝ)) ≤
        (T.card : ℝ) * ((N : ℝ) / (α - ((r : ℝ) - 1))) + (Tᶜ.card : ℝ) * M +
        (∑ i : Fin r, (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M := by
      have h1 := add_le_add hT_le hTc_le
      have hrhs : ∑ i ∈ T, ((N : ℝ) / (α - ((r : ℝ) - 1)) +
            ((bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M) +
          ∑ i ∈ Tᶜ, (M + ((bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M) =
          (T.card : ℝ) * ((N : ℝ) / (α - ((r : ℝ) - 1))) + (Tᶜ.card : ℝ) * M +
          (∑ i : Fin r, (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul, ← hsum_div]
        have hcompl := Finset.sum_add_sum_compl T (fun i : Fin r ↦
          ((bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M)
        linarith
      rw [← Finset.sum_add_sum_compl T]
      linarith
    have htail : (∑ i : Fin r,
        (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M ≤
        C_val * σ * (N : ℝ) := by
      calc (∑ i : Fin r,
              (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ)) / M
          ≤ (σ ^ 2 * (N : ℝ) ^ 2) / M := div_le_div_of_nonneg_right hprod hM_pos.le
        _ = C_val * σ * (N : ℝ) := by dsimp [M]; field_simp [hC.ne', hσ_pos'.ne', hN_pos.ne']
    have hterm1 : (T.card : ℝ) * ((N : ℝ) / (α - ((r : ℝ) - 1))) =
        (T.card : ℝ) / (α - ((r : ℝ) - 1)) * (N : ℝ) := by ring
    have hterm2 : (Tᶜ.card : ℝ) * M = ((r - T.card : ℕ) : ℝ) * (σ / C_val) * (N : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin]; dsimp [M]; ring
    linarith

private lemma card_left_le_sum_bipColorCountLeft_add_doubles (hN : r * n + 1 ≤ N) :
    N ≤ (∑ i : Fin r, bipColorCountLeft C n i) +
      ∑ k ∈ Finset.Icc 2 r, bipColorDegCount C n k := by
  let S₁ : Finset (Fin N) := Finset.univ.filter fun x ↦ (bipVertexColors C n (.inl x)).card = 1
  let S₂ : Finset (Fin N) := Finset.univ.filter fun x ↦ 2 ≤ (bipVertexColors C n (.inl x)).card
  have huniv : Finset.univ ⊆ S₁ ∪ S₂ := fun x _ ↦ by
    have hpos := Finset.card_pos.mpr (bipVertexColors_nonempty C n hN (.inl x))
    rw [Finset.mem_union]
    by_cases h1 : (bipVertexColors C n (.inl x)).card = 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hS₁ : S₁.card = ∑ i : Fin r, bipColorCountLeft C n i := card_left_deg_one C n
  have hS₂ : S₂.card ≤ ∑ k ∈ Finset.Icc 2 r, bipColorDegCount C n k := by
    let V : ℕ → Finset (Fin N ⊕ Fin N) :=
      fun k ↦ Finset.univ.filter fun v ↦ (bipVertexColors C n v).card = k
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 2 r)) V := by
      intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro v h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hsub : S₂.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ (Finset.Icc 2 r).biUnion V := by
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_Icc.mpr
        ⟨(Finset.mem_filter.mp hx).2, (Finset.card_le_univ _).trans (by simp)⟩, by simp [V]⟩
    calc S₂.card
        = (S₂.map ⟨Sum.inl, Sum.inl_injective⟩).card := (Finset.card_map _).symm
      _ ≤ ((Finset.Icc 2 r).biUnion V).card := Finset.card_le_card hsub
      _ = ∑ k ∈ Finset.Icc 2 r, (V k).card := Finset.card_biUnion hdisj
      _ = ∑ k ∈ Finset.Icc 2 r, bipColorDegCount C n k :=
          Finset.sum_congr rfl fun k _ ↦ (bipColorDegCount_def C n k).symm
  calc N = (Finset.univ : Finset (Fin N)).card := by simp
    _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card huniv
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ (∑ i : Fin r, bipColorCountLeft C n i) +
        ∑ k ∈ Finset.Icc 2 r, bipColorDegCount C n k := by omega

private lemma card_right_le_sum_bipColorCountRight_add_doubles (hN : r * n + 1 ≤ N) :
    N ≤ (∑ i : Fin r, bipColorCountRight C n i) +
      ∑ k ∈ Finset.Icc 2 r, bipColorDegCount C n k := by
  simpa [swapColoring_bipColorCountLeft, swapColoring_bipColorDegCount] using
    card_left_le_sum_bipColorCountLeft_add_doubles (swapColoring C) n hN

end Claims

/-! ### 3. Main Bipartite Ramsey Upper Bounds -/

section MainTheorem

/-- Leading coefficient `(3r - 5 + √(r^2 - 2r + 9)) / 2` in the general bipartite upper bound. -/
noncomputable def thm_bipmain_i_bound (r : ℕ) : ℝ :=
  (3 * (r : ℝ) - 5 + Real.sqrt ((r : ℝ) ^ 2 - 2 * (r : ℝ) + 9)) / 2

lemma thm_bipmain_i_bound_def (r : ℕ) :
    thm_bipmain_i_bound r =
      (3 * (r : ℝ) - 5 + Real.sqrt ((r : ℝ) ^ 2 - 2 * (r : ℝ) + 9)) / 2 := by rfl

private lemma thm_bipmain_i_bound_ge (r : ℕ) (hr : 2 ≤ r) : (r : ℝ) ≤ thm_bipmain_i_bound r := by
  rw [thm_bipmain_i_bound_def]
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsqrt : 5 - (r : ℝ) ≤ Real.sqrt ((r : ℝ) ^ 2 - 2 * (r : ℝ) + 9) := by
    by_cases h5 : 5 - (r : ℝ) ≤ 0
    · exact h5.trans (Real.sqrt_nonneg _)
    · push Not at h5
      calc 5 - (r : ℝ) = Real.sqrt ((5 - (r : ℝ)) ^ 2) := (Real.sqrt_sq h5.le).symm
        _ ≤ Real.sqrt ((r : ℝ) ^ 2 - 2 * (r : ℝ) + 9) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

private lemma thm_bipmain_i_key_ineq {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hα : thm_bipmain_i_bound r < α) :
    (r : ℝ) / (α - ((r : ℝ) - 1)) + (2 * (r : ℝ) - 2 - α) < 2 := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hαr : (r : ℝ) < α := (thm_bipmain_i_bound_ge r hr).trans_lt hα
  have hden : 0 < α - ((r : ℝ) - 1) := by linarith
  have hlt_sqrt : Real.sqrt ((r : ℝ) ^ 2 - 2 * (r : ℝ) + 9) < 2 * α - (3 * (r : ℝ) - 5) := by
    rw [thm_bipmain_i_bound_def] at hα; linarith
  have hsq_lt : (r : ℝ) ^ 2 - 2 * (r : ℝ) + 9 < (2 * α - (3 * (r : ℝ) - 5)) ^ 2 := by
    have hnn := Real.sqrt_nonneg ((r : ℝ) ^ 2 - 2 * (r : ℝ) + 9)
    have hsq := Real.sq_sqrt (by nlinarith : 0 ≤ (r : ℝ) ^ 2 - 2 * (r : ℝ) + 9)
    nlinarith
  have hdiv : (r : ℝ) / (α - ((r : ℝ) - 1)) < α - (2 * (r : ℝ) - 4) :=
    (div_lt_iff₀ hden).mpr (by linarith)
  linarith

/-- General bipartite multicolor upper bound for balanced double stars:
`R^{\mathrm{bip}}_r(S_{n, n}) ≤ ⌊((3r - 5 + √(r^2 - 2r + 9)) / 2) n⌋ + 1` for all `r ≥ 2`. -/
theorem thm_bipmain_i (r n : ℕ) (hr : 2 ≤ r) :
    bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n n) ≤
      ((Nat.floor (thm_bipmain_i_bound r * (n : ℝ)) + 1 : ℕ) : ℕ∞) := by
  classical
  set N : ℕ := Nat.floor (thm_bipmain_i_bound r * (n : ℝ)) + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  rw [bipartiteRamseyNumber_le_coe_iff hN1, isEdgeRamsey_iff]
  intro C
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let x₀ : Fin N := ⟨0, by omega⟩
    let c : Fin r := C.get (.inl x₀) (.inr x₀) (by simp)
    refine ⟨c, doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
      ⟨.inl x₀, .inr x₀, (labelGraph_adj_inl_inr C c x₀ x₀).mpr rfl, ?_, ?_, ?_⟩⟩
    · rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨.inr x₀, (mem_neighborFinset _ _ _).mpr
        ((labelGraph_adj_inl_inr C c x₀ x₀).mpr rfl)⟩
    · rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨.inl x₀, (mem_neighborFinset _ _ _).mpr
        ((labelGraph_adj_inr_inl C c x₀ x₀).mpr rfl)⟩
    · have hsub : ({Sum.inl x₀, Sum.inr x₀} : Finset (Fin N ⊕ Fin N)) ⊆
          (C.labelGraph c).neighborFinset (.inl x₀) ∪
            (C.labelGraph c).neighborFinset (.inr x₀) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
        rcases hv with rfl | rfl
        · exact Or.inr ((labelGraph_adj_inr_inl C c x₀ x₀).mpr rfl)
        · exact Or.inl ((labelGraph_adj_inl_inr C c x₀ x₀).mpr rfl)
      exact (by simp : ({Sum.inl x₀, Sum.inr x₀} : Finset (Fin N ⊕ Fin N)).card = 2) ▸
        Finset.card_le_card hsub
  · by_contra hno
    have hfree : ∀ c : Fin r, ¬ (doubleStar n n ⊑ C.labelGraph c) := fun c hc ↦ hno ⟨c, hc⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hN_gt : thm_bipmain_i_bound r * (n : ℝ) < (N : ℝ) := by
      dsimp [N]; exact_mod_cast Nat.lt_floor_add_one (thm_bipmain_i_bound r * (n : ℝ))
    set α : ℝ := (N : ℝ) / (n : ℝ)
    have hα : thm_bipmain_i_bound r < α := (lt_div_iff₀ hn_pos).mpr hN_gt
    have hαr : (r : ℝ) < α := (thm_bipmain_i_bound_ge r hr).trans_lt hα
    have hN_ge : r * n + 1 ≤ N := by
      have hlt : r * n < N := by exact_mod_cast (lt_div_iff₀ hn_pos).mp hαr
      omega
    have hkey := thm_bipmain_i_key_ineq hr hα
    set σ : ℝ := bipSigma C n
    have hdoub := claim_doubles C n hn hN_ge hfree
    have hsum_z : (bipColorDegCount C n 1 : ℝ) +
        ∑ k ∈ Finset.Icc 2 r, (bipColorDegCount C n k : ℝ) = 2 * (N : ℝ) := by
      have hsplit : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnat := bipColorDegCount_sum C n hN_ge
      rw [hsplit, Finset.sum_insert (by simp)] at hnat
      exact_mod_cast hnat
    rcases eq_or_lt_of_le (bipSigma_nonneg C n) with hσ0 | hσ_pos
    · have hσ_eq : σ = 0 := hσ0.symm
      have hbig := claim_bigC C n hn hN_ge hfree (C_val := 1) zero_lt_one
      dsimp only at hbig hdoub
      have hT_card : (Finset.univ.filter fun i : Fin r ↦
          bipSigma C n * (N : ℝ) / 1 ≤
            max (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ)).card = r := by
        have hTu : (Finset.univ.filter fun i : Fin r ↦
            bipSigma C n * (N : ℝ) / 1 ≤
              max (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ)) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, ← hσ0,
            zero_mul, zero_div]
          exact le_max_of_le_left (Nat.cast_nonneg _)
        rw [hTu, Finset.card_univ, Fintype.card_fin]
      rw [hT_card, Nat.sub_self, Nat.cast_zero] at hbig
      change (bipColorDegCount C n 1 : ℝ) ≤
        (r : ℝ) / (α - ((r : ℝ) - 1)) * (N : ℝ) + 0 * (σ / 1) * (N : ℝ) + 1 * σ * (N : ℝ) at hbig
      change ∑ k ∈ Finset.Icc 2 r, (bipColorDegCount C n k : ℝ) ≤
        (2 * (r : ℝ) - 2 - α * (1 + σ ^ 2)) * (N : ℝ) at hdoub
      rw [hσ_eq] at hbig hdoub; nlinarith
    · have hden : 0 < α - ((r : ℝ) - 1) := by linarith
      have hσ_ne : σ ≠ 0 := hσ_pos.ne'
      have hC_pos : 0 < (α - ((r : ℝ) - 1)) * σ := mul_pos hden hσ_pos
      have hbig := claim_bigC C n hn hN_ge hfree (C_val := (α - ((r : ℝ) - 1)) * σ) hC_pos
      dsimp only at hbig hdoub
      set T := Finset.univ.filter fun i : Fin r ↦
        bipSigma C n * (N : ℝ) / ((α - ((r : ℝ) - 1)) * σ) ≤
          max (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ)
      have hT_le : T.card ≤ r := (Finset.card_le_univ _).trans (by simp)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hcomb : (T.card : ℝ) / (α - ((r : ℝ) - 1)) * (N : ℝ) +
          ((r - T.card : ℕ) : ℝ) * (σ / ((α - ((r : ℝ) - 1)) * σ)) * (N : ℝ) +
          ((α - ((r : ℝ) - 1)) * σ) * σ * (N : ℝ) +
          (2 * (r : ℝ) - 2 - α * (1 + σ ^ 2)) * (N : ℝ) =
          ((r : ℝ) / (α - ((r : ℝ) - 1)) + (2 * (r : ℝ) - 2 - α) -
            ((r : ℝ) - 1) * σ ^ 2) * (N : ℝ) := by
        rw [Nat.cast_sub hT_le]; field_simp [hσ_ne, hden.ne']; ring
      have hσsq : 0 ≤ ((r : ℝ) - 1) * σ ^ 2 := by positivity
      change (bipColorDegCount C n 1 : ℝ) ≤
        (T.card : ℝ) / (α - ((r : ℝ) - 1)) * (N : ℝ) +
        ((r - T.card : ℕ) : ℝ) * (σ / ((α - ((r : ℝ) - 1)) * σ)) * (N : ℝ) +
        ((α - ((r : ℝ) - 1)) * σ) * σ * (N : ℝ) at hbig
      change ∑ k ∈ Finset.Icc 2 r, (bipColorDegCount C n k : ℝ) ≤
        (2 * (r : ℝ) - 2 - α * (1 + σ ^ 2)) * (N : ℝ) at hdoub
      nlinarith

/-- Real-valued form and finiteness corollary of the general bipartite upper bound. -/
theorem thm_bipmain_i_real (r n : ℕ) (hr : 2 ≤ r) :
    bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n n) ≠ ⊤ ∧
      ((bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n n)).toNat : ℝ) ≤
        thm_bipmain_i_bound r * (n : ℝ) + 1 := by
  have hle := thm_bipmain_i r n hr
  have hne : bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n n) ≠ ⊤ :=
    (lt_of_le_of_lt hle (WithTop.coe_lt_top _)).ne_top
  refine ⟨hne, ?_⟩
  have hnat : (bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n n)).toNat ≤
      Nat.floor (thm_bipmain_i_bound r * (n : ℝ)) + 1 := by
    have hcoe : ((bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n n)).toNat : ℕ∞) ≤
        ((Nat.floor (thm_bipmain_i_bound r * (n : ℝ)) + 1 : ℕ) : ℕ∞) := by
      rw [ENat.natCast_toNat hne]; exact hle
    exact_mod_cast hcoe
  have hnn : 0 ≤ thm_bipmain_i_bound r * (n : ℝ) :=
    mul_nonneg ((Nat.cast_nonneg r).trans (thm_bipmain_i_bound_ge r hr)) (Nat.cast_nonneg n)
  have hreal : ((bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n n)).toNat : ℝ) ≤
      (Nat.floor (thm_bipmain_i_bound r * (n : ℝ)) : ℝ) + 1 := by exact_mod_cast hnat
  linarith [Nat.floor_le hnn]

/-- Two-color specialization `R^{\mathrm{bip}}_2(S_{n, n}) ≤ 2n + 1`. -/
theorem thm_bipmain_i_two (n : ℕ) :
    bipartiteRamseyNumber (fun _ : Fin 2 ↦ doubleStar n n) ≤ ((2 * n + 1 : ℕ) : ℕ∞) := by
  have h := thm_bipmain_i 2 n (by decide)
  have hb2 : thm_bipmain_i_bound 2 = 2 := by
    rw [thm_bipmain_i_bound_def,
      show ((2 : ℕ) : ℝ) ^ 2 - 2 * ((2 : ℕ) : ℝ) + 9 = (3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hb2, show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
    Nat.floor_natCast] at h
  exact h

/-- Asymptotic expansion `thm_bipmain_i_bound r = 2r - 3 + 2 / r + O(1 / r^2)` as `r → ∞`. -/
theorem thm_bipmain_i_asymptotic :
    (fun r : ℕ ↦ thm_bipmain_i_bound r - (2 * (r : ℝ) - 3 + 2 / (r : ℝ))) =O[Filter.atTop]
      (fun r : ℕ ↦ 1 / ((r : ℝ) ^ 2)) := by
  refine Asymptotics.IsBigO.of_bound 4 (Filter.eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  set s : ℝ := Real.sqrt ((r : ℝ) ^ 2 - 2 * (r : ℝ) + 9)
  have hs_sq : s ^ 2 = (r : ℝ) ^ 2 - 2 * (r : ℝ) + 9 := Real.sq_sqrt (by nlinarith)
  have hs_ge : (r : ℝ) - 1 ≤ s :=
    (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hs_le : s ≤ (r : ℝ) + 1 :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  have hden1 : (r : ℝ) ≤ s + ((r : ℝ) - 1) := by linarith
  have hden1_pos : 0 < s + ((r : ℝ) - 1) := by linarith
  have hrat : s - ((r : ℝ) - 1) = 8 / (s + ((r : ℝ) - 1)) := by
    rw [eq_div_iff hden1_pos.ne']; nlinarith [hs_sq]
  have hdiff : thm_bipmain_i_bound r - (2 * (r : ℝ) - 3 + 2 / (r : ℝ)) =
      2 * ((r : ℝ) + 1 - s) / ((r : ℝ) * (s + ((r : ℝ) - 1))) := by
    rw [thm_bipmain_i_bound_def]
    change (3 * (r : ℝ) - 5 + s) / 2 - (2 * (r : ℝ) - 3 + 2 / (r : ℝ)) = _
    rw [show (3 * (r : ℝ) - 5 + s) / 2 - (2 * (r : ℝ) - 3 + 2 / (r : ℝ)) =
        (s - ((r : ℝ) - 1)) / 2 - 2 / (r : ℝ) by ring, hrat]
    field_simp [hden1_pos.ne', hr_pos.ne']; ring
  have hnum_nn : 0 ≤ (r : ℝ) + 1 - s := by linarith
  have hnum_le : (r : ℝ) + 1 - s ≤ 2 := by
    have hprod : ((r : ℝ) + 1 - s) * ((r : ℝ) + 1 + s) = 4 * (r : ℝ) - 8 := by nlinarith [hs_sq]
    nlinarith
  have hf_nn : 0 ≤ thm_bipmain_i_bound r - (2 * (r : ℝ) - 3 + 2 / (r : ℝ)) := by
    rw [hdiff]; positivity
  have hf_le : thm_bipmain_i_bound r - (2 * (r : ℝ) - 3 + 2 / (r : ℝ)) ≤ 4 * (1 / (r : ℝ) ^ 2) := by
    rw [hdiff, div_le_iff₀ (mul_pos hr_pos hden1_pos)]
    have hden_ge : (r : ℝ) ^ 2 ≤ (r : ℝ) * (s + ((r : ℝ) - 1)) := by nlinarith
    have hmul : 4 * (1 / (r : ℝ) ^ 2) * ((r : ℝ) ^ 2) = 4 := by field_simp [hr_pos.ne']
    have hstep := mul_le_mul_of_nonneg_left hden_ge
      (by positivity : (0 : ℝ) ≤ 4 * (1 / (r : ℝ) ^ 2))
    linarith
  rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg (by positivity)]
  exact hf_le

/-- Direct lower bound `R^{\mathrm{bip}}_3(S_{1, 1}) > 3` via a proper 3-edge-coloring of
`K_{3, 3}`. -/
theorem not_bipartiteRamseyNumber_fin_three_doubleStar_one_le_three :
    ¬ (bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar 1 1) ≤ (3 : ℕ∞)) := by
  classical
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, bipartiteRamseyNumber_le_coe_iff (by decide),
    isEdgeRamsey_iff]
  intro hR
  let f : ∀ u v : Fin 3 ⊕ Fin 3,
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v → Fin 3 :=
    fun u v _ ↦ match u, v with
      | .inl i, .inr j => i + j
      | .inr j, .inl i => i + j
      | _, _ => 0
  have hf_symm : ∀ (u v : Fin 3 ⊕ Fin 3) (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v),
      f v u h.symm = f u v h := by
    intro u v h; rcases u with i | j <;> rcases v with i' | j' <;> simp [f] at h ⊢
  let C : (completeBipartiteGraph (Fin 3) (Fin 3)).EdgeLabeling (Fin 3) :=
    EdgeLabeling.mk f hf_symm
  obtain ⟨c, hsub⟩ := hR C
  obtain ⟨u, _, _, hdu, _, _⟩ :=
    doubleStar_isContained_iff_exists_adj_degree_card_union.mp hsub
  have hdeg_le : (C.labelGraph c).degree u ≤ 1 := by
    rcases u with i | j
    · rw [degree_labelGraph_inl]
      have hsub_s : (Finset.univ.filter fun y : Fin 3 ↦
          C.get (.inl i) (.inr y) (by simp) = c) ⊆ {c - i} := fun y hy ↦ by
        have hy' := (Finset.mem_filter.mp hy).2
        simp only [C, EdgeLabeling.get_mk, f] at hy'
        exact Finset.mem_singleton.mpr (eq_sub_of_add_eq' hy')
      exact (Finset.card_le_card hsub_s).trans (by simp)
    · rw [degree_labelGraph_inr]
      have hsub_s : (Finset.univ.filter fun x : Fin 3 ↦
          C.get (.inl x) (.inr j) (by simp) = c) ⊆ {c - j} := fun x hx ↦ by
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [C, EdgeLabeling.get_mk, f] at hx'
        exact Finset.mem_singleton.mpr (eq_sub_of_add_eq hx')
      exact (Finset.card_le_card hsub_s).trans (by simp)
  omega

/-- Refutation of the literal statement `R^{\mathrm{bip}}_3(S_{n, n}) < 3.6678 n` at `n = 1`. -/
theorem thm_bipmain_ii_refuted :
    ∃ n : ℕ, 1 ≤ n ∧
      ¬ (((bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar n n)).toNat : ℝ) <
        3.6678 * (n : ℝ)) := by
  refine ⟨1, le_rfl, ?_⟩
  have hne : bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar 1 1) ≠ ⊤ :=
    (thm_bipmain_i_real 3 1 (by decide)).1
  have hge4 : 4 ≤ (bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar 1 1)).toNat := by
    by_contra hlt
    have hcoe : bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar 1 1) ≤ (3 : ℕ∞) := by
      rw [← ENat.natCast_toNat hne]; exact_mod_cast (by omega : _ ≤ 3)
    exact not_bipartiteRamseyNumber_fin_three_doubleStar_one_le_three hcoe
  have hge4_real : (4 : ℝ) ≤
      ((bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar 1 1)).toNat : ℝ) := by exact_mod_cast hge4
  push Not; norm_num; linarith

private lemma quad_maxsig {k α σ : ℝ} (hα : 0 < α) : σ * (k - α * σ) ≤ k ^ 2 / (4 * α) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (2 * α * σ - k)]

private lemma alpha_ineq_sigma0 {α : ℝ} (hα : (3.6678 : ℝ) ≤ α) : 1 / (α - 2) + (4 - α) < 1 := by
  have hα2 : 0 < α - 2 := by linarith
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hα2]; nlinarith

private lemma alpha_ineq_t0 {α : ℝ} (hα : (3.6678 : ℝ) ≤ α) : 4 - α + 4 / α < 2 := by
  linarith [(div_lt_iff₀ (by linarith : 0 < α)).mpr (by nlinarith : 4 < (α - 2) * α)]

private lemma alpha_ineq_t12 {α : ℝ} (hα : (3.6678 : ℝ) ≤ α) :
    2 / (α - 2) + 4 - α + 1 / α < 2 := by
  have hαp : 0 < α := by linarith
  have hα2 : 0 < α - 2 := by linarith
  set δ : ℝ := α - 3.6678
  have hδ : 0 ≤ δ := sub_nonneg.mpr hα
  have hpoly : 0 < α * (α - 2) ^ 2 - (2 * α + (α - 2)) := by
    rw [show α * (α - 2) ^ 2 - (2 * α + (α - 2)) =
        δ ^ 3 + 7.0034 * δ ^ 2 + 12.01587052 * δ + 1.198794177752 by dsimp [δ]; ring]
    positivity
  have hdiv : 2 / (α - 2) + 1 / α < α - 2 := by
    rw [div_add_div _ _ hα2.ne' hαp.ne', div_lt_iff₀ (mul_pos hα2 hαp)]; nlinarith
  linarith

private lemma alpha_ineq_t3 {α : ℝ} (hα : (3.6678 : ℝ) ≤ α) :
    1 / (α - 2) + 4 - α + 1 / (4 * α) < 1 := by
  have hαp : 0 < α := by linarith
  have hα2 : 0 < α - 2 := by linarith
  have h4α : 0 < 4 * α := by positivity
  set δ : ℝ := α - 3.6678
  have hδ : 0 ≤ δ := sub_nonneg.mpr hα
  have hpoly : 0 < 4 * α ^ 3 - 20 * α ^ 2 + 19 * α + 2 := by
    rw [show 4 * α ^ 3 - 20 * α ^ 2 + 19 * α + 2 =
        4 * δ ^ 3 + 24.0136 * δ ^ 2 + 33.72108208 * δ + 0.001149351008 by dsimp [δ]; ring]
    positivity
  have hdiv : 1 / (α - 2) + 1 / (4 * α) < α - 3 := by
    rw [div_add_div _ _ hα2.ne' h4α.ne', div_lt_iff₀ (mul_pos hα2 h4α)]; nlinarith
  linarith

private lemma three_color_t3_side_contr {α σ N D : ℝ} (hα : (3.6678 : ℝ) ≤ α)
    (hσ : 0 < σ) (hN : 0 < N) {x y : Fin 3 → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hy_nn : ∀ i, 0 ≤ y i)
    (hx_le : ∀ i, x i ≤ N / (α - 2))
    (hprod : ∑ i : Fin 3, x i * y i ≤ σ ^ 2 * N ^ 2)
    (hdecomp : N ≤ (∑ i : Fin 3, x i) + D)
    (hdoub : D ≤ (4 - α * (1 + σ ^ 2)) * N)
    (hJ2 : 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ σ * N ≤ y i).card) : False := by
  have hαp : 0 < α := by linarith
  have hα2 : 0 < α - 2 := by linarith
  set J : Finset (Fin 3) := Finset.univ.filter fun i ↦ σ * N ≤ y i
  have hJc1 : Jᶜ.card ≤ 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have hpart1 : ∑ i ∈ Jᶜ, x i ≤ N / (α - 2) := by
    calc ∑ i ∈ Jᶜ, x i
        ≤ ∑ _i ∈ Jᶜ, N / (α - 2) := Finset.sum_le_sum fun i _ ↦ hx_le i
      _ = (Jᶜ.card : ℝ) * (N / (α - 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (N / (α - 2)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hJc1) (by positivity)
      _ = N / (α - 2) := one_mul _
  have hpart2 : ∑ j ∈ J, x j ≤ σ * N := by
    have hmul : (σ * N) * ∑ j ∈ J, x j ≤ (σ * N) * (σ * N) := by
      calc (σ * N) * ∑ j ∈ J, x j
          = ∑ j ∈ J, x j * (σ * N) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ j ∈ J, x j * y j := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hj).2 (hx_nn j)
        _ ≤ ∑ i : Fin 3, x i * y i :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hx_nn i) (hy_nn i)
        _ ≤ σ ^ 2 * N ^ 2 := hprod
        _ = (σ * N) * (σ * N) := by ring
    exact le_of_mul_le_mul_left hmul (mul_pos hσ hN)
  have hsumX : ∑ i : Fin 3, x i ≤ N / (α - 2) + σ * N := by
    rw [← Finset.sum_add_sum_compl J x]; linarith
  have hq := quad_maxsig (k := 1) (α := α) (σ := σ) hαp
  have hlt := alpha_ineq_t3 hα
  rw [show (1 : ℝ) ^ 2 / (4 * α) = 1 / (4 * α) by ring] at hq
  have h2 : N / (α - 2) = 1 / (α - 2) * N := by ring
  nlinarith

/-- Sharp ceiling repair of the three-color bipartite upper bound:
`R^{\mathrm{bip}}_3(S_{n, n}) ≤ ⌈3.6678 n⌉` for all `n ≥ 1`. -/
theorem thm_bipmain_ii_repaired (n : ℕ) (hn : 1 ≤ n) :
    bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar n n) ≤
      ((Nat.ceil ((3.6678 : ℝ) * (n : ℝ)) : ℕ) : ℕ∞) := by
  set N : ℕ := Nat.ceil ((3.6678 : ℝ) * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN_ge_real : (3.6678 : ℝ) * (n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_ge : 3 * n + 1 ≤ N := by
    have hlt_nat : 3 * n < N := by exact_mod_cast (by linarith : (3 : ℝ) * (n : ℝ) < (N : ℝ))
    omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  rw [bipartiteRamseyNumber_le_coe_iff hN1, isEdgeRamsey_iff]
  intro C
  by_contra hno
  have hfree : ∀ c : Fin 3, ¬ (doubleStar n n ⊑ C.labelGraph c) := fun c hc ↦ hno ⟨c, hc⟩
  set α : ℝ := (N : ℝ) / (n : ℝ)
  have hα : (3.6678 : ℝ) ≤ α := (le_div_iff₀ hn_pos).mpr hN_ge_real
  have hα_pos : 0 < α := by linarith
  have hα2_pos : 0 < α - 2 := by linarith
  set σ : ℝ := bipSigma C n
  have hXY := claim_XC_YC C n hn hN_ge hfree
  have hdoub := claim_doubles C n hn hN_ge hfree
  have hprod := bipImportant_nonImportant_eq C n hN1 hfree
  have hdoub' : ∑ k ∈ Finset.Icc 2 3, (bipColorDegCount C n k : ℝ) ≤
      (4 - α * (1 + σ ^ 2)) * (N : ℝ) := by
    change ∑ k ∈ Finset.Icc 2 3, (bipColorDegCount C n k : ℝ) ≤
      (2 * (3 : ℝ) - 2 - α * (1 + σ ^ 2)) * (N : ℝ) at hdoub
    linarith
  have hXY' : ∀ i : Fin 3,
      (bipColorCountLeft C n i : ℝ) ≤ (N : ℝ) / (α - 2) ∧
        (bipColorCountRight C n i : ℝ) ≤ (N : ℝ) / (α - 2) := fun i ↦ by
    have hi := hXY i
    change (bipColorCountLeft C n i : ℝ) ≤ (N : ℝ) / (α - ((3 : ℝ) - 1)) ∧
      (bipColorCountRight C n i : ℝ) ≤ (N : ℝ) / (α - ((3 : ℝ) - 1)) at hi
    simpa [show (3 : ℝ) - 1 = 2 by norm_num] using hi
  have hleft_decomp : (N : ℝ) ≤ (∑ i : Fin 3, (bipColorCountLeft C n i : ℝ)) +
      ∑ k ∈ Finset.Icc 2 3, (bipColorDegCount C n k : ℝ) := by
    exact_mod_cast card_left_le_sum_bipColorCountLeft_add_doubles C n hN_ge
  have hright_decomp : (N : ℝ) ≤ (∑ i : Fin 3, (bipColorCountRight C n i : ℝ)) +
      ∑ k ∈ Finset.Icc 2 3, (bipColorDegCount C n k : ℝ) := by
    exact_mod_cast card_right_le_sum_bipColorCountRight_add_doubles C n hN_ge
  have hsum_z : (bipColorDegCount C n 1 : ℝ) +
      ∑ k ∈ Finset.Icc 2 3, (bipColorDegCount C n k : ℝ) = 2 * (N : ℝ) := by
    have hnat := bipColorDegCount_sum C n hN_ge
    rw [show Finset.Icc 1 3 = insert 1 (Finset.Icc 2 3) by decide,
      Finset.sum_insert (by simp)] at hnat
    exact_mod_cast hnat
  rcases eq_or_lt_of_le (bipSigma_nonneg C n) with hσ0 | hσ_pos
  · have hσ_eq : σ = 0 := hσ0.symm
    have hzero : ∀ i : Fin 3,
        (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ) = 0 := by
      have hsum0 : ∑ i : Fin 3,
          (bipColorCountLeft C n i : ℝ) * (bipColorCountRight C n i : ℝ) = 0 :=
        le_antisymm (by simpa [← hσ0] using hprod) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hsum0 i
        (Finset.mem_univ i)
    let A : Finset (Fin 3) := Finset.univ.filter fun i ↦ bipColorCountLeft C n i ≠ 0
    let B : Finset (Fin 3) := Finset.univ.filter fun i ↦ bipColorCountRight C n i ≠ 0
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hiA).2)
        (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hiB).2) (hzero i)
    have hAB_card : A.card + B.card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hAB_disj]
      exact (Finset.card_le_univ _).trans (by simp)
    have hineq0 := alpha_ineq_sigma0 hα
    have hdoub0 : ∑ k ∈ Finset.Icc 2 3, (bipColorDegCount C n k : ℝ) ≤ (4 - α) * (N : ℝ) := by
      simpa [hσ_eq] using hdoub'
    have hside : ∀ (f : Fin 3 → ℕ), (∀ i, (f i : ℝ) ≤ (N : ℝ) / (α - 2)) →
        (Finset.univ.filter fun i ↦ f i ≠ 0).card ≤ 1 →
        (N : ℝ) ≤ (∑ i : Fin 3, (f i : ℝ)) + ∑ k ∈ Finset.Icc 2 3, (bipColorDegCount C n k : ℝ) →
        False := fun f hf hcard hdec ↦ by
      have hsum : ∑ i : Fin 3, (f i : ℝ) ≤ (N : ℝ) / (α - 2) := by
        calc ∑ i : Fin 3, (f i : ℝ)
            = ∑ i ∈ Finset.univ.filter (fun i ↦ f i ≠ 0), (f i : ℝ) :=
              (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
                simp [hi]).symm
          _ ≤ ∑ _i ∈ Finset.univ.filter (fun i ↦ f i ≠ 0), (N : ℝ) / (α - 2) :=
              Finset.sum_le_sum fun i _ ↦ hf i
          _ = ((Finset.univ.filter fun i ↦ f i ≠ 0).card : ℝ) * ((N : ℝ) / (α - 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * ((N : ℝ) / (α - 2)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = (N : ℝ) / (α - 2) := one_mul _
      have hdiv : (N : ℝ) / (α - 2) = 1 / (α - 2) * (N : ℝ) := by ring
      nlinarith
    rcases (by omega : A.card ≤ 1 ∨ B.card ≤ 1) with hA1 | hB1
    · exact hside _ (fun i ↦ (hXY' i).1) hA1 hleft_decomp
    · exact hside _ (fun i ↦ (hXY' i).2) hB1 hright_decomp
  · have hσ_pos' : 0 < σ := hσ_pos
    have hbig := claim_bigC C n hn hN_ge hfree (C_val := 1) zero_lt_one
    dsimp only at hbig
    set T : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦
      σ * (N : ℝ) ≤ max (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ)
    have hbig' : (bipColorDegCount C n 1 : ℝ) ≤
        ((T.card : ℝ) / (α - 2) + ((3 - T.card : ℕ) : ℝ) * σ + σ) * (N : ℝ) := by
      have hTeq : (Finset.univ.filter fun i : Fin 3 ↦
          bipSigma C n * (N : ℝ) / 1 ≤
            max (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ)) = T := by
        ext i; simp [T, σ]
      rw [hTeq] at hbig
      change (bipColorDegCount C n 1 : ℝ) ≤
        (T.card : ℝ) / (α - ((3 : ℝ) - 1)) * (N : ℝ) +
        ((3 - T.card : ℕ) : ℝ) * (σ / 1) * (N : ℝ) + 1 * σ * (N : ℝ) at hbig
      rw [show (3 : ℝ) - 1 = 2 by norm_num, div_one, one_mul] at hbig
      linarith
    have hT_le3 : T.card ≤ 3 := (Finset.card_le_univ _).trans (by simp)
    rcases Nat.eq_zero_or_pos T.card with ht0 | ht_pos
    · have hq := quad_maxsig (k := 4) (α := α) (σ := σ) hα_pos
      rw [show (4 : ℝ) ^ 2 / (4 * α) = 4 / α by ring] at hq
      rw [ht0] at hbig'; norm_num at hbig'
      have hlt := alpha_ineq_t0 hα
      nlinarith
    · have hσ_le : σ ≤ 1 / (α - 2) := by
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp ht_pos
        have hhi := (Finset.mem_filter.mp hi₀).2
        have hmax := max_le (hXY' i₀).1 (hXY' i₀).2
        have hrew : (N : ℝ) / (α - 2) = 1 / (α - 2) * (N : ℝ) := by ring
        exact le_of_mul_le_mul_right (by linarith) hN_pos
      by_cases ht2 : T.card ≤ 2
      · have hq := quad_maxsig (k := 2) (α := α) (σ := σ) hα_pos
        rw [show (2 : ℝ) ^ 2 / (4 * α) = 1 / α by ring] at hq
        have ht2_real : (T.card : ℝ) ≤ 2 := by exact_mod_cast ht2
        have hstep1 : (T.card : ℝ) / (α - 2) + ((3 - T.card : ℕ) : ℝ) * σ + σ ≤
            2 / (α - 2) + 2 * σ := by
          rw [Nat.cast_sub hT_le3]
          have h2t := mul_le_mul_of_nonneg_left hσ_le (by linarith : 0 ≤ 2 - (T.card : ℝ))
          have hrew : (T.card : ℝ) / (α - 2) + (2 - (T.card : ℝ)) * (1 / (α - 2)) =
              2 / (α - 2) := by ring
          linarith
        have hlt := alpha_ineq_t12 hα
        nlinarith
      · have hT_univ : T = Finset.univ :=
          Finset.eq_univ_of_card T (by rw [Fintype.card_fin]; omega)
        have hall : ∀ i : Fin 3,
            σ * (N : ℝ) ≤ max (bipColorCountLeft C n i : ℝ) (bipColorCountRight C n i : ℝ) := by
          intro i
          have hi : i ∈ T := by rw [hT_univ]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp hi).2
        let J : Finset (Fin 3) :=
          Finset.univ.filter fun i ↦ σ * (N : ℝ) ≤ (bipColorCountRight C n i : ℝ)
        by_cases hJ2 : 2 ≤ J.card
        · exact three_color_t3_side_contr hα hσ_pos' hN_pos
            (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
            (fun i ↦ (hXY' i).1) hprod hleft_decomp hdoub' hJ2
        · have hI2 : 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦
              σ * (N : ℝ) ≤ (bipColorCountLeft C n i : ℝ)).card := by
            have hsubI : Jᶜ ⊆ Finset.univ.filter fun i : Fin 3 ↦
                σ * (N : ℝ) ≤ (bipColorCountLeft C n i : ℝ) := by
              intro i hi
              have hnotJ : i ∉ J := Finset.mem_compl.mp hi
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hnotJ
              have hy_lt : (bipColorCountRight C n i : ℝ) < σ * (N : ℝ) := lt_of_not_ge hnotJ
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases le_max_iff.mp (hall i) with hx | hy
              · exact hx
              · linarith
            have hJc : 2 ≤ Jᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
            exact hJc.trans (Finset.card_le_card hsubI)
          exact three_color_t3_side_contr hα hσ_pos' hN_pos
            (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
            (fun i ↦ (hXY' i).2) (by simpa [mul_comm] using hprod) hright_decomp hdoub' hI2

/-- Real-valued strict upper bound corollary of the repaired three-color bipartite bound. -/
theorem thm_bipmain_ii_repaired_real (n : ℕ) (hn : 1 ≤ n) :
    bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar n n) ≠ ⊤ ∧
      ((bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar n n)).toNat : ℝ) <
        (3.6678 : ℝ) * (n : ℝ) + 1 := by
  have hle := thm_bipmain_ii_repaired n hn
  have hne : bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar n n) ≠ ⊤ :=
    (lt_of_le_of_lt hle (WithTop.coe_lt_top _)).ne_top
  refine ⟨hne, ?_⟩
  have hnat : (bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar n n)).toNat ≤
      Nat.ceil ((3.6678 : ℝ) * (n : ℝ)) := by
    have hcoe : ((bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar n n)).toNat : ℕ∞) ≤
        ((Nat.ceil ((3.6678 : ℝ) * (n : ℝ)) : ℕ) : ℕ∞) := by
      rw [ENat.natCast_toNat hne]; exact hle
    exact_mod_cast hcoe
  have hreal : ((bipartiteRamseyNumber (fun _ : Fin 3 ↦ doubleStar n n)).toNat : ℝ) ≤
      (Nat.ceil ((3.6678 : ℝ) * (n : ℝ)) : ℝ) := by exact_mod_cast hnat
  exact hreal.trans_lt (Nat.ceil_lt_add_one (by positivity))

end MainTheorem

end Papers.arxiv_2403_05677
