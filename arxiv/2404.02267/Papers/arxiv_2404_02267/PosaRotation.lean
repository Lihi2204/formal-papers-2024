module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Dirac-type Theorems for
Inhomogenous Random Graphs", arXiv:2404.02267, https://arxiv.org/abs/2404.02267. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02267.Concentration

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pósa Rotations and Iterative Pivot-Generation Bounds (Step 2 of Theorem 1)

This module formalizes Step 2 of the proof of Theorem 1 in Ghurumuruhan Ganesan, *Dirac-type
Theorems for Inhomogenous Random Graphs* (`arXiv:2404.02267`, Section 2, lines 513–574):

1. **Longest paths and Pósa rotations (`IsPathVec`, `IsMaxPathVec`, `posaRotate`)**:
   representation of simple paths as injective vertex sequences bridged to `SimpleGraph.Walk`,
   deterministic selection of maximum-length paths (`maxPathCard`, `chooseMaxPathVec`), endpoint
   neighbor containment (`maxPathVec_endpoint_neighbors_mem_range`, `(p1)`), and Pósa rotation
   preserving path length, vertex set, and edge set up to one removed and one added edge.
2. **Iterative `l`-th generation pivots (`pivotGen`, `pivotGen_card_bounds`,
   `pivotGen_linear_lower_bound`)**: recursive generation of `l`-th generation pivots in the
   vertex-deleted subgraph `G_j = G - {j}`, property `(p2)` (`pivotGen_neighbors_mem_range`),
   damaged-vertex set `R_j(v)` of size at most `4 l + 2`, two-sided inductive bounds
   `(c₁ n p / 8)^l ≤ #P_l ≤ (8 c₂ n p)^l` for `1 ≤ l ≤ k` (Equation (2.10)), and linear lower
   bound `#P_{k+1} ≥ ((C c₁ / 8)^{k+1}) n` on `IsGoodExpansion`.

## Main declarations

- `Papers.arxiv_2404_02267.IsPathVec`,
  `Papers.arxiv_2404_02267.IsMaxPathVec`,
  `Papers.arxiv_2404_02267.posaRotate`,
  `Papers.arxiv_2404_02267.maxPathCard`,
  `Papers.arxiv_2404_02267.chooseMaxPathVec`,
  `Papers.arxiv_2404_02267.deletedSubgraph`,
  `Papers.arxiv_2404_02267.pivotGen`.
- `Papers.arxiv_2404_02267.maxPathVec_endpoint_neighbors_mem_range`,
  `Papers.arxiv_2404_02267.pivotGen_neighbors_mem_range`,
  `Papers.arxiv_2404_02267.pivotGen_card_bounds`,
  `Papers.arxiv_2404_02267.pivotGen_linear_lower_bound`.

## Source correspondence

- `long_path_inhom_sub.tex` (lines 513–528, Figure 1):
  `IsPathVec`, `IsMaxPathVec`, `posaRotate`, `maxPathVec_endpoint_neighbors_mem_range` (`(p1)`),
  and `pivotGen_neighbors_mem_range` (`(p2)`).
- `long_path_inhom_sub.tex` (lines 532–566): `pivotGen`, `pivotGen_card_bounds`, and
  `pivotGen_linear_lower_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_02267

open SimpleGraph
open scoped Finset

/-! ### 1. Path vectors, longest paths, and Pósa rotations -/

section PosaRotation

/-- An injective vertex sequence `γ : Fin t → W` (`t ≥ 1`) whose consecutive vertices are adjacent
in `H : SimpleGraph W`. -/
def IsPathVec {W : Type*} (H : SimpleGraph W) {t : ℕ} (γ : Fin t → W) : Prop :=
  1 ≤ t ∧ Function.Injective γ ∧
    ∀ (i : ℕ) (hi : i + 1 < t), H.Adj (γ ⟨i, by omega⟩) (γ ⟨i + 1, hi⟩)

/-- Definitional unfolding of `IsPathVec`. -/
theorem isPathVec_def {W : Type*} (H : SimpleGraph W) {t : ℕ} (γ : Fin t → W) :
    IsPathVec H γ ↔
      1 ≤ t ∧ Function.Injective γ ∧
        ∀ (i : ℕ) (hi : i + 1 < t), H.Adj (γ ⟨i, by omega⟩) (γ ⟨i + 1, hi⟩) := by
  rfl

/-- Every `IsPathVec` has positive vertex count `1 ≤ t`. -/
theorem IsPathVec.one_le {W : Type*} {H : SimpleGraph W} {t : ℕ} {γ : Fin t → W}
    (hγ : IsPathVec H γ) : 1 ≤ t :=
  hγ.1

/-- Injectivity of `γ` for an `IsPathVec`. -/
theorem IsPathVec.injective {W : Type*} {H : SimpleGraph W} {t : ℕ} {γ : Fin t → W}
    (hγ : IsPathVec H γ) : Function.Injective γ :=
  hγ.2.1

/-- Adjacency of consecutive vertices along an `IsPathVec`. -/
theorem IsPathVec.adj_succ {W : Type*} {H : SimpleGraph W} {t : ℕ} {γ : Fin t → W}
    (hγ : IsPathVec H γ) (i : ℕ) (hi : i + 1 < t) :
    H.Adj (γ ⟨i, by omega⟩) (γ ⟨i + 1, hi⟩) :=
  hγ.2.2 i hi

private def walkOfPathVecAux {W : Type*} (H : SimpleGraph W) :
    ∀ (m : ℕ) (γ : Fin (m + 1) → W),
      (∀ (i : ℕ) (hi : i + 1 < m + 1), H.Adj (γ ⟨i, by omega⟩) (γ ⟨i + 1, hi⟩)) →
      {P : H.Walk (γ ⟨0, by omega⟩) (γ ⟨m, by omega⟩) // P.support = List.ofFn γ}
  | 0, γ, _ => ⟨Walk.nil, by simp⟩
  | m + 1, γ, hadj =>
    let tail : Fin (m + 1) → W := fun j ↦ γ j.succ
    let ⟨P_tail, hsupp⟩ := walkOfPathVecAux H m tail fun i hi ↦ hadj (i + 1) (by omega)
    ⟨Walk.cons (hadj 0 (by omega)) P_tail, by
      rw [Walk.support_cons, hsupp]
      exact (List.ofFn_succ (f := γ)).symm⟩

/-- Every `IsPathVec H γ` defines a genuine `SimpleGraph.Walk.IsPath` in `H` of length `t - 1`
whose support list is `List.ofFn γ`. -/
theorem IsPathVec.exists_walk {W : Type*} {H : SimpleGraph W} {t : ℕ} {γ : Fin t → W}
    (hγ : IsPathVec H γ) :
    ∃ P : H.Walk (γ ⟨0, hγ.one_le⟩) (γ ⟨t - 1, by have := hγ.one_le; omega⟩),
      P.IsPath ∧ P.support = List.ofFn γ ∧ P.length = t - 1 := by
  classical
  have ht := hγ.one_le
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  obtain ⟨P, hsupp⟩ := walkOfPathVecAux H m γ hγ.adj_succ
  have hnodup : P.support.Nodup := by
    rw [hsupp]
    exact List.nodup_ofFn.mpr hγ.injective
  have hlen : P.length = m := by
    have hs : P.support.length = m + 1 := by rw [hsupp, List.length_ofFn]
    have hl := Walk.length_support P
    omega
  exact ⟨P, Walk.IsPath.mk' hnodup, hsupp, hlen⟩

/-- Every `SimpleGraph.Walk.IsPath` of vertex count `t = P.support.length` yields an `IsPathVec`. -/
theorem exists_isPathVec_of_isPath {W : Type*} {H : SimpleGraph W} {u v : W} {P : H.Walk u v}
    (hP : P.IsPath) :
    ∃ γ : Fin P.support.length → W,
      IsPathVec H γ ∧ Set.range γ = {x | x ∈ P.support} := by
  let t := P.support.length
  have ht : 1 ≤ t := by
    have hlen := Walk.length_support P
    omega
  let γ : Fin t → W := fun i ↦ P.getVert i.1
  have hγ_get : γ = P.support.get := P.getVert_comp_val_eq_get_support
  have hinj : Function.Injective γ := by
    rw [hγ_get]
    exact List.nodup_iff_injective_get.mp hP.support_nodup
  refine ⟨γ, ⟨ht, hinj, fun i hi ↦ ?_⟩, ?_⟩
  · have hlt : i < P.length := by
      have hlen := Walk.length_support P
      omega
    exact P.adj_getVert_succ hlt
  · ext x
    rw [hγ_get]
    simp [List.mem_iff_get]

/-- Reindexing an `IsPathVec` along `Fin.cast` preserves `IsPathVec`. -/
theorem IsPathVec.comp_cast {W : Type*} {H : SimpleGraph W} {s t : ℕ} (h : t = s)
    {γ : Fin s → W} (hγ : IsPathVec H γ) : IsPathVec H (γ ∘ Fin.cast h) := by
  subst h
  exact hγ

/-- On a nonempty finite vertex type `W`, `HasHamiltonianPath H` holds if and only if there exists
a spanning path vector `γ : Fin (Fintype.card W) → W` satisfying `IsPathVec H γ`. -/
theorem hasHamiltonianPath_iff_exists_isPathVec {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} :
    HasHamiltonianPath H ↔ ∃ γ : Fin (Fintype.card W) → W, IsPathVec H γ := by
  classical
  rw [hasHamiltonianPath_iff_exists_isPath_length]
  constructor
  · rintro ⟨u, v, P, hP, hlen⟩
    obtain ⟨γ, hγ, _⟩ := exists_isPathVec_of_isPath hP
    have htsupp : P.support.length = Fintype.card W := by
      have hl := Walk.length_support P
      have hpos : 1 ≤ Fintype.card W := Fintype.card_pos
      omega
    exact ⟨γ ∘ Fin.cast htsupp.symm, hγ.comp_cast htsupp.symm⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨P, hP, _, hlen⟩ := IsPathVec.exists_walk hγ
    exact ⟨_, _, P, hP, hlen⟩

/-- `γ : Fin t → W` is a maximum-length path vector in `H` if `IsPathVec H γ` holds and every path
vector in `H` has at most `t` vertices. -/
def IsMaxPathVec {W : Type*} (H : SimpleGraph W) {t : ℕ} (γ : Fin t → W) : Prop :=
  IsPathVec H γ ∧ ∀ ⦃s : ℕ⦄ (δ : Fin s → W), IsPathVec H δ → s ≤ t

/-- Definitional unfolding of `IsMaxPathVec`. -/
theorem isMaxPathVec_def {W : Type*} (H : SimpleGraph W) {t : ℕ} (γ : Fin t → W) :
    IsMaxPathVec H γ ↔ IsPathVec H γ ∧ ∀ ⦃s : ℕ⦄ (δ : Fin s → W), IsPathVec H δ → s ≤ t := by
  rfl

/-- Underlying `IsPathVec` of an `IsMaxPathVec`. -/
theorem IsMaxPathVec.isPathVec {W : Type*} {H : SimpleGraph W} {t : ℕ} {γ : Fin t → W}
    (hmax : IsMaxPathVec H γ) : IsPathVec H γ :=
  hmax.1

/-- Positive vertex count `1 ≤ t` of an `IsMaxPathVec`. -/
theorem IsMaxPathVec.one_le {W : Type*} {H : SimpleGraph W} {t : ℕ} {γ : Fin t → W}
    (hmax : IsMaxPathVec H γ) : 1 ≤ t :=
  hmax.1.1

/-- Length maximality of an `IsMaxPathVec`. -/
theorem IsMaxPathVec.card_le {W : Type*} {H : SimpleGraph W} {t : ℕ} {γ : Fin t → W}
    (hmax : IsMaxPathVec H γ) {s : ℕ} (δ : Fin s → W) (hδ : IsPathVec H δ) : s ≤ t :=
  hmax.2 δ hδ

/-- Property `(p1)` (`arXiv:2404.02267`, line 526): if `γ : Fin t → W` is a maximum-length path in
`H`, then every neighbor in `H` of the starting endvertex `γ 0` lies on `γ` at some index `a ≥ 1`.
-/
theorem maxPathVec_endpoint_neighbors_mem_range {W : Type*} {H : SimpleGraph W} {t : ℕ}
    {γ : Fin t → W} (hmax : IsMaxPathVec H γ) {w : W}
    (hadj : H.Adj (γ ⟨0, hmax.one_le⟩) w) :
    ∃ a : Fin t, 1 ≤ a.1 ∧ γ a = w := by
  by_contra hno
  have hnot_range : w ∉ Set.range γ := by
    rintro ⟨a, rfl⟩
    apply hno
    rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos
    · have haeq : a = ⟨0, hmax.one_le⟩ := Fin.ext ha0
      exact False.elim (H.ne_of_adj (haeq ▸ hadj) rfl)
    · exact ⟨a, hapos, rfl⟩
  let δ : Fin (t + 1) → W := Fin.cons w γ
  have hδ : IsPathVec H δ := by
    have ht := hmax.one_le
    refine ⟨by omega, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
        exfalso
        exact hnot_range ⟨j', (by simpa [δ] using hij : w = γ j').symm⟩
      · refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
        · exfalso
          exact hnot_range ⟨i', by simpa [δ] using hij⟩
        · have hij' : γ i' = γ j' := by simpa [δ] using hij
          exact congrArg Fin.succ (hmax.isPathVec.injective hij')
    · intro i hi
      rcases i with _ | i'
      · have h0 : δ ⟨0, by omega⟩ = w := rfl
        have h1 : δ ⟨1, hi⟩ = γ ⟨0, hmax.one_le⟩ := rfl
        rw [h0, h1]
        exact hadj.symm
      · have h1 : δ ⟨i' + 1, by omega⟩ = γ ⟨i', by omega⟩ := rfl
        have h2 : δ ⟨i' + 2, hi⟩ = γ ⟨i' + 1, by omega⟩ := rfl
        rw [h1, h2]
        exact hmax.isPathVec.adj_succ i' (by omega)
  have hle := hmax.card_le δ hδ
  omega

/-- Index involution reversing the prefix `0, …, a - 1` and fixing `a, …, t - 1`. -/
def posaSwap {t : ℕ} (a : Fin t) (i : Fin t) : Fin t :=
  if _ : i.1 < a.1 then ⟨a.1 - 1 - i.1, by omega⟩ else i

private lemma posaSwap_involutive {t : ℕ} (a : Fin t) : Function.Involutive (posaSwap a) := by
  intro i
  unfold posaSwap
  by_cases hi : i.1 < a.1
  · have hlt : a.1 - 1 - i.1 < a.1 := by omega
    simp only [hi, ↓reduceDIte, hlt]
    exact Fin.ext (by dsimp; omega)
  · simp [hi]

/-- Pósa rotation of a path `γ : Fin t → W` around index `a : Fin t` (`arXiv:2404.02267`,
lines 513–522, Figure 1). -/
def posaRotate {W : Type*} {t : ℕ} (γ : Fin t → W) (a : Fin t) : Fin t → W :=
  γ ∘ posaSwap a

/-- Definitional unfolding of `posaRotate`. -/
theorem posaRotate_def {W : Type*} {t : ℕ} (γ : Fin t → W) (a : Fin t) :
    posaRotate γ a = γ ∘ posaSwap a := by
  rfl

/-- Starting vertex of `posaRotate γ a` for `a ≥ 1` is the pivot `γ (a - 1)`. -/
theorem posaRotate_zero {W : Type*} {t : ℕ} (γ : Fin t → W) {a : Fin t} (ha : 1 ≤ a.1)
    (ht : 1 ≤ t) :
    posaRotate γ a ⟨0, ht⟩ = γ ⟨a.1 - 1, by omega⟩ := by
  change γ (posaSwap a ⟨0, ht⟩) = γ ⟨a.1 - 1, by omega⟩
  unfold posaSwap
  have h0 : (0 : ℕ) < a.1 := by omega
  simp [h0]

/-- `posaRotate γ a` has the exact same vertex set as `γ`. -/
theorem range_posaRotate {W : Type*} {t : ℕ} (γ : Fin t → W) (a : Fin t) :
    Set.range (posaRotate γ a) = Set.range γ :=
  (posaSwap_involutive a).surjective.range_comp γ

/-- Performing a Pósa rotation at `a` where `H.Adj (γ 0) (γ a)` yields a valid `IsPathVec`. -/
theorem IsPathVec.posaRotate {W : Type*} {H : SimpleGraph W} {t : ℕ} {γ : Fin t → W}
    (hγ : IsPathVec H γ) {a : Fin t} (hadj : H.Adj (γ ⟨0, hγ.one_le⟩) (γ a)) :
    IsPathVec H (Papers.arxiv_2404_02267.posaRotate γ a) := by
  refine ⟨hγ.one_le, hγ.injective.comp (posaSwap_involutive a).injective, fun i hi ↦ ?_⟩
  change H.Adj (γ (posaSwap a ⟨i, by omega⟩)) (γ (posaSwap a ⟨i + 1, hi⟩))
  have ha_lt_t := a.2
  by_cases h1 : i + 1 < a.1
  · have h0 : i < a.1 := by omega
    have hL : posaSwap a ⟨i, by omega⟩ = ⟨a.1 - 1 - i, by omega⟩ := by simp [posaSwap, h0]
    have hR : posaSwap a ⟨i + 1, hi⟩ = ⟨a.1 - 2 - i, by omega⟩ := by
      unfold posaSwap; simp only [h1, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
    rw [hL, hR]
    have hstep := hγ.adj_succ (a.1 - 2 - i) (by omega)
    have hidx : (⟨a.1 - 2 - i + 1, by omega⟩ : Fin t) = ⟨a.1 - 1 - i, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hstep
    exact hstep.symm
  · by_cases h2 : i < a.1
    · have hL : posaSwap a ⟨i, by omega⟩ = ⟨0, hγ.one_le⟩ := by
        unfold posaSwap; simp only [h2, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      have hR : posaSwap a ⟨i + 1, hi⟩ = a := by
        unfold posaSwap; simp only [h1, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      rw [hL, hR]
      exact hadj
    · have hL : posaSwap a ⟨i, by omega⟩ = ⟨i, by omega⟩ := by simp [posaSwap, h2]
      have hR : posaSwap a ⟨i + 1, hi⟩ = ⟨i + 1, hi⟩ := by simp [posaSwap, h1]
      rw [hL, hR]
      exact hγ.adj_succ i hi

/-- Pósa rotation preserves `IsMaxPathVec`. -/
theorem IsMaxPathVec.posaRotate {W : Type*} {H : SimpleGraph W} {t : ℕ} {γ : Fin t → W}
    (hmax : IsMaxPathVec H γ) {a : Fin t}
    (hadj : H.Adj (γ ⟨0, hmax.one_le⟩) (γ a)) :
    IsMaxPathVec H (Papers.arxiv_2404_02267.posaRotate γ a) :=
  ⟨hmax.isPathVec.posaRotate hadj, hmax.2⟩

private noncomputable def pathEdgeFinset {W : Type*} {t : ℕ} (γ : Fin t → W) : Finset (Sym2 W) :=
  let _ := Classical.decEq W
  (Finset.range (t - 1)).attach.image fun m ↦
    s(γ ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩,
      γ ⟨m.1 + 1, by have := Finset.mem_range.mp m.2; omega⟩)

private lemma mem_pathEdgeFinset_iff {W : Type*} {t : ℕ} {γ : Fin t → W} {e : Sym2 W} :
    e ∈ pathEdgeFinset γ ↔
      ∃ (i : ℕ) (hi : i + 1 < t), e = s(γ ⟨i, by omega⟩, γ ⟨i + 1, hi⟩) := by
  classical
  unfold pathEdgeFinset
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩

private lemma pathEdgeFinset_posaRotate_mem {W : Type*} {t : ℕ} (γ : Fin t → W) (ht : 1 ≤ t)
    {a : Fin t} {e : Sym2 W} (he : e ∈ pathEdgeFinset (posaRotate γ a)) :
    e = s(γ ⟨0, ht⟩, γ a) ∨ e ∈ pathEdgeFinset γ := by
  obtain ⟨i, hi, rfl⟩ := mem_pathEdgeFinset_iff.mp he
  dsimp only [posaRotate, Function.comp_apply]
  have ha_lt_t := a.2
  by_cases h1 : i + 1 < a.1
  · right
    have h0 : i < a.1 := by omega
    have hL : posaSwap a ⟨i, by omega⟩ = ⟨a.1 - 1 - i, by omega⟩ := by simp [posaSwap, h0]
    have hR : posaSwap a ⟨i + 1, hi⟩ = ⟨a.1 - 2 - i, by omega⟩ := by
      unfold posaSwap; simp only [h1, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
    rw [hL, hR, Sym2.eq_swap]
    refine mem_pathEdgeFinset_iff.mpr ⟨a.1 - 2 - i, by omega, ?_⟩
    have hidx : (⟨a.1 - 2 - i + 1, by omega⟩ : Fin t) = ⟨a.1 - 1 - i, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
  · by_cases h2 : i < a.1
    · left
      have hL : posaSwap a ⟨i, by omega⟩ = ⟨0, ht⟩ := by
        unfold posaSwap; simp only [h2, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      have hR : posaSwap a ⟨i + 1, hi⟩ = a := by
        unfold posaSwap; simp only [h1, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      rw [hL, hR]
    · right
      have hL : posaSwap a ⟨i, by omega⟩ = ⟨i, by omega⟩ := by simp [posaSwap, h2]
      have hR : posaSwap a ⟨i + 1, hi⟩ = ⟨i + 1, hi⟩ := by simp [posaSwap, h1]
      rw [hL, hR]
      exact mem_pathEdgeFinset_iff.mpr ⟨i, hi, rfl⟩

private lemma pathEdgeFinset_orig_mem {W : Type*} {t : ℕ} (γ : Fin t → W)
    {a : Fin t} (ha : 1 ≤ a.1) {e : Sym2 W} (he : e ∈ pathEdgeFinset γ) :
    e = s(γ ⟨a.1 - 1, by have := a.2; omega⟩, γ a) ∨ e ∈ pathEdgeFinset (posaRotate γ a) := by
  obtain ⟨j, hj, rfl⟩ := mem_pathEdgeFinset_iff.mp he
  have ha_lt_t := a.2
  by_cases h1 : j + 1 < a.1
  · right
    refine mem_pathEdgeFinset_iff.mpr ⟨a.1 - 2 - j, by omega, ?_⟩
    dsimp only [posaRotate, Function.comp_apply]
    have hlt1 : a.1 - 2 - j < a.1 := by omega
    have hlt2 : a.1 - 2 - j + 1 < a.1 := by omega
    have hL : posaSwap a ⟨a.1 - 2 - j, by omega⟩ = ⟨j + 1, hj⟩ := by
      unfold posaSwap; simp only [hlt1, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
    have hR : posaSwap a ⟨a.1 - 2 - j + 1, by omega⟩ = ⟨j, by omega⟩ := by
      unfold posaSwap; simp only [hlt2, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
    rw [hL, hR, Sym2.eq_swap]
  · by_cases h2 : j < a.1
    · left
      have hja : (⟨j, by omega⟩ : Fin t) = ⟨a.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hja1 : (⟨j + 1, hj⟩ : Fin t) = a := Fin.ext (by dsimp; omega)
      rw [hja, hja1]
    · right
      refine mem_pathEdgeFinset_iff.mpr ⟨j, hj, ?_⟩
      dsimp only [posaRotate, Function.comp_apply]
      simp [posaSwap, h2, h1]

end PosaRotation

/-! ### 2. Maximum-path selector and iterative `l`-th generation pivots -/

section PivotCounting

private noncomputable def pathLenFinset {W : Type*} [Fintype W] (H : SimpleGraph W) : Finset ℕ :=
  let _ := Classical.decPred fun s : ℕ ↦ ∃ δ : Fin s → W, IsPathVec H δ
  (Finset.Icc 1 (Fintype.card W)).filter fun s ↦ ∃ δ : Fin s → W, IsPathVec H δ

private lemma mem_pathLenFinset_iff {W : Type*} [Fintype W] {H : SimpleGraph W} {s : ℕ} :
    s ∈ pathLenFinset H ↔
      (1 ≤ s ∧ s ≤ Fintype.card W) ∧ ∃ δ : Fin s → W, IsPathVec H δ := by
  unfold pathLenFinset
  simp

private lemma pathLenFinset_nonempty {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) : (pathLenFinset H).Nonempty :=
  ⟨1, mem_pathLenFinset_iff.mpr ⟨⟨le_rfl, Fintype.card_pos⟩,
    ⟨fun _ ↦ Classical.arbitrary W,
      ⟨le_rfl, Function.injective_of_subsingleton _, fun _ hi ↦ by omega⟩⟩⟩⟩

/-- Vertex count `t ≥ 1` of a maximum-length path vector in `H : SimpleGraph W` on a nonempty
finite vertex type `W`. -/
noncomputable def maxPathCard {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) : ℕ :=
  (pathLenFinset H).max' (pathLenFinset_nonempty H)

private lemma exists_maxPathVec_card {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    ∃ π : Fin (maxPathCard H) → W, IsMaxPathVec H π := by
  have hmem : maxPathCard H ∈ pathLenFinset H :=
    Finset.max'_mem (pathLenFinset H) (pathLenFinset_nonempty H)
  obtain ⟨_, π, hπ⟩ := mem_pathLenFinset_iff.mp hmem
  refine ⟨π, hπ, fun s δ hδ ↦ ?_⟩
  have hs_le : s ≤ Fintype.card W :=
    Fintype.card_fin s ▸ Fintype.card_le_of_injective δ hδ.injective
  exact Finset.le_max' (pathLenFinset H) s (mem_pathLenFinset_iff.mpr ⟨⟨hδ.one_le, hs_le⟩, ⟨δ, hδ⟩⟩)

/-- Canonical choice of a maximum-length path vector in `H : SimpleGraph W`. -/
noncomputable def chooseMaxPathVec {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) : Fin (maxPathCard H) → W :=
  (exists_maxPathVec_card H).choose

/-- `chooseMaxPathVec H` satisfies `IsMaxPathVec H`. -/
theorem isMaxPathVec_chooseMaxPathVec {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) : IsMaxPathVec H (chooseMaxPathVec H) :=
  (exists_maxPathVec_card H).choose_spec

private structure RotatedWitness {W : Type*} (H : SimpleGraph W) {t : ℕ}
    (π : Fin t → W) (l : ℕ) (v : W) where
  path : Fin t → W
  isMax : IsMaxPathVec H path
  start_eq : path ⟨0, isMax.one_le⟩ = v
  range_eq : Set.range path = Set.range π
  removed : Finset (Sym2 W)
  added : Finset (Sym2 W)
  card_removed_le : removed.card ≤ l
  card_added_le : added.card ≤ l
  orig_subset : ∀ e ∈ pathEdgeFinset π, e ∈ pathEdgeFinset path ∨ e ∈ removed
  rot_subset : ∀ e ∈ pathEdgeFinset path, e ∈ pathEdgeFinset π ∨ e ∈ added

private structure PivotGenData {W : Type*} (H : SimpleGraph W) {t : ℕ}
    (π : Fin t → W) (l : ℕ) where
  pivots : Finset W
  witness : ∀ v ∈ pivots, RotatedWitness H π l v

private noncomputable def buildPivotGenData {W : Type*} (H : SimpleGraph W) {t : ℕ}
    (π : Fin t → W) (hmax : IsMaxPathVec H π) : ∀ l : ℕ, PivotGenData H π l
  | 0 =>
    let _ := Classical.decEq W
    { pivots := {π ⟨0, hmax.one_le⟩}
      witness := fun v hv ↦
        { path := π
          isMax := hmax
          start_eq := (Finset.mem_singleton.mp hv).symm
          range_eq := rfl
          removed := ∅
          added := ∅
          card_removed_le := Nat.zero_le 0
          card_added_le := Nat.zero_le 0
          orig_subset := fun _ he ↦ Or.inl he
          rot_subset := fun _ he ↦ Or.inl he } }
  | l + 1 =>
    let _ := Classical.decEq W
    let _ := Classical.decRel H.Adj
    let prev := buildPivotGenData H π hmax l
    let nextOf : {v : W // v ∈ prev.pivots} → Finset W := fun v ↦
      let w := prev.witness v.1 v.2
      ((Finset.univ : Finset (Fin t)).filter fun a ↦ 1 ≤ a.1 ∧ H.Adj v.1 (w.path a)).image
        fun a ↦ w.path ⟨a.1 - 1, by omega⟩
    let P_next : Finset W := prev.pivots.attach.biUnion nextOf
    { pivots := P_next
      witness := fun u hu ↦ by
        have hex : ∃ (v : {v : W // v ∈ prev.pivots}) (a : Fin t),
            1 ≤ a.1 ∧ H.Adj v.1 ((prev.witness v.1 v.2).path a) ∧
              (prev.witness v.1 v.2).path ⟨a.1 - 1, by omega⟩ = u := by
          obtain ⟨v, _, ha_img⟩ := Finset.mem_biUnion.mp hu
          obtain ⟨a, ha_filt, rfl⟩ := Finset.mem_image.mp ha_img
          obtain ⟨_, ha1, hadj⟩ := Finset.mem_filter.mp ha_filt
          exact ⟨v, a, ha1, hadj, rfl⟩
        let v := hex.choose
        let a := hex.choose_spec.choose
        have ha_spec := hex.choose_spec.choose_spec
        let w := prev.witness v.1 v.2
        have hadj0 : H.Adj (w.path ⟨0, w.isMax.one_le⟩) (w.path a) := by
          rw [w.start_eq]; exact ha_spec.2.1
        let e_rem : Sym2 W := s(w.path ⟨a.1 - 1, by have := a.2; omega⟩, w.path a)
        let e_add : Sym2 W := s(w.path ⟨0, w.isMax.one_le⟩, w.path a)
        exact
          { path := posaRotate w.path a
            isMax := w.isMax.posaRotate hadj0
            start_eq := by
              rw [posaRotate_zero w.path ha_spec.1 w.isMax.one_le]
              exact ha_spec.2.2
            range_eq := (range_posaRotate w.path a).trans w.range_eq
            removed := insert e_rem w.removed
            added := insert e_add w.added
            card_removed_le := (Finset.card_insert_le e_rem w.removed).trans
              (Nat.add_le_add_right w.card_removed_le 1)
            card_added_le := (Finset.card_insert_le e_add w.added).trans
              (Nat.add_le_add_right w.card_added_le 1)
            orig_subset := fun e he ↦ by
              rcases w.orig_subset e he with hp | hr
              · rcases pathEdgeFinset_orig_mem w.path ha_spec.1 hp with rfl | hrot
                · exact Or.inr (Finset.mem_insert_self _ _)
                · exact Or.inl hrot
              · exact Or.inr (Finset.mem_insert_of_mem hr)
            rot_subset := fun e he ↦ by
              rcases pathEdgeFinset_posaRotate_mem w.path w.isMax.one_le he with rfl | hp
              · exact Or.inr (Finset.mem_insert_self _ _)
              · rcases w.rot_subset e hp with horig | ha'
                · exact Or.inl horig
                · exact Or.inr (Finset.mem_insert_of_mem ha') } }

/-- The set `P_l` of `l`-th generation Pósa pivots associated with a maximum-length path
`π : Fin t → W` in `H : SimpleGraph W` (`arXiv:2404.02267`, lines 525–536). -/
noncomputable def pivotGen {W : Type*} (H : SimpleGraph W) {t : ℕ} (π : Fin t → W)
    (hmax : IsMaxPathVec H π) (l : ℕ) : Finset W :=
  (buildPivotGenData H π hmax l).pivots

private lemma mem_pivotGen_succ_iff {W : Type*} {H : SimpleGraph W} {t : ℕ} {π : Fin t → W}
    (hmax : IsMaxPathVec H π) {l : ℕ} {u : W} :
    u ∈ pivotGen H π hmax (l + 1) ↔
      ∃ (v : W) (hv : v ∈ pivotGen H π hmax l) (a : Fin t),
        1 ≤ a.1 ∧ H.Adj v (((buildPivotGenData H π hmax l).witness v hv).path a) ∧
          ((buildPivotGenData H π hmax l).witness v hv).path ⟨a.1 - 1, by have := a.2; omega⟩ =
            u := by
  conv_lhs =>
    unfold pivotGen buildPivotGenData
    dsimp only
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, and_assoc]
  rfl

/-- Membership characterization of `pivotGen` at `l = 0`: `pivotGen H π hmax 0` consists solely of
the starting vertex `π 0`. -/
@[simp]
theorem mem_pivotGen_zero_iff {W : Type*} {H : SimpleGraph W} {t : ℕ} {π : Fin t → W}
    (hmax : IsMaxPathVec H π) {v : W} :
    v ∈ pivotGen H π hmax 0 ↔ v = π ⟨0, hmax.one_le⟩ := by
  unfold pivotGen buildPivotGenData
  simp

/-- Cardinality of `pivotGen H π hmax 0` is `1`. -/
@[simp]
theorem card_pivotGen_zero {W : Type*} (H : SimpleGraph W) {t : ℕ} (π : Fin t → W)
    (hmax : IsMaxPathVec H π) :
    (pivotGen H π hmax 0).card = 1 := by
  unfold pivotGen buildPivotGenData
  exact Finset.card_singleton _

/-- Property `(p2)` (`arXiv:2404.02267`, line 527): every `l`-th generation pivot `v ∈ pivotGen`
is the starting vertex of a maximum-length path `γ` in `H` with `Set.range γ = Set.range π`, and
every neighbor of `v` in `H` belongs to `Set.range π`. -/
theorem pivotGen_neighbors_mem_range {W : Type*} {H : SimpleGraph W} {t : ℕ} {π : Fin t → W}
    (hmax : IsMaxPathVec H π) {l : ℕ} {v : W} (hv : v ∈ pivotGen H π hmax l) :
    (∃ γ : Fin t → W, IsMaxPathVec H γ ∧ γ ⟨0, hmax.one_le⟩ = v ∧ Set.range γ = Set.range π) ∧
      ∀ w : W, H.Adj v w → w ∈ Set.range π := by
  let wit := (buildPivotGenData H π hmax l).witness v hv
  refine ⟨⟨wit.path, wit.isMax, wit.start_eq, wit.range_eq⟩, fun w hadj ↦ ?_⟩
  rw [← wit.start_eq] at hadj
  obtain ⟨a, _, rfl⟩ := maxPathVec_endpoint_neighbors_mem_range wit.isMax hadj
  rw [← wit.range_eq]
  exact ⟨a, rfl⟩

private noncomputable def edgeEndpoints {W : Type*} [Fintype W] (E : Finset (Sym2 W)) :
    Finset W :=
  let _ := Classical.decEq W
  E.biUnion fun e ↦ Finset.univ.filter (· ∈ e)

private lemma mem_edgeEndpoints_iff {W : Type*} [Fintype W] {E : Finset (Sym2 W)} {x : W} :
    x ∈ edgeEndpoints E ↔ ∃ e ∈ E, x ∈ e := by
  classical
  unfold edgeEndpoints
  simp

private lemma card_edgeEndpoints_le {W : Type*} [Fintype W] (E : Finset (Sym2 W)) :
    (edgeEndpoints E).card ≤ 2 * E.card := by
  classical
  unfold edgeEndpoints
  refine (Finset.card_biUnion_le).trans ?_
  calc
    ∑ e ∈ E, (Finset.univ.filter (· ∈ e)).card ≤ ∑ _e ∈ E, 2 := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      have hsub : Finset.univ.filter (· ∈ s(x, y)) ⊆ ({x, y} : Finset W) := by
        intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hz
        simpa using hz
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le x {y})
    _ = 2 * E.card := by simp [mul_comm]

private noncomputable def damagedVerts {W : Type*} [Fintype W] {H : SimpleGraph W} {t : ℕ}
    {π : Fin t → W} {l : ℕ} {v : W} (w : RotatedWitness H π l v) : Finset W :=
  let _ := Classical.decEq W
  edgeEndpoints w.removed ∪ edgeEndpoints w.added ∪
    {w.path ⟨0, w.isMax.one_le⟩, w.path ⟨t - 1, by have := w.isMax.one_le; omega⟩}

private lemma mem_damagedVerts_iff {W : Type*} [Fintype W] {H : SimpleGraph W} {t : ℕ}
    {π : Fin t → W} {l : ℕ} {v : W} (w : RotatedWitness H π l v) {x : W} :
    x ∈ damagedVerts w ↔
      (x ∈ edgeEndpoints w.removed ∨ x ∈ edgeEndpoints w.added) ∨
        (x = w.path ⟨0, w.isMax.one_le⟩ ∨
          x = w.path ⟨t - 1, by have := w.isMax.one_le; omega⟩) := by
  unfold damagedVerts
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

private lemma card_damagedVerts_le {W : Type*} [Fintype W] {H : SimpleGraph W} {t : ℕ}
    {π : Fin t → W} {l : ℕ} {v : W} (w : RotatedWitness H π l v) :
    (damagedVerts w).card ≤ 4 * l + 2 := by
  classical
  let D' : Finset W :=
    edgeEndpoints w.removed ∪ edgeEndpoints w.added ∪
      {w.path ⟨0, w.isMax.one_le⟩, w.path ⟨t - 1, by have := w.isMax.one_le; omega⟩}
  have hEq : damagedVerts w = D' := by
    ext x
    rw [mem_damagedVerts_iff]
    simp only [D', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  rw [hEq]
  have ha := Finset.card_union_le (edgeEndpoints w.removed ∪ edgeEndpoints w.added)
    {w.path ⟨0, w.isMax.one_le⟩, w.path ⟨t - 1, by have := w.isMax.one_le; omega⟩}
  have hb := Finset.card_union_le (edgeEndpoints w.removed) (edgeEndpoints w.added)
  have hr := card_edgeEndpoints_le w.removed
  have hadd := card_edgeEndpoints_le w.added
  have hpair : ({w.path ⟨0, w.isMax.one_le⟩,
      w.path ⟨t - 1, by have := w.isMax.one_le; omega⟩} : Finset W).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hrl := w.card_removed_le
  have hal := w.card_added_le
  dsimp only [D']
  omega

/-- Key structural lemma (`arXiv:2404.02267`, lines 551–553): if `w_rot : RotatedWitness H π l v`
and `w_rot.path a = π idx ∉ damagedVerts w_rot`, then `idx` is strictly interior (`1 ≤ idx < t - 1`)
and the predecessor `w_rot.path (a - 1)` is either `π (idx - 1)` or `π (idx + 1)`. -/
private lemma pred_mem_orig_neighbors_of_notMem_damagedVerts {W : Type*} [Fintype W]
    {H : SimpleGraph W} {t : ℕ} {π : Fin t → W} (hπ : IsPathVec H π) {l : ℕ} {v : W}
    (w_rot : RotatedWitness H π l v) {a idx : Fin t} (ha1 : 1 ≤ a.1)
    (heq : w_rot.path a = π idx) (hnot : w_rot.path a ∉ damagedVerts w_rot) :
    ∃ (h1 : 1 ≤ idx.1) (h2 : idx.1 + 1 < t),
      w_rot.path ⟨a.1 - 1, by have := a.2; omega⟩ = π ⟨idx.1 - 1, by omega⟩ ∨
        w_rot.path ⟨a.1 - 1, by have := a.2; omega⟩ = π ⟨idx.1 + 1, h2⟩ := by
  have ht := hπ.one_le
  have ha_lt_t := a.2
  have hidx_lt_t := idx.2
  have ha_lt : a.1 + 1 < t := by
    by_contra hge
    have ha_end : a = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hnot ((mem_damagedVerts_iff w_rot).mpr (Or.inr (Or.inr (congrArg w_rot.path ha_end))))
  let x : W := w_rot.path a
  let e₁ : Sym2 W := s(w_rot.path ⟨a.1 - 1, by omega⟩, x)
  let e₂ : Sym2 W := s(x, w_rot.path ⟨a.1 + 1, ha_lt⟩)
  have he₁_rot : e₁ ∈ pathEdgeFinset w_rot.path :=
    mem_pathEdgeFinset_iff.mpr ⟨a.1 - 1, by omega, by
      have hidx : (⟨a.1 - 1 + 1, by omega⟩ : Fin t) = a := Fin.ext (by dsimp; omega)
      simp [e₁, x, hidx]⟩
  have he₂_rot : e₂ ∈ pathEdgeFinset w_rot.path :=
    mem_pathEdgeFinset_iff.mpr ⟨a.1, ha_lt, rfl⟩
  have hx_not_add : x ∉ edgeEndpoints w_rot.added := fun hx ↦
    hnot ((mem_damagedVerts_iff w_rot).mpr (Or.inl (Or.inr hx)))
  have he₁_orig : e₁ ∈ pathEdgeFinset π := by
    rcases w_rot.rot_subset e₁ he₁_rot with h | hadd
    · exact h
    · exfalso; exact hx_not_add (mem_edgeEndpoints_iff.mpr ⟨e₁, hadd, by simp [e₁]⟩)
  have he₂_orig : e₂ ∈ pathEdgeFinset π := by
    rcases w_rot.rot_subset e₂ he₂_rot with h | hadd
    · exact h
    · exfalso; exact hx_not_add (mem_edgeEndpoints_iff.mpr ⟨e₂, hadd, by simp [e₂]⟩)
  have he_ne : e₁ ≠ e₂ := by
    intro hEq
    have hpath_inj := w_rot.isMax.isPathVec.injective
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h2, _⟩
    · have hc := Fin.ext_iff.mp (hpath_inj h1)
      dsimp only at hc
      omega
    · have hc := Fin.ext_iff.mp (hpath_inj h2)
      dsimp only at hc
      omega
  obtain ⟨m₁, hm₁, hm₁_eq⟩ := mem_pathEdgeFinset_iff.mp he₁_orig
  obtain ⟨m₂, hm₂, hm₂_eq⟩ := mem_pathEdgeFinset_iff.mp he₂_orig
  have hm₁_idx : m₁ = idx.1 ∨ m₁ + 1 = idx.1 := by
    have hx_mem : π idx ∈ s(π ⟨m₁, by omega⟩, π ⟨m₁ + 1, hm₁⟩) := by
      rw [← heq, ← hm₁_eq]; simp [e₁, x]
    rcases Sym2.mem_iff.mp hx_mem with h | h
    · left; exact (by simpa using Fin.ext_iff.mp (hπ.injective h) : idx.1 = m₁).symm
    · right; exact (by simpa using Fin.ext_iff.mp (hπ.injective h) : idx.1 = m₁ + 1).symm
  have hm₂_idx : m₂ = idx.1 ∨ m₂ + 1 = idx.1 := by
    have hx_mem : π idx ∈ s(π ⟨m₂, by omega⟩, π ⟨m₂ + 1, hm₂⟩) := by
      rw [← heq, ← hm₂_eq]; simp [e₂, x]
    rcases Sym2.mem_iff.mp hx_mem with h | h
    · left; exact (by simpa using Fin.ext_iff.mp (hπ.injective h) : idx.1 = m₂).symm
    · right; exact (by simpa using Fin.ext_iff.mp (hπ.injective h) : idx.1 = m₂ + 1).symm
  have hm_ne : m₁ ≠ m₂ := by
    intro hEq; subst hEq
    exact he_ne (hm₁_eq.trans hm₂_eq.symm)
  have h1 : 1 ≤ idx.1 := by omega
  have h2 : idx.1 + 1 < t := by omega
  refine ⟨h1, h2, ?_⟩
  rcases hm₁_idx with rfl | hm₁_pred
  · right
    rcases Sym2.eq_iff.mp hm₁_eq with ⟨_, hR⟩ | ⟨hL, _⟩
    · exfalso
      have hidx_eq : idx.1 = idx.1 + 1 := by
        simpa using Fin.ext_iff.mp (hπ.injective (heq.symm.trans hR))
      omega
    · exact hL
  · left
    have hm₁_val : (⟨m₁, by omega⟩ : Fin t) = ⟨idx.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hm₁_succ : (⟨m₁ + 1, hm₁⟩ : Fin t) = idx := Fin.ext hm₁_pred
    rw [hm₁_val, hm₁_succ] at hm₁_eq
    rcases Sym2.eq_iff.mp hm₁_eq with ⟨hL, _⟩ | ⟨hL, _⟩
    · exact hL
    · exfalso
      have hne := Fin.ext_iff.mp (w_rot.isMax.isPathVec.injective (hL.trans heq.symm))
      dsimp only at hne
      omega

/-- Vertex-deleted subgraph `G - {j}` realized on `{x : Fin n // x ≠ j}`. -/
def deletedSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) (j : Fin n) :
    SimpleGraph {x : Fin n // x ≠ j} :=
  G.comap Subtype.val

/-- Adjacency in `deletedSubgraph G j` is adjacency in `G` on the underlying vertices. -/
@[simp]
theorem deletedSubgraph_adj {n : ℕ} {G : SimpleGraph (Fin n)} {j : Fin n}
    {x y : {x : Fin n // x ≠ j}} :
    (deletedSubgraph G j).Adj x y ↔ G.Adj x.1 y.1 := by
  rfl

/-- Single-generation pivot ratio bounds: if `1 ≤ #P_l ≤ 1 / (10 c₂ p)` and `l ≤ k`, then
`(c₁ n p / 8) #P_l ≤ #P_{l+1} ≤ (8 c₂ n p) #P_l`. -/
private lemma pivotGen_succ_bounds {k l n : ℕ} {c₁ c₂ p : ℝ}
    (hlk : l ≤ k)
    (hc1_large : 32 * ((k : ℝ) + 1) + 16 ≤ c₁ * (n : ℝ) * p)
    {G : SimpleGraph (Fin n)} (hgood : IsGoodExpansion c₁ c₂ p G)
    (j : Fin n) {t : ℕ} {π_j : Fin t → {x : Fin n // x ≠ j}}
    (hmax : IsMaxPathVec (deletedSubgraph G j) π_j)
    (hPl_1 : 1 ≤ (pivotGen (deletedSubgraph G j) π_j hmax l).card)
    (hPl_cap : ((pivotGen (deletedSubgraph G j) π_j hmax l).card : ℝ) ≤ 1 / (10 * c₂ * p)) :
    (c₁ * (n : ℝ) * p / 8) * ((pivotGen (deletedSubgraph G j) π_j hmax l).card : ℝ) ≤
        ((pivotGen (deletedSubgraph G j) π_j hmax (l + 1)).card : ℝ) ∧
      ((pivotGen (deletedSubgraph G j) π_j hmax (l + 1)).card : ℝ) ≤
        (8 * c₂ * (n : ℝ) * p) * ((pivotGen (deletedSubgraph G j) π_j hmax l).card : ℝ) := by
  classical
  let G_j := deletedSubgraph G j
  let P_l := pivotGen G_j π_j hmax l
  let emb : {x : Fin n // x ≠ j} ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let P_l' : Finset (Fin n) := P_l.map emb
  have hPl'_card : P_l'.card = P_l.card := Finset.card_map emb
  obtain ⟨hExp_lo, hExp_up⟩ :=
    isGoodExpansion_iff.mp hgood P_l' (hPl'_card ▸ hPl_1) (hPl'_card ▸ hPl_cap)
  rw [Fintype.card_fin, hPl'_card] at hExp_lo hExp_up
  let N_union : Finset {x : Fin n // x ≠ j} := P_l.biUnion fun v ↦ G_j.neighborFinset v
  have hN_lo : c₁ * (n : ℝ) * p * (P_l.card : ℝ) / 2 - 1 ≤ (N_union.card : ℝ) := by
    have hsub : outNeighborFinset G P_l' ⊆ insert j (N_union.map emb) := by
      intro y hy
      obtain ⟨_, u, hu_mem, hadj⟩ := mem_outNeighborFinset_iff.mp hy
      by_cases hyj : y = j
      · exact Finset.mem_insert.mpr (Or.inl hyj)
      · obtain ⟨u₀, hu₀P, rfl⟩ := Finset.mem_map.mp hu_mem
        refine Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨⟨y, hyj⟩, ?_, rfl⟩))
        exact Finset.mem_biUnion.mpr ⟨u₀, hu₀P, (G_j.mem_neighborFinset u₀ ⟨y, hyj⟩).mpr hadj⟩
    have hcard_le : outNeighborCount G P_l' ≤ N_union.card + 1 := by
      rw [outNeighborCount_def]
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans (by rw [Finset.card_map]))
    have hcast : (outNeighborCount G P_l' : ℝ) ≤ (N_union.card : ℝ) + 1 := by
      exact_mod_cast hcard_le
    linarith
  have hN_up : (N_union.card : ℝ) ≤ (2 * c₂ * (n : ℝ) * p + 1) * (P_l.card : ℝ) := by
    have hsub : N_union.map emb ⊆ outNeighborFinset G P_l' ∪ P_l' := by
      intro y hy
      obtain ⟨y₀, hy₀N, rfl⟩ := Finset.mem_map.mp hy
      by_cases hyP : y₀ ∈ P_l
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨y₀, hyP, rfl⟩)
      · obtain ⟨u₀, hu₀P, hadj⟩ := Finset.mem_biUnion.mp hy₀N
        refine Finset.mem_union_left _ (mem_outNeighborFinset_iff.mpr ⟨?_, u₀.1,
          Finset.mem_map.mpr ⟨u₀, hu₀P, rfl⟩, (G_j.mem_neighborFinset u₀ y₀).mp hadj⟩)
        intro hm
        obtain ⟨z₀, hz₀P, hzeq⟩ := Finset.mem_map.mp hm
        exact hyP ((Subtype.ext hzeq) ▸ hz₀P)
    have hcard_le : N_union.card ≤ outNeighborCount G P_l' + P_l.card := by
      rw [← Finset.card_map emb, outNeighborCount_def, ← hPl'_card]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcast : (N_union.card : ℝ) ≤ (outNeighborCount G P_l' : ℝ) + (P_l.card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  have hN_in_range : ∀ w ∈ N_union, ∃ idx : Fin t, π_j idx = w := by
    intro w hw
    obtain ⟨v, hvP, hadj⟩ := Finset.mem_biUnion.mp hw
    exact (pivotGen_neighbors_mem_range hmax hvP).2 w ((G_j.mem_neighborFinset v w).mp hadj)
  let prev := buildPivotGenData G_j π_j hmax l
  let P_next := pivotGen G_j π_j hmax (l + 1)
  let cleanSet : Finset {x : Fin n // x ≠ j} :=
    ((Finset.univ : Finset (Fin t)).filter fun idx ↦
      π_j idx ∈ N_union ∧ 1 ≤ idx.1 ∧ idx.1 + 1 < t).biUnion fun idx ↦
        if h : 1 ≤ idx.1 ∧ idx.1 + 1 < t then
          ({π_j ⟨idx.1 - 1, by omega⟩, π_j ⟨idx.1 + 1, h.2⟩} : Finset _)
        else ∅
  let damPreds : Finset {x : Fin n // x ≠ j} :=
    prev.pivots.attach.biUnion fun v ↦
      let w := prev.witness v.1 v.2
      ((Finset.univ : Finset (Fin t)).filter fun a ↦
        1 ≤ a.1 ∧ w.path a ∈ damagedVerts w).image fun a ↦
          w.path ⟨a.1 - 1, by have := a.2; omega⟩
  have hPnext_sub : P_next ⊆ cleanSet ∪ damPreds := by
    intro u hu
    obtain ⟨v, hvP, a, ha1, hadj, rfl⟩ := (mem_pivotGen_succ_iff hmax).mp hu
    let w := prev.witness v hvP
    by_cases hdam : w.path a ∈ damagedVerts w
    · refine Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨v, hvP⟩, Finset.mem_attach _ _, ?_⟩)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha1, hdam⟩, rfl⟩
    · have hwN : w.path a ∈ N_union :=
        Finset.mem_biUnion.mpr ⟨v, hvP, (G_j.mem_neighborFinset v (w.path a)).mpr hadj⟩
      obtain ⟨idx, hidx⟩ := hN_in_range (w.path a) hwN
      obtain ⟨h1, h2, hor⟩ :=
        pred_mem_orig_neighbors_of_notMem_damagedVerts hmax.isPathVec w ha1 hidx.symm hdam
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx ▸ hwN, h1, h2⟩, ?_⟩)
      simp only [h1, h2, and_self, ↓reduceDIte]
      rcases hor with hL | hR
      · exact Finset.mem_insert.mpr (Or.inl hL)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hR))
  have hclean_card : cleanSet.card ≤ 2 * N_union.card := by
    have h1 : cleanSet.card ≤
        2 * ((Finset.univ : Finset (Fin t)).filter fun idx ↦
          π_j idx ∈ N_union ∧ 1 ≤ idx.1 ∧ idx.1 + 1 < t).card := by
      dsimp only [cleanSet]
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _idx ∈ ((Finset.univ : Finset (Fin t)).filter fun idx ↦
              π_j idx ∈ N_union ∧ 1 ≤ idx.1 ∧ idx.1 + 1 < t), 2 := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          split_ifs
          · exact Finset.card_insert_le _ _
          · simp
        _ = _ := by simp [mul_comm]
    have hinj_card : ((Finset.univ : Finset (Fin t)).filter fun idx ↦
        π_j idx ∈ N_union ∧ 1 ≤ idx.1 ∧ idx.1 + 1 < t).card ≤ N_union.card := by
      have himg : (((Finset.univ : Finset (Fin t)).filter fun idx ↦
          π_j idx ∈ N_union ∧ 1 ≤ idx.1 ∧ idx.1 + 1 < t).image π_j) ⊆ N_union := by
        intro y hy
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hidx).2.1
      rw [← Finset.card_image_of_injective _ hmax.isPathVec.injective]
      exact Finset.card_le_card himg
    omega
  have hdam_card : damPreds.card ≤ (4 * l + 2) * P_l.card := by
    dsimp only [damPreds]
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _v ∈ prev.pivots.attach, (4 * l + 2) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        let w := prev.witness v.1 v.2
        refine Finset.card_image_le.trans ?_
        have himg_sub : (((Finset.univ : Finset (Fin t)).filter fun a ↦
            1 ≤ a.1 ∧ w.path a ∈ damagedVerts w).image w.path) ⊆ damagedVerts w := by
          intro y hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp ha).2.2
        rw [← Finset.card_image_of_injective _ w.isMax.isPathVec.injective]
        exact (Finset.card_le_card himg_sub).trans (card_damagedVerts_le w)
      _ = (4 * l + 2) * P_l.card := by simp [prev, P_l, pivotGen, mul_comm]
  have hPnext_up : (P_next.card : ℝ) ≤ (8 * c₂ * (n : ℝ) * p) * (P_l.card : ℝ) := by
    have hnat : P_next.card ≤ 2 * N_union.card + (4 * l + 2) * P_l.card :=
      (Finset.card_le_card hPnext_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hclean_card hdam_card))
    have hreal : (P_next.card : ℝ) ≤
        2 * (N_union.card : ℝ) + (4 * (l : ℝ) + 2) * (P_l.card : ℝ) := by
      exact_mod_cast hnat
    have hlk_r : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlk
    have hPl_nn : 0 ≤ (P_l.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  let Dam_union : Finset {x : Fin n // x ≠ j} :=
    prev.pivots.attach.biUnion fun v ↦ damagedVerts (prev.witness v.1 v.2)
  have hDam_union_card : Dam_union.card ≤ (4 * l + 2) * P_l.card := by
    dsimp only [Dam_union]
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _v ∈ prev.pivots.attach, (4 * l + 2) :=
        Finset.sum_le_sum fun v _ ↦ card_damagedVerts_le (prev.witness v.1 v.2)
      _ = (4 * l + 2) * P_l.card := by simp [prev, P_l, pivotGen, mul_comm]
  let Λ_j : Finset {x : Fin n // x ≠ j} := N_union \ Dam_union
  have hΛ_witness : ∀ w ∈ Λ_j, ∃ u ∈ P_next, ∃ (idx : Fin t) (h1 : 1 ≤ idx.1) (h2 : idx.1 + 1 < t),
      π_j idx = w ∧ (u = π_j ⟨idx.1 - 1, by omega⟩ ∨ u = π_j ⟨idx.1 + 1, h2⟩) := by
    intro w hw
    obtain ⟨hwN, hw_notDam⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨v, hvP, hadj_mem⟩ := Finset.mem_biUnion.mp hwN
    have hadj : G_j.Adj v w := (G_j.mem_neighborFinset v w).mp hadj_mem
    let wit_v := prev.witness v hvP
    have hadj0 : G_j.Adj (wit_v.path ⟨0, wit_v.isMax.one_le⟩) w := by
      rw [wit_v.start_eq]; exact hadj
    obtain ⟨a, ha1, ha_eq⟩ := maxPathVec_endpoint_neighbors_mem_range wit_v.isMax hadj0
    have hw_not_v : wit_v.path a ∉ damagedVerts wit_v := by
      rw [ha_eq]
      intro hmem
      exact hw_notDam (Finset.mem_biUnion.mpr ⟨⟨v, hvP⟩, Finset.mem_attach _ _, hmem⟩)
    obtain ⟨idx, hidx⟩ := hN_in_range w hwN
    obtain ⟨h1, h2, hor⟩ := pred_mem_orig_neighbors_of_notMem_damagedVerts hmax.isPathVec wit_v ha1
      (ha_eq.trans hidx.symm) hw_not_v
    let u := wit_v.path ⟨a.1 - 1, by have := a.2; omega⟩
    have hu_mem : u ∈ P_next :=
      (mem_pivotGen_succ_iff hmax).mpr ⟨v, hvP, a, ha1, ha_eq ▸ hadj, rfl⟩
    exact ⟨u, hu_mem, idx, h1, h2, hidx, hor⟩
  let creatorMap : {w // w ∈ Λ_j} → {x : Fin n // x ≠ j} := fun w ↦ (hΛ_witness w.1 w.2).choose
  have hcreator_mem : ∀ w ∈ Λ_j.attach, creatorMap w ∈ P_next :=
    fun w _ ↦ (hΛ_witness w.1 w.2).choose_spec.1
  have hfiber_le2 : ∀ u ∈ P_next, (Λ_j.attach.filter (fun w ↦ creatorMap w = u)).card ≤ 2 := by
    intro u _
    by_cases hu_range : ∃ y : Fin t, π_j y = u
    · obtain ⟨y, rfl⟩ := hu_range
      have hy_lt_t := y.2
      let cand : Finset (Fin t) :=
        (if h1 : y.1 + 1 < t then {⟨y.1 + 1, h1⟩} else ∅) ∪
          (if h2 : 1 ≤ y.1 then {⟨y.1 - 1, by omega⟩} else ∅)
      have hcand_le2 : cand.card ≤ 2 := by
        refine (Finset.card_union_le _ _).trans ?_
        have c1 :
            (if h1 : y.1 + 1 < t then ({⟨y.1 + 1, h1⟩} : Finset (Fin t)) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        have c2 :
            (if h2 : 1 ≤ y.1 then ({⟨y.1 - 1, by omega⟩} : Finset (Fin t)) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        omega
      have hinj_map : Function.Injective (fun w : {w // w ∈ Λ_j} ↦
          (hΛ_witness w.1 w.2).choose_spec.2.choose) := by
        intro w₁ w₂ hEq
        have hπ₁ := (hΛ_witness w₁.1 w₁.2).choose_spec.2.choose_spec.2.2.1
        have hπ₂ := (hΛ_witness w₂.1 w₂.2).choose_spec.2.choose_spec.2.2.1
        exact Subtype.ext (hπ₁.symm.trans ((congrArg π_j hEq).trans hπ₂))
      have himg_sub : ((Λ_j.attach.filter (fun w ↦ creatorMap w = π_j y)).image
          (fun w ↦ (hΛ_witness w.1 w.2).choose_spec.2.choose)) ⊆ cand := by
        intro idx hidx
        obtain ⟨w, hw_filt, rfl⟩ := Finset.mem_image.mp hidx
        have hcre : creatorMap w = π_j y := (Finset.mem_filter.mp hw_filt).2
        obtain ⟨h1_w, h2_w, _, hor⟩ := (hΛ_witness w.1 w.2).choose_spec.2.choose_spec
        rcases hor with hL | hR
        · have hy_val : y.1 = (hΛ_witness w.1 w.2).choose_spec.2.choose.1 - 1 := by
            simpa using Fin.ext_iff.mp (hmax.isPathVec.injective (hcre.symm.trans hL))
          have hy_lt : y.1 + 1 < t := by omega
          have hidx_eq : (hΛ_witness w.1 w.2).choose_spec.2.choose = ⟨y.1 + 1, hy_lt⟩ :=
            Fin.ext (by dsimp; omega)
          refine Finset.mem_union_left _ ?_
          simp only [hy_lt, ↓reduceDIte]
          exact Finset.mem_singleton.mpr hidx_eq
        · have hy_val : y.1 = (hΛ_witness w.1 w.2).choose_spec.2.choose.1 + 1 := by
            simpa using Fin.ext_iff.mp (hmax.isPathVec.injective (hcre.symm.trans hR))
          have hy_ge1 : 1 ≤ y.1 := by omega
          have hidx_eq : (hΛ_witness w.1 w.2).choose_spec.2.choose = ⟨y.1 - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          refine Finset.mem_union_right _ ?_
          simp only [hy_ge1, ↓reduceDIte]
          exact Finset.mem_singleton.mpr hidx_eq
      rw [← Finset.card_image_of_injective _ hinj_map]
      exact (Finset.card_le_card himg_sub).trans hcand_le2
    · have hempty : Λ_j.attach.filter (fun w ↦ creatorMap w = u) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun w _ hcre ↦ hu_range ?_
        rcases (hΛ_witness w.1 w.2).choose_spec.2.choose_spec.2.2.2 with hL | hR
        · exact ⟨_, hL.symm.trans hcre⟩
        · exact ⟨_, hR.symm.trans hcre⟩
      rw [hempty]; simp
  have hΛ_le_2P : Λ_j.card ≤ 2 * P_next.card := by
    have hpart : Λ_j.attach.card =
        ∑ u ∈ P_next, (Λ_j.attach.filter (fun w ↦ creatorMap w = u)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext w
        simp only [Finset.mem_attach, true_iff, Finset.mem_biUnion, Finset.mem_filter, true_and]
        exact ⟨creatorMap w, hcreator_mem w (Finset.mem_attach _ w), rfl⟩
      · intro u₁ _ u₂ _ hne
        refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
        exact (Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2
    calc
      Λ_j.card = Λ_j.attach.card := (Finset.card_attach).symm
      _ = ∑ u ∈ P_next, (Λ_j.attach.filter (fun w ↦ creatorMap w = u)).card := hpart
      _ ≤ ∑ _u ∈ P_next, 2 := Finset.sum_le_sum hfiber_le2
      _ = 2 * P_next.card := by simp [mul_comm]
  have hPnext_lo : (c₁ * (n : ℝ) * p / 8) * (P_l.card : ℝ) ≤ (P_next.card : ℝ) := by
    have hsdiff : N_union.card ≤ Λ_j.card + Dam_union.card := by
      have h := Finset.card_sdiff_add_card_inter N_union Dam_union
      have hinter : (N_union ∩ Dam_union).card ≤ Dam_union.card :=
        Finset.card_le_card Finset.inter_subset_right
      dsimp only [Λ_j]; omega
    have hnat : N_union.card ≤ 2 * P_next.card + (4 * l + 2) * P_l.card := by omega
    have hreal : (N_union.card : ℝ) ≤
        2 * (P_next.card : ℝ) + (4 * (l : ℝ) + 2) * (P_l.card : ℝ) := by
      exact_mod_cast hnat
    have hlk_r : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlk
    have hPl_1r : (1 : ℝ) ≤ (P_l.card : ℝ) := by exact_mod_cast hPl_1
    nlinarith
  exact ⟨hPnext_lo, hPnext_up⟩

/-- Step 2 inductive pivot-cardinality bounds (Equation (2.10) of `arXiv:2404.02267`): if `G`
satisfies `IsGoodExpansion c₁ c₂ p G` with `(8 c₂ n p)^k ≤ 1 / (10 c₂ p)` and sufficiently large
`n p`, then for every excluded vertex `j : Fin n`, every maximum-length path `π_j` in
`deletedSubgraph G j`, and every `1 ≤ l ≤ k`,
`(c₁ n p / 8)^l ≤ #(pivotGen (deletedSubgraph G j) π_j hmax l) ≤ (8 c₂ n p)^l`. -/
theorem pivotGen_card_bounds {k n : ℕ} {c₁ c₂ p : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hcap : (8 * c₂ * (n : ℝ) * p) ^ k ≤ 1 / (10 * c₂ * p))
    (hc1_large : 32 * ((k : ℝ) + 1) + 16 ≤ c₁ * (n : ℝ) * p)
    (hc2_large : 4 * (k : ℝ) + 4 ≤ 4 * c₂ * (n : ℝ) * p)
    {G : SimpleGraph (Fin n)} (hgood : IsGoodExpansion c₁ c₂ p G)
    (j : Fin n) {t : ℕ} {π_j : Fin t → {x : Fin n // x ≠ j}}
    (hmax : IsMaxPathVec (deletedSubgraph G j) π_j) :
    ∀ l : ℕ, 1 ≤ l → l ≤ k →
      (c₁ * (n : ℝ) * p / 8) ^ l ≤
          ((pivotGen (deletedSubgraph G j) π_j hmax l).card : ℝ) ∧
        ((pivotGen (deletedSubgraph G j) π_j hmax l).card : ℝ) ≤
          (8 * c₂ * (n : ℝ) * p) ^ l := by
  have h8c2_ge1 : 1 ≤ 8 * c₂ * (n : ℝ) * p := by linarith
  have hc1_8_ge1 : 1 ≤ c₁ * (n : ℝ) * p / 8 := by linarith
  have hc1_nn : 0 ≤ c₁ * (n : ℝ) * p / 8 :=
    div_nonneg (mul_nonneg (mul_nonneg hc₁.le (Nat.cast_nonneg n)) hp.le) (by norm_num)
  have h8c2_nn : 0 ≤ 8 * c₂ * (n : ℝ) * p :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₂.le) (Nat.cast_nonneg n)) hp.le
  intro l hl1 hlk
  induction l with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hP0_card := card_pivotGen_zero (deletedSubgraph G j) π_j hmax
      have hcap0 : ((pivotGen (deletedSubgraph G j) π_j hmax 0).card : ℝ) ≤ 1 / (10 * c₂ * p) := by
        rw [hP0_card, Nat.cast_one]
        exact (one_le_pow₀ h8c2_ge1).trans hcap
      obtain ⟨hlo, hup⟩ := pivotGen_succ_bounds (Nat.zero_le k) hc1_large hgood j hmax
        (by rw [hP0_card]) hcap0
      rw [hP0_card, Nat.cast_one, mul_one] at hlo hup
      simpa using ⟨hlo, hup⟩
    · obtain ⟨hih_lo, hih_up⟩ := ih hm_pos (by omega)
      have hPm_1 : 1 ≤ (pivotGen (deletedSubgraph G j) π_j hmax m).card := by
        have h1 : (1 : ℝ) ≤ ((pivotGen (deletedSubgraph G j) π_j hmax m).card : ℝ) :=
          (one_le_pow₀ hc1_8_ge1).trans hih_lo
        exact_mod_cast h1
      have hPm_cap :
          ((pivotGen (deletedSubgraph G j) π_j hmax m).card : ℝ) ≤ 1 / (10 * c₂ * p) :=
        hih_up.trans ((pow_le_pow_right₀ h8c2_ge1 (by omega)).trans hcap)
      obtain ⟨hlo, hup⟩ :=
        pivotGen_succ_bounds (by omega) hc1_large hgood j hmax hPm_1 hPm_cap
      refine ⟨?_, ?_⟩
      · calc
          (c₁ * (n : ℝ) * p / 8) ^ (m + 1) =
              (c₁ * (n : ℝ) * p / 8) * (c₁ * (n : ℝ) * p / 8) ^ m := by ring
          _ ≤ (c₁ * (n : ℝ) * p / 8) * ((pivotGen (deletedSubgraph G j) π_j hmax m).card : ℝ) :=
              mul_le_mul_of_nonneg_left hih_lo hc1_nn
          _ ≤ ((pivotGen (deletedSubgraph G j) π_j hmax (m + 1)).card : ℝ) := hlo
      · calc
          ((pivotGen (deletedSubgraph G j) π_j hmax (m + 1)).card : ℝ) ≤
              (8 * c₂ * (n : ℝ) * p) * ((pivotGen (deletedSubgraph G j) π_j hmax m).card : ℝ) := hup
          _ ≤ (8 * c₂ * (n : ℝ) * p) * (8 * c₂ * (n : ℝ) * p) ^ m :=
              mul_le_mul_of_nonneg_left hih_up h8c2_nn
          _ = (8 * c₂ * (n : ℝ) * p) ^ (m + 1) := by ring

/-- Step 2 linear `(k + 1)`-th generation pivot lower bound (`arXiv:2404.02267`, line 565): on
`IsGoodExpansion c₁ c₂ p G` with `p = C n^{-k/(k+1)}` and `C ≤ 1 / (10 c₂)`, the `(k + 1)`-th
generation pivot set has size at least `((C c₁ / 8)^{k+1}) n`. -/
theorem pivotGen_linear_lower_bound {k n : ℕ} (hk : 1 ≤ k) {c₁ c₂ C : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC0 : 0 < C) (hC : C ≤ 1 / (10 * c₂)) (hn1 : 1 ≤ n)
    (hc1_large : 32 * ((k : ℝ) + 1) + 16 ≤
      c₁ * (n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))))
    (hc2_large : 4 * (k : ℝ) + 4 ≤
      4 * c₂ * (n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))))
    {G : SimpleGraph (Fin n)}
    (hgood : IsGoodExpansion c₁ c₂ (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) G)
    (j : Fin n) {t : ℕ} {π_j : Fin t → {x : Fin n // x ≠ j}}
    (hmax : IsMaxPathVec (deletedSubgraph G j) π_j) :
    ((C * c₁ / 8) ^ (k + 1)) * (n : ℝ) ≤
      ((pivotGen (deletedSubgraph G j) π_j hmax (k + 1)).card : ℝ) := by
  set p : ℝ := C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hp_pos : 0 < p := mul_pos hC0 (Real.rpow_pos_of_pos hn_pos _)
  have hprod_id : p * ((n : ℝ) * p) ^ k = C ^ (k + 1) := by
    have hnp : (n : ℝ) * p = C * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
      dsimp only [p]
      rw [show (n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) =
        C * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) by
        rw [Real.rpow_one]; ring]
      rw [← Real.rpow_add hn_pos]
      congr 2; field_simp; ring
    rw [hnp, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / ((k : ℝ) + 1))) k,
      ← Real.rpow_mul hn_pos.le]
    dsimp only [p]
    calc
      C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1)) *
          (C ^ k * (n : ℝ) ^ (1 / ((k : ℝ) + 1) * (k : ℝ)))
        = C ^ (k + 1) * ((n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1)) *
            (n : ℝ) ^ (1 / ((k : ℝ) + 1) * (k : ℝ))) := by ring
      _ = C ^ (k + 1) * (n : ℝ) ^ (0 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; congr 2; field_simp; ring
      _ = C ^ (k + 1) := by simp
  have hcap : (8 * c₂ * (n : ℝ) * p) ^ k ≤ 1 / (10 * c₂ * p) := by
    have hpos10 : 0 < 10 * c₂ * p := by positivity
    rw [le_div_iff₀ hpos10]
    have hCc2 : C * (10 * c₂) ≤ 1 := (le_div_iff₀ (by positivity)).mp hC
    have hpow_le : (8 * C * c₂) ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) (by linarith)
    have hlhs : (8 * c₂ * (n : ℝ) * p) ^ k * (10 * c₂ * p) =
        (10 * c₂ * C) * (8 * C * c₂) ^ k := by
      calc
        (8 * c₂ * (n : ℝ) * p) ^ k * (10 * c₂ * p)
          = (10 * c₂) * (8 * c₂) ^ k * (p * ((n : ℝ) * p) ^ k) := by ring
        _ = (10 * c₂) * (8 * c₂) ^ k * C ^ (k + 1) := by rw [hprod_id]
        _ = (10 * c₂ * C) * (8 * C * c₂) ^ k := by rw [pow_succ]; ring
    rw [hlhs]
    exact (mul_le_of_le_one_right (by positivity) hpow_le).trans (by linarith)
  have hid_D : (c₁ * (n : ℝ) * p / 8) ^ (k + 1) = ((C * c₁ / 8) ^ (k + 1)) * (n : ℝ) := by
    calc
      (c₁ * (n : ℝ) * p / 8) ^ (k + 1)
        = (c₁ / 8) ^ (k + 1) * (n : ℝ) * (p * ((n : ℝ) * p) ^ k) := by rw [pow_succ]; ring
      _ = (c₁ / 8) ^ (k + 1) * (n : ℝ) * C ^ (k + 1) := by rw [hprod_id]
      _ = ((C * c₁ / 8) ^ (k + 1)) * (n : ℝ) := by ring
  rw [← hid_D]
  obtain ⟨hPk_lo, hPk_up⟩ :=
    pivotGen_card_bounds hc₁ hc₂ hp_pos hcap hc1_large hc2_large hgood j hmax k hk le_rfl
  have hc1_8_ge1 : 1 ≤ c₁ * (n : ℝ) * p / 8 := by linarith
  have hPk_1 : 1 ≤ (pivotGen (deletedSubgraph G j) π_j hmax k).card := by
    have h1 : (1 : ℝ) ≤ ((pivotGen (deletedSubgraph G j) π_j hmax k).card : ℝ) :=
      (one_le_pow₀ hc1_8_ge1).trans hPk_lo
    exact_mod_cast h1
  obtain ⟨hstep_lo, _⟩ :=
    pivotGen_succ_bounds le_rfl hc1_large hgood j hmax hPk_1 (hPk_up.trans hcap)
  calc
    (c₁ * (n : ℝ) * p / 8) ^ (k + 1) =
        (c₁ * (n : ℝ) * p / 8) * (c₁ * (n : ℝ) * p / 8) ^ k := by ring
    _ ≤ (c₁ * (n : ℝ) * p / 8) * ((pivotGen (deletedSubgraph G j) π_j hmax k).card : ℝ) :=
        mul_le_mul_of_nonneg_left hPk_lo (by positivity)
    _ ≤ ((pivotGen (deletedSubgraph G j) π_j hmax (k + 1)).card : ℝ) := hstep_lo

end PivotCounting

end Papers.arxiv_2404_02267
