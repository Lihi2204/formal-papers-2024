module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Bagheri Bardi, Taher Yazdanpanah, Milos
   Dakovic, Ljubisa Stankovic, "Graph Fourier Transform Enhancement through Envelope
   Extensions", arXiv:2407.19934 (v1), https://arxiv.org/abs/2407.19934. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19934.Defs
public import Papers.arxiv_2407_19934.PseudoPermutation
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Envelope Extension Theorem (Steps 2–3) and Algorithm 1

Formalization of Section II.A (`Invertibility.tex`, L313–L415) and Figure `fig3.png` from
"Graph Fourier Transform Enhancement through Envelope Extensions" (`arXiv:2407.19934v1`) inside
`namespace Papers.arxiv_2407_19934`. Dependency lists, `IsPseudoPermutation`, and Step 1 live in
`Papers.arxiv_2407_19934.PseudoPermutation`.

## Main declarations

- **Theorem `Edge` (`\label{Edge}`, L319–L356)**:
  - Step 2 (Hamiltonian cycle creation by cycle splicing, `fig3.png`):
    `exists_perm_prod_ne_zero_of_det_ne_zero`, `exists_isOneFactor_of_det_ne_zero`,
    `exists_hasDirectedHamiltonCycle_by_splicing`, plus the Case 1 disproof
    `erratum_edge_step2_abs_det_eq_sum_prod_false` and `fin3_abs_det_ne_sum_prod_witness`.
  - Step 3 (Cayley digraph embedding):
    `exists_bijective_hom_cayleyDigraphZMod_of_hasDirectedHamiltonCycle`,
    `theorem_edge_embed_cayley`, `theorem_edge_embed_cayley_iso`,
    `theorem_edge_embed_cayley_zero`, `theorem_edge_embed_cayley_all`, plus the Case 1 disproof
    `erratum_edge_step3_abs_diff_cayley_false`.
- **Extensions & Algorithm 1 (`\label{Enveloping Graphs}`, L368–L411)**:
  `exists_digraph_no_simple_isNonsingularExtension`, `algorithm1Matrix`,
  `isUnit_algorithm1Matrix`, `isPseudoPermutation_algorithm1Matrix_sub`,
  `exists_algorithm1Matrix_of_isPseudoPermutation`, `totalInvCount_eq_card_triples`,
  `totalInvCount_eq_card_isPseudoPermutation_triples`, `one_le_totalInvCount`,
  `isNonsingularExtension_of_algorithm1`, `isAdmissibleExtension_of_algorithm1`,
  `isNonsingularExtension_of_isPseudoPermutation`, `isAdmissibleExtension_of_isPseudoPermutation`,
  `exists_isAdmissibleExtension_lineDigraph`.

## Source correspondence

- `Invertibility.tex`:
  - L313–L356 & `fig3.png`: Theorem `\label{Edge}` (Steps 2–3).
  - L368–L411: extensions, Eq. `\label{total}` (`TotalInvCount`), and Algorithm 1.

## Formalization Notes

Two compiled Case 1 formula discrepancies in Steps 2–3 of Theorem `\label{Edge}` are refuted and
paired with their exact repairs (see `PseudoPermutation.lean` for L311 & Step 1):
1. L341 writes `|det(A_Inv)| = ∑_σ ∏_i a_{i, σ(i)}` (the permanent instead of the Leibniz signed
   sum); refuted on an invertible `Fin 3` `{0, 1}` digraph adjacency matrix in
   `erratum_edge_step2_abs_det_eq_sum_prod_false`, repaired via
   `exists_perm_prod_ne_zero_of_det_ne_zero`.
2. L351 defines `Γ_0 = {|a - b| : (a, b) ∈ E}` using absolute differences rather than modular
   differences `b - a (mod N)`; refuted on a `Fin 4` digraph in
   `erratum_edge_step3_abs_diff_cayley_false`, repaired via modular differences in
   `exists_bijective_hom_cayleyDigraphZMod_of_hasDirectedHamiltonCycle`.
-/

open scoped BigOperators Matrix

public section

namespace Papers.arxiv_2407_19934

/-! ### 1. Theorem `Edge` Step 2: Hamiltonian Cycle Creation & Case 1 Erratum (`L341`) -/

section Step2

/-- Correct Leibniz justification for Step 2 (repairing Eq. (341)): if `det M ≠ 0` over any
commutative ring, some permutation `σ` has `∏ i, M i (σ i) ≠ 0`. -/
theorem exists_perm_prod_ne_zero_of_det_ne_zero {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] {M : Matrix V V K} (hM : M.det ≠ 0) :
    ∃ σ : Equiv.Perm V, ∏ i : V, M i (σ i) ≠ 0 := by
  rw [Matrix.det_apply] at hM
  obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  have hprod : ∏ i : V, M (τ i) i ≠ 0 := fun h0 ↦ hτ (by simp [h0])
  refine ⟨τ⁻¹, fun h0 ↦ hprod ?_⟩
  rw [← Equiv.prod_comp τ fun i ↦ M i (τ⁻¹ i)] at h0
  simpa using h0

/-- If `M.det ≠ 0`, then `M` contains a non-zero permutation transversal and hence
`supportDigraph M` admits a directed 1-factor (L343). -/
theorem exists_isOneFactor_of_det_ne_zero {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    {M : Matrix V V K} (hM : M.det ≠ 0) :
    ∃ σ : Equiv.Perm V, (∀ i : V, M i (σ i) ≠ 0) ∧ (supportDigraph M).IsOneFactor σ := by
  obtain ⟨σ, hσ⟩ := exists_perm_prod_ne_zero_of_det_ne_zero hM
  have hent : ∀ i : V, M i (σ i) ≠ 0 := fun i hi ↦
    hσ (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  exact ⟨σ, hent, (Digraph.isOneFactor_iff).mpr fun i ↦ (supportDigraph_adj M i (σ i)).mpr (hent i)⟩

private lemma isDirectedPath_flatten_of_linked {V : Type*} {E : Digraph V} :
    ∀ (L : List (List V)) (hne : L ≠ []) (hpaths : ∀ C ∈ L, E.IsDirectedPath C),
      L.flatten.Nodup →
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        E.Adj (L[i].getLast (hpaths L[i] (List.getElem_mem _)).ne_nil)
          (L[i + 1].head (hpaths L[i + 1] (List.getElem_mem _)).ne_nil)) →
      ∃ hflat : L.flatten ≠ [],
        E.IsDirectedPath L.flatten ∧
        L.flatten.head hflat =
          (L[0]'(List.length_pos_iff.mpr hne)).head
            (hpaths (L[0]'(List.length_pos_iff.mpr hne)) (List.getElem_mem _)).ne_nil ∧
        L.flatten.getLast hflat =
          (L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)).getLast
            (hpaths
              (L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos))
              (List.getElem_mem _)).ne_nil := by
  intro L
  induction L with
  | nil => intro hne; exact absurd rfl hne
  | cons C rest ih =>
    intro _ hpaths hnd hlink
    cases rest with
    | nil =>
      have hC := hpaths C (List.mem_cons_self ..)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact ⟨hC.ne_nil, hC, rfl, rfl⟩
    | cons C' rest' =>
      have hC : E.IsDirectedPath C := hpaths C (List.mem_cons_self ..)
      have hrest_ne : C' :: rest' ≠ [] := List.cons_ne_nil _ _
      have hrest_paths : ∀ R ∈ C' :: rest', E.IsDirectedPath R := fun R hR ↦
        hpaths R (List.mem_cons_of_mem C hR)
      have hrest_nd : (C' :: rest').flatten.Nodup := by
        rw [List.flatten_cons] at hnd
        exact (List.nodup_append.mp hnd).2.1
      have hrest_link : ∀ (i : ℕ) (hi : i + 1 < (C' :: rest').length),
          E.Adj ((C' :: rest')[i].getLast (hrest_paths _ (List.getElem_mem _)).ne_nil)
            ((C' :: rest')[i + 1].head (hrest_paths _ (List.getElem_mem _)).ne_nil) := by
        intro i hi
        exact hlink (i + 1) (by simpa using hi)
      obtain ⟨hM_ne, hM_path, hM_head, hM_last⟩ := ih hrest_ne hrest_paths hrest_nd hrest_link
      have hflat_ne : (C :: C' :: rest').flatten ≠ [] := by
        rw [List.flatten_cons]
        exact List.append_ne_nil_of_left_ne_nil hC.ne_nil _
      have hlink0 : E.Adj (C.getLast hC.ne_nil)
          ((C' :: rest').flatten.head hM_ne) := by
        rw [hM_head]
        exact hlink 0 (by simp)
      have hchain : (C ++ (C' :: rest').flatten).IsChain E.Adj := by
        rw [List.isChain_append]
        refine ⟨hC.isChain, hM_path.isChain, fun x hx y hy ↦ ?_⟩
        have hx' : C.getLast hC.ne_nil = x := by
          simpa [List.getLast?_eq_some_getLast hC.ne_nil] using hx
        have hy' : (C' :: rest').flatten.head hM_ne = y := by
          rw [List.head?_eq_some_head hM_ne, Option.mem_some_iff] at hy
          exact hy
        rw [← hx', ← hy']
        exact hlink0
      refine ⟨hflat_ne, ⟨hflat_ne, hnd, hchain⟩, ?_, ?_⟩
      · simp only [List.flatten_cons]
        exact List.head_append_of_ne_nil hC.ne_nil
      · have h1 : (C :: C' :: rest').flatten = C ++ (C' :: rest').flatten := List.flatten_cons
        rw [List.getLast_congr hflat_ne (List.append_ne_nil_of_right_ne_nil C hM_ne) h1,
          List.getLast_append_of_ne_nil _ hM_ne, hM_last]
        rfl

/-- Step 2 of Theorem `Edge` (L342–L344 & Figure `fig3.png`): given a directed 1-factor `σ` of `D`
with `k = Digraph.permCycleCount σ` disjoint cycles, splicing the cycles together adds at most `k`
new arcs (`0` arcs if `k = 1`) to yield a superdigraph `D' ≥ D` with a directed Hamilton cycle. -/
theorem exists_hasDirectedHamiltonCycle_by_splicing {V : Type*} [Fintype V]
    [Nonempty V] {D : Digraph V} {σ : Equiv.Perm V} (hσ : D.IsOneFactor σ) :
    ∃ (D' : Digraph V) (added : Finset (V × V)),
      D ≤ D' ∧
      (∀ p ∈ added, ¬ D.Adj p.1 p.2 ∧ D'.Adj p.1 p.2) ∧
      (∀ u v : V, D'.Adj u v ↔ D.Adj u v ∨ (u, v) ∈ added) ∧
      added.card ≤ Digraph.permCycleCount σ ∧
      D'.HasDirectedHamiltonCycle := by
  classical
  obtain ⟨Cs, hCs_len, hCs_cyc, hCs_disj, hCs_cov, _⟩ := hσ.exists_cycle_decomposition
  have hCs_ne : Cs ≠ [] := by
    intro h0
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨C, hC, _⟩ := hCs_cov v
    simp [h0] at hC
  have hCs_pos : 0 < Cs.length := List.length_pos_iff.mpr hCs_ne
  let rawArcs : Finset (V × V) :=
    if h : 1 < Cs.length then
      Finset.univ.image fun i : Fin Cs.length ↦
        let j : Fin Cs.length := ⟨(i.1 + 1) % Cs.length, Nat.mod_lt _ hCs_pos⟩
        (Cs[i].getLast (hCs_cyc Cs[i] (List.getElem_mem i.isLt)).ne_nil,
         Cs[j].head (hCs_cyc Cs[j] (List.getElem_mem j.isLt)).ne_nil)
    else ∅
  let added : Finset (V × V) := rawArcs.filter fun p ↦ ¬ D.Adj p.1 p.2
  let D' : Digraph V := ⟨fun u v ↦ D.Adj u v ∨ (u, v) ∈ added⟩
  have hle : D ≤ D' := fun _ _ hadj ↦ Or.inl hadj
  have hadded_card : added.card ≤ Digraph.permCycleCount σ := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [← hCs_len]
    by_cases h1 : 1 < Cs.length
    · simp only [rawArcs, dite_eq_left h1]
      exact Finset.card_image_le.trans (by simp)
    · simp only [rawArcs, dite_eq_right h1, Finset.card_empty]
      exact Nat.zero_le _
  have hflat_nd : Cs.flatten.Nodup :=
    List.nodup_flatten.mpr ⟨fun C hC ↦ (hCs_cyc C hC).nodup, hCs_disj⟩
  have hflat_len : Cs.flatten.length = Fintype.card V := by
    have htoFin : Cs.flatten.toFinset = Finset.univ := by
      ext v
      simp only [List.mem_toFinset, List.mem_flatten, Finset.mem_univ, iff_true]
      exact hCs_cov v
    rw [← List.toFinset_card_of_nodup hflat_nd, htoFin, Finset.card_univ]
  have hcyc : D'.IsDirectedCycle Cs.flatten := by
    by_cases h1 : 1 < Cs.length
    · have hmem_raw : ∀ i : Fin Cs.length,
          let j : Fin Cs.length := ⟨(i.1 + 1) % Cs.length, Nat.mod_lt _ hCs_pos⟩
          D'.Adj
            (Cs[i].getLast (hCs_cyc Cs[i] (List.getElem_mem i.isLt)).ne_nil)
            (Cs[j].head (hCs_cyc Cs[j] (List.getElem_mem j.isLt)).ne_nil) := by
        intro i
        set j : Fin Cs.length := ⟨(i.1 + 1) % Cs.length, Nat.mod_lt _ hCs_pos⟩
        let u := Cs[i].getLast (hCs_cyc Cs[i] (List.getElem_mem i.isLt)).ne_nil
        let v := Cs[j].head (hCs_cyc Cs[j] (List.getElem_mem j.isLt)).ne_nil
        by_cases hadj : D.Adj u v
        · exact Or.inl hadj
        · refine Or.inr (Finset.mem_filter.mpr ⟨?_, hadj⟩)
          simp only [rawArcs, dite_eq_left h1, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨i, rfl⟩
      have hpaths : ∀ C ∈ Cs, D'.IsDirectedPath C := fun C hC ↦
        (hCs_cyc C hC).isDirectedPath.mono hle
      have hlink : ∀ (i : ℕ) (hi : i + 1 < Cs.length),
          D'.Adj (Cs[i].getLast (hpaths _ (List.getElem_mem _)).ne_nil)
            (Cs[i + 1].head (hpaths _ (List.getElem_mem _)).ne_nil) := by
        intro i hi
        have h := hmem_raw ⟨i, Nat.lt_of_succ_lt hi⟩
        have hmod : (i + 1) % Cs.length = i + 1 := Nat.mod_eq_of_lt hi
        simpa [hmod] using h
      obtain ⟨hflat_ne, hflat_path, hflat_head, hflat_last⟩ :=
        isDirectedPath_flatten_of_linked Cs hCs_ne hpaths hflat_nd hlink
      refine ⟨hflat_ne, hflat_path.nodup, hflat_path.isChain, ?_⟩
      rw [hflat_last, hflat_head]
      have h := hmem_raw ⟨Cs.length - 1, Nat.sub_lt hCs_pos Nat.one_pos⟩
      have hmod : ((Cs.length - 1) + 1) % Cs.length = 0 := by
        rw [show (Cs.length - 1) + 1 = Cs.length by omega, Nat.mod_self]
      simpa [hmod] using h
    · have hlen1 : Cs.length = 1 := by omega
      obtain ⟨C₀, rfl⟩ := List.length_eq_one_iff.mp hlen1
      simpa using (hCs_cyc C₀ (List.mem_cons_self ..)).mono hle
  refine ⟨D', added, hle, fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2, Or.inr hp⟩,
    fun _ _ ↦ Iff.rfl, hadded_card, hcyc.hasDirectedHamiltonCycle_of_length_eq_card hflat_len⟩

private def erratumStep2Digraph : Digraph (Fin 3) where
  Adj i j := ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))

/-- Positive witness on `Fin 3` refuting Eq. (341): `|det A| = 1 ≠ 3 = ∑ σ, ∏ i, A i (σ i)`. -/
theorem fin3_abs_det_ne_sum_prod_witness :
    let G : Digraph (Fin 3) := ⟨fun i j ↦ ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))⟩
    IsUnit (G.adjMatrix ℝ) ∧
      |(G.adjMatrix ℝ).det| = 1 ∧
      (∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, G.adjMatrix ℝ i (σ i)) = 3 ∧
      |(G.adjMatrix ℝ).det| ≠
        ∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, G.adjMatrix ℝ i (σ i) := by
  classical
  intro G
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) then (0 : ℝ) else 1
  have hGM : G.adjMatrix ℝ = M := by
    ext i j
    rw [Digraph.adjMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [G, M]
  have hdet : M.det = -1 := by
    rw [Matrix.det_fin_three]
    norm_num [M]
  have hsum : (∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, M i (σ i)) = 3 := by
    have heq : (∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, M i (σ i)) =
        ((∑ σ : Equiv.Perm (Fin 3),
          ∏ i : Fin 3, (if ((i = 0 ∧ σ i = 2) ∨ (i = 2 ∧ σ i = 0)) then (0 : ℕ) else 1) : ℕ) :
          ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [M]
    have hnat : (∑ σ : Equiv.Perm (Fin 3),
        ∏ i : Fin 3, (if ((i = 0 ∧ σ i = 2) ∨ (i = 2 ∧ σ i = 0)) then (0 : ℕ) else 1)) = 3 := by
      decide
    rw [heq, hnat]
    norm_num
  have hunit : IsUnit (G.adjMatrix ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, hGM, hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨hunit, ?_, ?_, ?_⟩
  · rw [hGM, hdet]
    norm_num
  · rw [hGM, hsum]
  · rw [hGM, hdet, hsum]
    norm_num

/-- **Verified Case 1 Erratum (`Invertibility.tex` L341)**: the literal unsigned formula
`|det(A_Inv)| = ∑_σ ∏_i a_{i, σ(i)}` fails already for an invertible `{0, 1}` digraph adjacency
matrix on `Fin 3`. -/
theorem erratum_edge_step2_abs_det_eq_sum_prod_false :
    ¬ ∀ (N : ℕ) (G : Digraph (Fin N)),
      IsUnit (G.adjMatrix ℝ) →
        |(G.adjMatrix ℝ).det| =
          ∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, G.adjMatrix ℝ i (σ i) := by
  intro h
  obtain ⟨hunit, _, _, hne⟩ := fin3_abs_det_ne_sum_prod_witness
  exact hne (h 3 ⟨fun i j ↦ ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))⟩ hunit)

end Step2

/-! ### 2. Theorem `Edge` Step 3: Cayley Digraph Embedding & Case 1 Erratum (`L351`) -/

section Step3

private def toFinZMod (N : ℕ) [NeZero N] : ZMod N ≃ Fin N :=
  (ZMod.finEquiv N).symm.toEquiv

@[simp]
private lemma natCast_toFinZMod (N : ℕ) [NeZero N] (t : ZMod N) :
    ((toFinZMod N t : Fin N) : ZMod N) = t := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => exact Fin.ext (Nat.mod_eq_of_lt (toFinZMod (n + 1) t).isLt)

/-- Step 3 of Theorem `Edge` (L346–L356, corrected with modular differences `ψ⁻¹(v) - ψ⁻¹(u)`):
given `D' ≥ G` with a directed Hamilton cycle, `G` embeds as a spanning subgraph (via a bijective
`Digraph.Hom`) into `cayleyDigraphZMod N Γ` with `1 ∈ Γ`. -/
theorem exists_bijective_hom_cayleyDigraphZMod_of_hasDirectedHamiltonCycle {N : ℕ} [NeZero N]
    {G D' : Digraph (Fin N)} (hle : G ≤ D') (hham : D'.HasDirectedHamiltonCycle) :
    ∃ (Γ : Finset (ZMod N)) (φ : G.Hom (cayleyDigraphZMod N (Γ : Set (ZMod N)))),
      Function.Bijective φ ∧ (1 : ZMod N) ∈ Γ ∧
      ∃ H : Digraph (Fin N), G ≤ H ∧ Nonempty (H.Iso (cayleyDigraphZMod N (Γ : Set (ZMod N)))) := by
  classical
  obtain ⟨ψ₀, hψ₀⟩ := (Digraph.hasDirectedHamiltonCycle_iff).mp hham
  let castZMod : ZMod N ≃+* ZMod (Fintype.card (Fin N)) :=
    ZMod.ringEquivCongr (Fintype.card_fin N).symm
  let ψ : ZMod N ≃ Fin N := castZMod.toEquiv.trans ψ₀
  have hψ : ∀ t : ZMod N, D'.Adj (ψ t) (ψ (t + 1)) := by
    intro t
    have hcast : castZMod (t + 1) = castZMod t + 1 := by simp [map_add]
    simpa [ψ, hcast] using hψ₀ (castZMod t)
  let nonCycleArcs : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p : Fin N × Fin N ↦ D'.Adj p.1 p.2 ∧ p.2 ≠ ψ (ψ.symm p.1 + 1)
  let Γ₀ : Finset (ZMod N) := nonCycleArcs.image fun p ↦ ψ.symm p.2 - ψ.symm p.1
  let Γ : Finset (ZMod N) := insert (1 : ZMod N) Γ₀
  let φEquiv : Fin N ≃ Fin N := ψ.symm.trans (toFinZMod N)
  have hmap_rel : ∀ {u v : Fin N}, G.Adj u v →
      (cayleyDigraphZMod N (Γ : Set (ZMod N))).Adj (φEquiv u) (φEquiv v) := by
    intro u v huv
    have hD' : D'.Adj u v := hle huv
    rw [cayleyDigraphZMod_adj]
    simp only [φEquiv, Equiv.trans_apply, natCast_toFinZMod, Finset.mem_coe, Γ,
      Finset.mem_insert]
    by_cases hstep : v = ψ (ψ.symm u + 1)
    · left
      rw [hstep, ψ.symm_apply_apply]
      ring
    · right
      refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD', hstep⟩,
        rfl⟩
  let φ : G.Hom (cayleyDigraphZMod N (Γ : Set (ZMod N))) :=
    ⟨φEquiv, fun h ↦ hmap_rel h⟩
  let H : Digraph (Fin N) :=
    ⟨fun u v ↦ (cayleyDigraphZMod N (Γ : Set (ZMod N))).Adj (φEquiv u) (φEquiv v)⟩
  let iso : H.Iso (cayleyDigraphZMod N (Γ : Set (ZMod N))) :=
    { toEquiv := φEquiv
      map_rel_iff' := Iff.rfl }
  refine ⟨Γ, φ, φEquiv.bijective, Finset.mem_insert_self 1 Γ₀, H, fun _ _ h ↦ hmap_rel h,
    ⟨iso⟩⟩

private lemma theorem_edge_embed_cayley_core (N : ℕ) [NeZero N] (G : Digraph (Fin N)) :
    ∃ (Γ : Finset (ZMod N)) (φ : G.Hom (cayleyDigraphZMod N (Γ : Set (ZMod N)))),
      Function.Bijective φ ∧ (1 : ZMod N) ∈ Γ ∧
      ∃ H : Digraph (Fin N), G ≤ H ∧ Nonempty (H.Iso (cayleyDigraphZMod N (Γ : Set (ZMod N)))) := by
  obtain ⟨R, hR⟩ := exists_isRowDepList (G.adjMatrix ℂ)
  obtain ⟨C, hC⟩ := exists_isColDepList (G.adjMatrix ℂ)
  have hcard : R.card = C.card := by rw [(isRowDepList_iff.mp hR).1, (isColDepList_iff.mp hC).1]
  let Q := pseudoPermMatrix ℂ (Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard))
  have hQ : IsPseudoPermutation R C Q := isPseudoPermutation_pseudoPermMatrix _
  have hdet : (G.adjMatrix ℂ + Q).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_add_of_isPseudoPermutation hR hC hQ)).ne_zero
  obtain ⟨σ, _, hσ⟩ := exists_isOneFactor_of_det_ne_zero hdet
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  obtain ⟨D', _, hle_inv, _, _, _, hham⟩ := exists_hasDirectedHamiltonCycle_by_splicing hσ
  have hle : G ≤ D' := (le_supportDigraph_add_of_isPseudoPermutation G hQ).trans hle_inv
  exact exists_bijective_hom_cayleyDigraphZMod_of_hasDirectedHamiltonCycle hle hham

/-- **Theorem `Edge` (`\label{Edge}`, L319–L321)**: every finite digraph `G` on `N ≥ 1` vertices
embeds as a spanning subgraph (via a bijective `Digraph.Hom`) into a Cayley digraph
`cayleyDigraphZMod N Γ` with `1 ∈ Γ`. -/
theorem theorem_edge_embed_cayley (N : ℕ) [NeZero N] (G : Digraph (Fin N)) :
    ∃ (Γ : Finset (ZMod N)) (φ : G.Hom (cayleyDigraphZMod N (Γ : Set (ZMod N)))),
      Function.Bijective φ ∧ (1 : ZMod N) ∈ Γ := by
  obtain ⟨Γ, φ, hbij, h1, _⟩ := theorem_edge_embed_cayley_core N G
  exact ⟨Γ, φ, hbij, h1⟩

/-- Spanning-subgraph / isomorphism formulation of Theorem `Edge` (`\label{Edge}`, L319–L321):
for every `N ≥ 1` and `G : Digraph (Fin N)`, there exist `Γ` and `H ≥ G` isomorphic to
`cayleyDigraphZMod N Γ`. -/
theorem theorem_edge_embed_cayley_iso (N : ℕ) [NeZero N] (G : Digraph (Fin N)) :
    ∃ (Γ : Finset (ZMod N)) (H : Digraph (Fin N)),
      G ≤ H ∧ Nonempty (H.Iso (cayleyDigraphZMod N (Γ : Set (ZMod N)))) := by
  obtain ⟨Γ, _, _, _, H, hGH, hiso⟩ := theorem_edge_embed_cayley_core N G
  exact ⟨Γ, H, hGH, hiso⟩

/-- Corner case `N = 0` for Theorem `Edge`: the unique empty digraph on `Fin 0` embeds
isomorphically into `cayleyDigraphZMod 0 (∅ : Set (ZMod 0))`. -/
theorem theorem_edge_embed_cayley_zero (G : Digraph (Fin 0)) :
    ∃ (Γ : Finset (ZMod 0)) (φ : G.Hom (cayleyDigraphZMod 0 (Γ : Set (ZMod 0)))),
      Function.Bijective φ ∧
      ∃ H : Digraph (Fin 0), G ≤ H ∧ Nonempty (H.Iso (cayleyDigraphZMod 0 (Γ : Set (ZMod 0)))) := by
  let φ : G.Hom (cayleyDigraphZMod 0 ((∅ : Finset (ZMod 0)) : Set (ZMod 0))) :=
    ⟨id, fun {u} _ _ ↦ Fin.elim0 u⟩
  let iso : G.Iso (cayleyDigraphZMod 0 ((∅ : Finset (ZMod 0)) : Set (ZMod 0))) :=
    { toEquiv := Equiv.refl (Fin 0)
      map_rel_iff' := fun {u} _ ↦ Fin.elim0 u }
  exact ⟨∅, φ, Function.bijective_id, G, le_rfl, ⟨iso⟩⟩

/-- Combined statement of Theorem `Edge` (`\label{Edge}`, L319–L321) for every `N : ℕ`. -/
theorem theorem_edge_embed_cayley_all (N : ℕ) (G : Digraph (Fin N)) :
    ∃ (Γ : Finset (ZMod N)) (φ : G.Hom (cayleyDigraphZMod N (Γ : Set (ZMod N)))),
      Function.Bijective φ ∧
      ∃ H : Digraph (Fin N), G ≤ H ∧ Nonempty (H.Iso (cayleyDigraphZMod N (Γ : Set (ZMod N)))) := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact theorem_edge_embed_cayley_zero G
  · have : NeZero N := ⟨hN⟩
    obtain ⟨Γ, φ, hbij, _, H, hGH, hiso⟩ := theorem_edge_embed_cayley_core N G
    exact ⟨Γ, φ, hbij, H, hGH, hiso⟩

/-- **Verified Case 1 Erratum (`Invertibility.tex` L351)**: using absolute differences
`Γ₀ = {|a - b| : (a, b) ∈ E}` with `Γ = Γ₀ ∪ {1}` instead of modular differences fails to embed
the `Fin 4` digraph `0 → 1 → 2 → 3 → 0` with extra arc `1 → 0`. -/
theorem erratum_edge_step3_abs_diff_cayley_false :
    let G : Digraph (Fin 4) := ⟨fun u v ↦ (u.1 + 1) % 4 = v.1 ∨ (u = 1 ∧ v = 0)⟩
    let ψ : ZMod 4 ≃ Fin 4 := (ZMod.finEquiv 4).symm.toEquiv
    let E : Finset (Fin 4 × Fin 4) :=
      Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ G.Adj p.1 p.2 ∧ p.2 ≠ ψ (ψ.symm p.1 + 1)
    let Γ_lit : Finset (ZMod 4) :=
      insert (1 : ZMod 4)
        (E.image fun p ↦ ((Int.natAbs ((p.1.1 : ℤ) - (p.2.1 : ℤ)) : ℕ) : ZMod 4))
    G = Digraph.directedCycle 4 ⊔ ⟨fun u v ↦ u = 1 ∧ v = 0⟩ ∧
      IsUnit (G.adjMatrix ℝ) ∧
      (∀ t : ZMod 4, G.Adj (ψ t) (ψ (t + 1))) ∧
      Γ_lit = {1} ∧
      ¬ (cayleyDigraphZMod 4 (Γ_lit : Set (ZMod 4))).Adj 1 0 ∧
      ¬ ∃ φ : G.Hom (cayleyDigraphZMod 4 (Γ_lit : Set (ZMod 4))), Function.Bijective φ := by
  classical
  intro G ψ E Γ_lit
  have hAdjG : ∀ u v : Fin 4, G.Adj u v ↔ ((u.1 + 1) % 4 = v.1 ∨ (u = 1 ∧ v = 0)) :=
    fun _ _ ↦ Iff.rfl
  have hG_eq : G = Digraph.directedCycle 4 ⊔ ⟨fun u v ↦ u = 1 ∧ v = 0⟩ := by
    ext u v
    rw [hAdjG, Digraph.sup_adj, Digraph.directedCycle_adj]
  have hM : G.adjMatrix ℝ = Matrix.of fun i j : Fin 4 ↦
      if (i.1 + 1) % 4 = j.1 ∨ (i = 1 ∧ j = 0) then (1 : ℝ) else 0 := by
    ext i j
    simp only [Digraph.adjMatrix_apply, Matrix.of_apply, hAdjG]
  have hdet : (G.adjMatrix ℝ).det = -1 := by
    rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Fin.succAbove, Fin.lt_def]
  have hunit : IsUnit (G.adjMatrix ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hham : ∀ t : ZMod 4, G.Adj (ψ t) (ψ (t + 1)) := by
    intro t
    rw [hAdjG]
    fin_cases t <;> decide
  have hE : E = {(1, 0)} := by
    ext ⟨u, v⟩
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff,
      hAdjG]
    fin_cases u <;> fin_cases v <;> decide
  have hΓ : Γ_lit = {1} := by
    simp only [Γ_lit, hE, Finset.image_singleton]
    decide
  have hnotAdj : ¬ (cayleyDigraphZMod 4 (Γ_lit : Set (ZMod 4))).Adj 1 0 := by
    rw [hΓ, cayleyDigraphZMod_adj]
    decide
  have hnoBij : ¬ ∃ φ : G.Hom (cayleyDigraphZMod 4 (Γ_lit : Set (ZMod 4))),
      Function.Bijective φ := by
    rintro ⟨φ, hbij⟩
    have h10 : G.Adj 1 0 := (hAdjG 1 0).mpr (Or.inr ⟨rfl, rfl⟩)
    have h12 : G.Adj 1 2 := (hAdjG 1 2).mpr (Or.inl (by decide))
    have h0 : (cayleyDigraphZMod 4 (Γ_lit : Set (ZMod 4))).Adj (φ 1) (φ 0) :=
      φ.map_rel h10
    have h2 : (cayleyDigraphZMod 4 (Γ_lit : Set (ZMod 4))).Adj (φ 1) (φ 2) :=
      φ.map_rel h12
    have hΓ' : ∀ x : ZMod 4, x ∈ Γ_lit ↔ x = 1 := fun x ↦ by rw [hΓ, Finset.mem_singleton]
    have h0_mem := (cayleyDigraphZMod_adj 4 (Γ_lit : Set (ZMod 4)) (φ 1) (φ 0)).mp h0
    have h2_mem := (cayleyDigraphZMod_adj 4 (Γ_lit : Set (ZMod 4)) (φ 1) (φ 2)).mp h2
    have h0' : (((φ 0).1 : ZMod 4) - ((φ 1).1 : ZMod 4)) = 1 := (hΓ' _).mp h0_mem
    have h2' : (((φ 2).1 : ZMod 4) - ((φ 1).1 : ZMod 4)) = 1 := (hΓ' _).mp h2_mem
    have hEq : ((φ 0).1 : ZMod 4) = ((φ 2).1 : ZMod 4) := by
      linear_combination h0' - h2'
    have hfin : (φ 0 : Fin 4) = φ 2 := Fin.ext <| by
      have hv := congrArg ZMod.val hEq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (φ 0).isLt, Nat.mod_eq_of_lt (φ 2).isLt] using hv
    exact absurd (hbij.injective hfin) (by decide)
  exact ⟨hG_eq, hunit, hham, hΓ, hnotAdj, hnoBij⟩

end Step3

/-! ### 3. Extensions, Counterexample to Simple Unweighted Extensions, and Algorithm 1 -/

section Algorithm1

private def nonDiagFin2Digraph : Digraph (Fin 2) where
  Adj i j := ¬ (i = 1 ∧ j = 0)

/-- Sharpness counterexample alongside Remark (L360–L363): an arbitrary (even invertible) digraph
need not admit a simple unweighted `IsNonsingularExtension` (`0-1` adjacency and diagonalizable),
whereas adding weighted/multi-edge entries via `weightedPseudoPermMatrix` always yields an
invertible matrix extension. -/
theorem exists_digraph_no_simple_isNonsingularExtension :
    ∃ G : Digraph (Fin 2),
      IsUnit (G.adjMatrix ℂ) ∧ ¬ ∃ G_e : Digraph (Fin 2), IsNonsingularExtension G G_e := by
  classical
  let G := nonDiagFin2Digraph
  have hMG : G.adjMatrix ℂ = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (0 : ℂ) else 1 := by
    ext i j
    rw [Digraph.adjMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [G, nonDiagFin2Digraph]
  have hunit : IsUnit (G.adjMatrix ℂ) := by
    rw [Matrix.isUnit_iff_isUnit_det, hMG, Matrix.det_fin_two]
    norm_num
  refine ⟨G, hunit, ?_⟩
  rintro ⟨G_e, hGe⟩
  rw [isNonsingularExtension_iff] at hGe
  obtain ⟨hle, hns⟩ := hGe
  by_cases h10 : G_e.Adj 1 0
  · have htop : G_e.adjMatrix ℂ = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ) := by
      ext i j
      rw [Digraph.adjMatrix_apply]
      fin_cases i <;> fin_cases j
      · exact ite_eq_left (hle (by simp [G, nonDiagFin2Digraph]))
      · exact ite_eq_left (hle (by simp [G, nonDiagFin2Digraph]))
      · exact ite_eq_left h10
      · exact ite_eq_left (hle (by simp [G, nonDiagFin2Digraph]))
    have hdet0 : (G_e.adjMatrix ℂ).det = 0 := by
      rw [htop, Matrix.det_fin_two]
      norm_num
    have hunitGe : IsUnit (G_e.adjMatrix ℂ) := hns.isDiagonalizable_and_isUnit.2
    rw [Matrix.isUnit_iff_isUnit_det, hdet0] at hunitGe
    exact one_ne_zero (isUnit_zero_iff.mp hunitGe).symm
  · have hGe_eq : G_e = G := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact ⟨fun _ ↦ by simp [G, nonDiagFin2Digraph], fun h ↦ hle h⟩
      · exact ⟨fun _ ↦ by simp [G, nonDiagFin2Digraph], fun h ↦ hle h⟩
      · exact ⟨fun h ↦ absurd h h10, fun h ↦ absurd ⟨rfl, rfl⟩ h⟩
      · exact ⟨fun _ ↦ by simp [G, nonDiagFin2Digraph], fun h ↦ hle h⟩
    have hdiag : PaperLib.Matrix.IsDiagonalizable (G.adjMatrix ℂ) :=
      hGe_eq ▸ hns.isDiagonalizable_and_isUnit.1
    have hnilp_diag :
        PaperLib.Matrix.IsDiagonalizable
          (G.adjMatrix ℂ - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      (PaperLib.Matrix.isDiagonalizable_sub_smul_one_iff (G.adjMatrix ℂ) 1).mpr hdiag
    have hN_sq : (G.adjMatrix ℂ - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 0 := by
      rw [sq]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [hMG]
    have hN0 : G.adjMatrix ℂ - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
      hnilp_diag.eq_zero_of_isNilpotent ⟨2, hN_sq⟩
    have h01 := congrFun (congrFun hN0 0) 1
    simp [hMG] at h01

/-- Matrix `A_inv = A + Q` constructed in Algorithm 1 (`\label{Enveloping Graphs}`, L407). -/
noncomputable def algorithm1Matrix {N : ℕ} (G : Digraph (Fin N)) (R C : Finset (Fin N))
    (e : R ≃ C) : Matrix (Fin N) (Fin N) ℂ :=
  G.adjMatrix ℂ + pseudoPermMatrix ℂ e

lemma algorithm1Matrix_def {N : ℕ} (G : Digraph (Fin N)) (R C : Finset (Fin N)) (e : R ≃ C) :
    algorithm1Matrix G R C e = G.adjMatrix ℂ + pseudoPermMatrix ℂ e := by
  rfl

@[simp]
theorem algorithm1Matrix_apply {N : ℕ} (G : Digraph (Fin N)) (R C : Finset (Fin N)) (e : R ≃ C)
    (i j : Fin N) :
    algorithm1Matrix G R C e i j = G.adjMatrix ℂ i j + pseudoPermMatrix ℂ e i j := by
  rfl

/-- Every choice `(R, C, e)` from dependency lists produces an invertible matrix
`algorithm1Matrix G R C e` (Algorithm 1, L404–L407). -/
theorem isUnit_algorithm1Matrix {N : ℕ} {G : Digraph (Fin N)} {R C : Finset (Fin N)}
    (hR : IsRowDepList (G.adjMatrix ℂ) R) (hC : IsColDepList (G.adjMatrix ℂ) C) (e : R ≃ C) :
    IsUnit (algorithm1Matrix G R C e) :=
  isUnit_add_pseudoPermMatrix hR hC e

/-- The perturbation `algorithm1Matrix G R C e - G.adjMatrix ℂ` satisfies
`IsPseudoPermutation R C`. -/
theorem isPseudoPermutation_algorithm1Matrix_sub {N : ℕ} (G : Digraph (Fin N))
    {R C : Finset (Fin N)} (e : R ≃ C) :
    IsPseudoPermutation R C (algorithm1Matrix G R C e - G.adjMatrix ℂ) := by
  simpa [algorithm1Matrix_def] using isPseudoPermutation_pseudoPermMatrix (K := ℂ) e

/-- Every `IsPseudoPermutation R C Q` yields `G.adjMatrix ℂ + Q = algorithm1Matrix G R C e`
for a bijection `e : R ≃ C`. -/
theorem exists_algorithm1Matrix_of_isPseudoPermutation {N : ℕ} (G : Digraph (Fin N))
    {R C : Finset (Fin N)} {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : IsPseudoPermutation R C Q) :
    ∃ e : R ≃ C, G.adjMatrix ℂ + Q = algorithm1Matrix G R C e := by
  obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
  exact ⟨e, rfl⟩

/-- Combinatorial identity for Eq. (`\label{total}`, L382): `TotalInvCount G` equals the number of
all dependency-list pseudo-permutation triples `(R, C, e)`. -/
theorem totalInvCount_eq_card_triples {N : ℕ} (G : Digraph (Fin N)) :
    TotalInvCount G =
      Nat.card
        (Σ (R : {R : Finset (Fin N) // IsRowDepList (G.adjMatrix ℂ) R})
           (C : {C : Finset (Fin N) // IsColDepList (G.adjMatrix ℂ) C}),
          ↥R.1 ≃ ↥C.1) := by
  classical
  rw [TotalInvCount_def, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hconst : ∀ (R : {R : Finset (Fin N) // IsRowDepList (G.adjMatrix ℂ) R})
      (C : {C : Finset (Fin N) // IsColDepList (G.adjMatrix ℂ) C}),
      Fintype.card (↥R.1 ≃ ↥C.1) = Nat.factorial (N - (G.adjMatrix ℂ).rank) := by
    intro R C
    exact card_pseudoPermEquiv (isRowDepList_iff.mp R.2).1 (isColDepList_iff.mp C.2).1
  simp_rw [Fintype.card_sigma, hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hRow : Fintype.card {R : Finset (Fin N) // IsRowDepList (G.adjMatrix ℂ) R} =
      (Finset.univ.filter (IsRowDepList (G.adjMatrix ℂ))).card := by
    convert Fintype.card_subtype (IsRowDepList (G.adjMatrix ℂ))
  have hCol : Fintype.card {C : Finset (Fin N) // IsColDepList (G.adjMatrix ℂ) C} =
      (Finset.univ.filter (IsColDepList (G.adjMatrix ℂ))).card := by
    convert Fintype.card_subtype (IsColDepList (G.adjMatrix ℂ))
  rw [hRow, hCol]
  ring

/-- Combinatorial identity for Eq. (`\label{total}`, L382) directly in terms of
`IsPseudoPermutation`: `TotalInvCount G` equals the cardinality of triples `(R, C, Q)`. -/
theorem totalInvCount_eq_card_isPseudoPermutation_triples {N : ℕ} (G : Digraph (Fin N)) :
    TotalInvCount G =
      Nat.card
        (Σ (R : {R : Finset (Fin N) // IsRowDepList (G.adjMatrix ℂ) R})
           (C : {C : Finset (Fin N) // IsColDepList (G.adjMatrix ℂ) C}),
          {Q : Matrix (Fin N) (Fin N) ℂ // IsPseudoPermutation R.1 C.1 Q}) := by
  rw [totalInvCount_eq_card_triples]
  let fiber : ∀ (R : {R : Finset (Fin N) // IsRowDepList (G.adjMatrix ℂ) R})
      (C : {C : Finset (Fin N) // IsColDepList (G.adjMatrix ℂ) C}),
      (↥R.1 ≃ ↥C.1) ≃ {Q : Matrix (Fin N) (Fin N) ℂ // IsPseudoPermutation R.1 C.1 Q} :=
    fun _ _ ↦ Equiv.ofBijective
      (fun e ↦ ⟨pseudoPermMatrix ℂ e, isPseudoPermutation_pseudoPermMatrix e⟩)
      ⟨fun _ _ h ↦ pseudoPermMatrix_injective ℂ (congrArg Subtype.val h),
       fun ⟨_, hQ⟩ ↦ by
         obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
         exact ⟨e, rfl⟩⟩
  exact Nat.card_congr
    (Equiv.sigmaCongrRight fun R ↦ Equiv.sigmaCongrRight fun C ↦ fiber R C)

/-- Every finite digraph `G` has `1 ≤ TotalInvCount G` (so Algorithm 1 always finds at least one
non-singular extension matrix). -/
theorem one_le_totalInvCount {N : ℕ} (G : Digraph (Fin N)) : 1 ≤ TotalInvCount G := by
  classical
  rw [totalInvCount_eq_card_triples]
  obtain ⟨R, hR⟩ := exists_isRowDepList (G.adjMatrix ℂ)
  obtain ⟨C, hC⟩ := exists_isColDepList (G.adjMatrix ℂ)
  have hcard : R.card = C.card := by
    rw [(isRowDepList_iff.mp hR).1, (isColDepList_iff.mp hC).1]
  have hne : Nonempty
      (Σ (R' : {R : Finset (Fin N) // IsRowDepList (G.adjMatrix ℂ) R})
         (C' : {C : Finset (Fin N) // IsColDepList (G.adjMatrix ℂ) C}),
        ↥R'.1 ≃ ↥C'.1) :=
    ⟨⟨⟨R, hR⟩, ⟨C, hC⟩, Fintype.equivOfCardEq (by simp [hcard])⟩⟩
  exact Nat.card_pos

private lemma diag_nz_of_isUnit_conj {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hunit : IsUnit M) (Vmat : (Matrix (Fin N) (Fin N) ℂ)ˣ) (d : Fin N → ℂ)
    (hV : M = (Vmat : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
      (↑Vmat⁻¹ : Matrix (Fin N) (Fin N) ℂ)) :
    ∀ i : Fin N, d i ≠ 0 := by
  have hdiag_eq : Matrix.diagonal d =
      (↑Vmat⁻¹ : Matrix (Fin N) (Fin N) ℂ) * M * (Vmat : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hV]
    simp [Matrix.mul_assoc]
  have hd_unit : IsUnit (Matrix.diagonal d) := by
    rw [hdiag_eq]
    exact (Vmat⁻¹.isUnit.mul hunit).mul Vmat.isUnit
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff] at hd_unit
  exact fun i ↦ hd_unit i (Finset.mem_univ i)

/-- Soundness of Algorithm 1 for non-singular extensions: when `e` avoids existing arcs of `G` and
`algorithm1Matrix G R C e` is diagonalizable, `supportDigraph (algorithm1Matrix G R C e)` is a
non-singular extension of `G`. -/
theorem isNonsingularExtension_of_algorithm1 {N : ℕ} {G : Digraph (Fin N)}
    {R C : Finset (Fin N)} (hR : IsRowDepList (G.adjMatrix ℂ) R)
    (hC : IsColDepList (G.adjMatrix ℂ) C) (e : R ≃ C)
    (havoid : ∀ i : R, ¬ G.Adj i.1 (e i).1)
    (hdiag : PaperLib.Matrix.IsDiagonalizable (algorithm1Matrix G R C e)) :
    IsNonsingularExtension G (supportDigraph (algorithm1Matrix G R C e)) := by
  rw [isNonsingularExtension_iff]
  refine ⟨le_supportDigraph_add_pseudoPermMatrix G e, ?_⟩
  rw [isNonsingularDigraph_iff]
  obtain ⟨Vmat, d, hV⟩ := (PaperLib.Matrix.isDiagonalizable_iff _).mp hdiag
  have hAeq := adjMatrix_supportDigraph_add_pseudoPermMatrix_eq G e havoid
  have hV' : algorithm1Matrix G R C e =
      (Vmat : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
        (↑Vmat⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by
    calc algorithm1Matrix G R C e
        = (Vmat : Matrix (Fin N) (Fin N) ℂ) *
            ((↑Vmat⁻¹ : Matrix (Fin N) (Fin N) ℂ) * algorithm1Matrix G R C e *
              (Vmat : Matrix (Fin N) (Fin N) ℂ)) *
            (↑Vmat⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hV]
  exact ⟨Vmat, d, hAeq.trans hV',
    diag_nz_of_isUnit_conj (isUnit_algorithm1Matrix hR hC e) Vmat d hV'⟩

/-- Soundness of Algorithm 1 for admissible extensions (L408–L409): when `e` avoids existing arcs
of `G` and `algorithm1Matrix G R C e` diagonalizes with distinct eigenvalues `d`,
`supportDigraph (algorithm1Matrix G R C e)` is an admissible extension of `G`. -/
theorem isAdmissibleExtension_of_algorithm1 {N : ℕ} {G : Digraph (Fin N)}
    {R C : Finset (Fin N)} (hR : IsRowDepList (G.adjMatrix ℂ) R)
    (hC : IsColDepList (G.adjMatrix ℂ) C) (e : R ≃ C)
    (havoid : ∀ i : R, ¬ G.Adj i.1 (e i).1)
    (hdiag : ∃ (Vmat : (Matrix (Fin N) (Fin N) ℂ)ˣ) (d : Fin N → ℂ),
      algorithm1Matrix G R C e =
        (Vmat : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
          (↑Vmat⁻¹ : Matrix (Fin N) (Fin N) ℂ) ∧
        Function.Injective d) :
    IsAdmissibleExtension G (supportDigraph (algorithm1Matrix G R C e)) := by
  rw [isAdmissibleExtension_iff]
  refine ⟨le_supportDigraph_add_pseudoPermMatrix G e, ?_⟩
  rw [isAdmissibleDigraph_iff]
  obtain ⟨Vmat, d, hV, hd_inj⟩ := hdiag
  exact ⟨Vmat, d, (adjMatrix_supportDigraph_add_pseudoPermMatrix_eq G e havoid).trans hV,
    diag_nz_of_isUnit_conj (isUnit_algorithm1Matrix hR hC e) Vmat d hV, hd_inj⟩

/-- Soundness of Algorithm 1 stated directly for any `IsPseudoPermutation R C Q` avoiding arcs
of `G`. -/
theorem isNonsingularExtension_of_isPseudoPermutation {N : ℕ} {G : Digraph (Fin N)}
    {R C : Finset (Fin N)} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hR : IsRowDepList (G.adjMatrix ℂ) R) (hC : IsColDepList (G.adjMatrix ℂ) C)
    (hQ : IsPseudoPermutation R C Q) (havoid : ∀ i j : Fin N, Q i j ≠ 0 → ¬ G.Adj i j)
    (hdiag : PaperLib.Matrix.IsDiagonalizable (G.adjMatrix ℂ + Q)) :
    IsNonsingularExtension G (supportDigraph (G.adjMatrix ℂ + Q)) := by
  obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
  exact isNonsingularExtension_of_algorithm1 hR hC e
    (fun i hadj ↦ havoid i.1 (e i).1 (by simp [i.2]) hadj) hdiag

/-- Admissible-extension soundness of Algorithm 1 stated directly for any
`IsPseudoPermutation R C Q`. -/
theorem isAdmissibleExtension_of_isPseudoPermutation {N : ℕ} {G : Digraph (Fin N)}
    {R C : Finset (Fin N)} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hR : IsRowDepList (G.adjMatrix ℂ) R) (hC : IsColDepList (G.adjMatrix ℂ) C)
    (hQ : IsPseudoPermutation R C Q) (havoid : ∀ i j : Fin N, Q i j ≠ 0 → ¬ G.Adj i j)
    (hdiag : ∃ (Vmat : (Matrix (Fin N) (Fin N) ℂ)ˣ) (d : Fin N → ℂ),
      G.adjMatrix ℂ + Q =
        (Vmat : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
          (↑Vmat⁻¹ : Matrix (Fin N) (Fin N) ℂ) ∧
        Function.Injective d) :
    IsAdmissibleExtension G (supportDigraph (G.adjMatrix ℂ + Q)) := by
  obtain ⟨e, rfl⟩ := isPseudoPermutation_iff_exists_pseudoPermMatrix.mp hQ
  exact isAdmissibleExtension_of_algorithm1 hR hC e
    (fun i hadj ↦ havoid i.1 (e i).1 (by simp [i.2]) hadj) hdiag

private lemma fin_natCast_eq_finEquiv (N : ℕ) [NeZero N] (x : Fin N) :
    (x : ZMod N) = ZMod.finEquiv N x := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

private lemma fin_sub_eq_one_iff_zmod (N : ℕ) [NeZero N] (i j : Fin N) :
    j - i = (1 : Fin N) ↔ ((j : ZMod N) - (i : ZMod N)) = 1 := by
  rw [fin_natCast_eq_finEquiv N i, fin_natCast_eq_finEquiv N j, ← map_sub,
    ← map_one (ZMod.finEquiv N)]
  exact (ZMod.finEquiv N).injective.eq_iff.symm

/-- For every `N ≥ 1`, `cayleyDigraphZMod N {1}` is an admissible extension of `lineDigraph N`
(diagonalized by `invNormDFT N` with distinct eigenvalues `exp(2πi k / N)`). -/
theorem exists_isAdmissibleExtension_lineDigraph (N : ℕ) [NeZero N] :
    ∃ G_e : Digraph (Fin N),
      IsAdmissibleExtension (lineDigraph N) G_e ∧
        G_e = cayleyDigraphZMod N ({(1 : ZMod N)} : Set (ZMod N)) := by
  classical
  refine ⟨cayleyDigraphZMod N ({(1 : ZMod N)} : Set (ZMod N)), ?_, rfl⟩
  rw [isAdmissibleExtension_iff]
  refine ⟨?_, ?_⟩
  · intro i j hij
    rw [lineDigraph_adj] at hij
    rw [cayleyDigraphZMod_adj, Set.mem_singleton_iff, hij, Nat.cast_add, Nat.cast_one]
    ring
  · have hAeq : (cayleyDigraphZMod N ({(1 : ZMod N)} : Set (ZMod N))).adjMatrix ℂ =
        cyclicBackwardShiftMatrix N := by
      ext i j
      simp only [Digraph.adjMatrix_apply, cayleyDigraphZMod_adj, cyclicBackwardShiftMatrix_apply,
        Set.mem_singleton_iff, fin_sub_eq_one_iff_zmod]
    have hleft : normDFT N * invNormDFT N = 1 := by
      rw [normDFT_def, invNormDFT_def]
      exact Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup N)
    have hright : invNormDFT N * normDFT N = 1 := by
      rw [normDFT_def, invNormDFT_def]
      exact Matrix.dftMatrix_conjTranspose_mul_self N
    let Vmat : (Matrix (Fin N) (Fin N) ℂ)ˣ := ⟨invNormDFT N, normDFT N, hright, hleft⟩
    let d : Fin N → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hmul : cyclicBackwardShiftMatrix N * invNormDFT N =
        invNormDFT N * Matrix.diagonal d := by
      ext r k
      have hpow_entry : ∀ i : Fin N,
          invNormDFT N i k = ((Real.sqrt N : ℂ)⁻¹) * (d k) ^ (i : ℕ) := by
        intro i
        rw [invNormDFT_apply]
        congr 1
        dsimp only [d]
        rw [← Complex.exp_nat_mul]
        congr 1
        ring
      have hpowN : (d k) ^ N = 1 := by
        dsimp only [d]
        rw [← Complex.exp_nat_mul,
          show (N : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) =
            (((k : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            push_cast
            field_simp [hNne]]
        exact Complex.exp_int_mul_two_pi_mul_I k
      have heig := congrFun (Matrix.rowCirculant_mulVec_pow hpowN
        (Pi.single (1 : Fin N) (1 : ℂ))) r
      have heval : (Matrix.circulantPoly (Pi.single (1 : Fin N) (1 : ℂ))).eval (d k) = d k := by
        rw [Matrix.eval_circulantPoly]
        rw [Finset.sum_eq_single (1 : Fin N)]
        · rw [Pi.single_eq_same, one_mul]
          rcases eq_or_ne N 1 with rfl | hN1
          · have hk0 : k = 0 := Subsingleton.elim k 0
            simp [hk0, d]
          · have hNgt : 1 < N := Nat.lt_of_le_of_ne (NeZero.pos N) hN1.symm
            have h1val : ((1 : Fin N) : ℕ) = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt hNgt]
            rw [h1val, pow_one]
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [heval] at heig
      calc (cyclicBackwardShiftMatrix N * invNormDFT N) r k
          = ∑ j : Fin N, cyclicBackwardShiftMatrix N r j * invNormDFT N j k := by
            rw [Matrix.mul_apply]
        _ = ∑ j : Fin N, cyclicBackwardShiftMatrix N r j *
              (((Real.sqrt N : ℂ)⁻¹) * (d k) ^ (j : ℕ)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hpow_entry j]
        _ = ((Real.sqrt N : ℂ)⁻¹) *
              ∑ j : Fin N, cyclicBackwardShiftMatrix N r j * (d k) ^ (j : ℕ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ((Real.sqrt N : ℂ)⁻¹) *
              (Matrix.rowCirculant (Pi.single (1 : Fin N) (1 : ℂ)) *ᵥ
                (fun j : Fin N ↦ (d k) ^ (j : ℕ))) r := by
            rw [cyclicBackwardShiftMatrix_def]
            rfl
        _ = ((Real.sqrt N : ℂ)⁻¹) * (d k * (d k) ^ (r : ℕ)) := by
            rw [heig]
            simp [Pi.smul_apply, smul_eq_mul]
        _ = invNormDFT N r k * d k := by
            rw [hpow_entry r]
            ring
        _ = (invNormDFT N * Matrix.diagonal d) r k := by
            rw [Matrix.mul_diagonal]
    have hdiag_eq : (cayleyDigraphZMod N ({(1 : ZMod N)} : Set (ZMod N))).adjMatrix ℂ =
        (Vmat : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
          (↑Vmat⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by
      rw [hAeq]
      change cyclicBackwardShiftMatrix N = invNormDFT N * Matrix.diagonal d * normDFT N
      rw [← hmul, Matrix.mul_assoc, hright, Matrix.mul_one]
    have hd_nz : ∀ k : Fin N, d k ≠ 0 := fun k ↦ Complex.exp_ne_zero _
    have hd_inj : Function.Injective d := by
      intro k₁ k₂ heq
      dsimp only [d] at heq
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℂ) /
          (N : ℂ)) = 1 := by
        have hsub : 2 * Real.pi * Complex.I * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℂ) / (N : ℂ) =
            2 * Real.pi * Complex.I * (k₁ : ℂ) / (N : ℂ) -
            2 * Real.pi * Complex.I * (k₂ : ℂ) / (N : ℂ) := by
          push_cast
          ring
        rw [hsub, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hkm : (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℂ) / (N : ℂ) = (m : ℂ) :=
        mul_left_cancel₀ h2piI (by linear_combination hm)
      have hdiv : ((k₁ : ℤ) - (k₂ : ℤ)) = (N : ℤ) * m := by
        exact_mod_cast (show (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℂ) = (N : ℂ) * (m : ℂ) by
          rw [← hkm]
          field_simp [hNne])
      have hm0 : m = 0 := by nlinarith [Int.ofNat_lt.mpr k₁.2, Int.ofNat_lt.mpr k₂.2]
      rw [hm0, mul_zero] at hdiv
      exact Fin.ext (by omega)
    exact (isAdmissibleDigraph_iff).mpr ⟨Vmat, d, hdiag_eq, hd_nz, hd_inj⟩

end Algorithm1

end Papers.arxiv_2407_19934

end
