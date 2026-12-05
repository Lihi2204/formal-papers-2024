module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10996.HeawoodAndPetersen

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Layer Decomposition, Petersen Case, and Distance-$2$ Hubs Around a $5$-Cycle

This module develops the structural layer decomposition `(fiveCycleC, fiveCycleA, fiveCycleU,
fiveCycleD)` around an induced $5$-cycle `v : Fin 5 → V` in a finite connected $\{C_3, C_4, P_8\}$-
free simple graph $G$ with $\delta(G) \ge 3$ under standard Lean axioms, proves the `D = ∅`
classification (`nonempty_iso_petersenGraph_of_emptyD`), and establishes that when `D ≠ ∅`, `D` is
an independent set in which every vertex has degree $3$ and hits `{A_i, A_{i+1}, A_{i+3}}` for some
cyclic index `i` (`fiveCycleD_hub_pattern`).

## Main declarations

- `fiveCycleC`, `fiveCycleA`, `fiveCycleU`, `fiveCycleD` and their membership/symmetry API.
- `nonempty_iso_petersenGraph_of_emptyD`.
- `fiveCycleD_indep`, `fiveCycle_mem_U_or_D`, `fiveCycleD_consec_unique_left`,
  `fiveCycleD_hub_pattern`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`), Section 1.1 (`main.tex` lines
  602–607), Theorem A (`\label{Thm-P8-free}`, Chudnovsky and Stacho): base $5$-cycle layer
  decomposition, the `D = ∅` Petersen subcase, and distance-$2$ hub neighborhood structure.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### Layer decomposition `(C, A, U, D)` and $5$-cycle symmetries -/

section LayerHelpers

/-- Vertex set `Set.range v` of a $5$-cycle `v : Fin 5 → V`. -/
def fiveCycleC {V : Type*} (v : Fin 5 → V) : Set V := Set.range v

/-- Definitional equality for `fiveCycleC`. -/
theorem fiveCycleC_def {V : Type*} (v : Fin 5 → V) :
    fiveCycleC v = Set.range v := by rfl

/-- Membership in `fiveCycleC v` unfolds to existence of a cycle index `k : Fin 5`. -/
@[simp, grind =]
theorem mem_fiveCycleC {V : Type*} {v : Fin 5 → V} {x : V} :
    x ∈ fiveCycleC v ↔ ∃ k : Fin 5, v k = x := by rfl

/-- External neighbor layer `N_G(v i) \ C` attached to vertex `v i` of a $5$-cycle `v`. -/
def fiveCycleA {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V) (i : Fin 5) : Set V :=
  G.neighborSet (v i) \ fiveCycleC v

/-- Definitional equality for `fiveCycleA`. -/
theorem fiveCycleA_def {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V) (i : Fin 5) :
    fiveCycleA G v i = G.neighborSet (v i) \ fiveCycleC v := by rfl

/-- Membership in `fiveCycleA G v i` means adjacency to `v i` outside `fiveCycleC v`. -/
@[simp, grind =]
theorem mem_fiveCycleA {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V} {i : Fin 5} {x : V} :
    x ∈ fiveCycleA G v i ↔ G.Adj (v i) x ∧ x ∉ fiveCycleC v := by rfl

/-- Every vertex of `fiveCycleA G v i` is adjacent to `v i`. -/
theorem adj_of_mem_fiveCycleA {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V} {i : Fin 5}
    {x : V} (hx : x ∈ fiveCycleA G v i) : G.Adj (v i) x := hx.1

/-- Every vertex of `fiveCycleA G v i` lies outside `fiveCycleC v`. -/
theorem not_mem_fiveCycleC_of_mem_fiveCycleA {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    {i : Fin 5} {x : V} (hx : x ∈ fiveCycleA G v i) : x ∉ fiveCycleC v := hx.2

/-- Union `⋃ i, fiveCycleA G v i` of all external neighbor layers of a $5$-cycle `v`. -/
def fiveCycleU {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V) : Set V :=
  ⋃ i : Fin 5, fiveCycleA G v i

/-- Definitional equality for `fiveCycleU`. -/
theorem fiveCycleU_def {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V) :
    fiveCycleU G v = ⋃ i : Fin 5, fiveCycleA G v i := by rfl

/-- Membership in `fiveCycleU G v` unfolds to membership in some layer `fiveCycleA G v i`. -/
@[simp, grind =]
theorem mem_fiveCycleU {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V} {x : V} :
    x ∈ fiveCycleU G v ↔ ∃ i : Fin 5, x ∈ fiveCycleA G v i := Set.mem_iUnion

/-- Set `(C ∪ U)ᶜ` of vertices at distance at least $2$ from every vertex of the $5$-cycle `v`. -/
def fiveCycleD {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V) : Set V :=
  (fiveCycleC v ∪ fiveCycleU G v)ᶜ

/-- Definitional equality for `fiveCycleD`. -/
theorem fiveCycleD_def {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V) :
    fiveCycleD G v = (fiveCycleC v ∪ fiveCycleU G v)ᶜ := by rfl

/-- Membership in `fiveCycleD G v` means lying outside both `fiveCycleC v` and `fiveCycleU G v`. -/
@[simp, grind =]
theorem mem_fiveCycleD {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V} {x : V} :
    x ∈ fiveCycleD G v ↔ ¬ (x ∈ fiveCycleC v ∨ x ∈ fiveCycleU G v) := by rfl

/-- Cyclic index shift preserves injectivity of a $5$-cycle enumeration. -/
theorem fiveCycle_shift_inj {V : Type*} {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (s : Fin 5) : Function.Injective (fun k : Fin 5 ↦ v (s + k)) :=
  fun _ _ h ↦ add_left_cancel (hv_inj h)

/-- Cyclic index shift preserves the induced $5$-cycle adjacency characterization. -/
theorem fiveCycle_shift_adj {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1) (s : Fin 5) :
    ∀ a b : Fin 5, G.Adj (v (s + a)) (v (s + b)) ↔ b = a + 1 ∨ b = a - 1 := by
  intro a b
  rw [hv_adj]
  have hfin : ∀ s a b : Fin 5,
      (s + b = (s + a) + 1 ∨ s + b = (s + a) - 1) ↔ (b = a + 1 ∨ b = a - 1) := by decide
  exact hfin s a b

/-- Cyclic index shift leaves `fiveCycleC` invariant. -/
theorem fiveCycleC_shift {V : Type*} (v : Fin 5 → V) (s : Fin 5) :
    fiveCycleC (fun k ↦ v (s + k)) = fiveCycleC v := by
  ext x; simp only [fiveCycleC, Set.mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨s + k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k - s, by simpa [add_sub_cancel] using hk⟩⟩

/-- Cyclic index shift shifts the layer index of `fiveCycleA`. -/
theorem fiveCycleA_shift {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V) (s k : Fin 5) :
    fiveCycleA G (fun j ↦ v (s + j)) k = fiveCycleA G v (s + k) := by
  simp only [fiveCycleA, fiveCycleC_shift]

/-- Transport membership in `fiveCycleA` along a cyclic shift when `s + k = m`. -/
theorem mem_fiveCycleA_shift_of_eq {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    {s k m : Fin 5} {x : V} (h : s + k = m) (hx : x ∈ fiveCycleA G v m) :
    x ∈ fiveCycleA G (fun j ↦ v (s + j)) k := by
  rw [fiveCycleA_shift, h]
  exact hx

/-- Cyclic index shift leaves `fiveCycleD` invariant. -/
theorem fiveCycleD_shift {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V) (s : Fin 5) :
    fiveCycleD G (fun k ↦ v (s + k)) = fiveCycleD G v := by
  have hU : fiveCycleU G (fun k ↦ v (s + k)) = fiveCycleU G v := by
    ext x; simp only [fiveCycleU, Set.mem_iUnion, fiveCycleA_shift]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨s + k, hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨k - s, by simpa [add_sub_cancel] using hk⟩⟩
  simp only [fiveCycleD, fiveCycleC_shift, hU]

/-- Reflection `k ↦ s - k` preserves injectivity of a $5$-cycle enumeration. -/
theorem fiveCycle_reflect_inj {V : Type*} {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (s : Fin 5) : Function.Injective (fun k : Fin 5 ↦ v (s - k)) :=
  fun _ _ h ↦ sub_right_inj.mp (hv_inj h)

/-- Reflection `k ↦ s - k` preserves the induced $5$-cycle adjacency characterization. -/
theorem fiveCycle_reflect_adj {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1) (s : Fin 5) :
    ∀ a b : Fin 5, G.Adj (v (s - a)) (v (s - b)) ↔ b = a + 1 ∨ b = a - 1 := by
  intro a b
  rw [hv_adj]
  have hfin : ∀ s a b : Fin 5,
      (s - b = (s - a) + 1 ∨ s - b = (s - a) - 1) ↔ (b = a + 1 ∨ b = a - 1) := by decide
  exact hfin s a b

/-- Reflection `k ↦ s - k` leaves `fiveCycleC` invariant. -/
theorem fiveCycleC_reflect {V : Type*} (v : Fin 5 → V) (s : Fin 5) :
    fiveCycleC (fun k ↦ v (s - k)) = fiveCycleC v := by
  ext x; simp only [fiveCycleC, Set.mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨s - k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨s - k, by simpa [sub_sub_self] using hk⟩⟩

/-- Reflection `k ↦ s - k` reflects the layer index of `fiveCycleA`. -/
theorem fiveCycleA_reflect {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V) (s k : Fin 5) :
    fiveCycleA G (fun j ↦ v (s - j)) k = fiveCycleA G v (s - k) := by
  simp only [fiveCycleA, fiveCycleC_reflect]

/-- Transport membership in `fiveCycleA` along a reflection when `s - k = m`. -/
theorem mem_fiveCycleA_reflect_of_eq {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    {s k m : Fin 5} {x : V} (h : s - k = m) (hx : x ∈ fiveCycleA G v m) :
    x ∈ fiveCycleA G (fun j ↦ v (s - j)) k := by
  rw [fiveCycleA_reflect, h]
  exact hx

/-- Reflection `k ↦ s - k` leaves `fiveCycleD` invariant. -/
theorem fiveCycleD_reflect {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V) (s : Fin 5) :
    fiveCycleD G (fun k ↦ v (s - k)) = fiveCycleD G v := by
  have hU : fiveCycleU G (fun k ↦ v (s - k)) = fiveCycleU G v := by
    ext x; simp only [fiveCycleU, Set.mem_iUnion, fiveCycleA_reflect]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨s - k, hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨s - k, by simpa [sub_sub_self] using hk⟩⟩
  simp only [fiveCycleD, fiveCycleC_reflect, hU]

private lemma fiveCycle_ext_unique {V : Type*} {G : SimpleGraph V} (hc34 : IsC3C4Free G)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {x : V} (hx : x ∉ fiveCycleC v) {i j : Fin 5}
    (hi : G.Adj x (v i)) (hj : G.Adj x (v j)) : i = j := by
  by_contra hij
  have hx_ne : ∀ k : Fin 5, x ≠ v k := fun k h ↦ hx ⟨k, h.symm⟩
  have hcases : ∀ a b : Fin 5,
      a ≠ b → b = a + 1 ∨ b = a - 1 ∨ b = a + 2 ∨ b = a - 2 := by decide
  rcases hcases i j hij with rfl | rfl | rfl | rfl
  · exact hc34.not_adj_of_adj_adj hi ((hv_adj i (i + 1)).mpr (Or.inl rfl)) hj
  · exact hc34.not_adj_of_adj_adj hi ((hv_adj i (i - 1)).mpr (Or.inr rfl)) hj
  · exact hc34.not_adj_of_common_neighbors (hx_ne (i + 1))
      (hv_inj.ne (by fin_cases i <;> decide)) hi hj
      ((hv_adj (i + 1) i).mpr (Or.inr (by fin_cases i <;> decide)))
      ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)))
  · exact hc34.not_adj_of_common_neighbors (hx_ne (i - 1))
      (hv_inj.ne (by fin_cases i <;> decide)) hi hj
      ((hv_adj (i - 1) i).mpr (Or.inl (by fin_cases i <;> decide)))
      ((hv_adj (i - 1) (i - 2)).mpr (Or.inr (by fin_cases i <;> decide)))

/-- No vertex of `fiveCycleA G v i` equals any cycle vertex `v k`. -/
theorem mem_fiveCycleA_nonC {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    {i : Fin 5} {x : V} (hx : x ∈ fiveCycleA G v i) (k : Fin 5) : x ≠ v k :=
  fun h ↦ hx.2 ⟨k, h.symm⟩

/-- In a $\{C_3, C_4\}$-free graph, a vertex in `fiveCycleA G v i` is non-adjacent to `v j` for
every `j ≠ i`. -/
theorem fiveCycleA_not_adj_v {V : Type*} {G : SimpleGraph V} (hc34 : IsC3C4Free G)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {i j : Fin 5} {x : V} (hx : x ∈ fiveCycleA G v i) (hij : i ≠ j) : ¬ G.Adj x (v j) :=
  fun hxv ↦ hij (fiveCycle_ext_unique hc34 hv_inj hv_adj hx.2 hx.1.symm hxv)

/-- In a $\{C_3, C_4\}$-free graph, the external neighbor layers `fiveCycleA G v i` are pairwise
disjoint. -/
theorem fiveCycleA_disj {V : Type*} {G : SimpleGraph V} (hc34 : IsC3C4Free G)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {i j : Fin 5} {x : V} (hxi : x ∈ fiveCycleA G v i) (hxj : x ∈ fiveCycleA G v j) : i = j :=
  fiveCycle_ext_unique hc34 hv_inj hv_adj hxi.2 hxi.1.symm hxj.1.symm

/-- Each external neighbor layer `fiveCycleA G v i` is an independent set when `G` is
$\{C_3, C_4\}$-free. -/
theorem fiveCycleA_indep {V : Type*} {G : SimpleGraph V} (hc34 : IsC3C4Free G)
    {v : Fin 5 → V} {i : Fin 5} {x y : V}
    (hx : x ∈ fiveCycleA G v i) (hy : y ∈ fiveCycleA G v i) : ¬ G.Adj x y :=
  hc34.not_adj_of_adj_adj hx.1.symm hy.1

/-- Consecutive external neighbor layers `fiveCycleA G v i` and `fiveCycleA G v (i + 1)` have no
edges between them in a $\{C_3, C_4\}$-free graph. -/
theorem fiveCycleA_not_adj_succ {V : Type*} {G : SimpleGraph V} (hc34 : IsC3C4Free G)
    {v : Fin 5 → V} (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {i : Fin 5} {x y : V} (hx : x ∈ fiveCycleA G v i) (hy : y ∈ fiveCycleA G v (i + 1)) :
    ¬ G.Adj x y := fun hxy ↦
  hc34.not_adj_of_common_neighbors (mem_fiveCycleA_nonC hx (i + 1))
    (mem_fiveCycleA_nonC hy i).symm hx.1.symm hxy
    ((hv_adj (i + 1) i).mpr (Or.inr (by fin_cases i <;> decide))) hy.1

/-- Any edge between `fiveCycleA G v i` and `fiveCycleA G v j` in a $\{C_3, C_4\}$-free graph has
index offset `j = i + 2` or `j = i + 3`. -/
theorem fiveCycleA_adj_offset {V : Type*} {G : SimpleGraph V} (hc34 : IsC3C4Free G)
    {v : Fin 5 → V} (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {i j : Fin 5} {x y : V} (hx : x ∈ fiveCycleA G v i) (hy : y ∈ fiveCycleA G v j)
    (hxy : G.Adj x y) : j = i + 2 ∨ j = i + 3 := by
  have hij : i ≠ j := fun h ↦ fiveCycleA_indep hc34 hx (h ▸ hy) hxy
  have h1 : j ≠ i + 1 := fun h ↦ fiveCycleA_not_adj_succ hc34 hv_adj hx (h ▸ hy) hxy
  have h4 : j ≠ i + 4 := fun h ↦ by
    have hi_eq : (i + 4) + 1 = i := by fin_cases i <;> decide
    exact fiveCycleA_not_adj_succ hc34 hv_adj (h ▸ hy) (hi_eq.symm ▸ hx) hxy.symm
  have hfin : ∀ a b : Fin 5, a ≠ b → b ≠ a + 1 → b ≠ a + 4 → b = a + 2 ∨ b = a + 3 := by decide
  exact hfin i j hij h1 h4

/-- Any vertex `w ∉ fiveCycleC v` has at most one neighbor in `fiveCycleA G v j`. -/
theorem fiveCycleA_inter_subsingleton {V : Type*} {G : SimpleGraph V} (hc34 : IsC3C4Free G)
    {v : Fin 5 → V} {w : V} (hw : w ∉ fiveCycleC v) (j : Fin 5) :
    (G.neighborSet w ∩ fiveCycleA G v j).Subsingleton := fun _ hy₁ _ hy₂ ↦
  hc34.eq_of_common_neighbors (fun h ↦ hw ⟨j, h.symm⟩) hy₁.1 hy₂.1 hy₁.2.1 hy₂.2.1

/-- When `3 ≤ G.minDegree`, every external neighbor layer `fiveCycleA G v i` of an induced
$5$-cycle is nonempty. -/
theorem fiveCycleA_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : 3 ≤ G.minDegree) {v : Fin 5 → V}
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1) (i : Fin 5) :
    (fiveCycleA G v i).Nonempty := by
  obtain ⟨x, hvx, hxp, hxs⟩ :=
    exists_adj_ne_ne_of_three_le_minDegree hdeg (v i) (v (i - 1)) (v (i + 1))
  refine ⟨x, hvx, ?_⟩
  rintro ⟨k, rfl⟩
  rcases (hv_adj i k).mp hvx with rfl | rfl <;> [exact hxs rfl; exact hxp rfl]

/-- Every vertex of `fiveCycleD G v` lies outside `fiveCycleC v`. -/
theorem fiveCycleD_not_C {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    {z : V} (hz : z ∈ fiveCycleD G v) : z ∉ fiveCycleC v :=
  fun hc ↦ hz (Or.inl hc)

/-- No vertex of `fiveCycleD G v` equals any cycle vertex `v k`. -/
theorem fiveCycleD_ne_v {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    {z : V} (hz : z ∈ fiveCycleD G v) (k : Fin 5) : z ≠ v k :=
  fun h ↦ hz (Or.inl ⟨k, h.symm⟩)

/-- Every vertex of `fiveCycleD G v` lies outside `fiveCycleA G v k`. -/
theorem fiveCycleD_not_A {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    {z : V} (hz : z ∈ fiveCycleD G v) (k : Fin 5) : z ∉ fiveCycleA G v k :=
  fun hk ↦ hz (Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩))

/-- No vertex of `fiveCycleD G v` is adjacent to any cycle vertex `v k`. -/
theorem fiveCycleD_not_adj_v {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    {z : V} (hz : z ∈ fiveCycleD G v) (k : Fin 5) : ¬ G.Adj z (v k) :=
  fun hzk ↦ fiveCycleD_not_A hz k ⟨hzk.symm, fiveCycleD_not_C hz⟩

/-- Every vertex of `fiveCycleD G v` is distinct from every vertex of `fiveCycleA G v k`. -/
theorem fiveCycleD_ne_A {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    {z x : V} {k : Fin 5} (hz : z ∈ fiveCycleD G v) (hx : x ∈ fiveCycleA G v k) : z ≠ x :=
  fun h ↦ fiveCycleD_not_A hz k (h ▸ hx)

private lemma not_fourArc_chain {V : Type*} {G : SimpleGraph V}
    (hc34 : IsC3C4Free G) (hfree : ¬ (pathGraph 8 ⊴ G)) {v : Fin 5 → V}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {w₄ w₅ w₆ w₇ : V} (hw₄ : w₄ ∈ fiveCycleA G v 0)
    (h45 : G.Adj w₄ w₅) (h56 : G.Adj w₅ w₆) (h67 : G.Adj w₆ w₇)
    (hne05 : v 0 ≠ w₅) (hne46 : w₄ ≠ w₆) (hne57 : w₅ ≠ w₇)
    (hn25 : ¬ G.Adj (v 2) w₅) (hn35 : ¬ G.Adj (v 3) w₅)
    (hn16 : ¬ G.Adj (v 1) w₆) (hn26 : ¬ G.Adj (v 2) w₆) (hn36 : ¬ G.Adj (v 3) w₆)
    (hn07 : ¬ G.Adj (v 0) w₇) (hn17 : ¬ G.Adj (v 1) w₇)
    (hn27 : ¬ G.Adj (v 2) w₇) (hn37 : ¬ G.Adj (v 3) w₇) : False :=
  hfree (hc34.pathGraph_eight_isIndContained_of_chain
    (v₀ := v 3) (v₁ := v 2) (v₂ := v 1) (v₃ := v 0)
    (v₄ := w₄) (v₅ := w₅) (v₆ := w₆) (v₇ := w₇)
    ((hv_adj 3 2).mpr (Or.inr rfl))
    ((hv_adj 2 1).mpr (Or.inr rfl))
    ((hv_adj 1 0).mpr (Or.inr rfl))
    hw₄.1 h45 h56 h67
    (hv_inj.ne (by decide))
    (hv_inj.ne (by decide))
    (mem_fiveCycleA_nonC hw₄ 1).symm
    hne05 hne46 hne57
    (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hw₄ (by decide) h.symm)
    hn25 hn16 hn07 hn35 hn26 hn17 hn36 hn27 hn37)

end LayerHelpers

/-! ### Subcase `D = ∅`: isomorphism with `petersenGraph` -/

section EmptyD

/-- If `fiveCycleD G v` is empty around an induced $5$-cycle `v` in a finite connected
$\{C_3, C_4, P_8\}$-free simple graph `G` with `3 ≤ G.minDegree`, then `G` is isomorphic to
`petersenGraph`. -/
theorem nonempty_iso_petersenGraph_of_emptyD {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hc34 : IsC3C4Free G)
    (hfree : ¬ (pathGraph 8 ⊴ G)) (hdeg : 3 ≤ G.minDegree)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    (hD_empty : ∀ w : V, w ∉ fiveCycleD G v) :
    Nonempty (G ≃g petersenGraph) := by
  have hV_mem : ∀ w : V, w ∈ fiveCycleC v ∨ ∃ j : Fin 5, w ∈ fiveCycleA G v j := fun w ↦ by
    by_contra hnot
    exact hD_empty w fun h ↦ hnot (h.imp_right Set.mem_iUnion.mp)
  have hA_hits_23 : ∀ {i : Fin 5} {x : V}, x ∈ fiveCycleA G v i →
      (∃ y ∈ fiveCycleA G v (i + 2), G.Adj x y) ∧
        (∃ z ∈ fiveCycleA G v (i + 3), G.Adj x z) := by
    intro i x hx
    obtain ⟨y₁, y₂, hy_ne, hxy₁, hy₁_ne, hxy₂, hy₂_ne⟩ :=
      exists_two_adj_ne_of_three_le_minDegree hdeg x (v i)
    have hmem23 : ∀ {y : V}, G.Adj x y → y ≠ v i →
        y ∈ fiveCycleA G v (i + 2) ∨ y ∈ fiveCycleA G v (i + 3) := fun {y} hxy hy_ne_v ↦ by
      rcases hV_mem y with ⟨k, rfl⟩ | ⟨j, hj⟩
      · exact False.elim (hy_ne_v (congrArg v
          (fiveCycle_ext_unique hc34 hv_inj hv_adj hx.2 hxy hx.1.symm)))
      · rcases fiveCycleA_adj_offset hc34 hv_adj hx hj hxy with rfl | rfl
        · exact Or.inl hj
        · exact Or.inr hj
    rcases hmem23 hxy₁ hy₁_ne with h12 | h13 <;> rcases hmem23 hxy₂ hy₂_ne with h22 | h23
    · exact False.elim (hy_ne (fiveCycleA_inter_subsingleton hc34 hx.2 (i + 2)
        ⟨hxy₁, h12⟩ ⟨hxy₂, h22⟩))
    · exact ⟨⟨y₁, h12, hxy₁⟩, ⟨y₂, h23, hxy₂⟩⟩
    · exact ⟨⟨y₂, h22, hxy₂⟩, ⟨y₁, h13, hxy₁⟩⟩
    · exact False.elim (hy_ne (fiveCycleA_inter_subsingleton hc34 hx.2 (i + 3)
        ⟨hxy₁, h13⟩ ⟨hxy₂, h23⟩))
  have hU_nbr_eq : ∀ {i : Fin 5} {x y₂ y₃ w : V},
      x ∈ fiveCycleA G v i → y₂ ∈ fiveCycleA G v (i + 2) → y₃ ∈ fiveCycleA G v (i + 3) →
      G.Adj x y₂ → G.Adj x y₃ → w ∉ fiveCycleC v → G.Adj x w → w = y₂ ∨ w = y₃ := by
    intro i x y₂ y₃ w hx hy₂ hy₃ hxy₂ hxy₃ hwC hxw
    rcases hV_mem w with hc | ⟨j, hj⟩
    · exact False.elim (hwC hc)
    · rcases fiveCycleA_adj_offset hc34 hv_adj hx hj hxw with rfl | rfl
      · exact Or.inl (fiveCycleA_inter_subsingleton hc34 hx.2 (i + 2) ⟨hxw, hj⟩ ⟨hxy₂, hy₂⟩)
      · exact Or.inr (fiveCycleA_inter_subsingleton hc34 hx.2 (i + 3) ⟨hxw, hj⟩ ⟨hxy₃, hy₃⟩)
  let step2 : ∀ (i : Fin 5) (x : V), x ∈ fiveCycleA G v i → V :=
    fun _ _ hx ↦ (hA_hits_23 hx).1.choose
  have hstep2_mem : ∀ {i : Fin 5} {x : V} (hx : x ∈ fiveCycleA G v i),
      step2 i x hx ∈ fiveCycleA G v (i + 2) := fun hx ↦ (hA_hits_23 hx).1.choose_spec.1
  have hstep2_adj : ∀ {i : Fin 5} {x : V} (hx : x ∈ fiveCycleA G v i),
      G.Adj x (step2 i x hx) := fun hx ↦ (hA_hits_23 hx).1.choose_spec.2
  let stepIdx : Fin 5 → ℕ → Fin 5 := fun i₀ k ↦
    i₀ + ⟨(2 * k) % 5, Nat.mod_lt _ (by decide)⟩
  have hstepIdx_zero : ∀ i₀ : Fin 5, stepIdx i₀ 0 = i₀ := fun i₀ ↦ add_zero i₀
  have hstepIdx_succ : ∀ (i₀ : Fin 5) (k : ℕ), stepIdx i₀ k + 2 = stepIdx i₀ (k + 1) := by
    intro i₀ k; apply Fin.ext
    change ((i₀.1 + (2 * k) % 5) % 5 + 2) % 5 = (i₀.1 + (2 * (k + 1)) % 5) % 5
    omega
  have hstepIdx_prev : ∀ (i₀ : Fin 5) (k : ℕ), stepIdx i₀ k = stepIdx i₀ (k + 1) + 3 := by
    intro i₀ k; apply Fin.ext
    change (i₀.1 + (2 * k) % 5) % 5 = ((i₀.1 + (2 * (k + 1)) % 5) % 5 + 3) % 5
    omega
  let seq : ∀ (i₀ : Fin 5) (x₀ : V), x₀ ∈ fiveCycleA G v i₀ →
      ∀ k : ℕ, {w : V // w ∈ fiveCycleA G v (stepIdx i₀ k)} :=
    fun i₀ x₀ hx₀ k ↦ Nat.rec
      (motive := fun m ↦ {w : V // w ∈ fiveCycleA G v (stepIdx i₀ m)})
      ⟨x₀, (hstepIdx_zero i₀).symm ▸ hx₀⟩
      (fun m prev ↦ ⟨step2 _ prev.1 prev.2, hstepIdx_succ i₀ m ▸ hstep2_mem prev.2⟩) k
  have hseq_adj : ∀ {i₀ : Fin 5} {x₀ : V} (hx₀ : x₀ ∈ fiveCycleA G v i₀) (k : ℕ),
      G.Adj (seq i₀ x₀ hx₀ k).1 (seq i₀ x₀ hx₀ (k + 1)).1 :=
    fun hx₀ k ↦ hstep2_adj (seq _ _ hx₀ k).2
  have hseq_nbr : ∀ {i₀ : Fin 5} {x₀ : V} (hx₀ : x₀ ∈ fiveCycleA G v i₀) (k : ℕ) {w : V},
      w ∉ fiveCycleC v → G.Adj (seq i₀ x₀ hx₀ (k + 1)).1 w →
      w = (seq i₀ x₀ hx₀ (k + 2)).1 ∨ w = (seq i₀ x₀ hx₀ k).1 := by
    intro i₀ x₀ hx₀ k w hwC hadj
    have h2 : (seq i₀ x₀ hx₀ (k + 2)).1 ∈ fiveCycleA G v (stepIdx i₀ (k + 1) + 2) := by
      rw [hstepIdx_succ]; exact (seq i₀ x₀ hx₀ (k + 2)).2
    have h0 : (seq i₀ x₀ hx₀ k).1 ∈ fiveCycleA G v (stepIdx i₀ (k + 1) + 3) := by
      rw [← hstepIdx_prev]; exact (seq i₀ x₀ hx₀ k).2
    exact hU_nbr_eq (seq i₀ x₀ hx₀ (k + 1)).2 h2 h0
      (hseq_adj hx₀ (k + 1)) (hseq_adj hx₀ k).symm hwC hadj
  have hseq_period5 : ∀ {i₀ : Fin 5} {x₀ : V} (hx₀ : x₀ ∈ fiveCycleA G v i₀),
      (seq i₀ x₀ hx₀ 5).1 = x₀ := by
    intro i₀ x₀ hx₀
    by_contra hne05
    let u : Fin 8 → V := fun m ↦ (seq i₀ x₀ hx₀ m.1).1
    have hu_mem : ∀ m : Fin 8, u m ∈ fiveCycleA G v (stepIdx i₀ m.1) :=
      fun m ↦ (seq i₀ x₀ hx₀ m.1).2
    have hne16 : u 1 ≠ u 6 := fun h16 ↦ by
      have h5_eq : stepIdx i₀ 5 = i₀ := add_zero i₀
      have h50 : u 5 ∈ fiveCycleA G v i₀ := h5_eq ▸ hu_mem 5
      have hadj15 : G.Adj (u 1) (u 5) := by
        rw [h16]; exact (hseq_adj hx₀ 5).symm
      have heq := fiveCycleA_inter_subsingleton hc34 (hu_mem 1).2 i₀
        ⟨(hseq_adj hx₀ 0).symm, hx₀⟩ ⟨hadj15, h50⟩
      exact hne05 heq.symm
    have hne27 : u 2 ≠ u 7 := fun h27 ↦ by
      have h1_mem : u 1 ∈ fiveCycleA G v (i₀ + 2) := hu_mem 1
      have h6_mem : u 6 ∈ fiveCycleA G v (i₀ + 2) := hu_mem 6
      have hadj26 : G.Adj (u 2) (u 6) := by
        rw [h27]; exact (hseq_adj hx₀ 6).symm
      exact hne16 (fiveCycleA_inter_subsingleton hc34 (hu_mem 2).2 (i₀ + 2)
        ⟨(hseq_adj hx₀ 1).symm, h1_mem⟩ ⟨hadj26, h6_mem⟩)
    have hu_inj : Function.Injective u := by
      intro a b hab
      by_contra hab_ne
      wlog hlt : a.1 < b.1 generalizing a b
      · exact this hab.symm (Ne.symm hab_ne) (by omega)
      have hidx := fiveCycleA_disj hc34 hv_inj hv_adj (hu_mem a) (hab ▸ hu_mem b)
      have hmod : (⟨(2 * a.1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
          ⟨(2 * b.1) % 5, Nat.mod_lt _ (by decide)⟩ := add_left_cancel hidx
      have hcases : ∀ a b : Fin 8, a.1 < b.1 →
          (⟨(2 * a.1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
            ⟨(2 * b.1) % 5, Nat.mod_lt _ (by decide)⟩ →
          a = 0 ∧ b = 5 ∨ a = 1 ∧ b = 6 ∨ a = 2 ∧ b = 7 := by decide
      rcases hcases a b hlt hmod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne05 hab.symm
      · exact hne16 hab
      · exact hne27 hab
    have hn_sep : ∀ (a b : Fin 8), a.1 + 2 ≤ b.1 → ¬ G.Adj (u a) (u b) := by
      intro a b hsep hadj
      by_cases hb6 : b.1 ≤ 6
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, b.1 = k + 1 := ⟨b.1 - 1, by omega⟩
        have hub : u b = (seq i₀ x₀ hx₀ (k + 1)).1 := by dsimp [u]; rw [hk]
        have hadj' : G.Adj (seq i₀ x₀ hx₀ (k + 1)).1 (u a) := hub ▸ hadj.symm
        rcases hseq_nbr hx₀ k (hu_mem a).2 hadj' with heq | heq
        · have : a = ⟨k + 2, by omega⟩ := hu_inj heq
          have := congrArg Fin.val this; dsimp at this; omega
        · have : a = ⟨k, by omega⟩ := hu_inj heq
          have := congrArg Fin.val this; dsimp at this; omega
      · have hb7 : b = 7 := Fin.ext (by omega)
        subst hb7
        by_cases ha0 : a = 0
        · subst ha0
          have hu0 : u 0 ∈ fiveCycleA G v i₀ := by simpa [stepIdx] using hu_mem 0
          have hu7 : u 7 ∈ fiveCycleA G v (i₀ + 4) := hu_mem 7
          have hi4 : (i₀ + 4) + 1 = i₀ := by fin_cases i₀ <;> decide
          exact fiveCycleA_not_adj_succ hc34 hv_adj hu7 (hi4.symm ▸ hu0) hadj.symm
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, a.1 = k + 1 :=
            ⟨a.1 - 1, by have := Fin.val_ne_of_ne ha0; omega⟩
          have hua : u a = (seq i₀ x₀ hx₀ (k + 1)).1 := by dsimp [u]; rw [hk]
          have hadj' : G.Adj (seq i₀ x₀ hx₀ (k + 1)).1 (u 7) := hua ▸ hadj
          rcases hseq_nbr hx₀ k (hu_mem 7).2 hadj' with heq | heq
          · have : (7 : Fin 8) = ⟨k + 2, by omega⟩ := hu_inj heq
            have := congrArg Fin.val this; dsimp at this; omega
          · have : (7 : Fin 8) = ⟨k, by omega⟩ := hu_inj heq
            have := congrArg Fin.val this; dsimp at this; omega
    refine hfree (exists_isInducedPathSeq_iff_isIndContained.mp ⟨u, hu_inj, fun a b ↦ ?_⟩)
    refine ⟨fun hadj ↦ ?_, fun hstep ↦ ?_⟩
    · by_contra hnot
      have hne : a ≠ b := fun h ↦ G.loopless.irrefl _ (h ▸ hadj)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hn_sep a b (by omega) hadj
      · exact hn_sep b a (by omega) hadj.symm
    · rcases hstep with h1 | h1
      · have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext h1.symm
        rw [hb]; exact hseq_adj hx₀ a.1
      · have ha : a = ⟨b.1 + 1, by omega⟩ := Fin.ext h1.symm
        rw [ha]; exact (hseq_adj hx₀ b.1).symm
  obtain ⟨x₀, hx₀⟩ := fiveCycleA_nonempty hdeg hv_adj 0
  let p : Fin 5 → V := fun k ↦ (seq 0 x₀ hx₀ k.1).1
  let a : Fin 5 → V := fun i ↦ p (3 * i)
  have hp_mem : ∀ k : Fin 5, p k ∈ fiveCycleA G v (2 * k) := fun k ↦ by
    have hk : stepIdx 0 k.1 = 2 * k := by fin_cases k <;> decide
    exact hk ▸ (seq 0 x₀ hx₀ k.1).2
  have ha_mem : ∀ i : Fin 5, a i ∈ fiveCycleA G v i := fun i ↦ by
    fin_cases i <;> [exact hp_mem 0; exact hp_mem 3; exact hp_mem 1; exact hp_mem 4; exact hp_mem 2]
  have ha_inj : Function.Injective a := fun i j hij ↦
    fiveCycleA_disj hc34 hv_inj hv_adj (ha_mem i) (hij ▸ ha_mem j)
  have hp_adj_succ : ∀ k : Fin 5, G.Adj (p k) (p (k + 1)) := by
    intro k
    fin_cases k
    · exact hseq_adj hx₀ 0
    · exact hseq_adj hx₀ 1
    · exact hseq_adj hx₀ 2
    · exact hseq_adj hx₀ 3
    · change G.Adj (seq 0 x₀ hx₀ 4).1 x₀
      have h45 : G.Adj (seq 0 x₀ hx₀ 4).1 (seq 0 x₀ hx₀ 5).1 := hseq_adj hx₀ 4
      rwa [hseq_period5 hx₀] at h45
  have ha_adj_plus2 : ∀ i : Fin 5, G.Adj (a i) (a (i + 2)) := fun i ↦ by
    have h3 : 3 * (i + 2) = 3 * i + 1 := by fin_cases i <;> decide
    change G.Adj (p (3 * i)) (p (3 * (i + 2)))
    rw [h3]; exact hp_adj_succ (3 * i)
  have ha_adj_minus2 : ∀ i : Fin 5, G.Adj (a i) (a (i - 2)) := fun i ↦ by
    have hi : (i - 2) + 2 = i := sub_add_cancel i 2
    simpa [hi] using (ha_adj_plus2 (i - 2)).symm
  have ha_U_nbr : ∀ (i : Fin 5) {w : V},
      w ∉ fiveCycleC v → G.Adj (a i) w → w = a (i + 2) ∨ w = a (i - 2) := by
    intro i w hwC hadj
    have hsub3 : i + 3 = i - 2 := by fin_cases i <;> decide
    exact hU_nbr_eq (ha_mem i) (ha_mem (i + 2)) (hsub3.symm ▸ ha_mem (i - 2))
      (ha_adj_plus2 i) (ha_adj_minus2 i) hwC hadj
  have hA_sub : ∀ i : Fin 5, ∀ y ∈ fiveCycleA G v i, y = a i := by
    intro i y₀ hy₀
    by_contra hne_ya
    let y : ℕ → V := fun k ↦ (seq i y₀ hy₀ k).1
    have hy_mem : ∀ k : ℕ, y k ∈ fiveCycleA G v (stepIdx i k) :=
      fun k ↦ (seq i y₀ hy₀ k).2
    have hy_not_a : ∀ k : ℕ, ∀ j : Fin 5, ¬ G.Adj (y k) (a j) ∧ y k ≠ a j := by
      have hne_all : ∀ k : ℕ, y k ≠ a (stepIdx i k) := by
        intro k; induction k with
        | zero =>
          rw [hstepIdx_zero]
          exact hne_ya
        | succ k ih =>
          intro heq
          have hm1 : y k ∈ fiveCycleA G v (stepIdx i k) := hy_mem k
          have hm2 : a (stepIdx i k) ∈ fiveCycleA G v (stepIdx i k) := ha_mem _
          have hadj1 : G.Adj (y (k + 1)) (y k) := (hseq_adj hy₀ k).symm
          have hadj2 : G.Adj (a (stepIdx i (k + 1))) (a (stepIdx i k)) := by
            rw [← hstepIdx_succ i k]
            exact (ha_adj_plus2 _).symm
          exact ih (fiveCycleA_inter_subsingleton hc34 (hy_mem (k + 1)).2 _
            ⟨hadj1, hm1⟩ ⟨heq ▸ hadj2, hm2⟩)
      have hne_any : ∀ k : ℕ, ∀ j : Fin 5, y k ≠ a j := fun k j h ↦ by
        have hj := fiveCycleA_disj hc34 hv_inj hv_adj (hy_mem k) (h ▸ ha_mem j)
        exact hne_all k (hj ▸ h)
      intro k j
      refine ⟨fun hadj ↦ ?_, hne_any k j⟩
      rcases ha_U_nbr j (hy_mem k).2 hadj.symm with heq | heq
      · exact hne_any k (j + 2) heq
      · exact hne_any k (j - 2) heq
    have hy3_mem : y 3 ∈ fiveCycleA G v (i + 1) := hy_mem 3
    exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
      (v₀ := y 3) (v₁ := y 2) (v₂ := y 1) (v₃ := y 0)
      (v₄ := v i) (v₅ := a i) (v₆ := a (i + 2)) (v₇ := a (i + 4))
      (hseq_adj hy₀ 2).symm (hseq_adj hy₀ 1).symm (hseq_adj hy₀ 0).symm
      hy₀.1.symm (ha_mem i).1 (ha_adj_plus2 i)
      (by simpa [add_assoc] using ha_adj_plus2 (i + 2))
      (fun h ↦ by
        have := fiveCycleA_disj hc34 hv_inj hv_adj hy3_mem (h ▸ hy_mem 1)
        have hne : ∀ b : Fin 5, b + 1 ≠ stepIdx b 1 := by decide
        exact hne i this)
      (fun h ↦ by
        have := fiveCycleA_disj hc34 hv_inj hv_adj (hy_mem 2) (h ▸ hy_mem 0)
        have hne : ∀ b : Fin 5, stepIdx b 2 ≠ stepIdx b 0 := by decide
        exact hne i this)
      (mem_fiveCycleA_nonC (hy_mem 1) i)
      hne_ya
      (mem_fiveCycleA_nonC (ha_mem (i + 2)) i).symm
      (ha_inj.ne (by fin_cases i <;> decide))
      (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hy3_mem (by fin_cases i <;> decide))
      (hy_not_a 2 i).1
      (hy_not_a 1 (i + 2)).1
      (hy_not_a 0 (i + 4)).1
      (hy_not_a 3 i).1
      (hy_not_a 2 (i + 2)).1
      (hy_not_a 1 (i + 4)).1
      (hy_not_a 3 (i + 2)).1
      (hy_not_a 2 (i + 4)).1
      (hy_not_a 3 (i + 4)).1)
  have hNv : ∀ i : Fin 5, G.neighborSet (v i) = {v (i - 1), v (i + 1), a i} := by
    intro i; ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · by_cases hwC : w ∈ fiveCycleC v
      · obtain ⟨k, rfl⟩ := hwC
        rcases (hv_adj i k).mp hw with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact Or.inr (Or.inr (hA_sub i w ⟨hw, hwC⟩))
    · rcases hw with rfl | rfl | rfl
      · exact (hv_adj i (i - 1)).mpr (Or.inr rfl)
      · exact (hv_adj i (i + 1)).mpr (Or.inl rfl)
      · exact (ha_mem i).1
  have hNa : ∀ i : Fin 5, G.neighborSet (a i) = {v i, a (i - 2), a (i + 2)} := by
    intro i; ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · by_cases hwC : w ∈ fiveCycleC v
      · obtain ⟨k, rfl⟩ := hwC
        exact Or.inl (congrArg v
          (fiveCycle_ext_unique hc34 hv_inj hv_adj (ha_mem i).2 hw (ha_mem i).1.symm))
      · rcases ha_U_nbr i hwC hw with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
    · rcases hw with rfl | rfl | rfl
      · exact (ha_mem i).1.symm
      · exact ha_adj_minus2 i
      · exact ha_adj_plus2 i
  exact nonempty_iso_petersenGraph_of_fiveCycle hconn v a hv_inj ha_inj
    (fun i j h ↦ mem_fiveCycleA_nonC (ha_mem j) i h.symm) hNv hNa

end EmptyD

/-! ### Subcase `D ≠ ∅`: `D` is independent and every hub hits `{i, i + 1, i + 3}` -/

section NonemptyDHubs

private lemma fiveCycleD_hits_U {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hc34 : IsC3C4Free G)
    (hfree : ¬ (pathGraph 8 ⊴ G)) (hdeg : 3 ≤ G.minDegree)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {w : V} (hw : w ∈ fiveCycleD G v) :
    ∃ (i : Fin 5) (x : V), x ∈ fiveCycleA G v i ∧ G.Adj w x := by
  by_contra! hnoU
  have hw_only_D : ∀ {u : V}, G.Adj w u → u ∈ fiveCycleD G v := fun {u} hwu ↦ by
    rintro (⟨k, rfl⟩ | hU)
    · exact fiveCycleD_not_adj_v hw k hwu
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
      exact hnoU i u hi hwu
  let f : Fin 5 → ℕ := fun k ↦ G.dist (v k) w
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (v i₀) w
  set d := G.dist (v i₀) w
  have hd_le : ∀ k : Fin 5, d ≤ G.dist (v k) w := fun k ↦ hi₀_min k (Finset.mem_univ k)
  have hd_ge3 : 3 ≤ d := by
    by_contra! hlt3
    have h012 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases h012 with hd0 | hd1 | hd2
    · exact fiveCycleD_ne_v hw i₀ (hconn.dist_eq_zero_iff.mp hd0).symm
    · exact fiveCycleD_not_adj_v hw i₀ (dist_eq_one_iff_adj.mp hd1).symm
    · have hp2 : p.length = 2 := hp.trans hd2
      have h01 : G.Adj (v i₀) (p.getVert 1) := by
        simpa [p.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
      have h12 : G.Adj (p.getVert 1) w := by
        have hstep := p.adj_getVert_succ (i := 1) (by omega)
        rwa [show 1 + 1 = p.length from hp2.symm, p.getVert_length] at hstep
      exact fiveCycleD_not_adj_v (hw_only_D h12.symm) i₀ h01.symm
  have hp_dist : ∀ {m : ℕ}, m ≤ d → G.dist (p.getVert m) w = d - m := fun {m} hm ↦ by
    have h := dist_getVert_of_length_eq_dist hp hm (hp.symm ▸ le_rfl)
    have hend : p.getVert d = w := hp ▸ p.getVert_length
    rwa [hend] at h
  have hp_notC : ∀ {m : ℕ}, 1 ≤ m → m ≤ d → p.getVert m ∉ fiveCycleC v := by
    rintro m hm1 hmd ⟨k, hk⟩
    have hdk := hd_le k
    rw [hk, hp_dist hmd] at hdk; omega
  have hp_inD : ∀ {m : ℕ}, 2 ≤ m → m ≤ d → p.getVert m ∈ fiveCycleD G v := by
    intro m hm2 hmd
    rintro (hc | hU)
    · exact hp_notC (by omega) hmd hc
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hU
      have htri : G.dist (v k) w ≤ G.dist (v k) (p.getVert m) + G.dist (p.getVert m) w :=
        hconn.dist_triangle
      rw [dist_eq_one_iff_adj.mpr hk.1, hp_dist hmd] at htri
      have := hd_le k; omega
  let a := p.getVert 1
  let z₁ := p.getVert 2
  let z₂ := p.getVert 3
  have ha_mem : a ∈ fiveCycleA G v i₀ :=
    ⟨by simpa [a, p.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega),
      hp_notC (by omega) (by omega)⟩
  have hz₁_D : z₁ ∈ fiveCycleD G v := hp_inD (by omega) (by omega)
  have hz₂_D : z₂ ∈ fiveCycleD G v := hp_inD (by omega) (by omega)
  have haz₁ : G.Adj a z₁ := p.adj_getVert_succ (i := 1) (by omega)
  have hz₁z₂ : G.Adj z₁ z₂ := p.adj_getVert_succ (i := 2) (by omega)
  obtain ⟨z₃, hz₃_D, hz₂z₃, hne_z₁z₃⟩ :
      ∃ z₃ : V, z₃ ∈ fiveCycleD G v ∧ G.Adj z₂ z₃ ∧ z₁ ≠ z₃ := by
    by_cases hd3 : d = 3
    · have hz₂_eq : z₂ = w := by dsimp [z₂]; rw [← hd3, ← hp, p.getVert_length]
      obtain ⟨z₃, hwz₃, hne⟩ := exists_adj_ne_of_two_le_minDegree (Nat.le_of_succ_le hdeg) w z₁
      exact ⟨z₃, hw_only_D hwz₃, hz₂_eq ▸ hwz₃, hne.symm⟩
    · have hd4 : 4 ≤ d := by omega
      have hne13 : p.getVert 2 ≠ p.getVert 4 := fun heq ↦ by
        have h2 := hp_dist (m := 2) (by omega)
        have h4 := hp_dist (m := 4) (by omega)
        rw [heq] at h2; omega
      exact ⟨p.getVert 4, hp_inD (by omega) hd4, p.adj_getVert_succ (i := 3) (by omega), hne13⟩
  let v' : Fin 5 → V := fun k ↦ v (i₀ + k)
  have ha' : a ∈ fiveCycleA G v' 0 := by simpa [v', fiveCycleA_shift] using ha_mem
  have hz₁' : z₁ ∈ fiveCycleD G v' := by rwa [fiveCycleD_shift]
  have hz₂' : z₂ ∈ fiveCycleD G v' := by rwa [fiveCycleD_shift]
  have hz₃' : z₃ ∈ fiveCycleD G v' := by rwa [fiveCycleD_shift]
  exact not_fourArc_chain hc34 hfree (fiveCycle_shift_inj hv_inj i₀)
    (fiveCycle_shift_adj hv_adj i₀) ha' haz₁ hz₁z₂ hz₂z₃
    (fiveCycleD_ne_v hz₁' 0).symm (fiveCycleD_ne_A hz₂' ha').symm hne_z₁z₃
    (fun h ↦ fiveCycleD_not_adj_v hz₁' 2 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz₁' 3 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz₂' 1 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz₂' 2 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz₂' 3 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz₃' 0 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz₃' 1 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz₃' 2 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz₃' 3 h.symm)

private lemma fiveCycleD_adj_nbr_mem_023 {V : Type*} {G : SimpleGraph V}
    (hc34 : IsC3C4Free G) (hfree : ¬ (pathGraph 8 ⊴ G))
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {i : Fin 5} {a z₁ z₂ w : V} (ha : a ∈ fiveCycleA G v i)
    (hz₁ : z₁ ∈ fiveCycleD G v) (hz₂ : z₂ ∈ fiveCycleD G v)
    (haz₁ : G.Adj a z₁) (hz₁z₂ : G.Adj z₁ z₂) (hz₂w : G.Adj z₂ w) (hw_ne : w ≠ z₁) :
    w ∈ fiveCycleA G v i ∪ fiveCycleA G v (i + 2) ∪ fiveCycleA G v (i + 3) := by
  have hw_notC : w ∉ fiveCycleC v := fun ⟨k, hk⟩ ↦
    fiveCycleD_not_adj_v hz₂ k (hk ▸ hz₂w)
  have hnot_cw : w ∉ fiveCycleD G v ∧ w ∉ fiveCycleA G v (i + 4) := by
    let v' : Fin 5 → V := fun k ↦ v (i + k)
    have ha' : a ∈ fiveCycleA G v' 0 := by simpa [v', fiveCycleA_shift] using ha
    have hz₁' : z₁ ∈ fiveCycleD G v' := by rwa [fiveCycleD_shift]
    have hz₂' : z₂ ∈ fiveCycleD G v' := by rwa [fiveCycleD_shift]
    refine ⟨fun hwD ↦ ?_, fun hw4 ↦ ?_⟩
    · have hwD' : w ∈ fiveCycleD G v' := by rwa [fiveCycleD_shift]
      exact not_fourArc_chain hc34 hfree (fiveCycle_shift_inj hv_inj i)
        (fiveCycle_shift_adj hv_adj i) ha' haz₁ hz₁z₂ hz₂w
        (fiveCycleD_ne_v hz₁' 0).symm (fiveCycleD_ne_A hz₂' ha').symm hw_ne.symm
        (fun h ↦ fiveCycleD_not_adj_v hz₁' 2 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz₁' 3 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz₂' 1 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz₂' 2 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz₂' 3 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hwD' 0 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hwD' 1 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hwD' 2 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hwD' 3 h.symm)
    · have hw4' : w ∈ fiveCycleA G v' 4 := by simpa [v', fiveCycleA_shift] using hw4
      exact not_fourArc_chain hc34 hfree (fiveCycle_shift_inj hv_inj i)
        (fiveCycle_shift_adj hv_adj i) ha' haz₁ hz₁z₂ hz₂w
        (fiveCycleD_ne_v hz₁' 0).symm (fiveCycleD_ne_A hz₂' ha').symm hw_ne.symm
        (fun h ↦ fiveCycleD_not_adj_v hz₁' 2 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz₁' 3 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz₂' 1 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz₂' 2 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz₂' 3 h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 (fiveCycle_shift_inj hv_inj i)
          (fiveCycle_shift_adj hv_adj i) hw4' (by decide) h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 (fiveCycle_shift_inj hv_inj i)
          (fiveCycle_shift_adj hv_adj i) hw4' (by decide) h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 (fiveCycle_shift_inj hv_inj i)
          (fiveCycle_shift_adj hv_adj i) hw4' (by decide) h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 (fiveCycle_shift_inj hv_inj i)
          (fiveCycle_shift_adj hv_adj i) hw4' (by decide) h.symm)
  have hnot_ccw : w ∉ fiveCycleA G v (i + 1) := fun hw1 ↦ by
    let v' : Fin 5 → V := fun k ↦ v (i - k)
    have ha' : a ∈ fiveCycleA G v' 0 := by simpa [v', fiveCycleA_reflect] using ha
    have hz₁' : z₁ ∈ fiveCycleD G v' := by rwa [fiveCycleD_reflect]
    have hz₂' : z₂ ∈ fiveCycleD G v' := by rwa [fiveCycleD_reflect]
    have hw4' : w ∈ fiveCycleA G v' 4 := by
      have hi : i - 4 = i + 1 := by fin_cases i <;> decide
      simpa [v', fiveCycleA_reflect, hi] using hw1
    exact not_fourArc_chain hc34 hfree (fiveCycle_reflect_inj hv_inj i)
      (fiveCycle_reflect_adj hv_adj i) ha' haz₁ hz₁z₂ hz₂w
      (fiveCycleD_ne_v hz₁' 0).symm (fiveCycleD_ne_A hz₂' ha').symm hw_ne.symm
      (fun h ↦ fiveCycleD_not_adj_v hz₁' 2 h.symm)
      (fun h ↦ fiveCycleD_not_adj_v hz₁' 3 h.symm)
      (fun h ↦ fiveCycleD_not_adj_v hz₂' 1 h.symm)
      (fun h ↦ fiveCycleD_not_adj_v hz₂' 2 h.symm)
      (fun h ↦ fiveCycleD_not_adj_v hz₂' 3 h.symm)
      (fun h ↦ fiveCycleA_not_adj_v hc34 (fiveCycle_reflect_inj hv_inj i)
        (fiveCycle_reflect_adj hv_adj i) hw4' (by decide) h.symm)
      (fun h ↦ fiveCycleA_not_adj_v hc34 (fiveCycle_reflect_inj hv_inj i)
        (fiveCycle_reflect_adj hv_adj i) hw4' (by decide) h.symm)
      (fun h ↦ fiveCycleA_not_adj_v hc34 (fiveCycle_reflect_inj hv_inj i)
        (fiveCycle_reflect_adj hv_adj i) hw4' (by decide) h.symm)
      (fun h ↦ fiveCycleA_not_adj_v hc34 (fiveCycle_reflect_inj hv_inj i)
        (fiveCycle_reflect_adj hv_adj i) hw4' (by decide) h.symm)
  have hwU : w ∈ fiveCycleU G v := by
    by_contra hnotU
    exact hnot_cw.1 (fun h ↦ h.elim hw_notC hnotU)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwU
  have hcases : ∀ i j : Fin 5,
      j ≠ i + 1 → j ≠ i + 4 → j = i ∨ j = i + 2 ∨ j = i + 3 := by decide
  rcases hcases i j (fun h ↦ hnot_ccw (h ▸ hj)) (fun h ↦ hnot_cw.2 (h ▸ hj)) with
    rfl | rfl | rfl
  · exact Or.inl (Or.inl hj)
  · exact Or.inl (Or.inr hj)
  · exact Or.inr hj

/-- In a finite connected $\{C_3, C_4, P_8\}$-free simple graph `G` with `3 ≤ G.minDegree`,
`fiveCycleD G v` is an independent set. -/
theorem fiveCycleD_indep {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hc34 : IsC3C4Free G)
    (hfree : ¬ (pathGraph 8 ⊴ G)) (hdeg : 3 ≤ G.minDegree)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ fiveCycleD G v) (hz₂ : z₂ ∈ fiveCycleD G v) :
    ¬ G.Adj z₁ z₂ := by
  intro hz₁z₂
  have hpair : ∀ {i : Fin 5} {u₁ u₂ a b : V},
      u₁ ∈ fiveCycleD G v → u₂ ∈ fiveCycleD G v → G.Adj u₁ u₂ →
      a ∈ fiveCycleA G v i → b ∈ fiveCycleA G v (i + 2) →
      G.Adj a u₁ → G.Adj b u₂ → False := by
    intro i u₁ u₂ a b hu₁ hu₂ hu₁₂ ha hb hau₁ hbu₂
    obtain ⟨c, hu₁c, hc_ne_u₂, hc_ne_a⟩ :=
      exists_adj_ne_ne_of_three_le_minDegree hdeg u₁ u₂ a
    have hc_mem :=
      fiveCycleD_adj_nbr_mem_023 hc34 hfree hv_inj hv_adj hb hu₂ hu₁ hbu₂ hu₁₂.symm hu₁c hc_ne_u₂
    have hi2_2 : (i + 2) + 2 = i + 4 := by fin_cases i <;> decide
    have hi2_3 : (i + 2) + 3 = i := by fin_cases i <;> decide
    rw [hi2_2, hi2_3] at hc_mem
    have hc_not_i : c ∉ fiveCycleA G v i := fun hci ↦
      hc_ne_a (fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hu₁) i
        ⟨hu₁c, hci⟩ ⟨hau₁.symm, ha⟩)
    have hc_not_i4 : c ∉ fiveCycleA G v (i + 4) := fun hci4 ↦ by
      obtain ⟨r₁, r₂, hr_ne, hu₂r₁, hr₁_ne, hu₂r₂, hr₂_ne⟩ :=
        exists_two_adj_ne_of_three_le_minDegree hdeg u₂ u₁
      have h1a := fiveCycleD_adj_nbr_mem_023 hc34 hfree hv_inj hv_adj ha hu₁ hu₂ hau₁ hu₁₂
        hu₂r₁ hr₁_ne
      have h1b := fiveCycleD_adj_nbr_mem_023 hc34 hfree hv_inj hv_adj hci4 hu₁ hu₂ hu₁c.symm hu₁₂
        hu₂r₁ hr₁_ne
      have h2a := fiveCycleD_adj_nbr_mem_023 hc34 hfree hv_inj hv_adj ha hu₁ hu₂ hau₁ hu₁₂
        hu₂r₂ hr₂_ne
      have h2b := fiveCycleD_adj_nbr_mem_023 hc34 hfree hv_inj hv_adj hci4 hu₁ hu₂ hu₁c.symm hu₁₂
        hu₂r₂ hr₂_ne
      have honly2 : ∀ {r : V},
          r ∈ fiveCycleA G v i ∪ fiveCycleA G v (i + 2) ∪ fiveCycleA G v (i + 3) →
          r ∈ fiveCycleA G v (i + 4) ∪ fiveCycleA G v ((i + 4) + 2) ∪
            fiveCycleA G v ((i + 4) + 3) → r ∈ fiveCycleA G v (i + 2) := by
        intro r hr1 hr2
        rcases hr1 with (hri | hri2) | hri3
        · rcases hr2 with (h | h) | h
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hri h; fin_cases i <;> simp at this
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hri h; fin_cases i <;> simp at this
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hri h; fin_cases i <;> simp at this
        · exact hri2
        · rcases hr2 with (h | h) | h
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hri3 h; fin_cases i <;> simp at this
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hri3 h; fin_cases i <;> simp at this
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hri3 h; fin_cases i <;> simp at this
      exact hr_ne (fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hu₂) (i + 2)
        ⟨hu₂r₁, honly2 h1a h1b⟩ ⟨hu₂r₂, honly2 h2a h2b⟩)
    have hc_i2 : c ∈ fiveCycleA G v (i + 2) := by
      rcases hc_mem with (h1 | h2) | h3
      · exact h1
      · exact False.elim (hc_not_i4 h2)
      · exact False.elim (hc_not_i h3)
    obtain ⟨a', hu₂a', ha'_ne_u₁, ha'_ne_b⟩ :=
      exists_adj_ne_ne_of_three_le_minDegree hdeg u₂ u₁ b
    have ha'_mem :=
      fiveCycleD_adj_nbr_mem_023 hc34 hfree hv_inj hv_adj ha hu₁ hu₂ hau₁ hu₁₂ hu₂a' ha'_ne_u₁
    have ha'_mem_c :=
      fiveCycleD_adj_nbr_mem_023 hc34 hfree hv_inj hv_adj hc_i2 hu₁ hu₂ hu₁c.symm hu₁₂
        hu₂a' ha'_ne_u₁
    rw [hi2_2, hi2_3] at ha'_mem_c
    have ha'_i : a' ∈ fiveCycleA G v i := by
      rcases ha'_mem with (h1 | h2) | h3
      · exact h1
      · exact False.elim (ha'_ne_b (fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hu₂)
          (i + 2) ⟨hu₂a', h2⟩ ⟨hbu₂.symm, hb⟩))
      · rcases ha'_mem_c with (hc1 | hc2) | hc3
        · have := fiveCycleA_disj hc34 hv_inj hv_adj h3 hc1; fin_cases i <;> simp at this
        · have := fiveCycleA_disj hc34 hv_inj hv_adj h3 hc2; fin_cases i <;> simp at this
        · exact hc3
    have ha_ne_a' : a ≠ a' := fun h ↦ hc34.not_adj_of_adj_adj hau₁ hu₁₂ (h ▸ hu₂a').symm
    obtain ⟨x₃, hx₃⟩ := fiveCycleA_nonempty hdeg hv_adj (i + 3)
    have hn_u₁_x₃ : ¬ G.Adj u₁ x₃ := fun h ↦ by
      have hm := fiveCycleD_adj_nbr_mem_023 hc34 hfree hv_inj hv_adj hb hu₂ hu₁ hbu₂ hu₁₂.symm h
        (fun heq ↦ fiveCycleD_ne_A hu₂ hx₃ heq.symm)
      rw [hi2_2, hi2_3] at hm
      rcases hm with (h1 | h2) | h3
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₃ h1; fin_cases i <;> simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₃ h2; fin_cases i <;> simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₃ h3; fin_cases i <;> simp at this
    have hn_u₂_x₃ : ¬ G.Adj u₂ x₃ := fun h ↦ by
      have hm := fiveCycleD_adj_nbr_mem_023 hc34 hfree hv_inj hv_adj hc_i2 hu₁ hu₂ hu₁c.symm hu₁₂ h
        (fun heq ↦ fiveCycleD_ne_A hu₁ hx₃ heq.symm)
      rw [hi2_2, hi2_3] at hm
      rcases hm with (h1 | h2) | h3
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₃ h1; fin_cases i <;> simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₃ h2; fin_cases i <;> simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₃ h3; fin_cases i <;> simp at this
    have hchain : ∀ {p q d₁ d₂ : V},
        p ∈ fiveCycleA G v i → q ∈ fiveCycleA G v (i + 2) →
        d₁ ∈ fiveCycleD G v → d₂ ∈ fiveCycleD G v →
        G.Adj p d₁ → G.Adj d₁ d₂ → G.Adj d₂ q →
        ¬ G.Adj d₁ x₃ → ¬ G.Adj d₂ x₃ → ¬ G.Adj p x₃ → False := by
      intro p q d₁ d₂ hp hq hd₁ hd₂ hpd₁ hd₁₂ hd₂q hnd₁ hnd₂ hnpx₃
      exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
        (v₀ := v i) (v₁ := p) (v₂ := d₁) (v₃ := d₂)
        (v₄ := q) (v₅ := v (i + 2)) (v₆ := v (i + 3)) (v₇ := x₃)
        hp.1 hpd₁ hd₁₂ hd₂q hq.1.symm
        ((hv_adj (i + 2) (i + 3)).mpr (Or.inl (by fin_cases i <;> decide)))
        hx₃.1
        (fiveCycleD_ne_v hd₁ i).symm
        (fiveCycleD_ne_A hd₂ hp).symm
        (fiveCycleD_ne_A hd₁ hq)
        (fiveCycleD_ne_v hd₂ (i + 2))
        (mem_fiveCycleA_nonC hq (i + 3))
        (mem_fiveCycleA_nonC hx₃ (i + 2)).symm
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hq (by fin_cases i <;> decide) h.symm)
        (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hp (by fin_cases i <;> decide))
        (fiveCycleD_not_adj_v hd₁ (i + 3))
        hnd₂
        ((hv_adj i (i + 2)).not.mpr (by fin_cases i <;> decide))
        (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hp (by fin_cases i <;> decide))
        hnd₁
        ((hv_adj i (i + 3)).not.mpr (by fin_cases i <;> decide))
        hnpx₃
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hx₃ (by fin_cases i <;> decide) h.symm))
    by_cases hax₃ : G.Adj a x₃
    · have hna'x₃ : ¬ G.Adj a' x₃ := fun ha'x₃ ↦
        ha_ne_a' (fiveCycleA_inter_subsingleton hc34 hx₃.2 i ⟨hax₃.symm, ha⟩ ⟨ha'x₃.symm, ha'_i⟩)
      exact hchain ha'_i hc_i2 hu₂ hu₁ hu₂a'.symm hu₁₂.symm hu₁c hn_u₂_x₃ hn_u₁_x₃ hna'x₃
    · exact hchain ha hb hu₁ hu₂ hau₁ hu₁₂ hbu₂.symm hn_u₁_x₃ hn_u₂_x₃ hax₃
  obtain ⟨i, a, ha, hz₁a⟩ := fiveCycleD_hits_U hconn hc34 hfree hdeg hv_inj hv_adj hz₁
  obtain ⟨w₁, w₂, hw_ne, hz₂w₁, hw₁_ne, hz₂w₂, hw₂_ne⟩ :=
    exists_two_adj_ne_of_three_le_minDegree hdeg z₂ z₁
  have hm₁ := fiveCycleD_adj_nbr_mem_023 hc34 hfree hv_inj hv_adj ha hz₁ hz₂ hz₁a.symm hz₁z₂
    hz₂w₁ hw₁_ne
  have hm₂ := fiveCycleD_adj_nbr_mem_023 hc34 hfree hv_inj hv_adj ha hz₁ hz₂ hz₁a.symm hz₁z₂
    hz₂w₂ hw₂_ne
  have hex23 : ∃ w, G.Adj z₂ w ∧ (w ∈ fiveCycleA G v (i + 2) ∨ w ∈ fiveCycleA G v (i + 3)) := by
    rcases hm₁ with (h1i | h12) | h13
    · rcases hm₂ with (h2i | h22) | h23
      · exact False.elim (hw_ne (fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hz₂) i
          ⟨hz₂w₁, h1i⟩ ⟨hz₂w₂, h2i⟩))
      · exact ⟨w₂, hz₂w₂, Or.inl h22⟩
      · exact ⟨w₂, hz₂w₂, Or.inr h23⟩
    · exact ⟨w₁, hz₂w₁, Or.inl h12⟩
    · exact ⟨w₁, hz₂w₁, Or.inr h13⟩
  obtain ⟨b, hz₂b, hb2 | hb3⟩ := hex23
  · exact hpair hz₁ hz₂ hz₁z₂ ha hb2 hz₁a.symm hz₂b.symm
  · have hi32 : (i + 3) + 2 = i := by fin_cases i <;> decide
    exact hpair hz₂ hz₁ hz₁z₂.symm hb3 (hi32.symm ▸ ha) hz₂b.symm hz₁a.symm

/-- Any neighbor `w ≠ v i` of `x ∈ fiveCycleA G v i` belongs either to some layer
`fiveCycleA G v j` or to `fiveCycleD G v`. -/
theorem fiveCycle_mem_U_or_D {V : Type*} {G : SimpleGraph V}
    (hc34 : IsC3C4Free G) {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {i : Fin 5} {x w : V} (hx : x ∈ fiveCycleA G v i) (hxw : G.Adj x w)
    (hw_ne : w ≠ v i) : (∃ j : Fin 5, w ∈ fiveCycleA G v j) ∨ w ∈ fiveCycleD G v := by
  have hwC : w ∉ fiveCycleC v := by
    rintro ⟨k, rfl⟩
    exact hw_ne (congrArg v (fiveCycle_ext_unique hc34 hv_inj hv_adj hx.2 hxw hx.1.symm))
  by_cases hwU : w ∈ fiveCycleU G v
  · exact Or.inl (Set.mem_iUnion.mp hwU)
  · exact Or.inr (fun h ↦ h.elim hwC hwU)

private lemma fiveCycleD_consec_unique_right {V : Type*} {G : SimpleGraph V}
    (hc34 : IsC3C4Free G) (hfree : ¬ (pathGraph 8 ⊴ G))
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {i : Fin 5} {z u₀ u₁ z' : V} (hz : z ∈ fiveCycleD G v)
    (hu₀ : u₀ ∈ fiveCycleA G v i) (hu₁ : u₁ ∈ fiveCycleA G v (i + 1))
    (hzu₀ : G.Adj z u₀) (hzu₁ : G.Adj z u₁)
    (hz' : z' ∈ fiveCycleD G v) (hu₁z' : G.Adj u₁ z') : z' = z := by
  by_contra hne
  let v' : Fin 5 → V := fun k ↦ v (i - k)
  have hu₀' : u₀ ∈ fiveCycleA G v' 0 := by simpa [v', fiveCycleA_reflect] using hu₀
  have hu₁' : u₁ ∈ fiveCycleA G v' 4 := by
    have hi : i - 4 = i + 1 := by fin_cases i <;> decide
    simpa [v', fiveCycleA_reflect, hi] using hu₁
  have hz_v' : z ∈ fiveCycleD G v' := by rwa [fiveCycleD_reflect]
  have hz'_v' : z' ∈ fiveCycleD G v' := by rwa [fiveCycleD_reflect]
  have hu₀₁_ne : u₀ ≠ u₁ := fun h ↦ by
    have := fiveCycleA_disj hc34 hv_inj hv_adj hu₀ (h ▸ hu₁)
    fin_cases i <;> simp at this
  exact not_fourArc_chain hc34 hfree (fiveCycle_reflect_inj hv_inj i)
    (fiveCycle_reflect_adj hv_adj i) hu₀' hzu₀.symm hzu₁ hu₁z'
    (fiveCycleD_ne_v hz_v' 0).symm hu₀₁_ne (Ne.symm hne)
    (fun h ↦ fiveCycleD_not_adj_v hz_v' 2 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz_v' 3 h.symm)
    (fun h ↦ fiveCycleA_not_adj_v hc34 (fiveCycle_reflect_inj hv_inj i)
      (fiveCycle_reflect_adj hv_adj i) hu₁' (by decide) h.symm)
    (fun h ↦ fiveCycleA_not_adj_v hc34 (fiveCycle_reflect_inj hv_inj i)
      (fiveCycle_reflect_adj hv_adj i) hu₁' (by decide) h.symm)
    (fun h ↦ fiveCycleA_not_adj_v hc34 (fiveCycle_reflect_inj hv_inj i)
      (fiveCycle_reflect_adj hv_adj i) hu₁' (by decide) h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz'_v' 0 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz'_v' 1 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz'_v' 2 h.symm)
    (fun h ↦ fiveCycleD_not_adj_v hz'_v' 3 h.symm)

/-- When `z ∈ fiveCycleD G v` hits consecutive layers `u₀ ∈ fiveCycleA G v i` and
`u₁ ∈ fiveCycleA G v (i + 1)`, `z` is the unique neighbor of `u₀` in `fiveCycleD G v`. -/
theorem fiveCycleD_consec_unique_left {V : Type*} {G : SimpleGraph V}
    (hc34 : IsC3C4Free G) (hfree : ¬ (pathGraph 8 ⊴ G))
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {i : Fin 5} {z u₀ u₁ z' : V} (hz : z ∈ fiveCycleD G v)
    (hu₀ : u₀ ∈ fiveCycleA G v i) (hu₁ : u₁ ∈ fiveCycleA G v (i + 1))
    (hzu₀ : G.Adj z u₀) (hzu₁ : G.Adj z u₁)
    (hz' : z' ∈ fiveCycleD G v) (hu₀z' : G.Adj u₀ z') : z' = z := by
  let v' : Fin 5 → V := fun k ↦ v ((i + 1) - k)
  have hu₁' : u₁ ∈ fiveCycleA G v' 0 := by simpa [v', fiveCycleA_reflect] using hu₁
  have hu₀' : u₀ ∈ fiveCycleA G v' 1 := by
    have hi : (i + 1) - 1 = i := add_sub_cancel_right i 1
    simpa [v', fiveCycleA_reflect, hi] using hu₀
  have hz_v' : z ∈ fiveCycleD G v' := by rwa [fiveCycleD_reflect]
  have hz'_v' : z' ∈ fiveCycleD G v' := by rwa [fiveCycleD_reflect]
  exact fiveCycleD_consec_unique_right hc34 hfree (fiveCycle_reflect_inj hv_inj (i + 1))
    (fiveCycle_reflect_adj hv_adj (i + 1)) hz_v' hu₁' hu₀' hzu₁ hzu₀ hz'_v' hu₀z'

private lemma fiveCycleD_not_three_consec {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc34 : IsC3C4Free G) (hfree : ¬ (pathGraph 8 ⊴ G))
    (hdeg : 3 ≤ G.minDegree) {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {i : Fin 5} {z u₀ u₁ u₂ : V} (hz : z ∈ fiveCycleD G v)
    (hu₀ : u₀ ∈ fiveCycleA G v i) (hu₁ : u₁ ∈ fiveCycleA G v (i + 1))
    (hu₂ : u₂ ∈ fiveCycleA G v (i + 2))
    (hzu₀ : G.Adj z u₀) (hzu₁ : G.Adj z u₁) (hzu₂ : G.Adj z u₂) : False := by
  have hcase4 : ∀ {w : Fin 5 → V} (hw_inj : Function.Injective w)
      (hw_adj : ∀ a b : Fin 5, G.Adj (w a) (w b) ↔ b = a + 1 ∨ b = a - 1)
      {d c₀ c₁ c₂ y₄ : V}, d ∈ fiveCycleD G w →
      c₀ ∈ fiveCycleA G w 0 → c₁ ∈ fiveCycleA G w 1 → c₂ ∈ fiveCycleA G w 2 →
      y₄ ∈ fiveCycleA G w 4 → G.Adj d c₀ → G.Adj d c₁ → G.Adj d c₂ →
      G.Adj c₁ y₄ → False := by
    intro w hw_inj hw_adj d c₀ c₁ c₂ y₄ hd hc₀ hc₁ hc₂ hy₄ hdc₀ hdc₁ hdc₂ hc₁y₄
    have hc₀₁_ne : c₀ ≠ c₁ := fun h ↦ by
      have := fiveCycleA_disj hc34 hw_inj hw_adj hc₀ (h ▸ hc₁); simp at this
    have hc₁₂_ne : c₁ ≠ c₂ := fun h ↦ by
      have := fiveCycleA_disj hc34 hw_inj hw_adj hc₁ (h ▸ hc₂); simp at this
    have hc₂₀_ne : c₂ ≠ c₀ := fun h ↦ by
      have := fiveCycleA_disj hc34 hw_inj hw_adj hc₂ (h ▸ hc₀); simp at this
    have hnc₂y₄ : ¬ G.Adj c₂ y₄ :=
      hc34.not_adj_of_common_neighbors hc₁₂_ne (fiveCycleD_ne_A hd hy₄)
        hdc₁.symm hc₁y₄ hdc₂.symm
    have hndy₄ : ¬ G.Adj d y₄ := hc34.not_adj_of_adj_adj hdc₁ hc₁y₄
    have hchain_A3 : ∀ {r : V}, r ∈ fiveCycleA G w 3 →
        ¬ G.Adj c₁ r → ¬ G.Adj d r → False := fun {r} hr hnc₁r hndr ↦
      hfree (hc34.pathGraph_eight_isIndContained_of_chain
        (v₀ := c₂) (v₁ := d) (v₂ := c₁) (v₃ := w 1)
        (v₄ := w 0) (v₅ := w 4) (v₆ := w 3) (v₇ := r)
        hdc₂.symm hdc₁ hc₁.1.symm
        ((hw_adj 1 0).mpr (Or.inr rfl))
        ((hw_adj 0 4).mpr (Or.inr rfl))
        ((hw_adj 4 3).mpr (Or.inr rfl))
        hr.1
        hc₁₂_ne.symm (fiveCycleD_ne_v hd 1) (mem_fiveCycleA_nonC hc₁ 0)
        (hw_inj.ne (by decide)) (hw_inj.ne (by decide)) (mem_fiveCycleA_nonC hr 4).symm
        (fiveCycleA_not_adj_v hc34 hw_inj hw_adj hc₂ (by decide))
        (fiveCycleD_not_adj_v hd 4)
        (fiveCycleA_not_adj_v hc34 hw_inj hw_adj hc₁ (by decide))
        (fun h ↦ fiveCycleA_not_adj_v hc34 hw_inj hw_adj hr (by decide) h.symm)
        (fiveCycleA_not_adj_v hc34 hw_inj hw_adj hc₂ (by decide))
        (fiveCycleD_not_adj_v hd 3)
        hnc₁r
        (fiveCycleA_not_adj_v hc34 hw_inj hw_adj hc₂ (by decide))
        hndr
        (fiveCycleA_not_adj_succ hc34 hw_adj hc₂ hr))
    obtain ⟨x₃, hx₃⟩ := fiveCycleA_nonempty hdeg hw_adj 3
    have hnc₁x₃ : ¬ G.Adj c₁ x₃ := fun hc₁x₃ ↦ by
      have hndx₃ : ¬ G.Adj d x₃ := hc34.not_adj_of_adj_adj hdc₁ hc₁x₃
      have hnc₀x₃ : ¬ G.Adj c₀ x₃ :=
        hc34.not_adj_of_common_neighbors hc₀₁_ne.symm (fiveCycleD_ne_A hd hx₃)
          hdc₁.symm hc₁x₃ hdc₀.symm
      obtain ⟨q, hc₀q, hq_ne_w0, hq_ne_d⟩ :=
        exists_adj_ne_ne_of_three_le_minDegree hdeg c₀ (w 0) d
      rcases fiveCycle_mem_U_or_D hc34 hw_inj hw_adj hc₀ hc₀q hq_ne_w0 with ⟨j, hqj⟩ | hqD
      · rcases fiveCycleA_adj_offset hc34 hw_adj hc₀ hqj hc₀q with rfl | rfl
        · have hnc₁q : ¬ G.Adj c₁ q :=
            hc34.not_adj_of_common_neighbors hc₀₁_ne (fiveCycleD_ne_A hd hqj)
              hdc₀.symm hc₀q hdc₁.symm
          by_cases hqy₄ : G.Adj q y₄
          · exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
              (v₀ := c₂) (v₁ := d) (v₂ := c₀) (v₃ := q)
              (v₄ := y₄) (v₅ := w 4) (v₆ := w 3) (v₇ := x₃)
              hdc₂.symm hdc₀ hc₀q hqy₄ hy₄.1.symm
              ((hw_adj 4 3).mpr (Or.inr rfl)) hx₃.1
              hc₂₀_ne (fiveCycleD_ne_A hd hqj)
              (fun h ↦ by have := fiveCycleA_disj hc34 hw_inj hw_adj hc₀ (h ▸ hy₄); simp at this)
              (mem_fiveCycleA_nonC hqj 4) (mem_fiveCycleA_nonC hy₄ 3)
              (mem_fiveCycleA_nonC hx₃ 4).symm
              hnc₂y₄ (fiveCycleD_not_adj_v hd 4)
              (fiveCycleA_not_adj_v hc34 hw_inj hw_adj hc₀ (by decide))
              (fiveCycleA_not_adj_succ hc34 hw_adj hqj hx₃)
              (fiveCycleA_not_adj_v hc34 hw_inj hw_adj hc₂ (by decide))
              (fiveCycleD_not_adj_v hd 3) hnc₀x₃
              (fiveCycleA_not_adj_v hc34 hw_inj hw_adj hc₂ (by decide))
              hndx₃ (fiveCycleA_not_adj_succ hc34 hw_adj hc₂ hx₃))
          · exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
              (v₀ := w 0) (v₁ := c₀) (v₂ := q) (v₃ := w 2)
              (v₄ := w 3) (v₅ := x₃) (v₆ := c₁) (v₇ := y₄)
              hc₀.1 hc₀q hqj.1.symm
              ((hw_adj 2 3).mpr (Or.inl rfl)) hx₃.1 hc₁x₃.symm hc₁y₄
              (mem_fiveCycleA_nonC hqj 0).symm (mem_fiveCycleA_nonC hc₀ 2)
              (mem_fiveCycleA_nonC hqj 3) (mem_fiveCycleA_nonC hx₃ 2).symm
              (mem_fiveCycleA_nonC hc₁ 3).symm
              (fun h ↦ by have := fiveCycleA_disj hc34 hw_inj hw_adj hx₃ (h ▸ hy₄); simp at this)
              ((hw_adj 0 3).not.mpr (by decide))
              hnc₀x₃ (fun h ↦ hnc₁q h.symm)
              (fun h ↦ fiveCycleA_not_adj_v hc34 hw_inj hw_adj hy₄ (by decide) h.symm)
              (fun h ↦ fiveCycleA_not_adj_v hc34 hw_inj hw_adj hx₃ (by decide) h.symm)
              (fiveCycleA_not_adj_succ hc34 hw_adj hc₀ hc₁) hqy₄
              (fun h ↦ fiveCycleA_not_adj_v hc34 hw_inj hw_adj hc₁ (by decide) h.symm)
              (fun h ↦ fiveCycleA_not_adj_succ hc34 hw_adj hy₄ hc₀ h.symm)
              (fun h ↦ fiveCycleA_not_adj_v hc34 hw_inj hw_adj hy₄ (by decide) h.symm))
        · have hq_ne_x₃ : q ≠ x₃ := fun h ↦ hnc₀x₃ (h ▸ hc₀q)
          have hnc₁q : ¬ G.Adj c₁ q := fun hc₁q ↦
            hq_ne_x₃ (fiveCycleA_inter_subsingleton hc34 hc₁.2 3 ⟨hc₁q, hqj⟩ ⟨hc₁x₃, hx₃⟩)
          have hndq : ¬ G.Adj d q := hc34.not_adj_of_adj_adj hdc₀ hc₀q
          exact hchain_A3 hqj hnc₁q hndq
      · exact hq_ne_d (fiveCycleD_consec_unique_left hc34 hfree hw_inj hw_adj
          hd hc₀ hc₁ hdc₀ hdc₁ hqD hc₀q)
    by_cases hdx₃ : G.Adj d x₃
    · exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
        (v₀ := y₄) (v₁ := w 4) (v₂ := w 0) (v₃ := w 1)
        (v₄ := w 2) (v₅ := c₂) (v₆ := d) (v₇ := x₃)
        hy₄.1.symm
        ((hw_adj 4 0).mpr (Or.inl rfl))
        ((hw_adj 0 1).mpr (Or.inl rfl))
        ((hw_adj 1 2).mpr (Or.inl rfl))
        hc₂.1 hdc₂.symm hdx₃
        (mem_fiveCycleA_nonC hy₄ 0) (hw_inj.ne (by decide)) (hw_inj.ne (by decide))
        (mem_fiveCycleA_nonC hc₂ 1).symm (fiveCycleD_ne_v hd 2).symm
        (fun h ↦ by have := fiveCycleA_disj hc34 hw_inj hw_adj hc₂ (h ▸ hx₃); simp at this)
        (fiveCycleA_not_adj_v hc34 hw_inj hw_adj hy₄ (by decide))
        (fun h ↦ fiveCycleA_not_adj_v hc34 hw_inj hw_adj hc₂ (by decide) h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hd 0 h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hw_inj hw_adj hx₃ (by decide) h.symm)
        (fun h ↦ hnc₂y₄ h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hd 4 h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hw_inj hw_adj hx₃ (by decide) h.symm)
        (fun h ↦ hndy₄ h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hw_inj hw_adj hx₃ (by decide) h.symm)
        (fun h ↦ fiveCycleA_not_adj_succ hc34 hw_adj hx₃ hy₄ h.symm))
    · exact hchain_A3 hx₃ hnc₁x₃ hdx₃
  let v₁ : Fin 5 → V := fun k ↦ v (i + k)
  have hv₁_inj := fiveCycle_shift_inj hv_inj i
  have hv₁_adj := fiveCycle_shift_adj hv_adj i
  have hz₁ : z ∈ fiveCycleD G v₁ := by rwa [fiveCycleD_shift]
  have hu₀' : u₀ ∈ fiveCycleA G v₁ 0 := by simpa [v₁, fiveCycleA_shift] using hu₀
  have hu₁' : u₁ ∈ fiveCycleA G v₁ 1 := by simpa [v₁, fiveCycleA_shift] using hu₁
  have hu₂' : u₂ ∈ fiveCycleA G v₁ 2 := by simpa [v₁, fiveCycleA_shift] using hu₂
  obtain ⟨r, hu₁r, hr_ne_v1, hr_ne_z⟩ :=
    exists_adj_ne_ne_of_three_le_minDegree hdeg u₁ (v₁ 1) z
  rcases fiveCycle_mem_U_or_D hc34 hv₁_inj hv₁_adj hu₁' hu₁r hr_ne_v1 with ⟨j, hrj⟩ | hrD
  · rcases fiveCycleA_adj_offset hc34 hv₁_adj hu₁' hrj hu₁r with rfl | rfl
    · let v₂ : Fin 5 → V := fun k ↦ v₁ (2 - k)
      have hz₂ : z ∈ fiveCycleD G v₂ := by rwa [fiveCycleD_reflect]
      have hc₀ : u₂ ∈ fiveCycleA G v₂ 0 := mem_fiveCycleA_reflect_of_eq (by decide) hu₂'
      have hc₁ : u₁ ∈ fiveCycleA G v₂ 1 := mem_fiveCycleA_reflect_of_eq (by decide) hu₁'
      have hc₂ : u₀ ∈ fiveCycleA G v₂ 2 := mem_fiveCycleA_reflect_of_eq (by decide) hu₀'
      have hy₄ : r ∈ fiveCycleA G v₂ 4 := mem_fiveCycleA_reflect_of_eq (by decide) hrj
      exact hcase4 (fiveCycle_reflect_inj hv₁_inj 2) (fiveCycle_reflect_adj hv₁_adj 2)
        hz₂ hc₀ hc₁ hc₂ hy₄ hzu₂ hzu₁ hzu₀ hu₁r
    · exact hcase4 hv₁_inj hv₁_adj hz₁ hu₀' hu₁' hu₂' hrj hzu₀ hzu₁ hzu₂ hu₁r
  · exact hr_ne_z (fiveCycleD_consec_unique_right hc34 hfree hv₁_inj hv₁_adj
      hz₁ hu₀' hu₁' hzu₀ hzu₁ hrD hu₁r)

/-- Every vertex `z ∈ fiveCycleD G v` in a finite connected $\{C_3, C_4, P_8\}$-free simple graph
`G` with `3 ≤ G.minDegree` has exact neighborhood `{a₀, a₁, a₃}` with `a₀ ∈ fiveCycleA G v i`,
`a₁ ∈ fiveCycleA G v (i + 1)`, and `a₃ ∈ fiveCycleA G v (i + 3)` for some cyclic index `i`. -/
theorem fiveCycleD_hub_pattern {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hc34 : IsC3C4Free G)
    (hfree : ¬ (pathGraph 8 ⊴ G)) (hdeg : 3 ≤ G.minDegree)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {z : V} (hz : z ∈ fiveCycleD G v) :
    ∃ (i : Fin 5) (a₀ a₁ a₃ : V),
      a₀ ∈ fiveCycleA G v i ∧ a₁ ∈ fiveCycleA G v (i + 1) ∧
      a₃ ∈ fiveCycleA G v (i + 3) ∧ G.neighborSet z = {a₀, a₁, a₃} := by
  have hnbr_U : ∀ {w : V}, G.Adj z w → ∃ j : Fin 5, w ∈ fiveCycleA G v j := by
    intro w hzw
    have hwC : w ∉ fiveCycleC v := by
      rintro ⟨k, rfl⟩; exact fiveCycleD_not_adj_v hz k hzw
    by_cases hwU : w ∈ fiveCycleU G v
    · exact Set.mem_iUnion.mp hwU
    · exact False.elim (fiveCycleD_indep hconn hc34 hfree hdeg hv_inj hv_adj
        hz (fun h ↦ h.elim hwC hwU) hzw)
  obtain ⟨w₁, hzw₁, _⟩ := exists_adj_ne_of_two_le_minDegree (Nat.le_of_succ_le hdeg) z z
  obtain ⟨w₂, hzw₂, hw₂₁, _⟩ := exists_adj_ne_ne_of_three_le_minDegree hdeg z w₁ w₁
  obtain ⟨w₃, hzw₃, hw₃₁, hw₃₂⟩ := exists_adj_ne_ne_of_three_le_minDegree hdeg z w₁ w₂
  obtain ⟨j₁, hj₁⟩ := hnbr_U hzw₁
  obtain ⟨j₂, hj₂⟩ := hnbr_U hzw₂
  obtain ⟨j₃, hj₃⟩ := hnbr_U hzw₃
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hw₂₁ (fiveCycleA_inter_subsingleton hc34
    (fiveCycleD_not_C hz) j₁ ⟨hzw₂, h ▸ hj₂⟩ ⟨hzw₁, hj₁⟩)
  have hj₁₃ : j₁ ≠ j₃ := fun h ↦ hw₃₁ (fiveCycleA_inter_subsingleton hc34
    (fiveCycleD_not_C hz) j₁ ⟨hzw₃, h ▸ hj₃⟩ ⟨hzw₁, hj₁⟩)
  have hj₂₃ : j₂ ≠ j₃ := fun h ↦ hw₃₂ (fiveCycleA_inter_subsingleton hc34
    (fiveCycleD_not_C hz) j₂ ⟨hzw₃, h ▸ hj₃⟩ ⟨hzw₂, hj₂⟩)
  let s : Finset (Fin 5) := {j₁, j₂, j₃}
  have hcard : s.card = 3 := by simp [s, hj₁₂, hj₁₃, hj₂₃]
  have hs_hit : ∀ m ∈ s, ∃ w ∈ fiveCycleA G v m, G.Adj z w := by
    intro m hm
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨w₁, hj₁, hzw₁⟩
    · exact ⟨w₂, hj₂, hzw₂⟩
    · exact ⟨w₃, hj₃, hzw₃⟩
  have hs_pat : ∀ t : Finset (Fin 5), t.card = 3 →
      (∃ k : Fin 5, k ∈ t ∧ k + 1 ∈ t ∧ k + 2 ∈ t) ∨
      (∃ i : Fin 5, i ∈ t ∧ i + 1 ∈ t ∧ i + 3 ∈ t) := by decide
  rcases hs_pat s hcard with ⟨k, hk0, hk1, hk2⟩ | ⟨i, hi0, hi1, hi3⟩
  · obtain ⟨u₀, hu₀, h0⟩ := hs_hit k hk0
    obtain ⟨u₁, hu₁, h1⟩ := hs_hit (k + 1) hk1
    obtain ⟨u₂, hu₂, h2⟩ := hs_hit (k + 2) hk2
    exact False.elim (fiveCycleD_not_three_consec hc34 hfree hdeg hv_inj hv_adj
      hz hu₀ hu₁ hu₂ h0 h1 h2)
  · obtain ⟨a₀, ha₀, hza₀⟩ := hs_hit i hi0
    obtain ⟨a₁, ha₁, hza₁⟩ := hs_hit (i + 1) hi1
    obtain ⟨a₃, ha₃, hza₃⟩ := hs_hit (i + 3) hi3
    refine ⟨i, a₀, a₁, a₃, ha₀, ha₁, ha₃, ?_⟩
    ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hzw ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hnbr_U hzw
      have hm_cases : ∀ i m : Fin 5,
          i = m ∨ m = i + 1 ∨ m = i + 3 ∨ m = i + 2 ∨ m = i + 4 := by decide
      rcases hm_cases i m with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hz) i
          ⟨hzw, hm⟩ ⟨hza₀, ha₀⟩)
      · exact Or.inr (Or.inl (fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hz) (i + 1)
          ⟨hzw, hm⟩ ⟨hza₁, ha₁⟩))
      · exact Or.inr (Or.inr (fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hz) (i + 3)
          ⟨hzw, hm⟩ ⟨hza₃, ha₃⟩))
      · exact False.elim (fiveCycleD_not_three_consec hc34 hfree hdeg hv_inj hv_adj
          hz ha₀ ha₁ hm hza₀ hza₁ hzw)
      · have hi41 : (i + 4) + 1 = i := by fin_cases i <;> decide
        have hi42 : (i + 4) + 2 = i + 1 := by fin_cases i <;> decide
        exact False.elim (fiveCycleD_not_three_consec hc34 hfree hdeg hv_inj hv_adj
          hz hm (hi41.symm ▸ ha₀) (hi42.symm ▸ ha₁) hzw hza₀ hza₁)
    · rcases hw with rfl | rfl | rfl <;> assumption

end NonemptyDHubs

end Papers.arxiv_2404_10996
