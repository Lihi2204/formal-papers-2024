

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Aragão, João Pedro Marciano, Walner
   Mendonça, "Degree conditions for Ramsey goodness of paths", arXiv:2403.13742,
   https://arxiv.org/abs/2403.13742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13742.Defs

import Mathlib.Tactic.Positivity
import Papers.arxiv_2403_13742.Decomposition
import Papers.arxiv_2403_13742.MultipartiteTuran

/-!
# Improved Minimum-Degree Triangle–Path Ramsey Theorem and the $r = 3$ Conjecture Case

This module formalizes Theorem 1.2, its Section 5 proof, the $r = 3$ case of Conjecture 1.3, and
the resulting Haxell-independent second proof of the $r = 3$ case of Theorem 1.1 of
Aragão–Marciano–Mendonça, *Degree conditions for Ramsey goodness of paths* (`arXiv:2403.13742`):

1. **Theorem 1.2**: For all $t, k \in \mathbb{N}$ and every finite
   graph $G$ on $n$ vertices with $2(t - 1)k < n \le 2(t - 1)(k + 1)$ and
   $\delta(G) \ge \lfloor n / 2 \rfloor + \lfloor \lceil n / 2 \rceil / (k + 1) \rfloor$,
   $G \to (K_3, P_t)$
   (`SimpleGraph.isEdgeRamsey₂_completeGraph_three_pathGraph_of_minDegree`), proved via
   red-neighborhood linear-path extraction (`Decomposition.lean`) when $\Delta(R) \ge \lceil n / 2
   \rceil$ and the $(2k + 1)$-component decomposition combined with the unbalanced odd-multipartite
   blow-up Turán corollary (`MultipartiteTuran.lean`) when $\Delta(R) < \lceil n / 2 \rceil$.
2. **Conjecture 1.3 at $r = 3$**: Complete proof of
   `SimpleGraph.CliquePathMinDegreeConjectureAt 3`
   (`SimpleGraph.cliquePathMinDegreeConjectureAt_three`) via `SimpleGraph.ceil_div_mul_eq_sub_div`.
3. **Second proof of Theorem 1.1 at $r = 3$**: Independent proof of
   $G \to (K_3, P_t)$ from $n \ge 2(t - 1) + 1$ and $\delta(G) \ge n - \lceil t / 2 \rceil$
   (`SimpleGraph.isEdgeRamsey₂_completeGraph_three_pathGraph_of_sub_ceil_le_minDegree`) without
   using Haxell's transversal theorem.
4. **Intended-domain non-vacuity witness**: Concrete verification on $(C_{10})^c$ at
   $t = 4, k = 1, n = 10$, which is strictly below the $n - \lceil t / 2 \rceil = 8$ degree
   threshold yet achieves exact equality $\delta((C_{10})^c) = 7 = \lfloor 10 / 2 \rfloor +
   \lfloor \lceil 10 / 2 \rceil / 2 \rfloor$ and arrows $(K_3, P_4)$
   (`SimpleGraph.compl_cycleGraph_ten_triangle_path_four_witness`).

## Main declarations

* `SimpleGraph.isEdgeRamsey₂_completeGraph_three_pathGraph_of_minDegree`: Theorem 1.2.
* `SimpleGraph.cliquePathMinDegreeConjectureAt_three`: proof of Conjecture 1.3 at $r = 3$.
* `SimpleGraph.isEdgeRamsey₂_completeGraph_three_pathGraph_of_sub_ceil_le_minDegree`: independent
  second proof of the $r = 3$ case of Theorem 1.1.
* `SimpleGraph.compl_cycleGraph_ten_triangle_path_four_witness`: intended-domain non-vacuity
  witness on `(cycleGraph 10)ᶜ` at $t = 4, k = 1, n = 10$.

## Source correspondence

Source file: `main.tex`:
* Lines 217–222 and 539–611 (`\label{thm:k3-more-vertices}`, Theorem 1.2 and its proof in
  Section 5) — `SimpleGraph.isEdgeRamsey₂_completeGraph_three_pathGraph_of_minDegree`,
  `SimpleGraph.compl_cycleGraph_ten_triangle_path_four_witness`.
* Lines 230–237 (`\label{conj:main}` at $r = 3$) —
  `SimpleGraph.cliquePathMinDegreeConjectureAt_three`.
* Line 224 (second proof of the $r = 3$ case of `\label{thm:Kr}` from
  `\label{thm:k3-more-vertices}`) —
  `SimpleGraph.isEdgeRamsey₂_completeGraph_three_pathGraph_of_sub_ceil_le_minDegree`.

## Formalization Notes

None. Note that Section 5 invokes Lemma 4.1 on $B$ at
$d = 2 \lfloor \frac{1}{k + 1} \lceil n / 2 \rceil \rfloor + 1$, which equals $3$ when
$t = 2, k = 1, n = 3$; `SimpleGraph.exists_finpartition_connectedComponent_isHamiltonian_walk`
from `Decomposition.lean` supplies component isolation, $\lfloor d / 2 \rfloor + 1 \le |A_i|$, and
induced Hamiltonian paths yielding $|A_i| \le t - 1$ for all $1 \le d$, without requiring
Hamiltonian cycles on $2$-vertex parts.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Arithmetic, Two-Color Edge-Labeling, and Subgraph Containment Helpers -/

private lemma natCeil_div_two (t : ℕ) : ⌈(t : ℚ) / 2⌉₊ = (t + 1) / 2 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · set m := (t + 1) / 2
    have hm_pos : m ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hm_pos]
    constructor
    · rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 2)]
      have hlt : (m - 1) * 2 < t := by omega
      exact_mod_cast hlt
    · rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2)]
      have hle : t ≤ m * 2 := by omega
      exact_mod_cast hle

private lemma sub_div_mono {c m k : ℕ} (hcm : c ≤ m) :
    c - c / (k + 1) ≤ m - m / (k + 1) := by
  rw [← ceil_div_mul_eq_sub_div c k, ← ceil_div_mul_eq_sub_div m k]
  refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact_mod_cast hcm

private lemma le_two_mul_div_add_one {t k c : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k)
    (hc : (t - 1) * k + 1 ≤ c) : t ≤ 2 * (c / (k + 1)) + 1 := by
  have hdiv_le : t / 2 ≤ c / (k + 1) := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr ?_
    have hq : 1 ≤ t / 2 := by omega
    have hrem : 2 * (t / 2) + t % 2 = t := Nat.div_add_mod t 2
    have hmul : (t / 2 - 1 + t % 2) * 1 ≤ (t / 2 - 1 + t % 2) * k :=
      Nat.mul_le_mul_left _ hk
    have hexp : (t - 1) * k = (t / 2) * k + (t / 2 - 1 + t % 2) * k := by
      rw [← add_mul]
      congr 1
      omega
    calc (t / 2) * (k + 1) = (t / 2) * k + t / 2 := by ring
      _ ≤ (t / 2) * k + (t / 2 - 1 + t % 2) + 1 := by omega
      _ ≤ (t / 2) * k + (t / 2 - 1 + t % 2) * k + 1 := by omega
      _ = (t - 1) * k + 1 := by rw [hexp]
      _ ≤ c := hc
  omega

private lemma pathGraph_isContained_of_le {a b : ℕ} (h : a ≤ b) : pathGraph a ⊑ pathGraph b :=
  ⟨⟨⟨Fin.castLE h, fun hab ↦ by simpa [pathGraph_adj] using hab⟩, Fin.castLE_injective h⟩⟩

private lemma top_three_isContained_of_adj {V : Type*} {H : SimpleGraph V} {u v w : V}
    (huv : H.Adj u v) (hvw : H.Adj v w) (huw : H.Adj u w) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ H := by
  let g : Fin 3 → V := fun | 0 => u | 1 => v | 2 => w
  have hinj : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [g] at hab
    all_goals first
      | rfl
      | exact (H.ne_of_adj huv hab).elim
      | exact (H.ne_of_adj huw hab).elim
      | exact (H.ne_of_adj huv.symm hab).elim
      | exact (H.ne_of_adj hvw hab).elim
      | exact (H.ne_of_adj huw.symm hab).elim
      | exact (H.ne_of_adj hvw.symm hab).elim
  refine ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  rw [top_adj] at hab
  fin_cases a <;> fin_cases b <;> dsimp [g]
  all_goals first
    | exact (hab rfl).elim | exact huv | exact huw | exact huv.symm
    | exact hvw | exact huw.symm | exact hvw.symm

private lemma labelGraph_zero_or_one_of_adj {V : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) {u v : V} (hadj : G.Adj u v) :
    (C.labelGraph 0).Adj u v ∨ (C.labelGraph 1).Adj u v := by
  match hc : C ⟨s(u, v), hadj⟩ with
  | 0 => exact Or.inl ((EdgeLabeling.labelGraph_adj u v).mpr ⟨hadj, hc⟩)
  | 1 => exact Or.inr ((EdgeLabeling.labelGraph_adj u v).mpr ⟨hadj, hc⟩)

private lemma degree_labelGraph_zero_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2)) (u : V) :
    (C.labelGraph 0).degree u + (C.labelGraph 1).degree u = G.degree u := by
  classical
  have hunion :
      (C.labelGraph 0).neighborFinset u ∪ (C.labelGraph 1).neighborFinset u =
        G.neighborFinset u := by
    ext v
    simp only [Finset.mem_union, mem_neighborFinset]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ C.labelGraph_le h0) (fun h1 ↦ C.labelGraph_le h1),
      fun h ↦ labelGraph_zero_or_one_of_adj C h⟩
  have hdisj :
      Disjoint ((C.labelGraph 0).neighborFinset u) ((C.labelGraph 1).neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj] at hv0 hv1
    obtain ⟨_, hc0⟩ := hv0
    obtain ⟨_, hc1⟩ := hv1
    exact zero_ne_one (hc0.symm.trans hc1)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj, hunion]

private lemma degree_induce_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : ↥(S : Set V)) :
    G.degree v.1 - (Fintype.card V - #S) ≤ (G.induce (S : Set V)).degree v := by
  classical
  have hmap :
      ((G.induce (S : Set V)).neighborFinset v).map (Function.Embedding.subtype _) =
        G.neighborFinset v.1 ∩ S := by
    ext w
    simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coe_subtype, Subtype.exists,
      Finset.mem_coe, induce_adj, Finset.mem_inter]
    exact ⟨fun ⟨_, hwS, hadj, rfl⟩ ↦ ⟨hadj, hwS⟩, fun ⟨hadj, hwS⟩ ↦ ⟨w, hwS, hadj, rfl⟩⟩
  have hsub : G.neighborFinset v.1 ⊆ (G.neighborFinset v.1 ∩ S) ∪ (Finset.univ \ S) := by
    intro w hw
    by_cases hwS : w ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwS⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩)
  have hle : G.degree v.1 ≤ #(G.neighborFinset v.1 ∩ S) + (Fintype.card V - #S) := by
    calc G.degree v.1 = #(G.neighborFinset v.1) := (G.card_neighborFinset_eq_degree v.1).symm
      _ ≤ #((G.neighborFinset v.1 ∩ S) ∪ (Finset.univ \ S)) := Finset.card_le_card hsub
      _ ≤ #(G.neighborFinset v.1 ∩ S) + #(Finset.univ \ S) := Finset.card_union_le _ _
      _ = #(G.neighborFinset v.1 ∩ S) + (Fintype.card V - #S) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have hind : (G.induce (S : Set V)).degree v = #(G.neighborFinset v.1 ∩ S) := by
    rw [← card_neighborFinset_eq_degree, ← hmap, Finset.card_map]
  omega

/-! ### 2. Improved Minimum-Degree Triangle–Path Ramsey Theorem -/

private lemma triangle_of_high_red_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2)) {t k : ℕ}
    (ht : 2 ≤ t) (hk : 1 ≤ k) (hn_gt : 2 * (t - 1) * k < Fintype.card V)
    (hdeg : Fintype.card V / 2 + ⌈(Fintype.card V : ℚ) / 2⌉₊ / (k + 1) ≤ G.minDegree)
    (hblue : ¬ pathGraph t ⊑ C.labelGraph 1)
    {u : V} (hu_deg : ⌈(Fintype.card V : ℚ) / 2⌉₊ ≤ (C.labelGraph 0).degree u) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ C.labelGraph 0 := by
  classical
  let R := C.labelGraph 0
  let B := C.labelGraph 1
  set n := Fintype.card V
  set c := ⌈(n : ℚ) / 2⌉₊
  have hc_eq : c = (n + 1) / 2 := natCeil_div_two n
  let S : Finset V := R.neighborFinset u
  have hS_card : #S = R.degree u := R.card_neighborFinset_eq_degree u
  have hc_le_S : c ≤ #S := hS_card ▸ hu_deg
  have hS_pos : 0 < #S := by omega
  have : Nonempty ↥(S : Set V) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hS_pos
    exact ⟨⟨x, hx⟩⟩
  let G' := G.induce (S : Set V)
  have hcard_S : Fintype.card ↥(S : Set V) = #S := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
  have hS_le_n : #S ≤ n := Finset.card_le_univ S
  have hmono : c - c / (k + 1) ≤ #S - #S / (k + 1) := sub_div_mono hc_le_S
  have hc_div_le : c / (k + 1) ≤ c := Nat.div_le_self c (k + 1)
  have hS_div_le : #S / (k + 1) ≤ #S := Nat.div_le_self #S (k + 1)
  have hG'_min : Fintype.card ↥(S : Set V) / (k + 1) ≤ G'.minDegree := by
    rw [hcard_S]
    refine le_minDegree_of_forall_le_degree G' _ fun v ↦ ?_
    have hv_ind : G.degree v.1 - (n - #S) ≤ G'.degree v := degree_induce_ge G S v
    have hv_G : n / 2 + c / (k + 1) ≤ G.degree v.1 := hdeg.trans (G.minDegree_le_degree v.1)
    omega
  have hpath_ceil : pathGraph ⌈(#S : ℚ) / k⌉₊ ⊑ G' := by
    rw [← hcard_S]
    exact pathGraph_ceil_isContained_of_minDegree (by omega : 0 < k) hG'_min
  have ht_le : t ≤ ⌈(#S : ℚ) / k⌉₊ := by
    have hlt_ceil : t - 1 < ⌈(#S : ℚ) / k⌉₊ := by
      rw [Nat.lt_ceil, lt_div_iff₀ (by positivity : (0 : ℚ) < (k : ℚ))]
      have h2mul : 2 * ((t - 1) * k) = 2 * (t - 1) * k := by ring
      have hnat : (t - 1) * k < #S := by omega
      exact_mod_cast hnat
    omega
  have hpath_t : pathGraph t ⊑ G' := (pathGraph_isContained_of_le ht_le).trans hpath_ceil
  have hred_edge : ∃ x y : ↥(S : Set V), R.Adj x.1 y.1 := by
    by_contra hno_red
    push Not at hno_red
    have hG'_le_B : G' ⊑ B :=
      ⟨⟨⟨Subtype.val, fun {x y} hadj ↦
        (labelGraph_zero_or_one_of_adj C hadj).resolve_left (hno_red x y)⟩,
        Subtype.coe_injective⟩⟩
    exact hblue (hpath_t.trans hG'_le_B)
  obtain ⟨x, y, hxyR⟩ := hred_edge
  exact top_three_isContained_of_adj
    ((R.mem_neighborFinset u x.1).mp x.2) hxyR ((R.mem_neighborFinset u y.1).mp y.2)

private lemma triangle_of_low_red_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2)) {t k : ℕ}
    (ht : 2 ≤ t) (hk : 1 ≤ k) (hn_gt : 2 * (t - 1) * k < Fintype.card V)
    (hdeg : Fintype.card V / 2 + ⌈(Fintype.card V : ℚ) / 2⌉₊ / (k + 1) ≤ G.minDegree)
    (hblue : ¬ pathGraph t ⊑ C.labelGraph 1)
    (hlow : ∀ u : V, (C.labelGraph 0).degree u < ⌈(Fintype.card V : ℚ) / 2⌉₊) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ C.labelGraph 0 := by
  classical
  let R := C.labelGraph 0
  let B := C.labelGraph 1
  set n := Fintype.card V
  set c := ⌈(n : ℚ) / 2⌉₊
  have hc_eq : c = (n + 1) / 2 := natCeil_div_two n
  have h2mul : 2 * ((t - 1) * k) = 2 * (t - 1) * k := by ring
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < n)
  have hB_min : c / (k + 1) ≤ B.minDegree := by
    refine le_minDegree_of_forall_le_degree B _ fun u ↦ ?_
    have hsum : R.degree u + B.degree u = G.degree u := degree_labelGraph_zero_add_one C u
    have huG : n / 2 + c / (k + 1) ≤ G.degree u := hdeg.trans (G.minDegree_le_degree u)
    have huR : R.degree u < c := hlow u
    omega
  set q := c / (k + 1)
  set d := 2 * q + 1
  have ht_le_d : t ≤ d := le_two_mul_div_add_one ht hk (by omega)
  have hB_free_d : (pathGraph d).Free B := fun hcont ↦
    hblue ((pathGraph_isContained_of_le ht_le_d).trans hcont)
  have hB_min_d : d / 2 ≤ B.minDegree := by
    have hd2 : d / 2 = q := by omega
    rwa [hd2]
  obtain ⟨P, hP⟩ :=
    exists_finpartition_connectedComponent_isHamiltonian_walk (by omega : 1 ≤ d) hB_free_d
      hB_min_d
  have hcomp : ∀ A ∈ P.parts, ∃ C_B : B.ConnectedComponent, (A : Set V) = C_B.supp :=
    fun A hA ↦ (hP A hA).2.2.1
  have hpart_bounds : ∀ A ∈ P.parts, q + 1 ≤ #A ∧ #A ≤ t - 1 := fun A hA ↦ by
    obtain ⟨hlb, _, _, ⟨u', v', p, hp⟩⟩ := hP A hA
    have hlb' : q + 1 ≤ #A := by
      have hd2 : d / 2 = q := by omega
      rwa [← hd2]
    refine ⟨hlb', ?_⟩
    by_contra hub
    push Not at hub
    have htA : t ≤ #A := by omega
    exact hblue ((pathGraph_isContained_of_le htA).trans
      (pathGraph_card_isContained_of_isHamiltonian_walk hp))
  have hm_eq : #P.parts = 2 * k + 1 := by
    have hsum_ub : n ≤ #P.parts * (t - 1) := by
      calc n = ∑ A ∈ P.parts, #A := by simpa [n] using P.sum_card_parts.symm
        _ ≤ ∑ _ ∈ P.parts, (t - 1) := Finset.sum_le_sum fun A hA ↦ (hpart_bounds A hA).2
        _ = #P.parts * (t - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hm_gt : 2 * k < #P.parts := by
      by_contra hle
      have hm_le : #P.parts ≤ 2 * k := by omega
      have hmul : #P.parts * (t - 1) ≤ (2 * k) * (t - 1) := Nat.mul_le_mul_right _ hm_le
      have hcomm : (2 * k) * (t - 1) = 2 * (t - 1) * k := by ring
      omega
    have hsum_lb : #P.parts * (q + 1) ≤ n := by
      calc #P.parts * (q + 1) = ∑ _ ∈ P.parts, (q + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ A ∈ P.parts, #A := Finset.sum_le_sum fun A hA ↦ (hpart_bounds A hA).1
        _ = n := by simpa [n] using P.sum_card_parts
    have hc_le : c + 1 ≤ (k + 1) * (q + 1) := by
      have hdiv : (k + 1) * q + c % (k + 1) = c := Nat.div_add_mod c (k + 1)
      have hmod : c % (k + 1) + 1 ≤ k + 1 := Nat.succ_le_of_lt (Nat.mod_lt c (by omega))
      calc c + 1 = (k + 1) * q + (c % (k + 1) + 1) := by omega
        _ ≤ (k + 1) * q + (k + 1) := by omega
        _ = (k + 1) * (q + 1) := by ring
    have hn_lt : #P.parts * (q + 1) < (2 * k + 2) * (q + 1) := by
      have hn_le_2c : n ≤ 2 * c := by omega
      calc #P.parts * (q + 1) ≤ n := hsum_lb
        _ ≤ 2 * c := hn_le_2c
        _ < 2 * (c + 1) := by omega
        _ ≤ 2 * ((k + 1) * (q + 1)) := Nat.mul_le_mul_left 2 hc_le
        _ = (2 * k + 2) * (q + 1) := by ring
    have hm_lt : #P.parts < 2 * k + 2 := Nat.lt_of_mul_lt_mul_right hn_lt
    omega
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ R.Adj u v ∧ P.part u ≠ P.part v
      symm := ⟨fun _ _ ⟨hadj, hne⟩ ↦ ⟨hadj.symm, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ R.loopless.irrefl _ hadj⟩ }
  have hH_indep : ∀ A ∈ P.parts, ∀ u ∈ A, ∀ v ∈ A, ¬ H.Adj u v := by
    intro A hA u hu v hv ⟨_, hne⟩
    exact hne ((P.part_eq_of_mem hA hu).trans (P.part_eq_of_mem hA hv).symm)
  have hH_cond : ∀ A ∈ P.parts, ∀ B' ∈ P.parts, ∀ u ∈ A,
      #((Finset.univ \ H.neighborFinset u) \ A) < k * #B' := by
    intro A hA B' hB' u hu
    set T : Finset V := (Finset.univ \ H.neighborFinset u) \ A
    have hdisj_T : Disjoint (insert u (G.neighborFinset u)) T := by
      rw [Finset.disjoint_left]
      intro v hvu hvT
      simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_neighborFinset] at hvT
      rcases Finset.mem_insert.mp hvu with rfl | hvG
      · exact hvT.2 hu
      · rw [mem_neighborFinset] at hvG
        have hu_part : P.part u = A := P.part_eq_of_mem hA hu
        have hv_mem : v ∈ P.part v := P.mem_part (Finset.mem_univ v)
        have hv_part_mem : P.part v ∈ P.parts := P.part_mem.mpr (Finset.mem_univ v)
        have hne_parts : A ≠ P.part v := fun heq ↦ hvT.2 (heq ▸ hv_mem)
        have hnotB : ¬ B.Adj u v :=
          not_adj_of_mem_parts_of_ne hcomp hA hv_part_mem hne_parts hu hv_mem
        have hR : R.Adj u v := (labelGraph_zero_or_one_of_adj C hvG).resolve_right hnotB
        exact hvT.1 ⟨hR, hu_part ▸ hne_parts⟩
    have hu_not_nb : u ∉ G.neighborFinset u := by
      rw [mem_neighborFinset]
      exact G.loopless.irrefl u
    have hcard_union : 1 + G.degree u + #T ≤ n := by
      have hle := Finset.card_le_univ (insert u (G.neighborFinset u) ∪ T)
      rw [Finset.card_union_of_disjoint hdisj_T, Finset.card_insert_of_notMem hu_not_nb,
        G.card_neighborFinset_eq_degree u] at hle
      omega
    have huG : n / 2 + q ≤ G.degree u := hdeg.trans (G.minDegree_le_degree u)
    have hc_add : c ≤ q + k * (q + 1) := by
      have hc_div_mod : (k + 1) * q + c % (k + 1) = c := Nat.div_add_mod c (k + 1)
      have hc_mod_le : c % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt c (by omega))
      calc c = (k + 1) * q + c % (k + 1) := hc_div_mod.symm
        _ ≤ (k + 1) * q + k := by omega
        _ = q + k * (q + 1) := by ring
    have hB'_lb : k * (q + 1) ≤ k * #B' :=
      Nat.mul_le_mul_left k (hpart_bounds B' hB').1
    omega
  have htriH : (⊤ : SimpleGraph (Fin 3)) ⊑ H :=
    exists_triangle_of_finpartition_odd_multipartite H P hm_eq hH_indep hH_cond
  exact htriH.trans ⟨⟨⟨id, fun h ↦ h.1⟩, Function.injective_id⟩⟩

/-- For all `t, k : ℕ` and every finite simple graph `G` on `V` satisfying
`2 * (t - 1) * k < Fintype.card V ≤ 2 * (t - 1) * (k + 1)` and
`Fintype.card V / 2 + ⌈(Fintype.card V : ℚ) / 2⌉₊ / (k + 1) ≤ G.minDegree`,
`G` is two-color edge-Ramsey for `(K_3, P_t)`. -/
theorem isEdgeRamsey₂_completeGraph_three_pathGraph_of_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t k : ℕ}
    (hn_gt : 2 * (t - 1) * k < Fintype.card V)
    (hn_le : Fintype.card V ≤ 2 * (t - 1) * (k + 1))
    (hdeg : Fintype.card V / 2 + ⌈(Fintype.card V : ℚ) / 2⌉₊ / (k + 1) ≤ G.minDegree) :
    G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 3)) (pathGraph t) := by
  classical
  set n := Fintype.card V
  have hn_pos : 0 < n := by omega
  have ht : 2 ≤ t := by
    by_contra ht1
    have ht0 : t - 1 = 0 := by omega
    rw [ht0] at hn_le
    omega
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp hn_pos
    have hc_eq : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := natCeil_div_two n
    have hv₀ := G.minDegree_le_degree v₀
    have hlt := G.degree_lt_card_verts v₀
    simp only [Nat.zero_add, Nat.div_one, hc_eq] at hdeg
    omega
  · rw [isEdgeRamsey₂_iff]
    intro C
    by_cases hblue : pathGraph t ⊑ C.labelGraph 1
    · exact Or.inr hblue
    · left
      by_cases hhigh : ∃ u : V, ⌈(n : ℚ) / 2⌉₊ ≤ (C.labelGraph 0).degree u
      · obtain ⟨u, hu_deg⟩ := hhigh
        exact triangle_of_high_red_degree G C ht hk_pos hn_gt hdeg hblue hu_deg
      · push Not at hhigh
        exact triangle_of_low_red_degree G C ht hk_pos hn_gt hdeg hblue hhigh

/-! ### 3. Minimum-Degree Clique–Path Ramsey Conjecture at `r = 3` -/

/-- The minimum-degree clique–path Ramsey conjecture `CliquePathMinDegreeConjectureAt r` holds at
`r = 3`: for all `t, k : ℕ` and every finite graph `G` on `n` vertices with
`2 * (t - 1) * k < n ≤ 2 * (t - 1) * (k + 1)` and
`n - ⌈(k / (k + 1)) * ⌈n / 2⌉₊⌉₊ ≤ G.minDegree`, `G` is two-color edge-Ramsey for `(K_3, P_t)`. -/
theorem cliquePathMinDegreeConjectureAt_three : CliquePathMinDegreeConjectureAt 3 := by
  rw [cliquePathMinDegreeConjectureAt_iff]
  intro V _ G _ t k hn_gt hn_le hdeg
  have hsub : ((3 : ℕ) : ℚ) - 1 = 2 := by norm_num
  rw [hsub] at hdeg
  set n := Fintype.card V
  set c := ⌈(n : ℚ) / 2⌉₊
  have hc_eq : c = (n + 1) / 2 := natCeil_div_two n
  rw [ceil_div_mul_eq_sub_div c k] at hdeg
  have hc_div_le : c / (k + 1) ≤ c := Nat.div_le_self c (k + 1)
  have hdeg' : n / 2 + c / (k + 1) ≤ G.minDegree := by omega
  exact isEdgeRamsey₂_completeGraph_three_pathGraph_of_minDegree G hn_gt hn_le hdeg'

/-! ### 4. Haxell-Independent Proof of the `r = 3` Threshold `n - ⌈t / 2⌉` -/

/-- Every finite simple graph `G` on `V` satisfying `2 * (t - 1) + 1 ≤ Fintype.card V` and
`Fintype.card V - ⌈(t : ℚ) / 2⌉₊ ≤ G.minDegree` is two-color edge-Ramsey for `(K_3, P_t)`. -/
theorem isEdgeRamsey₂_completeGraph_three_pathGraph_of_sub_ceil_le_minDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (hn : 2 * (t - 1) + 1 ≤ Fintype.card V)
    (hdeg : Fintype.card V - ⌈(t : ℚ) / 2⌉₊ ≤ G.minDegree) :
    G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 3)) (pathGraph t) := by
  set n := Fintype.card V
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < n)
  rcases t with _ | _ | t₀
  · rw [isEdgeRamsey₂_iff]
    exact fun _ ↦ Or.inr ⟨⟨⟨Fin.elim0, fun {x} ↦ Fin.elim0 x⟩, fun x ↦ Fin.elim0 x⟩⟩
  · rw [isEdgeRamsey₂_iff]
    refine fun _ ↦ Or.inr ⟨⟨⟨fun _ ↦ v₀, fun {x y} hxy ↦ ?_⟩,
      fun x y _ ↦ Fin.ext (by omega)⟩⟩
    rw [pathGraph_adj] at hxy
    omega
  · set t := t₀ + 2
    have ht : 2 ≤ t := by omega
    let k := (n - 1) / (2 * (t - 1))
    have hk : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * (t - 1))).mpr (by omega)
    have hn_gt : 2 * (t - 1) * k < n := by
      have hle : 2 * (t - 1) * k ≤ n - 1 := Nat.mul_div_le (n - 1) (2 * (t - 1))
      omega
    have hn_le : n ≤ 2 * (t - 1) * (k + 1) := by
      set m := n - 1
      have hm : m + 1 = n := by omega
      have hdiv : 2 * (t - 1) * k + m % (2 * (t - 1)) = m := Nat.div_add_mod m (2 * (t - 1))
      have hmod : m % (2 * (t - 1)) + 1 ≤ 2 * (t - 1) :=
        Nat.succ_le_of_lt (Nat.mod_lt m (by omega : 0 < 2 * (t - 1)))
      calc n = m + 1 := hm.symm
        _ = 2 * (t - 1) * k + (m % (2 * (t - 1)) + 1) := by omega
        _ ≤ 2 * (t - 1) * k + 2 * (t - 1) := by omega
        _ = 2 * (t - 1) * (k + 1) := by ring
    set c := ⌈(n : ℚ) / 2⌉₊
    have hc_eq : c = (n + 1) / 2 := natCeil_div_two n
    have ht_ceil : ⌈(t : ℚ) / 2⌉₊ = (t + 1) / 2 := natCeil_div_two t
    have ht_le_c : t ≤ c := by
      have h2mul : 2 * ((t - 1) * k) = 2 * (t - 1) * k := by ring
      have htk : t ≤ (t - 1) * k + 1 := by
        have hmul : (t - 1) * 1 ≤ (t - 1) * k := Nat.mul_le_mul_left _ hk
        omega
      omega
    have ht_div_le : t / (k + 1) ≤ t / 2 := Nat.div_le_div_left (by omega : 2 ≤ k + 1) (by omega)
    have hmono : t - t / (k + 1) ≤ c - c / (k + 1) := sub_div_mono ht_le_c
    have hc_div_le : c / (k + 1) ≤ c := Nat.div_le_self c (k + 1)
    have hdeg' : n / 2 + c / (k + 1) ≤ G.minDegree := by omega
    exact isEdgeRamsey₂_completeGraph_three_pathGraph_of_minDegree G hn_gt hn_le hdeg'

/-! ### 5. Intended-Domain Non-Vacuity Witness on `(cycleGraph 10)ᶜ` (`t = 4, k = 1, n = 10`) -/

/-- Intended-domain non-vacuity witness at `t = 4, k = 1, n = 10`: the complement `(cycleGraph 10)ᶜ`
is strictly sparser than `⊤`, lies in the vertex range `2 * (4 - 1) * 1 < 10 ≤ 2 * (4 - 1) * 2`,
has exact minimum degree `7 = 10 / 2 + ⌈(10 : ℚ) / 2⌉₊ / 2` strictly below the coarse threshold
`10 - ⌈(4 : ℚ) / 2⌉₊ = 8`, and is two-color edge-Ramsey for `(K_3, P_4)`. -/
theorem compl_cycleGraph_ten_triangle_path_four_witness :
    (cycleGraph 10)ᶜ ≠ ⊤ ∧
    2 * (4 - 1) * 1 < Fintype.card (Fin 10) ∧
    Fintype.card (Fin 10) ≤ 2 * (4 - 1) * (1 + 1) ∧
    ((cycleGraph 10)ᶜ).minDegree =
      Fintype.card (Fin 10) / 2 + ⌈(Fintype.card (Fin 10) : ℚ) / 2⌉₊ / (1 + 1) ∧
    ((cycleGraph 10)ᶜ).minDegree = 7 ∧
    ((cycleGraph 10)ᶜ).minDegree < Fintype.card (Fin 10) - ⌈(4 : ℚ) / 2⌉₊ ∧
    ((cycleGraph 10)ᶜ).IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 3)) (pathGraph 4) := by
  have hne_top : (cycleGraph 10)ᶜ ≠ ⊤ := by
    intro htop
    have hadj_c : ((cycleGraph 10)ᶜ).Adj 0 1 := by
      rw [htop]
      exact (by decide : (0 : Fin 10) ≠ 1)
    have hadj_cyc : (cycleGraph 10).Adj 0 1 := by decide
    exact (compl_adj (cycleGraph 10) 0 1).mp hadj_c |>.2 hadj_cyc
  have hreg : ((cycleGraph 10)ᶜ).IsRegularOfDegree 7 := fun v ↦ by
    rw [degree_compl, Fintype.card_fin, cycleGraph_degree_three_le (n := 7)]
  have hmin7 : ((cycleGraph 10)ᶜ).minDegree = 7 := hreg.minDegree_eq
  have hceil10 : ⌈(Fintype.card (Fin 10) : ℚ) / 2⌉₊ = 5 := by
    rw [Fintype.card_fin, natCeil_div_two 10]
  have hceil4 : ⌈(4 : ℚ) / 2⌉₊ = 2 := natCeil_div_two 4
  have hn_gt : 2 * (4 - 1) * 1 < Fintype.card (Fin 10) := by simp
  have hn_le : Fintype.card (Fin 10) ≤ 2 * (4 - 1) * (1 + 1) := by simp
  have hmin_eq : ((cycleGraph 10)ᶜ).minDegree =
      Fintype.card (Fin 10) / 2 + ⌈(Fintype.card (Fin 10) : ℚ) / 2⌉₊ / (1 + 1) := by
    rw [hmin7, hceil10, Fintype.card_fin]
  have hmin_lt : ((cycleGraph 10)ᶜ).minDegree < Fintype.card (Fin 10) - ⌈(4 : ℚ) / 2⌉₊ := by
    rw [hmin7, hceil4, Fintype.card_fin]
    omega
  exact ⟨hne_top, hn_gt, hn_le, hmin_eq, hmin7, hmin_lt,
    isEdgeRamsey₂_completeGraph_three_pathGraph_of_minDegree (cycleGraph 10)ᶜ hn_gt hn_le
      hmin_eq.symm.le⟩

end SimpleGraph
