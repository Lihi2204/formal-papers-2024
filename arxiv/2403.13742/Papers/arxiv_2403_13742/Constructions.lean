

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

/-!
# Extremal Tightness Constructions for Clique–Path Ramsey Degree Thresholds

This module formalizes Section 2 of Aragão–Marciano–Mendonça,
*Degree conditions for Ramsey goodness of paths* (`arXiv:2403.13742`), constructing explicit
finite simple graphs that witness the exactness of the minimum-degree thresholds for two-color
edge-Ramsey arrowing of `(K_r, P_t)`:

1. **Base-case sharpness (`2 ≤ r`, `2 ≤ t`)**: Every graph on a nonempty vertex type arrows
   `(K_1, H)` and `(H, P_1)`.
2. **Example 2.1**: On `n = (r - 1)(t - 1) + 1` vertices (`2 ≤ r`,
   `2 ≤ t`), removing a complete bipartite graph with part sizes `⌈t / 2⌉` and `⌊t / 2⌋` from `K_n`
   yields `SimpleGraph.extrCliquePathGraph r t` of minimum degree `n - ⌈t / 2⌉ - 1` that does not
   arrow `(K_r, P_t)`, proving tightness of Theorem 1.1.
3. **Example 2.2**: For `2 ≤ r` and
   `(r - 1)(t - 1)k < n ≤ (r - 1)(t - 1)(k + 1)`, placing `k + 1` balanced cliques inside each of
   the `r - 1` balanced parts of the Turán graph `T_{r - 1}(n)` yields
   `SimpleGraph.manyVtxCliquePathGraph n r k` of minimum degree
   `n - ⌈(k / (k + 1)) ⌈n / (r - 1)⌉⌉ - 1` that does not arrow `(K_r, P_t)`, motivating
   Conjecture 1.3 and proving tightness of Theorem 1.2 at `r = 3`.

## Main declarations

* `SimpleGraph.isEdgeRamsey₂_completeGraph_one_left`,
  `SimpleGraph.isEdgeRamsey₂_pathGraph_one_right`: sharpness of `2 ≤ r` and `2 ≤ t` on nonempty
  host graphs.
* `SimpleGraph.extrCliquePathGraph`, `SimpleGraph.extrCliquePathGraph_def`,
  `SimpleGraph.extrCliquePathGraph_adj`: extremal graph on `(r - 1)(t - 1) + 1` vertices obtained
  by deleting a `K_{⌈t / 2⌉, ⌊t / 2⌋}` from the complete graph.
* `SimpleGraph.extrCliquePathGraph_minDegree`,
  `SimpleGraph.not_isEdgeRamsey₂_extrCliquePathGraph`,
  `SimpleGraph.exists_not_isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree`: exact minimum degree
  and non-arrowing proof for `SimpleGraph.extrCliquePathGraph`.
* `SimpleGraph.manyVtxCliquePathGraph`, `SimpleGraph.manyVtxCliquePathGraph_def`,
  `SimpleGraph.manyVtxCliquePathGraph_adj`: modular balanced Turán-clique construction on `Fin n`.
* `SimpleGraph.manyVtxCliquePathGraph_minDegree`,
  `SimpleGraph.not_isEdgeRamsey₂_manyVtxCliquePathGraph`,
  `SimpleGraph.exists_not_isEdgeRamsey₂_manyVtx`,
  `SimpleGraph.exists_not_isEdgeRamsey₂_completeGraph_three_pathGraph`: exact minimum degree,
  non-arrowing proof, and `r = 3` floor-form tightness corollary.

## Source correspondence

Source file: `main.tex` (`\label{sec:example}`, lines 267–304):
* Lines 269–282 (`\label{ex:extr-Kr}`, Example 2.1) —
  `SimpleGraph.extrCliquePathGraph`, `SimpleGraph.extrCliquePathGraph_def`,
  `SimpleGraph.extrCliquePathGraph_adj`, `SimpleGraph.extrCliquePathGraph_minDegree`,
  `SimpleGraph.not_isEdgeRamsey₂_extrCliquePathGraph`,
  `SimpleGraph.exists_not_isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree`,
  `SimpleGraph.isEdgeRamsey₂_completeGraph_one_left`,
  `SimpleGraph.isEdgeRamsey₂_pathGraph_one_right`.
* Lines 225–228 and 284–303 (`\label{ex:many-vtx}`, Example 2.2) —
  `SimpleGraph.manyVtxCliquePathGraph`, `SimpleGraph.manyVtxCliquePathGraph_def`,
  `SimpleGraph.manyVtxCliquePathGraph_adj`, `SimpleGraph.manyVtxCliquePathGraph_minDegree`,
  `SimpleGraph.not_isEdgeRamsey₂_manyVtxCliquePathGraph`,
  `SimpleGraph.exists_not_isEdgeRamsey₂_manyVtx`,
  `SimpleGraph.exists_not_isEdgeRamsey₂_completeGraph_three_pathGraph`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Arithmetic, Counting, and Monochromatic Obstruction Helpers -/

private lemma natCeil_div_eq_add_div (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ⌈(n : ℚ) / (d : ℚ)⌉₊ = (n + d - 1) / d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.div_eq_of_lt (by omega : d - 1 < d)]
  · set m := (n + d - 1) / d
    set rem := (n + d - 1) % d
    have hm_pos : 0 < m := Nat.div_pos (by omega) (by omega)
    have hdiv : d * m + rem = n + d - 1 := Nat.div_add_mod (n + d - 1) d
    have hmod : rem < d := Nat.mod_lt _ (by omega)
    have hd_pos : (0 : ℚ) < (d : ℚ) := by positivity
    rw [Nat.ceil_eq_iff (by omega)]
    have hm_mul : m * d = d * m := mul_comm m d
    constructor
    · rw [lt_div_iff₀ hd_pos]
      have hlt : (m - 1) * d < n := by
        have hm_split : m * d = (m - 1) * d + d := by
          calc m * d = (m - 1 + 1) * d := by rw [Nat.sub_add_cancel hm_pos]
            _ = (m - 1) * d + d := by ring
        omega
      exact_mod_cast hlt
    · rw [div_le_iff₀ hd_pos]
      have hle : n ≤ m * d := by omega
      exact_mod_cast hle

private lemma card_filter_val_Ico {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    #(Finset.univ.filter fun v : Fin N ↦ a ≤ v.val ∧ v.val < b) = b - a := by
  let emb : Fin (b - a) ↪ Fin N :=
    ⟨fun i ↦ ⟨a + i.val, by omega⟩, fun i j hij ↦ by
      have hval : a + i.val = a + j.val := congrArg Fin.val hij
      exact Fin.ext (by omega)⟩
  have hemb : ∀ i : Fin (b - a), (emb i).val = a + i.val := fun _ ↦ rfl
  have hmap : Finset.univ.map emb = Finset.univ.filter fun v : Fin N ↦ a ≤ v.val ∧ v.val < b := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, fun ⟨hav, hvb⟩ ↦ ⟨⟨v.val - a, by omega⟩, Fin.ext ?_⟩⟩
    · rintro ⟨i, rfl⟩
      rw [hemb]
      exact ⟨by omega, by omega⟩
    · rw [hemb]
      change a + (v.val - a) = v.val
      omega
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma mul_add_lt_iff_lt_div {M m i q : ℕ} (hi : i < m) :
    m * q + i < M ↔ q < (M + (m - 1 - i)) / m := by
  have hm : 0 < m := by omega
  have hqm : (q + 1) * m = m * q + m := by ring
  rw [Nat.lt_iff_add_one_le]
  constructor
  · intro hle
    have hmul : (q + 1) * m ≤ M + (m - 1 - i) := by omega
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hm).mpr hmul)
  · intro hlt
    have hmul : (q + 1) * m ≤ M + (m - 1 - i) :=
      (Nat.le_div_iff_mul_le hm).mp (Nat.succ_le_of_lt hlt)
    omega

private def modClassEmb (M : ℕ) {m i : ℕ} (hi : i < m) :
    Fin ((M + (m - 1 - i)) / m) ↪ Fin M where
  toFun q := ⟨m * q.val + i, (mul_add_lt_iff_lt_div hi).mpr q.isLt⟩
  inj' q₁ q₂ h := by
    have hval : m * q₁.val + i = m * q₂.val + i := congrArg Fin.val h
    have hm : 0 < m := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (by omega))

private lemma map_univ_modClassEmb (M : ℕ) {m i : ℕ} (hi : i < m) :
    Finset.univ.map (modClassEmb M hi) = Finset.univ.filter fun x : Fin M ↦ x.val % m = i := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, modClassEmb]
  refine ⟨?_, fun hmod ↦ ?_⟩
  · rintro ⟨q, rfl⟩
    change (m * q.val + i) % m = i
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  · have hx_eq : m * (x.val / m) + i = x.val := by
      have hdiv := Nat.div_add_mod x.val m
      rwa [hmod] at hdiv
    have hq_lt : x.val / m < (M + (m - 1 - i)) / m :=
      (mul_add_lt_iff_lt_div hi).mp (hx_eq.symm ▸ x.isLt)
    exact ⟨⟨x.val / m, hq_lt⟩, Fin.ext hx_eq⟩

private lemma card_filter_mod_eq (M : ℕ) {m i : ℕ} (hi : i < m) :
    #(Finset.univ.filter fun x : Fin M ↦ x.val % m = i) = (M + (m - 1 - i)) / m := by
  rw [← map_univ_modClassEmb M hi, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_mod_and_div_mod (n : ℕ) {d m i j : ℕ} (hi : i < d) (hj : j < m) :
    #(Finset.univ.filter fun x : Fin n ↦ x.val % d = i ∧ (x.val / d) % m = j) =
      ((n + (d - 1 - i)) / d + (m - 1 - j)) / m := by
  have hd : 0 < d := by omega
  set c := (n + (d - 1 - i)) / d
  have hval_div : ∀ q : Fin c, (modClassEmb n hi q).val / d = q.val := by
    intro q
    change (d * q.val + i) / d = q.val
    rw [show d * q.val + i = i + q.val * d by ring, Nat.add_mul_div_right _ _ hd,
      Nat.div_eq_of_lt hi, zero_add]
  have hmap : (Finset.univ.filter fun q : Fin c ↦ q.val % m = j).map (modClassEmb n hi) =
      Finset.univ.filter fun x : Fin n ↦ x.val % d = i ∧ (x.val / d) % m = j := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨hxi, hxj⟩ ↦ ?_⟩
    · rintro ⟨q, hqj, rfl⟩
      have hx_mem : modClassEmb n hi q ∈ Finset.univ.filter fun y : Fin n ↦ y.val % d = i := by
        rw [← map_univ_modClassEmb n hi]
        exact Finset.mem_map_of_mem _ (Finset.mem_univ q)
      rw [Finset.mem_filter] at hx_mem
      exact ⟨hx_mem.2, by rw [hval_div q, hqj]⟩
    · have hx_mem : x ∈ Finset.univ.map (modClassEmb n hi) := by
        rw [map_univ_modClassEmb n hi, Finset.mem_filter]
        exact ⟨Finset.mem_univ x, hxi⟩
      rw [Finset.mem_map] at hx_mem
      obtain ⟨q, -, rfl⟩ := hx_mem
      exact ⟨q, by rwa [← hval_div q], rfl⟩
  rw [← hmap, Finset.card_map, card_filter_mod_eq c hj]

private lemma not_top_isContained_of_map_ne {V : Type*} {H : SimpleGraph V} {r b : ℕ}
    (hbr : b < r) (φ : V → Fin b) (hφ : ∀ {u v : V}, H.Adj u v → φ u ≠ φ v) :
    ¬ ((⊤ : SimpleGraph (Fin r)) ⊑ H) := by
  rintro ⟨g⟩
  have hinj : Function.Injective (φ ∘ g) := by
    intro x y hxy
    by_contra hne
    exact hφ (g.toHom.map_adj hne) hxy
  have hcard := Fintype.card_le_of_injective (φ ∘ g) hinj
  simp only [Fintype.card_fin] at hcard
  omega

private lemma not_pathGraph_isContained_of_fiber_card_lt {V β : Type*} [Fintype V]
    [DecidableEq β] {H : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) (ψ : V → β)
    (hψ : ∀ {u v : V}, H.Adj u v → ψ u = ψ v)
    (hcard : ∀ b : β, #(Finset.univ.filter fun v : V ↦ ψ v = b) < t) :
    ¬ (pathGraph t ⊑ H) := by
  rintro ⟨f⟩
  have hwalk : ∀ {x y : Fin t}, (pathGraph t).Walk x y → ψ (f x) = ψ (f y) := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hψ (f.toHom.map_adj hadj)).trans ih
  let x₀ : Fin t := ⟨0, ht⟩
  have hsub : Finset.univ.map f.toEmbedding ⊆ Finset.univ.filter fun v : V ↦ ψ v = ψ (f x₀) := by
    intro v hv
    rw [Finset.mem_map] at hv
    obtain ⟨x, -, rfl⟩ := hv
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hwalk ((preconnected_pathGraph t x x₀).some)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
  exact (hle.trans_lt (hcard (ψ (f x₀)))).false

/-! ### 2. Base-Case Sharpness (`r = 1` and `t = 1`) -/

/-- Every graph on a nonempty vertex type is two-color edge-Ramsey for `(K_1, H)`, witnessing the
sharpness of `2 ≤ r` in non-arrowing constructions on nonempty graphs. -/
theorem isEdgeRamsey₂_completeGraph_one_left {V W : Type*} [Nonempty V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 1)) H := by
  rw [isEdgeRamsey₂_iff]
  intro C
  let v₀ : V := Classical.arbitrary V
  refine Or.inl ⟨⟨⟨fun _ ↦ v₀, fun {x y} hxy ↦ ?_⟩, Function.injective_of_subsingleton _⟩⟩
  exact absurd (Subsingleton.elim x y) hxy

/-- Every graph on a nonempty vertex type is two-color edge-Ramsey for `(H, P_1)`, witnessing the
sharpness of `2 ≤ t` in non-arrowing constructions on nonempty graphs. -/
theorem isEdgeRamsey₂_pathGraph_one_right {V W : Type*} [Nonempty V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsEdgeRamsey₂ H (pathGraph 1) := by
  rw [isEdgeRamsey₂_iff]
  intro C
  let v₀ : V := Classical.arbitrary V
  refine Or.inr ⟨⟨⟨fun _ ↦ v₀, fun {x y} hxy ↦ ?_⟩, Function.injective_of_subsingleton _⟩⟩
  rw [pathGraph_adj] at hxy
  omega

/-! ### 3. Complete Graph Minus a Balanced Complete Bipartite Graph -/

/-- Extremal graph on `(r - 1) * (t - 1) + 1` vertices obtained from the complete graph by
deleting all edges between the two disjoint intervals
`{u | (r - 2) * (t - 1) ≤ u.val ∧ u.val < (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊}` and
`{v | (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ≤ v.val}` of sizes `⌈t / 2⌉` and `⌊t / 2⌋`. -/
def extrCliquePathGraph (r t : ℕ) : SimpleGraph (Fin ((r - 1) * (t - 1) + 1)) where
  Adj u v :=
    u ≠ v ∧
      ¬ (((r - 2) * (t - 1) ≤ u.val ∧ u.val < (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ∧
            (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ≤ v.val) ∨
          ((r - 2) * (t - 1) ≤ v.val ∧ v.val < (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ∧
            (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ≤ u.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hor ↦ h.2 hor.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.extrCliquePathGraph`. -/
theorem extrCliquePathGraph_def (r t : ℕ) :
    (extrCliquePathGraph r t).Adj =
      fun u v ↦
        u ≠ v ∧
          ¬ (((r - 2) * (t - 1) ≤ u.val ∧ u.val < (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ∧
                (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ≤ v.val) ∨
              ((r - 2) * (t - 1) ≤ v.val ∧ v.val < (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ∧
                (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ≤ u.val)) := by
  rfl

/-- Characterization of adjacency in `SimpleGraph.extrCliquePathGraph`. -/
@[simp, grind =]
theorem extrCliquePathGraph_adj {r t : ℕ} {u v : Fin ((r - 1) * (t - 1) + 1)} :
    (extrCliquePathGraph r t).Adj u v ↔
      u ≠ v ∧
        ¬ (((r - 2) * (t - 1) ≤ u.val ∧ u.val < (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ∧
              (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ≤ v.val) ∨
            ((r - 2) * (t - 1) ≤ v.val ∧ v.val < (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ∧
              (r - 2) * (t - 1) + ⌈(t : ℚ) / 2⌉₊ ≤ u.val)) := by
  rfl

/-- Decidable adjacency instance for `SimpleGraph.extrCliquePathGraph`. -/
instance instDecidableRelExtrCliquePathGraphAdj (r t : ℕ) :
    DecidableRel (extrCliquePathGraph r t).Adj :=
  fun _ _ ↦ decidable_of_iff' _ extrCliquePathGraph_adj

/-- For `2 ≤ r` and `2 ≤ t`, `SimpleGraph.extrCliquePathGraph r t` has exact minimum degree
`((r - 1) * (t - 1) + 1) - ⌈(t : ℚ) / 2⌉₊ - 1`. -/
theorem extrCliquePathGraph_minDegree {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    (extrCliquePathGraph r t).minDegree = ((r - 1) * (t - 1) + 1) - ⌈(t : ℚ) / 2⌉₊ - 1 := by
  set N := (r - 1) * (t - 1) + 1
  set a := (r - 2) * (t - 1)
  set c := ⌈(t : ℚ) / 2⌉₊
  set b := a + c
  have hc_eq : c = (t + 1) / 2 := by
    simpa [c] using natCeil_div_eq_add_div t (d := 2) (by omega)
  have hN_eq : N = a + t := by
    have hr1 : r - 1 = (r - 2) + 1 := by omega
    have hmul : (r - 1) * (t - 1) = a + (t - 1) := by rw [hr1, add_mul, one_mul]
    omega
  have hb_lt_N : b < N := by omega
  let U₁ : Finset (Fin N) := Finset.univ.filter fun w : Fin N ↦ a ≤ w.val ∧ w.val < b
  let U₂ : Finset (Fin N) := Finset.univ.filter fun w : Fin N ↦ b ≤ w.val ∧ w.val < N
  have hcard_U₁ : #U₁ = c := by
    rw [card_filter_val_Ico (by omega) (by omega)]
    omega
  have hcard_U₂ : #U₂ = t / 2 := by
    rw [card_filter_val_Ico (by omega) (le_refl N)]
    omega
  have hdeg_ge : ∀ v : Fin N, N - c - 1 ≤ (extrCliquePathGraph r t).degree v := by
    intro v
    by_cases hva : v.val < a
    · have hnb : (extrCliquePathGraph r t).neighborFinset v = Finset.univ.erase v := by
        ext w
        simp only [mem_neighborFinset, extrCliquePathGraph_adj, Finset.mem_erase,
          Finset.mem_univ, and_true, ne_comm]
        exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, by omega⟩⟩
      rw [← card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
      omega
    · by_cases hvb : v.val < b
      · have hnb : (extrCliquePathGraph r t).neighborFinset v = Finset.univ \ insert v U₂ := by
          ext w
          simp only [mem_neighborFinset, extrCliquePathGraph_adj, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_filter, U₂]
          refine ⟨fun ⟨hne, hnot⟩ hw ↦ ?_, fun h ↦ ?_⟩
          · rcases hw with rfl | ⟨hbw, _⟩
            · exact hne rfl
            · exact hnot (Or.inl ⟨by omega, hvb, hbw⟩)
          · rw [not_or] at h
            refine ⟨Ne.symm h.1, ?_⟩
            rintro (⟨_, _, hbw⟩ | ⟨_, _, hbu⟩)
            · exact h.2 ⟨hbw, w.isLt⟩
            · omega
        have hv_not : v ∉ U₂ := by
          simp only [Finset.mem_filter, U₂]
          omega
        rw [← card_neighborFinset_eq_degree, hnb,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem hv_not, hcard_U₂]
        omega
      · have hnb : (extrCliquePathGraph r t).neighborFinset v = Finset.univ \ insert v U₁ := by
          ext w
          simp only [mem_neighborFinset, extrCliquePathGraph_adj, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_filter, U₁]
          refine ⟨fun ⟨hne, hnot⟩ hw ↦ ?_, fun h ↦ ?_⟩
          · rcases hw with rfl | ⟨haw, hwb⟩
            · exact hne rfl
            · exact hnot (Or.inr ⟨haw, hwb, by omega⟩)
          · rw [not_or] at h
            refine ⟨Ne.symm h.1, ?_⟩
            rintro (⟨_, hub, _⟩ | ⟨haw, hwb, _⟩)
            · omega
            · exact h.2 ⟨haw, hwb⟩
        have hv_not : v ∉ U₁ := by
          simp only [Finset.mem_filter, U₁]
          omega
        rw [← card_neighborFinset_eq_degree, hnb,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem hv_not, hcard_U₁]
        omega
  let v₀ : Fin N := ⟨b, hb_lt_N⟩
  have hdeg_v₀ : (extrCliquePathGraph r t).degree v₀ = N - c - 1 := by
    have hnb : (extrCliquePathGraph r t).neighborFinset v₀ = Finset.univ \ insert v₀ U₁ := by
      ext w
      simp only [mem_neighborFinset, extrCliquePathGraph_adj, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_filter, U₁, v₀]
      refine ⟨fun ⟨hne, hnot⟩ hw ↦ ?_, fun h ↦ ?_⟩
      · rcases hw with rfl | ⟨haw, hwb⟩
        · exact hne rfl
        · exact hnot (Or.inr ⟨haw, hwb, le_refl b⟩)
      · rw [not_or] at h
        refine ⟨Ne.symm h.1, ?_⟩
        rintro (⟨_, hub, _⟩ | ⟨haw, hwb, _⟩)
        · omega
        · exact h.2 ⟨haw, hwb⟩
    have hv₀_not : v₀ ∉ U₁ := by
      simp only [Finset.mem_filter, U₁, v₀]
      omega
    rw [← card_neighborFinset_eq_degree, hnb,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hv₀_not, hcard_U₁]
    omega
  have : Nonempty (Fin N) := ⟨v₀⟩
  exact le_antisymm
    ((minDegree_le_degree (extrCliquePathGraph r t) v₀).trans_eq hdeg_v₀)
    (le_minDegree_of_forall_le_degree (extrCliquePathGraph r t) _ hdeg_ge)

/-- For `2 ≤ r` and `2 ≤ t`, `SimpleGraph.extrCliquePathGraph r t` is not two-color edge-Ramsey
for `(K_r, P_t)`. -/
theorem not_isEdgeRamsey₂_extrCliquePathGraph {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ¬ (extrCliquePathGraph r t).IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) := by
  rw [isEdgeRamsey₂_iff, not_forall]
  set N := (r - 1) * (t - 1) + 1
  set a := (r - 2) * (t - 1)
  set c := ⌈(t : ℚ) / 2⌉₊
  set b := a + c
  have hc_eq : c = (t + 1) / 2 := by
    simpa [c] using natCeil_div_eq_add_div t (d := 2) (by omega)
  have hN_eq : N = a + t := by
    have hr1 : r - 1 = (r - 2) + 1 := by omega
    have hmul : (r - 1) * (t - 1) = a + (t - 1) := by rw [hr1, add_mul, one_mul]
    omega
  let blueBlock : Fin N → ℕ := fun u ↦
    if u.val < a then u.val / (t - 1) else if u.val < b then r - 2 else r - 1
  let C : (extrCliquePathGraph r t).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if blueBlock u = blueBlock v then 1 else 0)
      (fun u v _ ↦ by simp only [eq_comm])
  refine ⟨C, ?_⟩
  rw [not_or]
  refine ⟨?_, ?_⟩
  · let redPart : Fin N → Fin (r - 1) := fun u ↦
      ⟨if u.val < a then u.val / (t - 1) else r - 2, by
        split_ifs with hua
        · have hlt : u.val / (t - 1) < r - 2 :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < t - 1)).mpr hua
          omega
        · omega⟩
    refine not_top_isContained_of_map_ne (by omega : r - 1 < r) redPart ?_
    intro u v hadj0 heq
    rw [EdgeLabeling.labelGraph_adj] at hadj0
    obtain ⟨hadj, hcol⟩ := hadj0
    change C.get u v hadj = 0 at hcol
    rw [EdgeLabeling.get_mk, ite_eq_right_iff] at hcol
    have hval : (redPart u).val = (redPart v).val := congrArg Fin.val heq
    simp only [redPart] at hval
    by_cases hua : u.val < a
    · have hu_div : u.val / (t - 1) < r - 2 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < t - 1)).mpr hua
      have hva : v.val < a := by
        by_contra hvna
        simp only [hua, hvna, ↓reduceIte] at hval
        omega
      simp only [hua, hva, ↓reduceIte] at hval
      exact one_ne_zero (hcol (by simp [blueBlock, hua, hva, hval]))
    · have hvna : ¬ v.val < a := by
        intro hva
        have hv_div : v.val / (t - 1) < r - 2 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < t - 1)).mpr hva
        simp only [hua, hva, ↓reduceIte] at hval
        omega
      rw [extrCliquePathGraph_adj] at hadj
      have hsame : blueBlock u = blueBlock v := by
        simp only [blueBlock, hua, hvna, ↓reduceIte]
        by_cases hub : u.val < b <;> by_cases hvb : v.val < b
        · simp only [hub, hvb]
        · exfalso
          exact hadj.2 (Or.inl ⟨by omega, hub, by omega⟩)
        · exfalso
          exact hadj.2 (Or.inr ⟨by omega, hvb, by omega⟩)
        · simp only [hub, hvb]
      exact one_ne_zero (hcol hsame)
  · refine not_pathGraph_isContained_of_fiber_card_lt (by omega : 1 ≤ t) blueBlock ?_ ?_
    · intro u v hadj1
      rw [EdgeLabeling.labelGraph_adj] at hadj1
      obtain ⟨hadj, hcol⟩ := hadj1
      change C.get u v hadj = 1 at hcol
      rw [EdgeLabeling.get_mk, ite_eq_left_iff] at hcol
      by_contra hne
      exact zero_ne_one (hcol hne)
    · intro k
      by_cases hk : k < r - 2
      · have hsub : (Finset.univ.filter fun v : Fin N ↦ blueBlock v = k) ⊆
            Finset.univ.filter fun v : Fin N ↦ k * (t - 1) ≤ v.val ∧ v.val < (k + 1) * (t - 1) := by
          intro v hv
          rw [Finset.mem_filter] at hv ⊢
          obtain ⟨-, hvk⟩ := hv
          have hva : v.val < a := by
            by_contra hvna
            simp only [blueBlock, hvna, ↓reduceIte] at hvk
            split_ifs at hvk <;> omega
          simp only [blueBlock, hva, ↓reduceIte] at hvk
          have hdiv := Nat.div_add_mod v.val (t - 1)
          have hmod := Nat.mod_lt v.val (by omega : 0 < t - 1)
          refine ⟨Finset.mem_univ v, ?_, ?_⟩
          · rw [← hvk, mul_comm]
            exact Nat.mul_div_le v.val (t - 1)
          · subst hvk
            nlinarith
        have hle_N : (k + 1) * (t - 1) ≤ N := by
          have hk1 : k + 1 ≤ r - 2 := by omega
          have hmul : (k + 1) * (t - 1) ≤ a := Nat.mul_le_mul_right _ hk1
          omega
        calc #(Finset.univ.filter fun v : Fin N ↦ blueBlock v = k)
            ≤ #(Finset.univ.filter fun v : Fin N ↦
                  k * (t - 1) ≤ v.val ∧ v.val < (k + 1) * (t - 1)) :=
              Finset.card_le_card hsub
          _ = (k + 1) * (t - 1) - k * (t - 1) :=
              card_filter_val_Ico (Nat.mul_le_mul_right _ (by omega)) hle_N
          _ < t := by
              rw [add_mul, one_mul, Nat.add_sub_cancel_left]
              omega
      · by_cases hk2 : k = r - 2
        · have hsub : (Finset.univ.filter fun v : Fin N ↦ blueBlock v = k) ⊆
              Finset.univ.filter fun v : Fin N ↦ a ≤ v.val ∧ v.val < b := by
            intro v hv
            rw [Finset.mem_filter] at hv ⊢
            obtain ⟨-, hvk⟩ := hv
            subst hk2
            by_cases hva : v.val < a
            · have hv_div : v.val / (t - 1) < r - 2 :=
                (Nat.div_lt_iff_lt_mul (by omega : 0 < t - 1)).mpr hva
              simp only [blueBlock, hva, ↓reduceIte] at hvk
              omega
            · simp only [blueBlock, hva, ↓reduceIte] at hvk
              by_cases hvb : v.val < b
              · exact ⟨Finset.mem_univ v, by omega, hvb⟩
              · simp only [hvb, ↓reduceIte] at hvk
                omega
          calc #(Finset.univ.filter fun v : Fin N ↦ blueBlock v = k)
              ≤ #(Finset.univ.filter fun v : Fin N ↦ a ≤ v.val ∧ v.val < b) :=
                Finset.card_le_card hsub
            _ = b - a := card_filter_val_Ico (by omega) (by omega)
            _ < t := by omega
        · by_cases hk3 : k = r - 1
          · have hsub : (Finset.univ.filter fun v : Fin N ↦ blueBlock v = k) ⊆
                Finset.univ.filter fun v : Fin N ↦ b ≤ v.val ∧ v.val < N := by
              intro v hv
              rw [Finset.mem_filter] at hv ⊢
              obtain ⟨-, hvk⟩ := hv
              subst hk3
              by_cases hva : v.val < a
              · have hv_div : v.val / (t - 1) < r - 2 :=
                  (Nat.div_lt_iff_lt_mul (by omega : 0 < t - 1)).mpr hva
                simp only [blueBlock, hva, ↓reduceIte] at hvk
                omega
              · simp only [blueBlock, hva, ↓reduceIte] at hvk
                by_cases hvb : v.val < b
                · simp only [hvb, ↓reduceIte] at hvk
                  omega
                · exact ⟨Finset.mem_univ v, by omega, v.isLt⟩
            calc #(Finset.univ.filter fun v : Fin N ↦ blueBlock v = k)
                ≤ #(Finset.univ.filter fun v : Fin N ↦ b ≤ v.val ∧ v.val < N) :=
                  Finset.card_le_card hsub
              _ = N - b := card_filter_val_Ico (by omega) (le_refl N)
              _ < t := by omega
          · have hempty : (Finset.univ.filter fun v : Fin N ↦ blueBlock v = k) = ∅ := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, blueBlock]
              split_ifs with hva hvb
              · have hv_div : v.val / (t - 1) < r - 2 :=
                  (Nat.div_lt_iff_lt_mul (by omega : 0 < t - 1)).mpr hva
                omega
              · omega
              · omega
            rw [hempty, Finset.card_empty]
            omega

/-- For every `2 ≤ r` and `2 ≤ t`, there exists a graph `G` on `(r - 1) * (t - 1) + 1` vertices
with minimum degree `((r - 1) * (t - 1) + 1) - ⌈(t : ℚ) / 2⌉₊ - 1` that is not two-color
edge-Ramsey for `(K_r, P_t)`. -/
theorem exists_not_isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree {r t : ℕ}
    (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ∃ (G : SimpleGraph (Fin ((r - 1) * (t - 1) + 1))) (_ : DecidableRel G.Adj),
      G.minDegree = ((r - 1) * (t - 1) + 1) - ⌈(t : ℚ) / 2⌉₊ - 1 ∧
        ¬ G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) :=
  ⟨extrCliquePathGraph r t, inferInstance, extrCliquePathGraph_minDegree hr ht,
    not_isEdgeRamsey₂_extrCliquePathGraph hr ht⟩

/-! ### 4. Modular Balanced Turán-Clique Construction on `n` Vertices -/

/-- Graph on `Fin n` obtained by partitioning the vertices modulo `r - 1` into `r - 1` balanced
parts `A_i = {v | v.val % (r - 1) = i}` and refining each part modulo `k + 1` via
`v ↦ (v.val / (r - 1)) % (k + 1)` into `k + 1` balanced sub-parts `A_{i, j}`: distinct vertices
are adjacent if they lie in distinct outer parts or in the same inner sub-part. -/
def manyVtxCliquePathGraph (n r k : ℕ) : SimpleGraph (Fin n) where
  Adj v w :=
    v ≠ w ∧
      (v.val % (r - 1) ≠ w.val % (r - 1) ∨
        (v.val / (r - 1)) % (k + 1) = (w.val / (r - 1)) % (k + 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Ne.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.manyVtxCliquePathGraph`. -/
theorem manyVtxCliquePathGraph_def (n r k : ℕ) :
    (manyVtxCliquePathGraph n r k).Adj =
      fun v w ↦
        v ≠ w ∧
          (v.val % (r - 1) ≠ w.val % (r - 1) ∨
            (v.val / (r - 1)) % (k + 1) = (w.val / (r - 1)) % (k + 1)) := by
  rfl

/-- Characterization of adjacency in `SimpleGraph.manyVtxCliquePathGraph`. -/
@[simp, grind =]
theorem manyVtxCliquePathGraph_adj {n r k : ℕ} {v w : Fin n} :
    (manyVtxCliquePathGraph n r k).Adj v w ↔
      v ≠ w ∧
        (v.val % (r - 1) ≠ w.val % (r - 1) ∨
          (v.val / (r - 1)) % (k + 1) = (w.val / (r - 1)) % (k + 1)) := by
  rfl

/-- Decidable adjacency instance for `SimpleGraph.manyVtxCliquePathGraph`. -/
instance instDecidableRelManyVtxCliquePathGraphAdj (n r k : ℕ) :
    DecidableRel (manyVtxCliquePathGraph n r k).Adj :=
  fun _ _ ↦ decidable_of_iff' _ manyVtxCliquePathGraph_adj

private lemma degree_manyVtxCliquePathGraph {n r k : ℕ} (hr : 2 ≤ r) (v : Fin n) :
    (manyVtxCliquePathGraph n r k).degree v =
      n -
        ((n + (r - 2 - v.val % (r - 1))) / (r - 1) -
          ((n + (r - 2 - v.val % (r - 1))) / (r - 1) +
              (k - (v.val / (r - 1)) % (k + 1))) /
            (k + 1)) -
        1 := by
  set i := v.val % (r - 1)
  set j := (v.val / (r - 1)) % (k + 1)
  have hi : i < r - 1 := Nat.mod_lt v.val (by omega)
  have hj : j < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
  let A : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ w.val % (r - 1) = i
  let B : Finset (Fin n) :=
    Finset.univ.filter fun w : Fin n ↦ w.val % (r - 1) = i ∧ (w.val / (r - 1)) % (k + 1) = j
  have hBA : B ⊆ A := fun w hw ↦ by
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ w, hw.2.1⟩
  have hvB : v ∈ B := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ v, rfl, rfl⟩
  have hv_not : v ∉ A \ B := by
    rw [Finset.mem_sdiff]
    exact fun h ↦ h.2 hvB
  have hnb : (manyVtxCliquePathGraph n r k).neighborFinset v = Finset.univ \ insert v (A \ B) := by
    ext w
    simp only [mem_neighborFinset, manyVtxCliquePathGraph_adj, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_filter, A, B, i, j]
    refine ⟨fun ⟨hne, hor⟩ hw ↦ ?_, fun h ↦ ?_⟩
    · rcases hw with rfl | ⟨hw_mod, hw_sub⟩
      · exact hne rfl
      · rcases hor with hne_mod | heq_sub
        · exact hne_mod hw_mod.symm
        · exact hw_sub ⟨hw_mod, heq_sub.symm⟩
    · rw [not_or] at h
      refine ⟨Ne.symm h.1, ?_⟩
      by_cases hw_mod : v.val % (r - 1) = w.val % (r - 1)
      · refine Or.inr ?_
        by_contra hne_sub
        exact h.2 ⟨hw_mod.symm, fun ⟨_, heq⟩ ↦ hne_sub heq.symm⟩
      · exact Or.inl hw_mod
  have hcard_A : #A = (n + (r - 2 - i)) / (r - 1) := by
    simpa [A, show r - 1 - 1 = r - 2 by omega] using card_filter_mod_eq n hi
  have hcard_B : #B = ((n + (r - 2 - i)) / (r - 1) + (k - j)) / (k + 1) := by
    simpa [B, show r - 1 - 1 = r - 2 by omega, Nat.add_sub_cancel] using
      card_filter_mod_and_div_mod n hi hj
  have hle_BA : #B ≤ #A := Finset.card_le_card hBA
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hv_not,
    Finset.card_sdiff_of_subset hBA]
  rw [hcard_A, hcard_B] at hle_BA ⊢
  omega

/-- For `2 ≤ r` and `(r - 1) * k < n`, `SimpleGraph.manyVtxCliquePathGraph n r k` has exact
minimum degree `n - ⌈((k : ℚ) / (k + 1)) * (⌈(n : ℚ) / (r - 1)⌉₊ : ℚ)⌉₊ - 1`. -/
theorem manyVtxCliquePathGraph_minDegree {n r k : ℕ} (hr : 2 ≤ r) (hn : (r - 1) * k < n) :
    (manyVtxCliquePathGraph n r k).minDegree =
      n - ⌈((k : ℚ) / (k + 1)) * (⌈(n : ℚ) / (r - 1)⌉₊ : ℚ)⌉₊ - 1 := by
  set c₀ := ⌈(n : ℚ) / (r - 1)⌉₊
  have hc₀_eq : c₀ = (n + (r - 2)) / (r - 1) := by
    have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [show c₀ = ⌈(n : ℚ) / ((r - 1 : ℕ) : ℚ)⌉₊ by rw [hcast],
      natCeil_div_eq_add_div n (by omega : 1 ≤ r - 1)]
    congr 1
    omega
  set M := ⌈((k : ℚ) / (k + 1)) * (c₀ : ℚ)⌉₊
  have hdeg_ge : ∀ v : Fin n, n - M - 1 ≤ (manyVtxCliquePathGraph n r k).degree v := by
    intro v
    rw [degree_manyVtxCliquePathGraph hr v]
    set ci := (n + (r - 2 - v.val % (r - 1))) / (r - 1)
    set sub_sz := (ci + (k - (v.val / (r - 1)) % (k + 1))) / (k + 1)
    have hci_le : ci ≤ c₀ := by
      rw [hc₀_eq]
      exact Nat.div_le_div_right (by omega)
    have hdiv_le : ci / (k + 1) ≤ sub_sz := Nat.div_le_div_right (by omega)
    have hceil_le : ⌈((k : ℚ) / (k + 1)) * (ci : ℚ)⌉₊ ≤ M := by
      refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact_mod_cast hci_le
    have hsub_le_M : ci - sub_sz ≤ M := by
      calc ci - sub_sz ≤ ci - ci / (k + 1) := by omega
        _ = ⌈((k : ℚ) / (k + 1)) * (ci : ℚ)⌉₊ := (ceil_div_mul_eq_sub_div ci k).symm
        _ ≤ M := hceil_le
    omega
  let v₀ : Fin n := ⟨(r - 1) * k, hn⟩
  have hdeg_v₀ : (manyVtxCliquePathGraph n r k).degree v₀ = n - M - 1 := by
    rw [degree_manyVtxCliquePathGraph hr v₀]
    have hv₀_mod : v₀.val % (r - 1) = 0 := Nat.mul_mod_right (r - 1) k
    have hv₀_div : v₀.val / (r - 1) = k := Nat.mul_div_right k (by omega : 0 < r - 1)
    have hk_mod : k % (k + 1) = k := Nat.mod_eq_of_lt (Nat.lt_succ_self k)
    rw [hv₀_mod, hv₀_div, hk_mod, Nat.sub_zero, Nat.sub_self, Nat.add_zero, ← hc₀_eq,
      ← ceil_div_mul_eq_sub_div c₀ k]
  have : Nonempty (Fin n) := ⟨v₀⟩
  exact le_antisymm
    ((minDegree_le_degree (manyVtxCliquePathGraph n r k) v₀).trans_eq hdeg_v₀)
    (le_minDegree_of_forall_le_degree (manyVtxCliquePathGraph n r k) _ hdeg_ge)

/-- For `2 ≤ r`, `2 ≤ t`, and `n ≤ (r - 1) * (t - 1) * (k + 1)`,
`SimpleGraph.manyVtxCliquePathGraph n r k` is not two-color edge-Ramsey for `(K_r, P_t)`. -/
theorem not_isEdgeRamsey₂_manyVtxCliquePathGraph {n r t k : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hn_le : n ≤ (r - 1) * (t - 1) * (k + 1)) :
    ¬ (manyVtxCliquePathGraph n r k).IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) := by
  rw [isEdgeRamsey₂_iff, not_forall]
  let C : (manyVtxCliquePathGraph n r k).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if u.val % (r - 1) ≠ v.val % (r - 1) then 0 else 1)
      (fun u v _ ↦ by simp only [ne_eq, eq_comm])
  refine ⟨C, ?_⟩
  rw [not_or]
  refine ⟨?_, ?_⟩
  · let φ : Fin n → Fin (r - 1) := fun v ↦ ⟨v.val % (r - 1), Nat.mod_lt v.val (by omega)⟩
    refine not_top_isContained_of_map_ne (by omega : r - 1 < r) φ ?_
    intro u v hadj0 heq
    rw [EdgeLabeling.labelGraph_adj] at hadj0
    obtain ⟨hadj, hcol⟩ := hadj0
    change C.get u v hadj = 0 at hcol
    rw [EdgeLabeling.get_mk, ite_eq_left_iff] at hcol
    have hmod : u.val % (r - 1) = v.val % (r - 1) := congrArg Fin.val heq
    exact one_ne_zero (hcol (not_not.mpr hmod))
  · let ψ : Fin n → ℕ × ℕ := fun v ↦ (v.val % (r - 1), (v.val / (r - 1)) % (k + 1))
    refine not_pathGraph_isContained_of_fiber_card_lt (by omega : 1 ≤ t) ψ ?_ ?_
    · intro u v hadj1
      rw [EdgeLabeling.labelGraph_adj] at hadj1
      obtain ⟨hadj, hcol⟩ := hadj1
      change C.get u v hadj = 1 at hcol
      rw [EdgeLabeling.get_mk, ite_eq_right_iff] at hcol
      have hmod : u.val % (r - 1) = v.val % (r - 1) := by
        by_contra hne
        exact zero_ne_one (hcol hne)
      rw [manyVtxCliquePathGraph_adj] at hadj
      rcases hadj.2 with hne_mod | hsub
      · exact absurd hmod hne_mod
      · exact Prod.ext hmod hsub
    · rintro ⟨i, j⟩
      by_cases hi : i < r - 1
      · by_cases hj : j < k + 1
        · have hset : (Finset.univ.filter fun v : Fin n ↦ ψ v = (i, j)) =
              Finset.univ.filter fun v : Fin n ↦
                v.val % (r - 1) = i ∧ (v.val / (r - 1)) % (k + 1) = j := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ψ, Prod.mk.injEq]
          rw [hset, card_filter_mod_and_div_mod n hi hj]
          set ci := (n + (r - 1 - 1 - i)) / (r - 1)
          have hci_le : ci ≤ (t - 1) * (k + 1) := by
            have hrem_lt : r - 1 - 1 - i < r - 1 := by omega
            have hrhs : ((t - 1) * (k + 1) + 1) * (r - 1) =
                (r - 1) * (t - 1) * (k + 1) + (r - 1) := by ring
            have hnum_lt : n + (r - 1 - 1 - i) < ((t - 1) * (k + 1) + 1) * (r - 1) := by omega
            have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < r - 1)).mpr hnum_lt
            omega
          have hsum_lt : ci + (k + 1 - 1 - j) < t * (k + 1) := by
            have hkj : k + 1 - 1 - j ≤ k := by omega
            have ht_mul : t * (k + 1) = (t - 1) * (k + 1) + (k + 1) := by
              calc t * (k + 1) = (t - 1 + 1) * (k + 1) := by rw [Nat.sub_add_cancel (by omega)]
                _ = (t - 1) * (k + 1) + (k + 1) := by ring
            omega
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mpr hsum_lt
        · have hempty : (Finset.univ.filter fun v : Fin n ↦ ψ v = (i, j)) = ∅ := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, ψ, Prod.mk.injEq, not_and]
            intro _ hmod
            have hlt := Nat.mod_lt (v.val / (r - 1)) (by omega : 0 < k + 1)
            omega
          rw [hempty, Finset.card_empty]
          omega
      · have hempty : (Finset.univ.filter fun v : Fin n ↦ ψ v = (i, j)) = ∅ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            ψ, Prod.mk.injEq, not_and]
          intro hmod _
          have hlt := Nat.mod_lt v.val (by omega : 0 < r - 1)
          omega
        rw [hempty, Finset.card_empty]
        omega

/-- For every `2 ≤ r` and `(r - 1) * (t - 1) * k < n ≤ (r - 1) * (t - 1) * (k + 1)`, there exists
a graph `G` on `n` vertices with minimum degree
`n - ⌈((k : ℚ) / (k + 1)) * (⌈(n : ℚ) / (r - 1)⌉₊ : ℚ)⌉₊ - 1` that is not two-color edge-Ramsey
for `(K_r, P_t)`. -/
theorem exists_not_isEdgeRamsey₂_manyVtx {n r t k : ℕ} (hr : 2 ≤ r)
    (hn_gt : (r - 1) * (t - 1) * k < n) (hn_le : n ≤ (r - 1) * (t - 1) * (k + 1)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.minDegree = n - ⌈((k : ℚ) / (k + 1)) * (⌈(n : ℚ) / (r - 1)⌉₊ : ℚ)⌉₊ - 1 ∧
        ¬ G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) := by
  have ht : 2 ≤ t := by
    by_contra! ht1
    have ht0 : t - 1 = 0 := by omega
    rw [ht0, mul_zero, zero_mul] at hn_le
    omega
  have hn : (r - 1) * k < n := by
    have hmul : (r - 1) * k ≤ (r - 1) * (t - 1) * k := by
      have hle1 : r - 1 ≤ (r - 1) * (t - 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.mul_le_mul_right k hle1
    exact lt_of_le_of_lt hmul hn_gt
  exact ⟨manyVtxCliquePathGraph n r k, inferInstance, manyVtxCliquePathGraph_minDegree hr hn,
    not_isEdgeRamsey₂_manyVtxCliquePathGraph hr ht hn_le⟩

/-- Specialization to `r = 3`: for `2 * (t - 1) * k < n ≤ 2 * (t - 1) * (k + 1)`, there exists a
graph `G` on `n` vertices with minimum degree `n / 2 + ⌈(n : ℚ) / 2⌉₊ / (k + 1) - 1` that is not
two-color edge-Ramsey for `(K_3, P_t)`. -/
theorem exists_not_isEdgeRamsey₂_completeGraph_three_pathGraph {n t k : ℕ}
    (hn_gt : 2 * (t - 1) * k < n) (hn_le : n ≤ 2 * (t - 1) * (k + 1)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.minDegree = n / 2 + ⌈(n : ℚ) / 2⌉₊ / (k + 1) - 1 ∧
        ¬ G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 3)) (pathGraph t) := by
  obtain ⟨G, hdec, hdeg, hnot⟩ :=
    exists_not_isEdgeRamsey₂_manyVtx (r := 3) (by omega) hn_gt hn_le
  refine ⟨G, hdec, ?_, hnot⟩
  have hsub : ((3 : ℕ) : ℚ) - 1 = 2 := by norm_num
  rw [hdeg, hsub]
  set c := ⌈(n : ℚ) / 2⌉₊
  have hc_eq : c = (n + 1) / 2 := by
    simpa [c] using natCeil_div_eq_add_div n (d := 2) (by omega)
  rw [ceil_div_mul_eq_sub_div c k]
  have hdiv_le : c / (k + 1) ≤ c := Nat.div_le_self c (k + 1)
  omega

end SimpleGraph
