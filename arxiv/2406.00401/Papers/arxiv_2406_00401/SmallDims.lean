module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Cooley, Johannes Machata, Matija
   Pasch, "Loose Hamilton paths in the 3-uniform cube hypergraph", arXiv:2406.00401,
   https://arxiv.org/abs/2406.00401v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00401.Basic
public import PaperLib.Combinatorics.Hypergraph.Transversal

/-!
# Small Dimensions and Section 5 Remarks for Cube Hypergraphs

This module formalizes the small-dimension results and Section 5 remarks of *Loose Hamilton paths
in the 3-uniform cube hypergraph* (`arXiv:2406.00401`) under standard Lean axioms:

- Non-existence of $3$-uniform loose Hamilton cycles in $\mathcal{Q}_d^3$
  (`not_hasLooseHamiltonCycle_Q3`).
- Divisibility of $k^d - 1$ by $k - 1$ and the loose Hamilton path vertex count
  (`cubeHypergraph_order_eq_loosePath_verts`, `cubeHypergraph_order_sub_one_dvd`).
- Positive small dimensions $d = 0, 1$: `Q3 0` and `cubeHypergraph k 1` (`2 ≤ k`) are loose
  Hamilton connected and admit loose Hamilton paths.
- Negative small dimensions $d = 2, 3$: no loose path of length `≥ 4` exists in
  `cubeHypergraph k 2` (`2 ≤ k`), and neither `cubeHypergraph k 2` nor `cubeHypergraph k 3`
  (`3 ≤ k`) admits a $k$-uniform loose Hamilton path (in particular for `Q3 2` and `Q3 3`).
- Section 5 matching bounds (`Hypergraph.IsMatching`, `exists_perfect_matching_Q3`,
  `looseHamiltonPath_matching_card_le`, `matching_bound_strict_lt`, `matching_bound_ratio_le`).

## Source correspondence

- `main.tex`:
  - Section 1.1 (`main.tex:161-162`): `not_hasLooseHamiltonCycle_Q3`.
  - Section 1.1 (`main.tex:174`): `isLooseHamiltonConnected_Q3_zero`,
    `hasLooseHamiltonPath_Q3_zero`, `isLooseHamiltonConnected_Q3_one`,
    `hasLooseHamiltonPath_Q3_one`, `not_hasLooseHamiltonPath_Q3_two`,
    `not_hasLooseHamiltonPath_Q3_three`.
  - Section 5 (`main.tex:823-825`): `cubeHypergraph_order_eq_loosePath_verts`,
    `cubeHypergraph_order_sub_one_dvd`, `isLooseHamiltonConnected_cubeHypergraph_one`,
    `hasLooseHamiltonPath_cubeHypergraph_one`, `no_loosePath_len_ge_four_cubeHypergraph_two`,
    `not_hasLooseHamiltonPath_cubeHypergraph_two`, `not_hasLooseHamiltonPath_cubeHypergraph_three`.
  - Section 5 (`main.tex:840`): `Hypergraph.IsMatching`, `exists_perfect_matching_Q3`,
    `looseHamiltonPath_matching_card_le`, `matching_bound_strict_lt`, `matching_bound_ratio_le`.

## Formalization Notes

None in these results.
-/

public section

namespace Papers.arxiv_2406_00401

open Hypergraph

section CyclesAndDivisibility

/-- For every dimension `d`, `Q3 d` contains no `3`-uniform loose Hamilton cycle. -/
theorem not_hasLooseHamiltonCycle_Q3 (d : ℕ) : ¬ (Q3 d).HasLooseHamiltonCycle 3 :=
  not_hasLooseHamiltonCycle_cubeHypergraph_three d

/-- For `1 ≤ k`, the vertex count of a `k`-uniform loose path of length
`∑ j ∈ Finset.range d, k ^ j` matches `(cubeHypergraph k d).order`. -/
theorem cubeHypergraph_order_eq_loosePath_verts {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    1 + (k - 1) * (∑ j ∈ Finset.range d, k ^ j) = (cubeHypergraph k d).order := by
  rw [cubeHypergraph_order]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ← Nat.add_assoc, ih, pow_succ]
    have hk1 : (k - 1) + 1 = k := by omega
    calc k ^ d + (k - 1) * k ^ d = ((k - 1) + 1) * k ^ d := by ring
      _ = k ^ d * k := by rw [hk1]; ring

/-- For `2 ≤ k`, `(k - 1)` divides `(cubeHypergraph k d).order - 1`. -/
theorem cubeHypergraph_order_sub_one_dvd {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    (k - 1) ∣ (cubeHypergraph k d).order - 1 := by
  rw [← cubeHypergraph_order_eq_loosePath_verts (by omega) d]; simp

end CyclesAndDivisibility

section DimZeroAndOne

/-- In dimension `d = 0`, `Q3 0` is vacuously `3`-uniformly loose Hamilton connected. -/
theorem isLooseHamiltonConnected_Q3_zero : (Q3 0).IsLooseHamiltonConnected 3 := by
  rw [isLooseHamiltonConnected_iff]
  intro a _ b _ hab
  exact absurd (Subsingleton.elim a b) hab

/-- In dimension `d = 0`, `Q3 0` admits a degenerate `3`-uniform loose Hamilton path of length `0`.
-/
theorem hasLooseHamiltonPath_Q3_zero : (Q3 0).HasLooseHamiltonPath 3 := by
  rw [hasLooseHamiltonPath_iff]
  let v0 : Fin 0 → Fin 3 := fun i ↦ Fin.elim0 i
  refine ⟨0, LoosePath.nil (by decide) (mem_Q3_vertexSet 0 v0), ?_⟩
  rw [LoosePath.nil_vertexSet, cubeHypergraph_vertexSet]
  ext x; simp [Subsingleton.elim x v0]

/-- For every `k ≥ 2`, `cubeHypergraph k 1` is `k`-uniformly loose Hamilton connected. -/
theorem isLooseHamiltonConnected_cubeHypergraph_one {k : ℕ} (hk : 2 ≤ k) :
    (cubeHypergraph k 1).IsLooseHamiltonConnected k := by
  rw [isLooseHamiltonConnected_iff]
  intro a _ b _ hab
  let z : Fin k := ⟨0, by omega⟩
  let m : Fin k := ⟨k - 1, by omega⟩
  have hzm : z ≠ m := fun h ↦ by have := congrArg Fin.val h; simp [z, m] at this; omega
  have hab0 : a 0 ≠ b 0 := fun h ↦ hab (funext fun i ↦ by rw [Fin.eq_zero i, h])
  let σ₁ : Equiv.Perm (Fin k) := Equiv.swap z (a 0)
  let σ : Equiv.Perm (Fin k) := σ₁.trans (Equiv.swap (σ₁ m) (b 0))
  have hσz : σ z = a 0 := by
    have h1 : σ₁ z = a 0 := Equiv.swap_apply_left z (a 0)
    have h2 : a 0 ≠ σ₁ m := fun h ↦ hzm (σ₁.injective (h1.trans h))
    exact (Equiv.trans_apply _ _ z).trans (h1 ▸ Equiv.swap_apply_of_ne_of_ne h2 hab0)
  have hσm : σ m = b 0 :=
    (Equiv.trans_apply _ _ m).trans (Equiv.swap_apply_left (σ₁ m) (b 0))
  let f : Fin k → (Fin 1 → Fin k) := fun t _ ↦ σ t
  have hfinj : Function.Injective f := fun _ _ h ↦ σ.injective (congrFun h 0)
  have hfrange : Set.range f = cubeLineEdge k 1 0 a := by
    ext v; simp only [Set.mem_range, mem_cubeLineEdge_iff]
    refine ⟨fun ⟨_, _⟩ j hj ↦ (hj (Fin.eq_zero j)).elim, fun _ ↦
      ⟨σ.symm (v 0), funext fun j ↦ by rw [Fin.eq_zero j]; simp [f]⟩⟩
  have he : cubeLineEdge k 1 0 a ∈ E(cubeHypergraph k 1) :=
    mem_cubeHypergraph_edgeSet_iff.mpr ⟨by omega, 0, a, rfl⟩
  refine ⟨1, LoosePath.single hk he f hfinj hfrange, ?_, ?_, ?_⟩
  · rw [LoosePath.single_startVertex]; funext j; rw [Fin.eq_zero j]; exact hσz
  · rw [LoosePath.single_endVertex]; funext j; rw [Fin.eq_zero j]; exact hσm
  · rw [LoosePath.single_vertexSet, cubeHypergraph_vertexSet]
    ext v; simp only [mem_cubeLineEdge_iff, Set.mem_univ, iff_true]
    intro j hj; exact (hj (Fin.eq_zero j)).elim

/-- For every `k ≥ 2`, `cubeHypergraph k 1` admits a `k`-uniform loose Hamilton path. -/
theorem hasLooseHamiltonPath_cubeHypergraph_one {k : ℕ} (hk : 2 ≤ k) :
    (cubeHypergraph k 1).HasLooseHamiltonPath k := by
  refine (isLooseHamiltonConnected_cubeHypergraph_one hk).hasLooseHamiltonPath ?_
  let a : Fin 1 → Fin k := fun _ ↦ ⟨0, by omega⟩
  let b : Fin 1 → Fin k := fun _ ↦ ⟨1, by omega⟩
  refine ⟨a, by simp [cubeHypergraph_vertexSet], b, by simp [cubeHypergraph_vertexSet], fun h ↦ ?_⟩
  have := congrArg Fin.val (congrFun h 0); simp [a, b] at this

/-- `Q3 1` is `3`-uniformly loose Hamilton connected. -/
theorem isLooseHamiltonConnected_Q3_one : (Q3 1).IsLooseHamiltonConnected 3 :=
  isLooseHamiltonConnected_cubeHypergraph_one (by decide)

/-- `Q3 1` admits a `3`-uniform loose Hamilton path. -/
theorem hasLooseHamiltonPath_Q3_one : (Q3 1).HasLooseHamiltonPath 3 :=
  hasLooseHamiltonPath_cubeHypergraph_one (by decide)

end DimZeroAndOne

section DimTwo

private lemma ne_dir_of_inter_ne_cubeLineEdge {k n : ℕ} (hk : 2 ≤ k)
    {d₁ d₂ : Fin n} {x₁ x₂ : Fin n → Fin k}
    (hne : cubeLineEdge k n d₁ x₁ ≠ cubeLineEdge k n d₂ x₂)
    {v : Fin n → Fin k} (hv₁ : v ∈ cubeLineEdge k n d₁ x₁) (hv₂ : v ∈ cubeLineEdge k n d₂ x₂) :
    d₁ ≠ d₂ := by
  intro hd; apply hne; rw [cubeLineEdge_eq_iff hk]
  refine ⟨hd, fun r hr ↦ ?_⟩
  rw [mem_cubeLineEdge_iff] at hv₁ hv₂
  exact (hv₁ r hr).symm.trans (hv₂ r (hd ▸ hr))

private lemma loosePath_adj_inter {V : Type*} {H : Hypergraph V} {k ℓ : ℕ}
    (P : H.LoosePath k ℓ) {j₁ j₂ : Fin ℓ} (hsucc : j₁.1 + 1 = j₂.1) :
    P.vertices ⟨(k - 1) * j₂.1, by
      have := P.two_le_k
      have hmul : (k - 1) * j₂.1 ≤ (k - 1) * ℓ := Nat.mul_le_mul_left _ j₂.isLt.le
      omega⟩ ∈ P.edges j₁ ∩ P.edges j₂ := by
  have hk := P.two_le_k
  refine ⟨?_, ?_⟩
  · rw [P.edge_eq j₁]
    refine ⟨⟨k - 1, by omega⟩, congrArg P.vertices (Fin.ext ?_)⟩
    simp only [loosePathVertIdx_val]
    calc (k - 1) * j₁.1 + (k - 1) = (k - 1) * (j₁.1 + 1) := by ring
      _ = (k - 1) * j₂.1 := by rw [hsucc]
  · rw [P.edge_eq j₂]
    exact ⟨⟨0, by omega⟩, congrArg P.vertices (Fin.ext (by simp [loosePathVertIdx_val]))⟩

/-- Every `k`-uniform loose path in `cubeHypergraph k 2` (`2 ≤ k`) has length at most `3`. -/
theorem no_loosePath_len_ge_four_cubeHypergraph_two {k ℓ : ℕ} (hk : 2 ≤ k)
    (P : (cubeHypergraph k 2).LoosePath k ℓ) : ℓ ≤ 3 := by
  by_contra hlt; have h4 : 4 ≤ ℓ := by omega
  have hrep : ∀ j : Fin ℓ, ∃ (d : Fin 2) (x : Fin 2 → Fin k),
      P.edges j = cubeLineEdge k 2 d x := fun j ↦
    (mem_cubeHypergraph_edgeSet_iff.mp (P.edges_mem j)).2
  let dir : Fin ℓ → Fin 2 := fun j ↦ Classical.choose (hrep j)
  let rep : Fin ℓ → (Fin 2 → Fin k) := fun j ↦ Classical.choose (Classical.choose_spec (hrep j))
  have hed : ∀ j : Fin ℓ, P.edges j = cubeLineEdge k 2 (dir j) (rep j) := fun j ↦
    Classical.choose_spec (Classical.choose_spec (hrep j))
  let j0 : Fin ℓ := ⟨0, by omega⟩; let j1 : Fin ℓ := ⟨1, by omega⟩
  let j2 : Fin ℓ := ⟨2, by omega⟩; let j3 : Fin ℓ := ⟨3, by omega⟩
  have hne_dir : ∀ {a b : Fin ℓ}, a.1 + 1 = b.1 → dir a ≠ dir b := fun {a b} hab ↦ by
    have hne_e : P.edges a ≠ P.edges b := P.edges_injective.ne (fun h ↦ by
      have := congrArg Fin.val h; omega)
    rw [hed a, hed b] at hne_e
    obtain ⟨hv₁, hv₂⟩ := loosePath_adj_inter P hab
    rw [hed a] at hv₁; rw [hed b] at hv₂
    exact ne_dir_of_inter_ne_cubeLineEdge hk hne_e hv₁ hv₂
  have h01 := hne_dir (a := j0) (b := j1) rfl
  have h12 := hne_dir (a := j1) (b := j2) rfl
  have h23 := hne_dir (a := j2) (b := j3) rfl
  have h03 : dir j0 ≠ dir j3 := fun heq ↦ by
    have := (dir j0).isLt; have := (dir j1).isLt
    have := (dir j2).isLt; have := (dir j3).isLt
    have h1 := Fin.val_ne_of_ne h01; have h2 := Fin.val_ne_of_ne h12
    have h3 := Fin.val_ne_of_ne h23; have h4' := congrArg Fin.val heq; omega
  let w : Fin 2 → Fin k := fun r ↦ if r = dir j0 then rep j3 r else rep j0 r
  have hw0 : w ∈ P.edges j0 := by rw [hed j0, mem_cubeLineEdge_iff]; intro r hr; simp [w, hr]
  have hw3 : w ∈ P.edges j3 := by
    rw [hed j3, mem_cubeLineEdge_iff]; intro r hr
    have hr0 : r = dir j0 := Fin.ext (by
      have := r.isLt; have := (dir j0).isLt; have := (dir j3).isLt
      have h1 := Fin.val_ne_of_ne h03; have h2 := Fin.val_ne_of_ne hr; omega)
    simp [w, hr0]
  rw [P.edge_eq j0] at hw0; rw [P.edge_eq j3] at hw3
  obtain ⟨t0, ht0⟩ := hw0; obtain ⟨t3, ht3⟩ := hw3
  have hidx := congrArg Fin.val (P.vertices_injective (ht0.trans ht3.symm))
  simp only [loosePathVertIdx_val, j0, j3, mul_zero, zero_add] at hidx
  have := t0.isLt; omega

/-- For `3 ≤ k`, `cubeHypergraph k 2` admits no `k`-uniform loose Hamilton path. -/
theorem not_hasLooseHamiltonPath_cubeHypergraph_two {k : ℕ} (hk : 3 ≤ k) :
    ¬ (cubeHypergraph k 2).HasLooseHamiltonPath k := by
  rw [hasLooseHamiltonPath_iff]; rintro ⟨ℓ, P, hcov⟩
  have hcard := P.ncard_vertexSet; rw [hcov, ← order_def, cubeHypergraph_order] at hcard
  have hmul : (k - 1) * ℓ = (k - 1) * (k + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have h1 : 1 + (m + 3 - 1) * (m + 3 + 1) = (m + 3) ^ 2 := by
      have : m + 3 - 1 = m + 2 := by omega
      rw [this]; ring
    omega
  have hℓ : ℓ = k + 1 := Nat.mul_left_cancel (by omega) hmul
  have hle : ℓ ≤ 3 := no_loosePath_len_ge_four_cubeHypergraph_two (by omega) P
  omega

/-- `Q3 2` admits no `3`-uniform loose Hamilton path. -/
theorem not_hasLooseHamiltonPath_Q3_two : ¬ (Q3 2).HasLooseHamiltonPath 3 :=
  not_hasLooseHamiltonPath_cubeHypergraph_two (by decide)

end DimTwo

section DimThree

private lemma loosePath_inter_edges_of_lt {V : Type*} {H : Hypergraph V} {k ℓ : ℕ}
    (P : H.LoosePath k ℓ) {j₁ j₂ : Fin ℓ} (hj : j₁.1 < j₂.1) {v : V}
    (hv₁ : v ∈ P.edges j₁) (hv₂ : v ∈ P.edges j₂) :
    j₁.1 + 1 = j₂.1 ∧
      v = P.vertices ⟨(k - 1) * j₂.1, by
        have := P.two_le_k
        have hmul : (k - 1) * j₂.1 ≤ (k - 1) * ℓ := Nat.mul_le_mul_left _ j₂.isLt.le
        omega⟩ := by
  rw [P.edge_eq j₁] at hv₁; rw [P.edge_eq j₂] at hv₂
  obtain ⟨t₁, ht₁⟩ := hv₁; obtain ⟨t₂, ht₂⟩ := hv₂
  have hidx := congrArg Fin.val (P.vertices_injective (ht₁.trans ht₂.symm))
  simp only [loosePathVertIdx_val] at hidx
  have hk := P.two_le_k; have ht₁lt := t₁.isLt
  have hmul : (k - 1) * (j₁.1 + 1) ≤ (k - 1) * j₂.1 := Nat.mul_le_mul_left (k - 1) hj
  rw [Nat.mul_add, mul_one] at hmul
  have ht₂0 : t₂.1 = 0 := by omega
  have heq : (k - 1) * (j₁.1 + 1) = (k - 1) * j₂.1 := by rw [Nat.mul_add, mul_one]; omega
  refine ⟨Nat.mul_left_cancel (by omega) heq, ?_⟩
  rw [← ht₂]; exact congrArg P.vertices (Fin.ext (by simp [loosePathVertIdx_val, ht₂0]))

private lemma loosePath_knot_mem_edge_iff {V : Type*} {H : Hypergraph V} {k ℓ : ℕ}
    (P : H.LoosePath k ℓ) (n : Fin (ℓ + 1)) (j : Fin ℓ) :
    P.vertices ⟨(k - 1) * n.1, by
      have := P.two_le_k
      have hmul : (k - 1) * n.1 ≤ (k - 1) * ℓ := Nat.mul_le_mul_left _ (by omega)
      omega⟩ ∈ P.edges j ↔ j.1 = n.1 ∨ j.1 + 1 = n.1 := by
  have hk := P.two_le_k; constructor
  · intro hv; rw [P.edge_eq j] at hv; obtain ⟨t, ht⟩ := hv
    have hidx := congrArg Fin.val (P.vertices_injective ht)
    simp only [loosePathVertIdx_val] at hidx; have htlt := t.isLt
    rcases lt_or_ge j.1 n.1 with hlt | hge
    · have hmul : (k - 1) * (j.1 + 1) ≤ (k - 1) * n.1 :=
        Nat.mul_le_mul_left (k - 1) (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_add, mul_one] at hmul
      have heq : (k - 1) * (j.1 + 1) = (k - 1) * n.1 := by rw [Nat.mul_add, mul_one]; omega
      exact Or.inr (Nat.mul_left_cancel (by omega) heq)
    · have hmul := Nat.mul_le_mul_left (k - 1) hge
      have heq : (k - 1) * j.1 = (k - 1) * n.1 := by omega
      exact Or.inl (Nat.mul_left_cancel (by omega) heq)
  · rintro (h | h) <;> rw [P.edge_eq j]
    · exact ⟨⟨0, by omega⟩, congrArg P.vertices (Fin.ext (by simp [loosePathVertIdx_val, h]))⟩
    · refine ⟨⟨k - 1, by omega⟩, congrArg P.vertices (Fin.ext ?_)⟩
      simp only [loosePathVertIdx_val]
      calc (k - 1) * j.1 + (k - 1) = (k - 1) * (j.1 + 1) := by ring
        _ = (k - 1) * n.1 := by rw [h]

private def interiorIdx (k ℓ : ℕ) (hk : 3 ≤ k) (j : Fin ℓ) (t : Fin (k - 2)) :
    Fin (1 + (k - 1) * ℓ) :=
  ⟨(k - 1) * j.1 + (t.1 + 1), by
    have hj : j.1 + 1 ≤ ℓ := j.isLt; have ht := t.isLt
    have hmul := Nat.mul_le_mul_left (k - 1) hj; rw [Nat.mul_add, mul_one] at hmul; omega⟩

private def knotIdx (k ℓ : ℕ) (n : Fin (ℓ + 1)) : Fin (1 + (k - 1) * ℓ) :=
  ⟨(k - 1) * n.1, by
    have hn := n.isLt; have hmul := Nat.mul_le_mul_left (k - 1) (by omega : n.1 ≤ ℓ); omega⟩

private lemma interiorIdx_injective (k ℓ : ℕ) (hk : 3 ≤ k) :
    Function.Injective (fun p : Fin ℓ × Fin (k - 2) ↦ interiorIdx k ℓ hk p.1 p.2) := by
  rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
  have hval := congrArg Fin.val h; simp only [interiorIdx] at hval
  have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
  rcases Nat.lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
  · have hmul : (k - 1) * (j₁.1 + 1) ≤ (k - 1) * j₂.1 :=
      Nat.mul_le_mul_left (k - 1) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_add, mul_one] at hmul; omega
  · have hj : j₁ = j₂ := Fin.ext heq; subst hj; simp [Fin.ext (by omega : t₁.1 = t₂.1)]
  · have hmul : (k - 1) * (j₂.1 + 1) ≤ (k - 1) * j₁.1 :=
      Nat.mul_le_mul_left (k - 1) (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_add, mul_one] at hmul; omega

private lemma knotIdx_injective (k ℓ : ℕ) (hk : 2 ≤ k) : Function.Injective (knotIdx k ℓ) :=
  fun _ _ h ↦ Fin.ext (Nat.mul_left_cancel (by omega) (congrArg Fin.val h))

private lemma interiorIdx_ne_knotIdx (k ℓ : ℕ) (hk : 3 ≤ k) (j : Fin ℓ) (t : Fin (k - 2))
    (n : Fin (ℓ + 1)) : interiorIdx k ℓ hk j t ≠ knotIdx k ℓ n := by
  intro h; have hval := congrArg Fin.val h; simp only [interiorIdx, knotIdx] at hval
  have ht := t.isLt
  rcases le_or_gt n.1 j.1 with hle | hgt
  · have hmul := Nat.mul_le_mul_left (k - 1) hle; omega
  · have hmul : (k - 1) * (j.1 + 1) ≤ (k - 1) * n.1 :=
      Nat.mul_le_mul_left (k - 1) (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_add, mul_one] at hmul; omega

private lemma fin_loosePath_eq_interior_or_knot (k ℓ : ℕ) (hk : 3 ≤ k)
    (idx : Fin (1 + (k - 1) * ℓ)) :
    (∃ j t, idx = interiorIdx k ℓ hk j t) ∨ ∃ n, idx = knotIdx k ℓ n := by
  have hqr := Nat.div_add_mod idx.1 (k - 1)
  have hr : idx.1 % (k - 1) < k - 1 := Nat.mod_lt idx.1 (by omega)
  have hidx : idx.1 ≤ (k - 1) * ℓ := by have := idx.isLt; omega
  by_cases hr0 : idx.1 % (k - 1) = 0
  · right
    have hq : idx.1 / (k - 1) ≤ ℓ := by
      by_contra hlt; have hmul := Nat.mul_le_mul_left (k - 1) (by omega : ℓ + 1 ≤ idx.1 / (k - 1))
      rw [Nat.mul_add, mul_one] at hmul; omega
    exact ⟨⟨idx.1 / (k - 1), by omega⟩, Fin.ext (by dsimp only [knotIdx]; omega)⟩
  · left
    have hq : idx.1 / (k - 1) < ℓ := by
      by_contra hlt; have hmul := Nat.mul_le_mul_left (k - 1) (by omega : ℓ ≤ idx.1 / (k - 1))
      omega
    exact ⟨⟨idx.1 / (k - 1), hq⟩, ⟨idx.1 % (k - 1) - 1, by omega⟩,
      Fin.ext (by dsimp only [interiorIdx]; omega)⟩

private lemma interior_mem_edge_iff {V : Type*} {H : Hypergraph V} {k ℓ : ℕ}
    (P : H.LoosePath k ℓ) (hk : 3 ≤ k) (j₀ : Fin ℓ) (t : Fin (k - 2)) (j : Fin ℓ) :
    P.vertices (interiorIdx k ℓ hk j₀ t) ∈ P.edges j ↔ j = j₀ := by
  have heq_idx : ∀ j', P.vertices (interiorIdx k ℓ hk j' t) ∈ P.edges j' := fun j' ↦ by
    rw [P.edge_eq j']
    exact ⟨⟨t.1 + 1, by have := t.isLt; omega⟩,
      congrArg P.vertices (Fin.ext (by simp [loosePathVertIdx_val, interiorIdx]))⟩
  constructor
  · intro hv; by_contra hne
    rcases Nat.lt_trichotomy j.1 j₀.1 with hlt | heq | hgt
    · obtain ⟨-, hpk⟩ := loosePath_inter_edges_of_lt P hlt hv (heq_idx j₀)
      exact interiorIdx_ne_knotIdx k ℓ hk j₀ t ⟨j₀.1, by omega⟩ (P.vertices_injective hpk)
    · exact hne (Fin.ext heq)
    · obtain ⟨-, hpk⟩ := loosePath_inter_edges_of_lt P hgt (heq_idx j₀) hv
      exact interiorIdx_ne_knotIdx k ℓ hk j₀ t ⟨j.1, by omega⟩ (P.vertices_injective hpk)
  · rintro rfl; exact heq_idx j

private lemma cubeHypergraph_three_layer_card (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) (s : Fin k) :
    (Finset.univ.filter (fun v : Fin 3 → Fin k ↦ v i = s)).card = k ^ 2 := by
  have hconst : ∀ s₁ s₂ : Fin k,
      (Finset.univ.filter (fun v : Fin 3 → Fin k ↦ v i = s₁)).card =
      (Finset.univ.filter (fun v : Fin 3 → Fin k ↦ v i = s₂)).card := fun s₁ s₂ ↦
    Finset.card_bij (fun v _ ↦ Function.update v i s₂) (fun _ _ ↦ by simp)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        funext r; by_cases hri : r = i
        · subst hri; exact hv₁.trans hv₂.symm
        · simpa [hri] using congrFun heq r)
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨Function.update w i s₁, by simp, funext fun r ↦ ?_⟩
        by_cases hri : r = i
        · subst hri; simpa using hw.symm
        · simp [hri])
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 3 → Fin k)))
    (f := fun v ↦ v i) (fun _ _ ↦ Finset.mem_univ _)
  have hsum : ∑ s' : Fin k, (Finset.univ.filter (fun v : Fin 3 → Fin k ↦ v i = s')).card =
      k * (Finset.univ.filter (fun v : Fin 3 → Fin k ↦ v i = s)).card := by
    rw [Finset.sum_congr rfl fun s' _ ↦ hconst s' s]; simp
  have huniv : (Finset.univ : Finset (Fin 3 → Fin k)).card = k * k ^ 2 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; ring
  rw [hpart, hsum] at huniv
  exact Nat.mul_left_cancel hk huniv

/-- For `3 ≤ k`, `cubeHypergraph k 3` admits no `k`-uniform loose Hamilton path. -/
theorem not_hasLooseHamiltonPath_cubeHypergraph_three {k : ℕ} (hk : 3 ≤ k) :
    ¬ (cubeHypergraph k 3).HasLooseHamiltonPath k := by
  classical
  rw [hasLooseHamiltonPath_iff]; rintro ⟨ℓ, P, hcov⟩
  have hverts := P.ncard_vertexSet; rw [hcov, ← order_def, cubeHypergraph_order] at hverts
  have hℓ : ℓ = k ^ 2 + k + 1 := by
    have hmul : (k - 1) * ℓ = (k - 1) * (k ^ 2 + k + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      have h1 : 1 + (m + 3 - 1) * ((m + 3) ^ 2 + (m + 3) + 1) = (m + 3) ^ 3 := by
        have : m + 3 - 1 = m + 2 := by omega
        rw [this]; ring
      omega
    exact Nat.mul_left_cancel (by omega) hmul
  have hℓ2 : 2 ≤ ℓ := by nlinarith
  have hrep : ∀ j : Fin ℓ, ∃ (d : Fin 3) (x : Fin 3 → Fin k),
      P.edges j = cubeLineEdge k 3 d x := fun j ↦
    (mem_cubeHypergraph_edgeSet_iff.mp (P.edges_mem j)).2
  let dir : Fin ℓ → Fin 3 := fun j ↦ Classical.choose (hrep j)
  let rep : Fin ℓ → (Fin 3 → Fin k) := fun j ↦ Classical.choose (Classical.choose_spec (hrep j))
  have hed : ∀ j : Fin ℓ, P.edges j = cubeLineEdge k 3 (dir j) (rep j) := fun j ↦
    Classical.choose_spec (Classical.choose_spec (hrep j))
  have hadj_ne_dir : ∀ {j₁ j₂ : Fin ℓ}, j₁.1 + 1 = j₂.1 → dir j₁ ≠ dir j₂ := fun {j₁ j₂} hsucc ↦ by
    have hne_e : P.edges j₁ ≠ P.edges j₂ := P.edges_injective.ne (fun h ↦ by
      have := congrArg Fin.val h; omega)
    rw [hed j₁, hed j₂] at hne_e
    have ⟨hv₁, hv₂⟩ := loosePath_adj_inter P hsucc
    rw [hed j₁] at hv₁; rw [hed j₂] at hv₂
    exact ne_dir_of_inter_ne_cubeLineEdge (by omega) hne_e hv₁ hv₂
  let dirEdges : Fin 3 → Finset (Fin ℓ) := fun i ↦ Finset.univ.filter (fun j ↦ dir j = i)
  let m : Fin 3 → ℕ := fun i ↦ (dirEdges i).card
  have hm_sum : m 0 + m 1 + m 2 = ℓ := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin ℓ)))
      (f := dir) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_fin, Fin.sum_univ_three] at hpart; exact hpart.symm
  let layerSet : Fin 3 → Fin k → Finset (Fin 3 → Fin k) := fun i s ↦
    Finset.univ.filter (fun v : Fin 3 → Fin k ↦ v i = s)
  let layerHits : Fin 3 → Fin k → Finset (Fin 3 → Fin k) := fun i s ↦
    (dirEdges i).image (fun j ↦ Function.update (rep j) i s)
  let U : Fin 3 → Fin k → Finset (Fin 3 → Fin k) := fun i s ↦ layerSet i s \ layerHits i s
  let layerEdges : Fin 3 → Fin k → Finset (Fin ℓ) := fun i s ↦
    Finset.univ.filter (fun j ↦ dir j ≠ i ∧ rep j i = s)
  let adjEdges : Fin 3 → Fin k → Finset (Fin (ℓ - 1)) := fun i s ↦
    Finset.univ.filter (fun n ↦
      ⟨n.1, by omega⟩ ∈ layerEdges i s ∧ ⟨n.1 + 1, by omega⟩ ∈ layerEdges i s)
  let bEnd : Fin 3 → Fin k → ℕ := fun i s ↦
    (if ⟨0, by omega⟩ ∈ layerEdges i s then 1 else 0) +
      (if ⟨ℓ - 1, by omega⟩ ∈ layerEdges i s then 1 else 0)
  let B : Fin 3 → ℕ := fun i ↦
    (if dir ⟨0, by omega⟩ ≠ i then 1 else 0) + (if dir ⟨ℓ - 1, by omega⟩ ≠ i then 1 else 0)
  have hbEnd_sum : ∀ i, ∑ s : Fin k, bEnd i s = B i := fun i ↦ by
    have hsum1 : ∀ j : Fin ℓ, (∑ s : Fin k, if j ∈ layerEdges i s then 1 else 0) =
        if dir j ≠ i then 1 else 0 := fun j ↦ by
      by_cases hdi : dir j ≠ i
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hdi).elim), Finset.sum_eq_single (rep j i)]
        · simp [layerEdges, hdi]
        · intro s _ hs; simp [layerEdges, hs.symm]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hdi h).elim)]
        exact Finset.sum_eq_zero fun s _ ↦ by simp [layerEdges, hdi]
    simp only [bEnd, Finset.sum_add_distrib, hsum1, B]
  have hB_sum : B 0 + B 1 + B 2 = 4 := by
    have hterm : ∀ d : Fin 3,
        (if d ≠ 0 then 1 else 0) + (if d ≠ 1 then 1 else 0) + (if d ≠ 2 then 1 else 0) = 2 := by
      intro d; fin_cases d <;> decide
    have h0 := hterm (dir ⟨0, by omega⟩); have h1 := hterm (dir ⟨ℓ - 1, by omega⟩)
    simp only [B]; omega
  have hlayerEdges_sum : ∀ i, ∑ s : Fin k, (layerEdges i s).card = ℓ - m i := fun i ↦ by
    let nonDir : Finset (Fin ℓ) := Finset.univ.filter (fun j ↦ dir j ≠ i)
    have hpart := Finset.card_eq_sum_card_fiberwise (s := nonDir) (f := fun j ↦ rep j i)
      (fun _ _ ↦ Finset.mem_univ _)
    have heq_f : ∀ s : Fin k, nonDir.filter (fun j ↦ rep j i = s) = layerEdges i s := fun s ↦ by
      ext j; simp [nonDir, layerEdges]
    have hcompl : m i + nonDir.card = ℓ := by
      simpa [dirEdges, m, nonDir] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin ℓ))) (p := fun j ↦ dir j = i)
    simp only [heq_f] at hpart; omega
  have hU_all : ∀ i s, m i ≤ k ^ 2 ∧ (U i s).card = k ^ 2 - m i := fun i s ↦ by
    have hsub : layerHits i s ⊆ layerSet i s := by
      rintro _ hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; simp [layerSet]
    have hcard_hits : (layerHits i s).card = m i := by
      refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dirEdges]
        at hj₁ hj₂
      apply P.edges_injective; rw [hed j₁, hed j₂, cubeLineEdge_eq_iff (by omega)]
      exact ⟨hj₁.trans hj₂.symm, fun r hr ↦ by simpa [hj₁ ▸ hr] using congrFun heq r⟩
    have hle := Finset.card_le_card hsub
    rw [cubeHypergraph_three_layer_card k (by omega) i s, hcard_hits] at hle
    exact ⟨hle, by rw [Finset.card_sdiff_of_subset hsub,
      cubeHypergraph_three_layer_card k (by omega) i s, hcard_hits]⟩
  have hm_le : ∀ i, m i ≤ k ^ 2 := fun i ↦ (hU_all i ⟨0, by omega⟩).1
  have hU_card : ∀ i s, (U i s).card = k ^ 2 - m i := fun i s ↦ (hU_all i s).2
  have hmem_U_iff : ∀ i s v, v ∈ U i s ↔ v i = s ∧ ∀ j : Fin ℓ, dir j = i → v ∉ P.edges j := by
    intro i s v
    simp only [U, Finset.mem_sdiff, layerSet, Finset.mem_filter, Finset.mem_univ, true_and,
      layerHits, Finset.mem_image, dirEdges, not_exists, not_and]
    constructor
    · rintro ⟨hvi, hno⟩; refine ⟨hvi, fun j hj hmem ↦ hno j hj ?_⟩
      rw [hed j, mem_cubeLineEdge_iff] at hmem
      funext r; by_cases hri : r = i
      · subst hri; simp [hvi]
      · simp [hri, (hmem r (hj ▸ hri)).symm]
    · rintro ⟨hvi, hno⟩; refine ⟨hvi, fun j hj heq ↦ hno j hj ?_⟩
      rw [hed j, mem_cubeLineEdge_iff]; intro r hr; rw [← heq]; simp [hj ▸ hr]
  have hU_eq_formula : ∀ i s,
      (U i s).card = (k - 2) * (layerEdges i s).card + bEnd i s + (adjEdges i s).card := by
    intro i s
    let IdxU := Finset.univ.filter (fun idx : Fin (1 + (k - 1) * ℓ) ↦ P.vertices idx ∈ U i s)
    have hcard_idx : (U i s).card = IdxU.card := by
      refine (Finset.card_bij (fun idx _ ↦ P.vertices idx) (fun idx h ↦ by simpa [IdxU] using h)
        (fun _ _ _ _ h ↦ P.vertices_injective h) (fun v hv ↦ ?_)).symm
      obtain ⟨idx, hidx⟩ := P.mem_vertexSet_iff.mp (by rw [hcov, cubeHypergraph_vertexSet]; trivial)
      exact ⟨idx, by simpa [IdxU, hidx] using hv, hidx⟩
    have hI₁ : ∀ j t, interiorIdx k ℓ hk j t ∈ IdxU ↔ j ∈ layerEdges i s := fun j t ↦ by
      simp only [IdxU, Finset.mem_filter, Finset.mem_univ, true_and, hmem_U_iff, layerEdges]
      have hmemj := (interior_mem_edge_iff P hk j t j).mpr rfl
      have hvj := hmemj; rw [hed j, mem_cubeLineEdge_iff] at hvj
      refine ⟨fun ⟨hvi, hno⟩ ↦ have hdj : dir j ≠ i := fun h ↦ hno j h hmemj;
          ⟨hdj, (hvj i hdj.symm).symm.trans hvi⟩,
        fun ⟨hdj, hrepj⟩ ↦ ⟨(hvj i hdj.symm).trans hrepj,
          fun j' hj' hmem' ↦ hdj ((interior_mem_edge_iff P hk j t j').mp hmem' ▸ hj')⟩⟩
    have hknot : ∀ n : Fin (ℓ + 1), knotIdx k ℓ n ∈ IdxU ↔
        ∀ j : Fin ℓ, j.1 = n.1 ∨ j.1 + 1 = n.1 → j ∈ layerEdges i s := fun n ↦ by
      simp only [IdxU, Finset.mem_filter, Finset.mem_univ, true_and, hmem_U_iff, layerEdges]
      constructor
      · rintro ⟨hvi, hno⟩ j hj
        have hmem := (loosePath_knot_mem_edge_iff P n j).mpr hj
        have hdj : dir j ≠ i := fun h ↦ hno j h hmem
        have hvj := hmem; rw [hed j, mem_cubeLineEdge_iff] at hvj
        exact ⟨hdj, (hvj i hdj.symm).symm.trans hvi⟩
      · intro hall
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin ℓ, j₀.1 = n.1 ∨ j₀.1 + 1 = n.1 := by
          by_cases hn : n.1 < ℓ
          · exact ⟨⟨n.1, hn⟩, Or.inl rfl⟩
          · exact ⟨⟨ℓ - 1, by omega⟩, Or.inr (by have := n.isLt; simp; omega)⟩
        obtain ⟨hd0, hr0⟩ := hall j₀ hj₀
        have hv0 := (loosePath_knot_mem_edge_iff P n j₀).mpr hj₀
        rw [hed j₀, mem_cubeLineEdge_iff] at hv0
        exact ⟨(hv0 i hd0.symm).trans hr0, fun j' hj' hmem' ↦
          (hall j' ((loosePath_knot_mem_edge_iff P n j').mp hmem')).1 hj'⟩
    let IdxInt := IdxU.filter (fun idx ↦ ∃ j t, idx = interiorIdx k ℓ hk j t)
    let IdxKnot := IdxU.filter (fun idx ↦ ∃ n, idx = knotIdx k ℓ n)
    have hsplit : IdxU = IdxInt ∪ IdxKnot := by
      ext idx; simp only [Finset.mem_union, Finset.mem_filter, IdxInt, IdxKnot]
      exact ⟨fun h ↦ (fin_loosePath_eq_interior_or_knot k ℓ hk idx).elim
        (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩),
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
    have hdisj_ik : Disjoint IdxInt IdxKnot := Finset.disjoint_left.mpr fun idx h1 h2 ↦ by
      simp only [Finset.mem_filter, IdxInt, IdxKnot] at h1 h2
      obtain ⟨j, t, rfl⟩ := h1.2; obtain ⟨n, heq⟩ := h2.2
      exact interiorIdx_ne_knotIdx k ℓ hk j t n heq
    have hInt_card : IdxInt.card = (k - 2) * (layerEdges i s).card := by
      have hbij : IdxInt.card =
          ((layerEdges i s) ×ˢ (Finset.univ : Finset (Fin (k - 2)))).card := by
        refine (Finset.card_bij (fun p _ ↦ interiorIdx k ℓ hk p.1 p.2) ?_ ?_ ?_).symm
        · rintro ⟨j, t⟩ hp
          exact Finset.mem_filter.mpr ⟨(hI₁ j t).mpr (by simpa using hp), j, t, rfl⟩
        · intro _ _ _ _ h; exact interiorIdx_injective k ℓ hk h
        · intro idx hidx
          simp only [Finset.mem_filter, IdxInt] at hidx
          obtain ⟨j, t, rfl⟩ := hidx.2
          exact ⟨(j, t), Finset.mem_product.mpr ⟨(hI₁ j t).mp hidx.1, Finset.mem_univ _⟩, rfl⟩
      rw [hbij, Finset.card_product, Finset.card_fin, mul_comm]
    let knotSet := Finset.univ.filter (fun n : Fin (ℓ + 1) ↦ knotIdx k ℓ n ∈ IdxU)
    have hKnot_card : IdxKnot.card = knotSet.card := by
      refine (Finset.card_bij (fun n _ ↦ knotIdx k ℓ n) ?_ ?_ ?_).symm
      · intro n hn; simp only [Finset.mem_filter, Finset.mem_univ, true_and, knotSet] at hn
        exact Finset.mem_filter.mpr ⟨hn, n, rfl⟩
      · intro _ _ _ _ h; exact knotIdx_injective k ℓ (by omega) h
      · intro idx hidx; simp only [Finset.mem_filter, IdxKnot] at hidx
        obtain ⟨n, rfl⟩ := hidx.2
        exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx.1⟩, rfl⟩
    have hknotSet_card : knotSet.card = bEnd i s + (adjEdges i s).card := by
      have h0 : (0 : Fin (ℓ + 1)) ∈ knotSet ↔ ⟨0, by omega⟩ ∈ layerEdges i s := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, knotSet, hknot 0]
        refine ⟨fun h ↦ h ⟨0, by omega⟩ (Or.inl rfl), fun h j hj ↦ ?_⟩
        rcases hj with hj | hj
        · have hj' : j = ⟨0, by omega⟩ := Fin.ext (by simpa using hj); rw [hj']; exact h
        · simp at hj
      have hℓm : (⟨ℓ, by omega⟩ : Fin (ℓ + 1)) ∈ knotSet ↔ ⟨ℓ - 1, by omega⟩ ∈ layerEdges i s := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, knotSet, hknot ⟨ℓ, by omega⟩]
        refine ⟨fun h ↦ h ⟨ℓ - 1, by omega⟩ (Or.inr (by simp; omega)), fun h j hj ↦ ?_⟩
        rcases hj with hj | hj
        · have hjval : j.1 = ℓ := by simpa using hj
          have := j.isLt; omega
        · have hjval : j.1 + 1 = ℓ := by simpa using hj
          have hj' : j = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hj']; exact h
      let knotMid := (knotSet.erase ⟨ℓ, by omega⟩).erase 0
      have hmid_bij : knotMid.card = (adjEdges i s).card := by
        refine (Finset.card_bij (fun n _ ↦ (⟨n.1 + 1, by omega⟩ : Fin (ℓ + 1))) ?_ ?_ ?_).symm
        · intro n hn
          simp only [adjEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hn
          refine Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by simp; omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
          rw [hknot]; intro j hj; rcases hj with hj | hj
          · have hj' : j = ⟨n.1 + 1, by omega⟩ := Fin.ext (by simpa using hj)
            rw [hj']; exact hn.2
          · have hj' : j = ⟨n.1, by omega⟩ := Fin.ext (by simp at hj; simp; omega)
            rw [hj']; exact hn.1
        · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
        · intro n hn
          simp only [knotMid, knotSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
            true_and] at hn
          have hn0 : n.1 ≠ 0 := fun h ↦ hn.1 (Fin.ext h)
          have hnℓ : n.1 ≠ ℓ := fun h ↦ hn.2.1 (Fin.ext h)
          have hmem := (hknot n).mp hn.2.2
          refine ⟨⟨n.1 - 1, by have := n.isLt; omega⟩, ?_, Fin.ext (by simp; omega)⟩
          simp only [adjEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hmem ⟨n.1 - 1, by omega⟩ (Or.inr (by simp; omega)), ?_⟩
          have heq : (⟨(⟨n.1 - 1, by omega⟩ : Fin (ℓ - 1)).1 + 1, by omega⟩ : Fin ℓ) =
              ⟨n.1, by have := n.isLt; omega⟩ := Fin.ext (by simp; omega)
          rw [heq]
          exact hmem ⟨n.1, by have := n.isLt; omega⟩ (Or.inl rfl)
      have hne0ℓ : (0 : Fin (ℓ + 1)) ≠ ⟨ℓ, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
      have hc1 : (knotSet.erase ⟨ℓ, by omega⟩).card +
          (if (⟨ℓ, by omega⟩ : Fin (ℓ + 1)) ∈ knotSet then 1 else 0) = knotSet.card := by
        split_ifs with hmem
        · exact Finset.card_erase_add_one hmem
        · rw [Finset.erase_eq_of_notMem hmem, add_zero]
      have hc2 : knotMid.card + (if (0 : Fin (ℓ + 1)) ∈ knotSet then 1 else 0) =
          (knotSet.erase ⟨ℓ, by omega⟩).card := by
        split_ifs with hmem
        · have hmem' : (0 : Fin (ℓ + 1)) ∈ knotSet.erase ⟨ℓ, by omega⟩ :=
            Finset.mem_erase.mpr ⟨hne0ℓ, hmem⟩
          simpa only [knotMid] using Finset.card_erase_add_one hmem'
        · have hmem' : (0 : Fin (ℓ + 1)) ∉ knotSet.erase ⟨ℓ, by omega⟩ :=
            fun h ↦ hmem (Finset.mem_erase.mp h).2
          simp only [knotMid, Finset.erase_eq_of_notMem hmem', add_zero]
      rw [← hc1, ← hc2, hmid_bij]
      simp only [h0, hℓm, bEnd]
      omega
    rw [hcard_idx, hsplit, Finset.card_union_of_disjoint hdisj_ik, hInt_card, hKnot_card,
      hknotSet_card]
    omega
  have hinter_adj : ∀ {i s} {j₁ j₂ : Fin ℓ},
      j₁ ∈ layerEdges i s → j₂ ∈ layerEdges i s → dir j₁ ≠ dir j₂ → j₁.1 < j₂.1 →
      j₁.1 + 1 = j₂.1 := by
    intro i s j₁ j₂ hj₁ hj₂ hne hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, layerEdges] at hj₁ hj₂
    let w : Fin 3 → Fin k := fun r ↦
      if r = i then s else if r = dir j₁ then rep j₂ r else rep j₁ r
    have hw₁ : w ∈ P.edges j₁ := by
      rw [hed j₁, mem_cubeLineEdge_iff]; intro r hr
      by_cases hri : r = i
      · subst hri; simp [w, hj₁.2]
      · simp [w, hri, hr]
    have hw₂ : w ∈ P.edges j₂ := by
      rw [hed j₂, mem_cubeLineEdge_iff]; intro r hr
      by_cases hri : r = i
      · subst hri; simp [w, hj₂.2]
      · have hr1 : r = dir j₁ := Fin.ext (by
          have := r.isLt; have := i.isLt; have := (dir j₁).isLt; have := (dir j₂).isLt
          have := Fin.val_ne_of_ne hri; have := Fin.val_ne_of_ne hr
          have := Fin.val_ne_of_ne hj₁.1; have := Fin.val_ne_of_ne hne; omega)
        simp [w, hr1, hj₁.1]
    exact (loosePath_inter_edges_of_lt P hlt hw₁ hw₂).1
  let IsPure : Fin 3 → Fin k → Prop := fun i s ↦
    ∀ j₁ ∈ layerEdges i s, ∀ j₂ ∈ layerEdges i s, dir j₁ = dir j₂
  have hpure_layer : ∀ {i s}, IsPure i s →
      (layerEdges i s).card ≤ k ∧
        k ^ 2 - m i = (k - 2) * (layerEdges i s).card + bEnd i s := by
    intro i s hpure
    have hadj0 : adjEdges i s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjEdges] at hn
      exact hadj_ne_dir rfl (hpure _ hn.1 _ hn.2)
    have hform := hU_eq_formula i s
    rw [hU_card i s, hadj0, Finset.card_empty, add_zero] at hform
    refine ⟨?_, hform⟩
    by_cases hem : (layerEdges i s).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hem
      have hj₀' := (Finset.mem_filter.mp hj₀).2
      let d₀ : Fin 3 := dir j₀
      let r₃ : Fin 3 := ⟨3 - i.1 - d₀.1, by
        have := i.isLt; have := d₀.isLt; have := Fin.val_ne_of_ne hj₀'.1; omega⟩
      have hr₃v : r₃.1 = 3 - i.1 - d₀.1 := rfl
      have hinj : Set.InjOn (fun j : Fin ℓ ↦ rep j r₃) ↑(layerEdges i s) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have hd₁ := hpure j₁ hj₁ j₀ hj₀; have hd₂ := hpure j₂ hj₂ j₀ hj₀
        have hj₁' := (Finset.mem_filter.mp hj₁).2; have hj₂' := (Finset.mem_filter.mp hj₂).2
        apply P.edges_injective; rw [hed j₁, hed j₂, cubeLineEdge_eq_iff (by omega)]
        refine ⟨hd₁.trans hd₂.symm, fun r hr ↦ ?_⟩
        have hr' : r ≠ d₀ := fun h ↦ hr (h.trans hd₁.symm)
        by_cases hri : r = i
        · subst hri; exact hj₁'.2.trans hj₂'.2.symm
        · have hrr₃ : r = r₃ := Fin.ext (by
            have := r.isLt; have := i.isLt; have := d₀.isLt
            have := Fin.val_ne_of_ne hri; have := Fin.val_ne_of_ne hr'; omega)
          subst hrr₃; exact heq
      simpa using Finset.card_le_card_of_injOn (fun j ↦ rep j r₃) (fun _ _ ↦ Finset.mem_univ _)
        hinj
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem]; simp
  have hmixed_layer : ∀ {i s}, ¬ IsPure i s →
      2 ≤ (layerEdges i s).card ∧ (layerEdges i s).card ≤ 3 ∧
        k ^ 2 - m i = (k - 1) * (layerEdges i s).card - 1 + bEnd i s := by
    intro i s hnp
    simp only [IsPure, not_forall] at hnp; obtain ⟨a, ha, b, hb, hne⟩ := hnp
    obtain ⟨j₁, hj₁, j₂, hj₂, hne12, hlt⟩ :
        ∃ j₁ ∈ layerEdges i s, ∃ j₂ ∈ layerEdges i s, dir j₁ ≠ dir j₂ ∧ j₁.1 < j₂.1 := by
      rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
      · exact ⟨a, ha, b, hb, hne, h⟩
      · exact absurd (Fin.ext h) (fun heq ↦ hne (congrArg dir heq))
      · exact ⟨b, hb, a, ha, Ne.symm hne, h⟩
    have hsucc : j₁.1 + 1 = j₂.1 := hinter_adj hj₁ hj₂ hne12 hlt
    have hwin : ∀ j ∈ layerEdges i s,
        j.1 + 1 = j₁.1 ∨ j.1 = j₁.1 ∨ j.1 = j₁.1 + 1 ∨ j.1 = j₁.1 + 2 := fun j hj ↦ by
      by_cases hdj1 : dir j ≠ dir j₁
      · rcases Nat.lt_trichotomy j.1 j₁.1 with h1 | h1 | h1
        · exact Or.inl (hinter_adj hj hj₁ hdj1 h1)
        · exact Or.inr (Or.inl h1)
        · have := hinter_adj hj₁ hj hdj1.symm h1; omega
      · have hdj2 : dir j ≠ dir j₂ := fun h ↦ hne12 ((not_not.mp hdj1) ▸ h)
        rcases Nat.lt_trichotomy j.1 j₂.1 with h2 | h2 | h2
        · have := hinter_adj hj hj₂ hdj2 h2; omega
        · omega
        · have := hinter_adj hj₂ hj hdj2.symm h2; omega
    have hno_both : ∀ jm ∈ layerEdges i s, jm.1 + 1 = j₁.1 →
        ∀ jp ∈ layerEdges i s, jp.1 = j₁.1 + 2 → False := by
      intro jm hjm hm jp hjp hp
      have hjm' := (Finset.mem_filter.mp hjm).2; have hjp' := (Finset.mem_filter.mp hjp).2
      have hj₁' := (Finset.mem_filter.mp hj₁).2; have hj₂' := (Finset.mem_filter.mp hj₂).2
      have hne_mp : dir jm ≠ dir jp := fun heq ↦ by
        have := i.isLt; have := (dir j₁).isLt; have := (dir j₂).isLt
        have := (dir jm).isLt; have := (dir jp).isLt
        have := Fin.val_ne_of_ne hjm'.1; have := Fin.val_ne_of_ne hjp'.1
        have := Fin.val_ne_of_ne hj₁'.1; have := Fin.val_ne_of_ne hj₂'.1
        have := Fin.val_ne_of_ne (hadj_ne_dir hm)
        have := Fin.val_ne_of_ne (hadj_ne_dir (by omega : j₂.1 + 1 = jp.1))
        have := Fin.val_ne_of_ne hne12; have := congrArg Fin.val heq; omega
      have := hinter_adj hjm hjp hne_mp (by omega); omega
    have hpair_rel : ∀ a b : Fin ℓ, a ∈ layerEdges i s → b ∈ layerEdges i s →
        a.1 + 1 = b.1 → layerEdges i s = {a, b} →
        (layerEdges i s).card = 2 ∧ (adjEdges i s).card = 1 := by
      intro a b ha hb hab hset
      have haset : adjEdges i s = {⟨a.1, by have := b.isLt; omega⟩} := by
        ext n; simp only [adjEdges, Finset.mem_filter, Finset.mem_univ, true_and, hset,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, haset, Finset.card_pair (Fin.ne_of_val_ne (by omega)), Finset.card_singleton]
      exact ⟨rfl, rfl⟩
    have htriple_rel : ∀ a b c : Fin ℓ, a ∈ layerEdges i s → b ∈ layerEdges i s →
        c ∈ layerEdges i s → a.1 + 1 = b.1 → b.1 + 1 = c.1 → layerEdges i s = {a, b, c} →
        (layerEdges i s).card = 3 ∧ (adjEdges i s).card = 2 := by
      intro a b c ha hb hc hab hbc hset
      have haset : adjEdges i s =
          {⟨a.1, by have := b.isLt; omega⟩, ⟨b.1, by have := c.isLt; omega⟩} := by
        ext n; simp only [adjEdges, Finset.mem_filter, Finset.mem_univ, true_and, hset,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, haset, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_pair (Fin.ne_of_val_ne (by omega)),
        Finset.card_pair (Fin.ne_of_val_ne (by simp; omega))]
      exact ⟨rfl, rfl⟩
    have hadj_rel : 2 ≤ (layerEdges i s).card ∧ (layerEdges i s).card ≤ 3 ∧
        (adjEdges i s).card + 1 = (layerEdges i s).card := by
      by_cases hexm : ∃ jm ∈ layerEdges i s, jm.1 + 1 = j₁.1
      · obtain ⟨jm, hjm, hm⟩ := hexm
        have hset : layerEdges i s = {jm, j₁, j₂} := by
          ext j; simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hj ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
          rcases hwin j hj with h | h | h | h
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext (by omega)))
          · exact absurd h (hno_both jm hjm hm j hj)
        obtain ⟨hc3, ha2⟩ := htriple_rel jm j₁ j₂ hjm hj₁ hj₂ hm hsucc hset
        omega
      · by_cases hexp : ∃ jp ∈ layerEdges i s, jp.1 = j₁.1 + 2
        · obtain ⟨jp, hjp, hp⟩ := hexp
          have hset : layerEdges i s = {j₁, j₂, jp} := by
            ext j; simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hj ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
            rcases hwin j hj with h | h | h | h
            · exact absurd ⟨j, hj, h⟩ hexm
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext (by omega)))
            · exact Or.inr (Or.inr (Fin.ext (by omega)))
          obtain ⟨hc3, ha2⟩ := htriple_rel j₁ j₂ jp hj₁ hj₂ hjp hsucc (by omega) hset
          omega
        · have hset : layerEdges i s = {j₁, j₂} := by
            ext j; simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hj ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
            rcases hwin j hj with h | h | h | h
            · exact absurd ⟨j, hj, h⟩ hexm
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext (by omega))
            · exact absurd ⟨j, hj, h⟩ hexp
          obtain ⟨hc2, ha1⟩ := hpair_rel j₁ j₂ hj₁ hj₂ hsucc hset
          omega
    have hform := hU_eq_formula i s; rw [hU_card i s] at hform
    refine ⟨hadj_rel.1, hadj_rel.2.1, ?_⟩
    have hmul : (k - 1) * (layerEdges i s).card =
        (k - 2) * (layerEdges i s).card + (layerEdges i s).card := by
      calc (k - 1) * (layerEdges i s).card = ((k - 2) + 1) * (layerEdges i s).card := by
            congr 1; omega
        _ = (k - 2) * (layerEdges i s).card + (layerEdges i s).card := by ring
    omega
  have hall_pure : ∀ {i}, (∀ s : Fin k, IsPure i s) → k ^ 2 + k ≤ 2 * m i := by
    intro i hpure
    let nonDir := Finset.univ.filter (fun j : Fin ℓ ↦ dir j ≠ i)
    let nonDirInit := nonDir.erase ⟨ℓ - 1, by omega⟩
    have hinj : nonDirInit.card ≤ m i := by
      refine Finset.card_le_card_of_injOn
        (fun j ↦ (⟨if h : j.1 + 1 < ℓ then j.1 + 1 else 0, by split_ifs <;> omega⟩ : Fin ℓ))
        ?_ ?_
      · intro j hj
        have hjmem := (Finset.mem_erase.mp hj).2
        have hj' : dir j ≠ i := (Finset.mem_filter.mp hjmem).2
        have hjne : j.1 ≠ ℓ - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (by simp [h]))
        have hlt : j.1 + 1 < ℓ := by have := j.isLt; omega
        let j' : Fin ℓ := ⟨j.1 + 1, hlt⟩
        have hdi : dir j' = i := by
          by_contra hne
          have ⟨hv₁, hv₂⟩ := loosePath_adj_inter P (j₁ := j) (j₂ := j') rfl
          set w := P.vertices ⟨(k - 1) * j'.1, _⟩
          rw [hed j, mem_cubeLineEdge_iff] at hv₁; rw [hed j', mem_cubeLineEdge_iff] at hv₂
          exact hadj_ne_dir rfl (hpure (w i)
            j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', (hv₁ i hj'.symm).symm⟩)
            j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, (hv₂ i (Ne.symm hne)).symm⟩))
        simpa [hlt, j', dirEdges] using hdi
      · intro a ha b hb heq
        have hane : a.1 ≠ ℓ - 1 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext (by simp [h]))
        have hbne : b.1 ≠ ℓ - 1 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext (by simp [h]))
        have halt : a.1 + 1 < ℓ := by have := a.isLt; omega
        have hblt : b.1 + 1 < ℓ := by have := b.isLt; omega
        have hval := congrArg Fin.val heq
        dsimp only at hval
        split_ifs at hval
        exact Fin.ext (by omega)
    have hcard_nonDir : nonDir.card = ℓ - m i := by
      have := hlayerEdges_sum i
      have hpart : nonDir.card = ∑ s : Fin k, (layerEdges i s).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun j ↦ rep j i) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun s _ ↦ congrArg Finset.card (by
          ext j; simp [nonDir, layerEdges])
      omega
    have hpred := Finset.pred_card_le_card_erase (s := nonDir) (a := ⟨ℓ - 1, by omega⟩)
    change nonDir.card - 1 ≤ nonDirInit.card at hpred
    rw [hcard_nonDir] at hpred
    have hmi := hm_le i
    omega
  have hb_le : ∀ i, B i ≤ 2 := fun i ↦ by dsimp [B]; split_ifs <;> omega
  have hex_b0 : ∀ i, ∃ s : Fin k, bEnd i s = 0 := fun i ↦ by
    by_contra hno; push Not at hno
    have hle : k ≤ ∑ s : Fin k, bEnd i s := by
      calc k = ∑ _s : Fin k, 1 := by simp
        _ ≤ ∑ s : Fin k, bEnd i s := Finset.sum_le_sum fun s _ ↦ Nat.pos_of_ne_zero (hno s)
    rw [hbEnd_sum i] at hle; have := hb_le i; omega
  rcases le_or_gt 5 k with hk5 | hklt5
  · have h3m : ∀ i : Fin 3, ℓ < 3 * m i := fun i ↦ by
      by_cases hall : ∀ s : Fin k, IsPure i s
      · have := hall_pure hall; nlinarith
      · push Not at hall; obtain ⟨s, hs⟩ := hall
        obtain ⟨_, he3, hmix⟩ := hmixed_layer hs
        have hb2 : bEnd i s ≤ 2 := by dsimp [bEnd]; split_ifs <;> omega
        have hle1 : (k - 1) * (layerEdges i s).card ≤ (k - 1) * 3 := Nat.mul_le_mul_left _ he3
        have hmi_ge : k ^ 2 + 2 ≤ m i + 3 * k := by omega
        nlinarith
    have h0 := h3m 0; have h1 := h3m 1; have h2 := h3m 2; omega
  · have hk34 : k = 3 ∨ k = 4 := by omega
    rcases hk34 with rfl | rfl
    · have hm_cases : ∀ i : Fin 3, m i = 4 ∨ m i = 6 ∨ (m i = 7 ∧ B i = 0) := fun i ↦ by
        obtain ⟨s₀, hs₀⟩ := hex_b0 i
        have hm_range : m i = 4 ∨ m i = 6 ∨ 7 ≤ m i := by
          by_cases hp : IsPure i s₀
          · obtain ⟨he3, hpeq⟩ := hpure_layer hp; rw [hs₀, add_zero] at hpeq
            have := hm_le i; omega
          · obtain ⟨_, _, hmeq⟩ := hmixed_layer hp; rw [hs₀, add_zero] at hmeq
            have := hm_le i; omega
        rcases hm_range with h4 | h6 | h7
        · exact Or.inl h4
        · exact Or.inr (Or.inl h6)
        · right; right
          have hallp : ∀ s : Fin 3, IsPure i s := fun s ↦ by
            by_contra hnp; obtain ⟨he2, _, hmeq⟩ := hmixed_layer hnp
            have hmul : 2 * 2 ≤ (3 - 1) * (layerEdges i s).card := Nat.mul_le_mul_left _ he2
            omega
          have hsum_eq : ∑ s : Fin 3, (9 - m i) =
              ∑ s : Fin 3, ((layerEdges i s).card + bEnd i s) :=
            Finset.sum_congr rfl fun s _ ↦ by
              have := (hpure_layer (hallp s)).2; simp at this ⊢; omega
          rw [Finset.sum_const, Finset.card_fin, Finset.sum_add_distrib,
            hlayerEdges_sum i, hbEnd_sum i, smul_eq_mul, hℓ] at hsum_eq
          have := hm_le i; exact ⟨by omega, by omega⟩
      rcases hm_cases 0 with h0 | h0 | ⟨h0, hB0⟩ <;>
        rcases hm_cases 1 with h1 | h1 | ⟨h1, hB1⟩ <;>
        rcases hm_cases 2 with h2 | h2 | ⟨h2, hB2⟩ <;>
        omega
    · have hm8 : ∀ i : Fin 3, 8 ≤ m i := fun i ↦ by
        obtain ⟨s₀, hs₀⟩ := hex_b0 i
        by_cases hp : IsPure i s₀
        · obtain ⟨_, hpeq⟩ := hpure_layer hp; rw [hs₀, add_zero] at hpeq; omega
        · obtain ⟨_, _, hmeq⟩ := hmixed_layer hp; rw [hs₀, add_zero] at hmeq; omega
      have h0 := hm8 0; have h1 := hm8 1; have h2 := hm8 2; omega

/-- `Q3 3` admits no `3`-uniform loose Hamilton path. -/
theorem not_hasLooseHamiltonPath_Q3_three : ¬ (Q3 3).HasLooseHamiltonPath 3 :=
  not_hasLooseHamiltonPath_cubeHypergraph_three (by decide)

end DimThree

section MatchingBound

/-- For every `d ≥ 1`, `Q3 d` contains a perfect matching of size `3 ^ (d - 1)`. -/
theorem exists_perfect_matching_Q3 {d : ℕ} (hd : 1 ≤ d) :
    ∃ M : Set (Set (Fin d → Fin 3)),
      Hypergraph.IsMatching (Q3 d) M ∧ M.ncard = 3 ^ (d - 1) ∧ ⋃₀ M = V(Q3 d) := by
  cases d with
  | zero => omega
  | succ m =>
    refine ⟨Set.range (fun v : Fin m → Fin 3 ↦ liftEdge v), ?_, ?_, ?_⟩
    · rw [Hypergraph.isMatching_iff]
      refine ⟨by rintro _ ⟨v, rfl⟩; exact liftEdge_mem_edgeSet_Q3 v, ?_⟩
      rintro _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩ hne
      rw [Set.disjoint_left]; intro w hw₁ hw₂
      change w ∈ liftEdge v₁ at hw₁; change w ∈ liftEdge v₂ at hw₂
      rw [mem_liftEdge_iff] at hw₁ hw₂
      exact hne (congrArg liftEdge (hw₁.symm.trans hw₂))
    · have hinj : Function.Injective (fun v : Fin m → Fin 3 ↦ liftEdge v) := fun v₁ v₂ h ↦ by
        dsimp only at h
        have hmem : layerVert v₁ 0 ∈ liftEdge v₂ := by
          rw [← h]; exact mem_liftEdge_iff.mpr (init_layerVert v₁ 0)
        rwa [mem_liftEdge_iff, init_layerVert] at hmem
      rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hinj]; simp
    · rw [Set.sUnion_range, cubeHypergraph_vertexSet]
      ext w; simp only [Set.mem_iUnion, mem_liftEdge_iff, Set.mem_univ, iff_true]
      exact ⟨Fin.init w, rfl⟩

/-- Any matching `M` contained in the edge set of a `3`-uniform loose Hamilton path of `Q3 d` has
cardinality at most `(3 ^ d + 1) / 4` (equivalently `⌈(3 ^ d - 1) / 4⌉`). -/
theorem looseHamiltonPath_matching_card_le {d ℓ : ℕ} (P : (Q3 d).LoosePath 3 ℓ)
    (hcov : P.vertexSet = V(Q3 d)) {M : Set (Set (Fin d → Fin 3))}
    (hM : M ⊆ P.edgeSet) (hdisj : M.Pairwise Disjoint) :
    M.ncard ≤ (3 ^ d + 1) / 4 ∧ M.ncard ≤ Nat.ceil (((3 ^ d : ℚ) - 1) / 4) := by
  classical
  have hverts := P.ncard_vertexSet; rw [hcov, ← order_def, Q3_order] at hverts
  let J : Finset (Fin ℓ) := Finset.univ.filter (fun j ↦ P.edges j ∈ M)
  have hMJ : M = P.edges '' (J : Set (Fin ℓ)) := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, J]
    exact ⟨fun he ↦ let ⟨j, hj⟩ := P.mem_edgeSet_iff.mp (hM he); ⟨j, hj.symm ▸ he, hj⟩,
      fun ⟨_, hj, hje⟩ ↦ hje ▸ hj⟩
  have hcardM : M.ncard = J.card := by
    rw [hMJ, Set.ncard_image_of_injective _ P.edges_injective, Set.ncard_coe_finset]
  have hnonadj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁.1 + 1 ≠ j₂.1 := fun j₁ hj₁ j₂ hj₂ hsucc ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, J] at hj₁ hj₂
    have hne : P.edges j₁ ≠ P.edges j₂ := P.edges_injective.ne (fun h ↦ by
      have := congrArg Fin.val h; omega)
    have hdj := hdisj hj₁ hj₂ hne; rw [Set.disjoint_left] at hdj
    obtain ⟨hv₁, hv₂⟩ := loosePath_adj_inter P hsucc; exact hdj hv₁ hv₂
  have hJ_le : 2 * J.card ≤ ℓ + 1 := by
    have hinj : Set.InjOn (fun j : Fin ℓ ↦ (⟨j.1 / 2, by have := j.isLt; omega⟩ :
        Fin ((ℓ + 1) / 2))) (J : Set (Fin ℓ)) := fun j₁ hj₁ j₂ hj₂ hdiv ↦ by
      have hdiv' : j₁.1 / 2 = j₂.1 / 2 := congrArg Fin.val hdiv
      rcases Nat.lt_trichotomy j₁.1 j₂.1 with _ | heq | _
      · exact absurd (by omega : j₁.1 + 1 = j₂.1) (hnonadj j₁ hj₁ j₂ hj₂)
      · exact Fin.ext heq
      · exact absurd (by omega : j₂.1 + 1 = j₁.1) (hnonadj j₂ hj₂ j₁ hj₁)
    have hle := Finset.card_le_card_of_injOn
      (fun j : Fin ℓ ↦ (⟨j.1 / 2, by have := j.isLt; omega⟩ : Fin ((ℓ + 1) / 2)))
      (fun _ _ ↦ Finset.mem_univ _) hinj
    simp only [Finset.card_fin] at hle; omega
  have h4M : 4 * M.ncard ≤ 3 ^ d + 1 := by
    have hpow : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide); omega
  refine ⟨Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega), ?_⟩
  by_contra hlt
  have hceil : Nat.ceil (((3 ^ d : ℚ) - 1) / 4) + 1 ≤ M.ncard := by omega
  have hq : ((3 ^ d : ℚ) - 1) / 4 ≤ (Nat.ceil (((3 ^ d : ℚ) - 1) / 4) : ℚ) := Nat.le_ceil _
  have hcast : ((Nat.ceil (((3 ^ d : ℚ) - 1) / 4) + 1 : ℕ) : ℚ) ≤ (M.ncard : ℚ) :=
    Nat.cast_le.mpr hceil
  push_cast at hcast
  have hmul : 3 ^ d + 3 ≤ 4 * M.ncard := by
    exact_mod_cast (by linarith : (3 ^ d : ℚ) + 3 ≤ 4 * (M.ncard : ℚ))
  omega

/-- For every `d ≥ 2`, `(3 ^ d + 1) / 4` is strictly smaller than `3 ^ (d - 1)`. -/
theorem matching_bound_strict_lt {d : ℕ} (hd : 2 ≤ d) :
    (3 ^ d + 1) / 4 < 3 ^ (d - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [Nat.div_lt_iff_lt_mul (by decide)]
  have hpow : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have h1 : 3 ^ (m + 2) = 9 * 3 ^ m := by ring
  have h2 : 3 ^ (m + 2 - 1) = 3 * 3 ^ m := by change 3 ^ (m + 1) = 3 * 3 ^ m; ring
  rw [h1, h2]; omega

/-- Asymptotic `3 / 4` ratio comparison: `4 * ((3 ^ d + 1) / 4) ≤ 3 ^ d + 1`. -/
theorem matching_bound_ratio_le (d : ℕ) : 4 * ((3 ^ d + 1) / 4) ≤ 3 ^ d + 1 :=
  Nat.mul_div_le (3 ^ d + 1) 4

end MatchingBound

end Papers.arxiv_2406_00401
