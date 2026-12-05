module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Pilsniak, Mariusz Wozniak, "A note
   on edge colorings distinguishing all triangles in a graph", arXiv:2407.19050,
   https://arxiv.org/abs/2407.19050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2407_19050.Invariants

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# General Edge Colorings Distinguishing All Triangles

This module formalizes the multiset palette counting identity, the elementary lower bound
`n - 2 ≤ τ_m(n)`, the exact small-case values `τ_m(3) = τ_s(3) = 1`, the sharpened lower bound
`n - 1 ≤ τ_m(n) ≤ τ_s(n)` for `n ≥ 4`, and the two conjectures asserting `τ_m(n) = n - 1` and
`τ_s(n) = n - 1` for all `n ≥ 4` (together with the implication between them). All proofs use
only standard Lean axioms.

## Main declarations

- **Counting and elementary lower bound**: `choose_three_add_two_mul_choose_two_add_self`,
  `card_sym_three`, `choose_le_add_two_choose_of_multisetTriangleColorable`,
  `sub_two_le_tauMultisetComplete`, `tauMultisetComplete_three`, `tauSetComplete_three`.
- **Structural lemma and sharpened lower bound**: `eq_of_mem_triangles_with_abb_palettes`,
  `not_multisetTriangleColorable_sub_two`, `sub_one_le_tauMultisetComplete`,
  `sub_one_le_tauSetComplete`.
- **Conjectures**: `MultisetTriangleConjecture`, `multisetTriangleConjecture_def`,
  `multisetTriangleConjecture_iff`, `SetTriangleConjecture`, `setTriangleConjecture_def`,
  `setTriangleConjecture_iff`, `setTriangleConjecture_implies_multisetTriangleConjecture`.

## Source correspondence

- `main.tex` (`arXiv:2407.19050`), Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19050

open SimpleGraph

/-! ### Multiset palette counting and the elementary lower bound -/

section CountingAndBaseCase

/-- In the complete graph `⊤`, `r`-cliques are precisely the `r`-element vertex finsets. -/
private theorem isNClique_top_iff {V : Type*} {r : ℕ} {T : Finset V} :
    (⊤ : SimpleGraph V).IsNClique r T ↔ T.card = r :=
  ⟨fun h ↦ h.card_eq, fun h ↦ ⟨fun _ _ _ _ hne ↦ hne, h⟩⟩

/-- Three pairwise distinct vertices form a triangle in the complete graph `⊤`. -/
private theorem isNClique_top_triple {V : Type*} [DecidableEq V] {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (⊤ : SimpleGraph V).IsNClique 3 ({u, v, w} : Finset V) := by
  rw [isNClique_top_iff, Finset.card_insert_of_notMem, Finset.card_pair hvw]
  simp [huv, huw]

/-- The complete graph on `Fin n` has exactly `n.choose r` cliques of size `r`. -/
private theorem card_cliqueFinset_top (n r : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).cliqueFinset r).card = n.choose r := by
  have hEq : (⊤ : SimpleGraph (Fin n)).cliqueFinset r =
      Finset.powersetCard r (Finset.univ : Finset (Fin n)) := by
    ext T
    simp [SimpleGraph.mem_cliqueFinset_iff, Finset.mem_powersetCard, isNClique_top_iff]
  rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The palette map sending each triangle of `K_n` to its 3-element multiset palette in
`Sym (Fin k) 3`. -/
private noncomputable def triangleSymMap {n k : ℕ} (c : TopEdgeLabeling (Fin n) (Fin k))
    (T : { s : Finset (Fin n) // s ∈ (⊤ : SimpleGraph (Fin n)).cliqueFinset 3 }) :
    Sym (Fin k) 3 :=
  ⟨triangleMultisetPalette c T.1 (SimpleGraph.mem_cliqueFinset_iff.mp T.2),
    card_triangleMultisetPalette c (SimpleGraph.mem_cliqueFinset_iff.mp T.2)⟩

/-- If `c` distinguishes triangles by multisets, then `triangleSymMap c` is injective. -/
private theorem triangleSymMap_injective {n k : ℕ} {c : TopEdgeLabeling (Fin n) (Fin k)}
    (hc : IsMultisetTriangleDistinguishing (⊤ : SimpleGraph (Fin n)) c) :
    Function.Injective (triangleSymMap c) := by
  intro T₁ T₂ hEq
  apply Subtype.ext
  exact (isMultisetTriangleDistinguishing_iff.mp hc)
    (SimpleGraph.mem_cliqueFinset_iff.mp T₁.2)
    (SimpleGraph.mem_cliqueFinset_iff.mp T₂.2)
    (congrArg Subtype.val hEq)

/-- Monotonicity inversion for `m ↦ m.choose 3` on `a ≥ 3`. -/
private theorem le_of_choose_three_le {a b : ℕ} (ha : 3 ≤ a) (h : a.choose 3 ≤ b.choose 3) :
    a ≤ b := by
  by_contra hlt
  have hba : b < a := Nat.lt_of_not_ge hlt
  by_cases hb : b < 3
  · have hb0 : b.choose 3 = 0 := Nat.choose_eq_zero_of_lt hb
    have ha1 : 1 ≤ a.choose 3 := by
      simpa using Nat.choose_le_choose 3 ha
    omega
  · have hb2 : 2 ≤ b := by omega
    have hsucc : (b + 1).choose 3 ≤ a.choose 3 := Nat.choose_le_choose 3 hba
    have hpas : (b + 1).choose 3 = b.choose 2 + b.choose 3 := Nat.choose_succ_succ b 2
    have hpos : 1 ≤ b.choose 2 := by
      simpa using Nat.choose_le_choose 2 hb2
    omega

/-- Counting identity decomposing the number of 3-element multisets over `k` colors into rainbow,
two-color, and monochromatic palettes: `C(k, 3) + 2 * C(k, 2) + k = C(k + 2, 3)`. -/
theorem choose_three_add_two_mul_choose_two_add_self (k : ℕ) :
    k.choose 3 + 2 * k.choose 2 + k = (k + 2).choose 3 := by
  have h1 : (k + 2).choose 3 = (k + 1).choose 2 + (k + 1).choose 3 :=
    Nat.choose_succ_succ (k + 1) 2
  have h2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
  have h3 : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
  have h4 : k.choose 1 = k := Nat.choose_one_right k
  omega

/-- The number of 3-element multisets over `Fin k` is `(k + 2).choose 3`. -/
theorem card_sym_three (k : ℕ) : Fintype.card (Sym (Fin k) 3) = (k + 2).choose 3 := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  rfl

/-- If `K_n` admits a multiset-triangle-distinguishing `k`-edge-coloring, then
`n.choose 3 ≤ (k + 2).choose 3`. -/
theorem choose_le_add_two_choose_of_multisetTriangleColorable {n k : ℕ}
    (h : MultisetTriangleColorable (⊤ : SimpleGraph (Fin n)) k) :
    n.choose 3 ≤ (k + 2).choose 3 := by
  rw [multisetTriangleColorable_iff] at h
  obtain ⟨c, hc⟩ := h
  have hcard := Fintype.card_le_of_injective (triangleSymMap c) (triangleSymMap_injective hc)
  rw [Fintype.card_coe, card_cliqueFinset_top, card_sym_three] at hcard
  exact hcard

/-- Elementary counting lower bound: for every `n ≥ 3`, `n - 2 ≤ τ_m(n)`. -/
theorem sub_two_le_tauMultisetComplete {n : ℕ} (hn : 3 ≤ n) :
    ((n - 2 : ℕ) : ℕ∞) ≤ tauMultisetComplete n := by
  rw [tauMultisetComplete_def, le_tauMultiset_iff]
  intro k hk
  have hle : n ≤ k + 2 :=
    le_of_choose_three_le hn (choose_le_add_two_choose_of_multisetTriangleColorable hk)
  omega

/-- A constant 1-coloring distinguishes all triangles of `K_3` by sets (as `K_3` has only one
triangle). -/
private theorem setTriangleColorable_top_three_one :
    SetTriangleColorable (⊤ : SimpleGraph (Fin 3)) 1 := by
  rw [setTriangleColorable_iff]
  refine ⟨EdgeLabeling.mk (fun _ _ _ ↦ (0 : Fin 1)) (fun _ _ _ ↦ rfl), ?_⟩
  rw [isSetTriangleDistinguishing_iff]
  intro T₁ T₂ h₁ h₂ _
  have h1 : T₁ = Finset.univ := Finset.eq_univ_of_card T₁ (by simpa using h₁.card_eq)
  have h2 : T₂ = Finset.univ := Finset.eq_univ_of_card T₂ (by simpa using h₂.card_eq)
  exact h1.trans h2.symm

/-- `K_3` cannot be edge-colored with `0` colors because it contains an edge. -/
private theorem not_multisetTriangleColorable_top_three_zero :
    ¬ MultisetTriangleColorable (⊤ : SimpleGraph (Fin 3)) 0 := by
  rw [multisetTriangleColorable_iff]
  rintro ⟨c, _⟩
  exact Fin.elim0 (c.get 0 1 (by decide))

/-- For `n = 3`, a single color suffices: `τ_m(3) = 1`. -/
theorem tauMultisetComplete_three : tauMultisetComplete 3 = 1 := by
  rw [tauMultisetComplete_def, show (1 : ℕ∞) = ((0 + 1 : ℕ) : ℕ∞) from rfl,
    tauMultiset_eq_succ_iff]
  exact ⟨setTriangleColorable_top_three_one.toMultiset,
    not_multisetTriangleColorable_top_three_zero⟩

/-- For `n = 3`, a single color suffices for set-distinguishing colorings: `τ_s(3) = 1`. -/
theorem tauSetComplete_three : tauSetComplete 3 = 1 := by
  rw [tauSetComplete_def, show (1 : ℕ∞) = ((0 + 1 : ℕ) : ℕ∞) from rfl,
    tauSet_eq_succ_iff]
  exact ⟨setTriangleColorable_top_three_one,
    fun h ↦ not_multisetTriangleColorable_top_three_zero h.toMultiset⟩

end CountingAndBaseCase

/-! ### Structural uniqueness lemma and sharpened lower bound for `n ≥ 4` -/

section SharpenedLowerBound

/-- If a two-element multiset `{a, b}` equals `{x, x}`, then both `a = x` and `b = x`. -/
private theorem eq_of_pair_multiset_eq_dup {α : Type*} {a b x : α}
    (h : ({a, b} : Multiset α) = {x, x}) : a = x ∧ b = x := by
  have ha : a ∈ ({x, x} : Multiset α) := h ▸ Multiset.mem_cons_self a _
  have hb : b ∈ ({x, x} : Multiset α) :=
    h ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self b _)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at ha hb
  exact ⟨ha, hb⟩

/-- Extracting the third vertex of a 3-element finset containing two distinct given elements. -/
private theorem exists_third_vertex_of_card_three {V : Type*} [DecidableEq V]
    {T : Finset V} (hcard : T.card = 3) {x₁ x₂ : V}
    (hx₁ : x₁ ∈ T) (hx₂ : x₂ ∈ T) (hx : x₁ ≠ x₂) :
    ∃ y : V, y ≠ x₁ ∧ y ≠ x₂ ∧ T = {x₁, x₂, y} := by
  have hx₂' : x₂ ∈ T.erase x₁ := Finset.mem_erase.mpr ⟨hx.symm, hx₂⟩
  have hcard1 : ((T.erase x₁).erase x₂).card = 1 := by
    rw [Finset.card_erase_of_mem hx₂', Finset.card_erase_of_mem hx₁, hcard]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
  have hymem : y ∈ (T.erase x₁).erase x₂ := by rw [hy]; exact Finset.mem_singleton_self y
  have hy₂ : y ≠ x₂ := (Finset.mem_erase.mp hymem).1
  have hymem' : y ∈ T.erase x₁ := (Finset.mem_erase.mp hymem).2
  have hy₁ : y ≠ x₁ := (Finset.mem_erase.mp hymem').1
  have hyT : y ∈ T := (Finset.mem_erase.mp hymem').2
  refine ⟨y, hy₁, hy₂, ?_⟩
  ext v
  constructor
  · intro hv
    by_cases hv₁ : v = x₁
    · simp [hv₁]
    · by_cases hv₂ : v = x₂
      · simp [hv₂]
      · have hv_er : v ∈ (T.erase x₁).erase x₂ :=
          Finset.mem_erase.mpr ⟨hv₂, Finset.mem_erase.mpr ⟨hv₁, hv⟩⟩
        rw [hy, Finset.mem_singleton] at hv_er
        simp [hv_er]
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hx₁
    · exact hx₂
    · exact hyT

/-- Under a multiset-triangle-distinguishing coloring of `K_n`, an edge `x₁x₂` of color `α` can
belong to at most one triangle whose multiset palette has the form `{α, β, β}` (for any `β`,
including `β = α`). -/
theorem eq_of_mem_triangles_with_abb_palettes {n k : ℕ} {c : TopEdgeLabeling (Fin n) (Fin k)}
    (hc : IsMultisetTriangleDistinguishing (⊤ : SimpleGraph (Fin n)) c)
    {x₁ x₂ y z : Fin n} (hx : x₁ ≠ x₂) (hy₁ : y ≠ x₁) (hy₂ : y ≠ x₂)
    (hz₁ : z ≠ x₁) (hz₂ : z ≠ x₂) {α β γ : Fin k}
    (he : c.get x₁ x₂ hx = α)
    {hTy : (⊤ : SimpleGraph (Fin n)).IsNClique 3 {x₁, x₂, y}}
    {hTz : (⊤ : SimpleGraph (Fin n)).IsNClique 3 {x₁, x₂, z}}
    (hT : triangleMultisetPalette c {x₁, x₂, y} hTy = {α, β, β})
    (hT' : triangleMultisetPalette c {x₁, x₂, z} hTz = {α, γ, γ}) :
    y = z := by
  have hy_pal : ({α, c.get x₂ y hy₂.symm, c.get x₁ y hy₁.symm} : Multiset (Fin k)) =
      {α, β, β} := by
    calc
      ({α, c.get x₂ y hy₂.symm, c.get x₁ y hy₁.symm} : Multiset (Fin k))
        = {c.get x₁ x₂ hx, c.get x₂ y hy₂.symm, c.get x₁ y hy₁.symm} := by rw [he]
      _ = triangleMultisetPalette c {x₁, x₂, y} hTy :=
          (triangleMultisetPalette_triple c hx hy₂.symm hy₁.symm hTy).symm
      _ = {α, β, β} := hT
  have hz_pal : ({α, c.get x₂ z hz₂.symm, c.get x₁ z hz₁.symm} : Multiset (Fin k)) =
      {α, γ, γ} := by
    calc
      ({α, c.get x₂ z hz₂.symm, c.get x₁ z hz₁.symm} : Multiset (Fin k))
        = {c.get x₁ x₂ hx, c.get x₂ z hz₂.symm, c.get x₁ z hz₁.symm} := by rw [he]
      _ = triangleMultisetPalette c {x₁, x₂, z} hTz :=
          (triangleMultisetPalette_triple c hx hz₂.symm hz₁.symm hTz).symm
      _ = {α, γ, γ} := hT'
  obtain ⟨hy₂_eq, hy₁_eq⟩ :=
    eq_of_pair_multiset_eq_dup ((Multiset.cons_inj_right α).mp hy_pal)
  obtain ⟨hz₂_eq, hz₁_eq⟩ :=
    eq_of_pair_multiset_eq_dup ((Multiset.cons_inj_right α).mp hz_pal)
  by_contra hyz
  have h1 : (⊤ : SimpleGraph (Fin n)).IsNClique 3 ({x₁, y, z} : Finset (Fin n)) :=
    isNClique_top_triple hy₁.symm hz₁.symm hyz
  have h2 : (⊤ : SimpleGraph (Fin n)).IsNClique 3 ({x₂, y, z} : Finset (Fin n)) :=
    isNClique_top_triple hy₂.symm hz₂.symm hyz
  have hpal_eq :
      triangleMultisetPalette c {x₁, y, z} h1 = triangleMultisetPalette c {x₂, y, z} h2 := by
    rw [triangleMultisetPalette_triple c hy₁.symm hyz hz₁.symm h1,
      triangleMultisetPalette_triple c hy₂.symm hyz hz₂.symm h2,
      hy₁_eq, hz₁_eq, hy₂_eq, hz₂_eq]
  have hset_eq : ({x₁, y, z} : Finset (Fin n)) = {x₂, y, z} :=
    (isMultisetTriangleDistinguishing_iff.mp hc) h1 h2 hpal_eq
  have hx₁_mem : x₁ ∈ ({x₂, y, z} : Finset (Fin n)) := by
    rw [← hset_eq]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem
  rcases hx₁_mem with hxx | hxy | hxz
  · exact hx hxx
  · exact hy₁ hxy.symm
  · exact hz₁ hxz.symm

/-- Edge-set formulation of the structural uniqueness lemma: if an edge `e` of color `α` belongs
to two triangles `T₁` and `T₂` with palettes `{α, β, β}` and `{α, γ, γ}`, then `T₁ = T₂`. -/
private theorem eq_of_edge_mem_triangles_with_abb_palettes {n k : ℕ}
    {c : TopEdgeLabeling (Fin n) (Fin k)}
    (hc : IsMultisetTriangleDistinguishing (⊤ : SimpleGraph (Fin n)) c)
    {T₁ T₂ : Finset (Fin n)} {h₁ : (⊤ : SimpleGraph (Fin n)).IsNClique 3 T₁}
    {h₂ : (⊤ : SimpleGraph (Fin n)).IsNClique 3 T₂}
    {e : (⊤ : SimpleGraph (Fin n)).edgeSet}
    (he₁ : e ∈ cliqueEdgeFinset (⊤) T₁ h₁.isClique)
    (he₂ : e ∈ cliqueEdgeFinset (⊤) T₂ h₂.isClique)
    {α β γ : Fin k} (hce : c e = α)
    (hp₁ : triangleMultisetPalette c T₁ h₁ = {α, β, β})
    (hp₂ : triangleMultisetPalette c T₂ h₂ = {α, γ, γ}) :
    T₁ = T₂ := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | _ x₁ x₂ =>
    have hx : x₁ ≠ x₂ := (⊤ : SimpleGraph (Fin n)).ne_of_adj hs
    obtain ⟨hx₁₁, hx₂₁⟩ := (mem_cliqueEdgeFinset_mk_iff hx).mp he₁
    obtain ⟨hx₁₂, hx₂₂⟩ := (mem_cliqueEdgeFinset_mk_iff hx).mp he₂
    obtain ⟨y, hy₁, hy₂, rfl⟩ := exists_third_vertex_of_card_three h₁.card_eq hx₁₁ hx₂₁ hx
    obtain ⟨z, hz₁, hz₂, rfl⟩ := exists_third_vertex_of_card_three h₂.card_eq hx₁₂ hx₂₂ hx
    have hget : c.get x₁ x₂ hx = α := hce
    have hyz : y = z :=
      eq_of_mem_triangles_with_abb_palettes hc hx hy₁ hy₂ hz₁ hz₂ hget hp₁ hp₂
    rw [hyz]

/-- When `n = k + 2`, any multiset-triangle-distinguishing `k`-coloring of `K_{k+2}` realizes
every 3-element multiset palette of colors on some triangle. -/
private theorem exists_triangle_with_palette_of_add_two {k : ℕ}
    {c : TopEdgeLabeling (Fin (k + 2)) (Fin k)}
    (hc : IsMultisetTriangleDistinguishing (⊤ : SimpleGraph (Fin (k + 2))) c)
    (m : Multiset (Fin k)) (hm : m.card = 3) :
    ∃ (T : Finset (Fin (k + 2))) (hT : (⊤ : SimpleGraph (Fin (k + 2))).IsNClique 3 T),
      triangleMultisetPalette c T hT = m := by
  have hcard :
      Fintype.card
        { s : Finset (Fin (k + 2)) // s ∈ (⊤ : SimpleGraph (Fin (k + 2))).cliqueFinset 3 } =
        Fintype.card (Sym (Fin k) 3) := by
    rw [Fintype.card_coe, card_cliqueFinset_top, card_sym_three]
  have hbij : Function.Bijective (triangleSymMap c) :=
    (Fintype.bijective_iff_injective_and_card (triangleSymMap c)).mpr
      ⟨triangleSymMap_injective hc, hcard⟩
  obtain ⟨⟨T, hTm⟩, hEq⟩ := hbij.surjective ⟨m, hm⟩
  exact ⟨T, SimpleGraph.mem_cliqueFinset_iff.mp hTm, congrArg Subtype.val hEq⟩

/-- View an edge labeling of `K_n` as a plain function `edgeSet → Fin k`. -/
private def edgeColor {n k : ℕ} (c : TopEdgeLabeling (Fin n) (Fin k))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) : Fin k :=
  c e

/-- In a multiset-triangle-distinguishing `k`-coloring of `K_{k+2}` (`k ≥ 1`), every color `α`
appears on at least `k + 2` edges (3 edges from the `{α, α, α}` triangle plus `k - 1` distinct
edges from the `{α, β, β}` triangles with `β ≠ α`). -/
private theorem add_two_le_card_color_fiber {k : ℕ} (hk : 1 ≤ k)
    {c : TopEdgeLabeling (Fin (k + 2)) (Fin k)}
    (hc : IsMultisetTriangleDistinguishing (⊤ : SimpleGraph (Fin (k + 2))) c)
    (α : Fin k) :
    k + 2 ≤ (Finset.univ.filter (fun e ↦ edgeColor c e = α)).card := by
  let Eα : Finset (⊤ : SimpleGraph (Fin (k + 2))).edgeSet :=
    Finset.univ.filter (fun e ↦ edgeColor c e = α)
  obtain ⟨Tα, hTα, hpα⟩ :=
    exists_triangle_with_palette_of_add_two hc {α, α, α} (by simp)
  let A : Finset (⊤ : SimpleGraph (Fin (k + 2))).edgeSet :=
    cliqueEdgeFinset (⊤) Tα hTα.isClique
  have hA_card : A.card = 3 := card_cliqueEdgeFinset_of_isNClique_three hTα
  have hA_sub : A ⊆ Eα := by
    intro e he
    have hmem : c e ∈ triangleMultisetPalette c Tα hTα :=
      (mem_triangleMultisetPalette_iff c hTα).mpr ⟨e, he, rfl⟩
    rw [hpα] at hmem
    have hce : c e = α := by
      simpa only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        or_self] using hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hce⟩
  have hex_edge : ∀ β : { x : Fin k // x ≠ α },
      ∃ (e : (⊤ : SimpleGraph (Fin (k + 2))).edgeSet)
        (T : Finset (Fin (k + 2))) (hT : (⊤ : SimpleGraph (Fin (k + 2))).IsNClique 3 T),
        triangleMultisetPalette c T hT = {α, β.1, β.1} ∧
          e ∈ cliqueEdgeFinset (⊤) T hT.isClique ∧ c e = α := by
    intro β
    obtain ⟨T, hT, hp⟩ :=
      exists_triangle_with_palette_of_add_two hc {α, β.1, β.1} (by simp)
    have hα_mem : α ∈ triangleMultisetPalette c T hT := by
      rw [hp]
      exact Multiset.mem_cons_self α _
    obtain ⟨e, heT, hce⟩ := (mem_triangleMultisetPalette_iff c hT).mp hα_mem
    exact ⟨e, T, hT, hp, heT, hce⟩
  let eFun : { x : Fin k // x ≠ α } → (⊤ : SimpleGraph (Fin (k + 2))).edgeSet :=
    fun β ↦ (hex_edge β).choose
  have heFun_spec : ∀ β : { x : Fin k // x ≠ α },
      ∃ (T : Finset (Fin (k + 2))) (hT : (⊤ : SimpleGraph (Fin (k + 2))).IsNClique 3 T),
        triangleMultisetPalette c T hT = {α, β.1, β.1} ∧
          eFun β ∈ cliqueEdgeFinset (⊤) T hT.isClique ∧ c (eFun β) = α :=
    fun β ↦ (hex_edge β).choose_spec
  have heFun_inj : Function.Injective eFun := by
    intro β₁ β₂ hEq
    obtain ⟨T₁, hT₁, hp₁, he₁, hc₁⟩ := heFun_spec β₁
    obtain ⟨T₂, hT₂, hp₂, he₂, _⟩ := heFun_spec β₂
    have he₂' : eFun β₁ ∈ cliqueEdgeFinset (⊤) T₂ hT₂.isClique := hEq ▸ he₂
    have hT_eq : T₁ = T₂ :=
      eq_of_edge_mem_triangles_with_abb_palettes hc he₁ he₂' hc₁ hp₁ hp₂
    subst hT_eq
    have hpal_eq : ({α, β₁.1, β₁.1} : Multiset (Fin k)) = {α, β₂.1, β₂.1} :=
      hp₁.symm.trans hp₂
    have hpair_eq : ({β₁.1, β₁.1} : Multiset (Fin k)) = {β₂.1, β₂.1} :=
      (Multiset.cons_inj_right α).mp hpal_eq
    exact Subtype.ext (eq_of_pair_multiset_eq_dup hpair_eq).1
  have heFun_notMem_A : ∀ β : { x : Fin k // x ≠ α }, eFun β ∉ A := by
    intro β hmemA
    obtain ⟨T, hT, hp, heT, hce⟩ := heFun_spec β
    have hT_eq : T = Tα :=
      eq_of_edge_mem_triangles_with_abb_palettes hc heT hmemA hce hp hpα
    subst hT_eq
    have hpal_eq : ({α, β.1, β.1} : Multiset (Fin k)) = {α, α, α} := hp.symm.trans hpα
    have hpair_eq : ({β.1, β.1} : Multiset (Fin k)) = {α, α} :=
      (Multiset.cons_inj_right α).mp hpal_eq
    exact β.2 (eq_of_pair_multiset_eq_dup hpair_eq).1
  let B : Finset (⊤ : SimpleGraph (Fin (k + 2))).edgeSet :=
    (Finset.univ.erase α).attach.map
      ⟨fun β ↦ eFun ⟨β.1, (Finset.mem_erase.mp β.2).1⟩, fun β₁ β₂ h ↦ by
        exact Subtype.ext (Subtype.mk.inj (heFun_inj h))⟩
  have hB_card : B.card = k - 1 := by
    rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ α),
      Finset.card_univ, Fintype.card_fin]
  have hB_sub : B ⊆ Eα := by
    intro e he
    obtain ⟨β, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨_, _, _, _, hce⟩ := heFun_spec ⟨β.1, (Finset.mem_erase.mp β.2).1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_right]
    intro e heB
    obtain ⟨β, _, rfl⟩ := Finset.mem_map.mp heB
    exact heFun_notMem_A ⟨β.1, (Finset.mem_erase.mp β.2).1⟩
  have hcard_le : (A ∪ B).card ≤ Eα.card :=
    Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card] at hcard_le
  change k + 2 ≤ Eα.card
  omega

/-- No `k`-coloring of `K_{k+2}` distinguishes all triangles by multisets when `k ≥ 2`. -/
private theorem not_multisetTriangleColorable_add_two {k : ℕ} (hk : 2 ≤ k) :
    ¬ MultisetTriangleColorable (⊤ : SimpleGraph (Fin (k + 2))) k := by
  rw [multisetTriangleColorable_iff]
  rintro ⟨c, hc⟩
  have hsum_le :
      ∑ _α : Fin k, (k + 2) ≤
        ∑ α : Fin k, (Finset.univ.filter (fun e ↦ edgeColor c e = α)).card :=
    Finset.sum_le_sum fun α _ ↦ add_two_le_card_color_fiber (by omega) hc α
  have hpart :
      ∑ α : Fin k, (Finset.univ.filter (fun e ↦ edgeColor c e = α)).card =
        (Finset.univ : Finset (⊤ : SimpleGraph (Fin (k + 2))).edgeSet).card := by
    exact (Finset.card_eq_sum_card_fiberwise
      (f := edgeColor c) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have hedge_card :
      (Finset.univ : Finset (⊤ : SimpleGraph (Fin (k + 2))).edgeSet).card = (k + 2).choose 2 := by
    rw [SimpleGraph.edgeSet_univ_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  have hmain : k * (k + 2) ≤ (k + 2).choose 2 := by
    calc
      k * (k + 2) = ∑ _α : Fin k, (k + 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ α : Fin k, (Finset.univ.filter (fun e ↦ edgeColor c e = α)).card := hsum_le
      _ = (Finset.univ : Finset (⊤ : SimpleGraph (Fin (k + 2))).edgeSet).card := hpart
      _ = (k + 2).choose 2 := hedge_card
  have hmul : 2 * (k * (k + 2)) ≤ (k + 2) * (k + 1) := by
    calc
      2 * (k * (k + 2)) ≤ 2 * (k + 2).choose 2 := Nat.mul_le_mul_left 2 hmain
      _ = 2 * ((k + 2) * (k + 1) / 2) := by rw [Nat.choose_two_right]; rfl
      _ ≤ (k + 2) * (k + 1) := Nat.mul_div_le ((k + 2) * (k + 1)) 2
  have hmul' : (2 * k) * (k + 2) ≤ (k + 1) * (k + 2) := by
    have h1 : (2 * k) * (k + 2) = 2 * (k * (k + 2)) := Nat.mul_assoc 2 k (k + 2)
    have h2 : (k + 1) * (k + 2) = (k + 2) * (k + 1) := Nat.mul_comm (k + 1) (k + 2)
    omega
  have hcancel : 2 * k ≤ k + 1 := Nat.le_of_mul_le_mul_right hmul' (Nat.succ_pos (k + 1))
  omega

/-- For every `n ≥ 4`, the complete graph `K_n` admits no multiset-triangle-distinguishing
coloring using `n - 2` colors. -/
theorem not_multisetTriangleColorable_sub_two {n : ℕ} (hn : 4 ≤ n) :
    ¬ MultisetTriangleColorable (⊤ : SimpleGraph (Fin n)) (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simpa using not_multisetTriangleColorable_add_two (k := k) (by omega)

/-- For every `n ≥ 4`, `n - 1 ≤ τ_m(n)`. -/
theorem sub_one_le_tauMultisetComplete {n : ℕ} (hn : 4 ≤ n) :
    ((n - 1 : ℕ) : ℕ∞) ≤ tauMultisetComplete n := by
  rw [tauMultisetComplete_def, le_tauMultiset_iff]
  intro k hk
  by_contra hlt
  have hle : k ≤ n - 2 := by omega
  exact not_multisetTriangleColorable_sub_two hn (hk.mono_colors hle)

/-- For every `n ≥ 4`, `n - 1 ≤ τ_s(n)`. -/
theorem sub_one_le_tauSetComplete {n : ℕ} (hn : 4 ≤ n) :
    ((n - 1 : ℕ) : ℕ∞) ≤ tauSetComplete n :=
  (sub_one_le_tauMultisetComplete hn).trans
    (tauMultisetComplete_le_tauSetComplete_le_tauPrimeComplete n).1

end SharpenedLowerBound

/-! ### Conjectures for general triangle-distinguishing edge colorings -/

section Conjectures

/-- Conjecture that for every `n ≥ 4`, the minimum number of colors in a general edge coloring of
`K_n` distinguishing all triangles by multisets is `n - 1`. -/
def MultisetTriangleConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → tauMultisetComplete n = ((n - 1 : ℕ) : ℕ∞)

/-- Definitional unfolding lemma for `MultisetTriangleConjecture`. -/
lemma multisetTriangleConjecture_def :
    MultisetTriangleConjecture =
      ∀ n : ℕ, 4 ≤ n → tauMultisetComplete n = ((n - 1 : ℕ) : ℕ∞) := by
  rfl

/-- Logical equivalence characterization of `MultisetTriangleConjecture`. -/
theorem multisetTriangleConjecture_iff :
    MultisetTriangleConjecture ↔
      ∀ n : ℕ, 4 ≤ n → tauMultisetComplete n = ((n - 1 : ℕ) : ℕ∞) := Iff.rfl

/-- Conjecture that for every `n ≥ 4`, the minimum number of colors in a general edge coloring of
`K_n` distinguishing all triangles by sets is `n - 1`. -/
def SetTriangleConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → tauSetComplete n = ((n - 1 : ℕ) : ℕ∞)

/-- Definitional unfolding lemma for `SetTriangleConjecture`. -/
lemma setTriangleConjecture_def :
    SetTriangleConjecture =
      ∀ n : ℕ, 4 ≤ n → tauSetComplete n = ((n - 1 : ℕ) : ℕ∞) := by
  rfl

/-- Logical equivalence characterization of `SetTriangleConjecture`. -/
theorem setTriangleConjecture_iff :
    SetTriangleConjecture ↔
      ∀ n : ℕ, 4 ≤ n → tauSetComplete n = ((n - 1 : ℕ) : ℕ∞) := Iff.rfl

/-- The set-distinguishing conjecture `τ_s(n) = n - 1` implies the multiset-distinguishing
conjecture `τ_m(n) = n - 1` for all `n ≥ 4`. -/
theorem setTriangleConjecture_implies_multisetTriangleConjecture :
    SetTriangleConjecture → MultisetTriangleConjecture := by
  intro hSet
  rw [setTriangleConjecture_def] at hSet
  rw [multisetTriangleConjecture_def]
  intro n hn
  have hle : tauMultisetComplete n ≤ ((n - 1 : ℕ) : ℕ∞) :=
    (tauMultisetComplete_le_tauSetComplete_le_tauPrimeComplete n).1.trans_eq (hSet n hn)
  exact le_antisymm hle (sub_one_le_tauMultisetComplete hn)

end Conjectures

end Papers.arxiv_2407_19050
