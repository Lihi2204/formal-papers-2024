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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2407_19050.Invariants

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Proper Triangle-Distinguishing Edge Colorings

This module determines the exact proper triangle-distinguishing index `τ'(n) := τ'(K_n)` for all
`n ≥ 3`: namely `τ'(n) = n` when `n` is odd and `τ'(n) = n + 1` when `n` is even. It proves the
rainbow palette counting lower bound `τ'(n) ≥ n`, the modular sum coloring `i + j (mod n)` for
odd `n` together with its explicit inverse linear system, the double-counting impossibility of
`n`-coloring `K_n` for even `n ≥ 4`, the vertex-deletion upper bound for even `n`, and the
resulting general bounds for arbitrary finite simple graphs.

## Main declarations

- **Counting lower bound**: `card_cliqueFinset_three_top`,
  `choose_le_choose_of_properTriangleColorable`, `le_tauPrimeComplete`.
- **Odd-order construction**: `oddSumColoring`, `oddSumColoring_get`, `oddSumColoring_apply`,
  `isProperEdgeColoring_oddSumColoring`, `oddSumSystem_solution`, `oddSumSystem_unique`,
  `exists_triangle_palette_eq_of_oddSumColoring`, `isProperTriangleDistinguishing_oddSumColoring`,
  `properTriangleColorable_odd`, `tauPrimeComplete_of_odd`.
- **Even-order impossibility and upper bound**: `not_properTriangleColorable_even_self`,
  `properTriangleColorable_even_succ`, `tauPrimeComplete_of_even`.
- **Main theorem and finite-graph corollaries**: `tauPrimeComplete_eq`,
  `tauPrime_le_card_of_odd`, `tauPrime_le_card_add_one_of_even`, `tauPrime_le_card_add_one`,
  `tauMultiset_le_card_add_one`.

## Source correspondence

- `main.tex` (`arXiv:2407.19050`), Section 2 (proper
  triangle-distinguishing colorings of complete graphs and general finite graphs) and Section 3
  (the bound `τ_m(G) ≤ |V(G)| + 1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19050

open SimpleGraph

/-! ### Rainbow palette counting lower bound -/

section LowerBound

/-- In a complete graph, the `k`-cliques are precisely the `k`-element subsets of vertices. -/
private theorem cliqueFinset_top_eq_powersetCard {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    (⊤ : SimpleGraph V).cliqueFinset k = Finset.univ.powersetCard k := by
  ext T
  simp [isNClique_iff, isClique_iff, Set.Pairwise, Finset.mem_powersetCard]

/-- The palette of a triangle `T` in a complete graph as a finite set of colors (or `∅` if `T` is
not a 3-clique). -/
private noncomputable def paletteFinset {V K : Type*} [DecidableEq V] [DecidableEq K]
    (c : TopEdgeLabeling V K) (T : Finset V) : Finset K :=
  if hT : (⊤ : SimpleGraph V).IsNClique 3 T then
    (triangleMultisetPalette c T hT).toFinset
  else ∅

private theorem paletteFinset_of_isNClique {V K : Type*} [DecidableEq V] [DecidableEq K]
    (c : TopEdgeLabeling V K) {T : Finset V} (hT : (⊤ : SimpleGraph V).IsNClique 3 T) :
    paletteFinset c T = (triangleMultisetPalette c T hT).toFinset := by
  simp [paletteFinset, hT]

private theorem coe_paletteFinset_of_isNClique {V K : Type*} [DecidableEq V] [DecidableEq K]
    (c : TopEdgeLabeling V K) {T : Finset V} (hT : (⊤ : SimpleGraph V).IsNClique 3 T) :
    (paletteFinset c T : Set K) = triangleSetPalette c T hT := by
  rw [paletteFinset_of_isNClique c hT]
  ext a
  simp [mem_triangleSetPalette_iff]

private theorem card_paletteFinset_of_isProper {V K : Type*} [DecidableEq V] [DecidableEq K]
    {c : TopEdgeLabeling V K} (hc : (⊤ : SimpleGraph V).IsProperEdgeColoring c)
    {T : Finset V} (hT : (⊤ : SimpleGraph V).IsNClique 3 T) :
    (paletteFinset c T).card = 3 := by
  rw [paletteFinset_of_isNClique c hT,
    Multiset.toFinset_card_of_nodup (nodup_triangleMultisetPalette_of_isProper hc hT),
    card_triangleMultisetPalette]

private theorem isNClique_three_of_mem_powersetCard {V : Type*} [Fintype V]
    {T : Finset V} (hT : T ∈ Finset.univ.powersetCard 3) :
    (⊤ : SimpleGraph V).IsNClique 3 T :=
  ⟨fun _ _ _ _ h ↦ h, (Finset.mem_powersetCard.mp hT).2⟩

private theorem injOn_paletteFinset_of_distinguishing {V K : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq K] {c : TopEdgeLabeling V K}
    (hc : IsProperTriangleDistinguishing (⊤ : SimpleGraph V) c) :
    Set.InjOn (paletteFinset c) (Finset.univ.powersetCard 3 : Finset (Finset V)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  have h₁ := isNClique_three_of_mem_powersetCard hT₁
  have h₂ := isNClique_three_of_mem_powersetCard hT₂
  have hset : triangleSetPalette c T₁ h₁ = triangleSetPalette c T₂ h₂ := by
    rw [← coe_paletteFinset_of_isNClique c h₁, ← coe_paletteFinset_of_isNClique c h₂, heq]
  exact (isSetTriangleDistinguishing_iff.mp (isProperTriangleDistinguishing_iff.mp hc).2)
    h₁ h₂ hset

private theorem image_paletteFinset_subset {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] {c : TopEdgeLabeling V K} (hc : (⊤ : SimpleGraph V).IsProperEdgeColoring c) :
    (Finset.univ.powersetCard 3 : Finset (Finset V)).image (paletteFinset c) ⊆
      Finset.univ.powersetCard 3 := by
  intro A hA
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hA
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    card_paletteFinset_of_isProper hc (isNClique_three_of_mem_powersetCard hT)⟩

/-- The complete graph `K_n` has exactly `n.choose 3` triangles. -/
theorem card_cliqueFinset_three_top (n : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).cliqueFinset 3).card = n.choose 3 := by
  rw [cliqueFinset_top_eq_powersetCard, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Any proper triangle-distinguishing `k`-coloring of `K_n` forces `n.choose 3 ≤ k.choose 3`,
since each triangle receives a distinct 3-element rainbow palette. -/
theorem choose_le_choose_of_properTriangleColorable {n k : ℕ}
    (h : ProperTriangleColorable (⊤ : SimpleGraph (Fin n)) k) :
    n.choose 3 ≤ k.choose 3 := by
  obtain ⟨c, hc⟩ := properTriangleColorable_iff.mp h
  have hprop := (isProperTriangleDistinguishing_iff.mp hc).1
  have hsub := image_paletteFinset_subset hprop
  have hcard : (Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).card ≤
      (Finset.univ.powersetCard 3 : Finset (Finset (Fin k))).card := by
    rw [← Finset.card_image_of_injOn (injOn_paletteFinset_of_distinguishing hc)]
    exact Finset.card_le_card hsub
  simpa [Finset.card_powersetCard] using hcard

/-- For every `n ≥ 3`, every proper triangle-distinguishing coloring of `K_n` uses at least `n`
colors. -/
theorem le_tauPrimeComplete (n : ℕ) (hn : 3 ≤ n) : (n : ℕ∞) ≤ tauPrimeComplete n := by
  rw [tauPrimeComplete_def, le_tauPrime_iff]
  intro k hk
  have hchoose := choose_le_choose_of_properTriangleColorable hk
  by_contra! hlt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : k.choose 3 ≤ m.choose 3 := Nat.choose_le_choose 3 (by omega)
  have h2 : m.choose 3 < (m + 1).choose 3 := by
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  omega

end LowerBound

/-! ### Modular sum coloring for odd orders -/

section OddConstruction

/-- The modular sum edge coloring of the complete graph on `ZMod n`, assigning color `i + j` to
the edge `{i, j}`. -/
def oddSumColoring (n : ℕ) : TopEdgeLabeling (ZMod n) (ZMod n) :=
  EdgeLabeling.mk (fun i j _ ↦ i + j) (fun i j _ ↦ add_comm j i)

lemma oddSumColoring_def (n : ℕ) :
    oddSumColoring n = EdgeLabeling.mk (fun i j _ ↦ i + j) (fun i j _ ↦ add_comm j i) := by
  rfl

/-- The color assigned by `oddSumColoring n` to an edge `{i, j}` via `EdgeLabeling.get` is
`i + j`. -/
@[simp]
theorem oddSumColoring_get (n : ℕ) (i j : ZMod n) (h : (⊤ : SimpleGraph (ZMod n)).Adj i j) :
    (oddSumColoring n).get i j h = i + j :=
  EdgeLabeling.get_mk _ _ i j h

/-- The color assigned by `oddSumColoring n` to an edge `⟨s(i, j), h⟩` is `i + j`. -/
@[simp]
theorem oddSumColoring_apply (n : ℕ) (i j : ZMod n) (h : (⊤ : SimpleGraph (ZMod n)).Adj i j) :
    oddSumColoring n ⟨s(i, j), h⟩ = i + j :=
  oddSumColoring_get n i j h

/-- The modular sum coloring `i + j (mod n)` is a proper edge coloring of `K_n` for every `n`. -/
theorem isProperEdgeColoring_oddSumColoring (n : ℕ) :
    (⊤ : SimpleGraph (ZMod n)).IsProperEdgeColoring (oddSumColoring n) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ heq
  rw [oddSumColoring_apply, oddSumColoring_apply] at heq
  exact add_left_cancel heq

/-- For odd `n`, `((n + 1) / 2 : ZMod n)` is a multiplicative inverse of `2` in `ZMod n`. -/
private theorem two_mul_half_succ_eq_one {n : ℕ} (hn : Odd n) :
    (2 : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n) = 1 := by
  have hnat : 2 * ((n + 1) / 2) = n + 1 := by obtain ⟨m, rfl⟩ := hn; omega
  calc
    (2 : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n)
      = ((2 * ((n + 1) / 2) : ℕ) : ZMod n) := by push_cast; rfl
    _ = ((n + 1 : ℕ) : ZMod n) := by rw [hnat]
    _ = (n : ZMod n) + 1 := by push_cast; rfl
    _ = 1 := by rw [ZMod.natCast_self, zero_add]

/-- Explicit solution to the pairwise-sum system `p + q = a`, `q + r = b`, `r + p = c` in
`ZMod n` for odd `n` and pairwise distinct colors `a, b, c`, yielding pairwise distinct vertices
`p, q, r`. -/
theorem oddSumSystem_solution {n : ℕ} (hn : Odd n) {a b c : ZMod n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    let h : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n)
    let p := h * (a - b + c)
    let q := h * (a + b - c)
    let r := h * (-a + b + c)
    (p + q = a ∧ q + r = b ∧ r + p = c) ∧ (p ≠ q ∧ q ≠ r ∧ p ≠ r) := by
  intro h p q r
  have hh : (2 : ZMod n) * h = 1 := two_mul_half_succ_eq_one hn
  have hpq : p + q = a := by rw [← one_mul a, ← hh]; simp only [p, q]; ring
  have hqr : q + r = b := by rw [← one_mul b, ← hh]; simp only [q, r]; ring
  have hrp : r + p = c := by rw [← one_mul c, ← hh]; simp only [r, p]; ring
  refine ⟨⟨hpq, hqr, hrp⟩, ?_, ?_, ?_⟩
  · exact fun hEq ↦ hbc (by rw [← hqr, ← hrp, ← hEq, add_comm])
  · exact fun hEq ↦ hac (by rw [← hpq, ← hrp, ← hEq, add_comm])
  · exact fun hEq ↦ hab (by rw [← hpq, ← hqr, hEq, add_comm])

/-- Uniqueness of the solution to `p + q = a`, `q + r = b`, `r + p = c` in `ZMod n` for odd
`n`. -/
theorem oddSumSystem_unique {n : ℕ} (hn : Odd n) {a b c p q r : ZMod n}
    (hpq : p + q = a) (hqr : q + r = b) (hrp : r + p = c) :
    let h : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n)
    p = h * (a - b + c) ∧ q = h * (a + b - c) ∧ r = h * (-a + b + c) := by
  intro h
  have hh : (2 : ZMod n) * h = 1 := two_mul_half_succ_eq_one hn
  refine ⟨?_, ?_, ?_⟩
  · rw [← hpq, ← hqr, ← hrp]; (conv_lhs => rw [← one_mul p, ← hh]); ring
  · rw [← hpq, ← hqr, ← hrp]; (conv_lhs => rw [← one_mul q, ← hh]); ring
  · rw [← hpq, ← hqr, ← hrp]; (conv_lhs => rw [← one_mul r, ← hh]); ring

/-- For odd `n`, every 3-element subset of `ZMod n` occurs as the triangle palette of some
triangle under `oddSumColoring n`. -/
theorem exists_triangle_palette_eq_of_oddSumColoring {n : ℕ} (hn : Odd n)
    {S : Finset (ZMod n)} (hS : S.card = 3) :
    ∃ (T : Finset (ZMod n)) (hT : (⊤ : SimpleGraph (ZMod n)).IsNClique 3 T),
      triangleSetPalette (oddSumColoring n) T hT = (S : Set (ZMod n)) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  obtain ⟨⟨hpq, hqr, hrp⟩, hpq_ne, hqr_ne, hpr_ne⟩ := oddSumSystem_solution hn hab hbc hac
  let h : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n)
  let p := h * (a - b + c)
  let q := h * (a + b - c)
  let r := h * (-a + b + c)
  have hT : (⊤ : SimpleGraph (ZMod n)).IsNClique 3 ({p, q, r} : Finset (ZMod n)) :=
    ⟨fun _ _ _ _ hne ↦ hne, Finset.card_eq_three.mpr ⟨p, q, r, hpq_ne, hpr_ne, hqr_ne, rfl⟩⟩
  refine ⟨{p, q, r}, hT, ?_⟩
  rw [triangleSetPalette_triple (oddSumColoring n) hpq_ne hqr_ne hpr_ne hT]
  simp only [oddSumColoring_get]
  rw [hpq, hqr, show p + r = c by rw [add_comm, hrp]]
  simp

/-- For odd `n`, the modular sum coloring `oddSumColoring n` is proper and distinguishes all
triangles of `K_n`. -/
theorem isProperTriangleDistinguishing_oddSumColoring {n : ℕ} (hn : Odd n) :
    IsProperTriangleDistinguishing (⊤ : SimpleGraph (ZMod n)) (oddSumColoring n) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hprop := isProperEdgeColoring_oddSumColoring n
  rw [isProperTriangleDistinguishing_iff]
  refine ⟨hprop, ?_⟩
  let Ω : Finset (Finset (ZMod n)) := Finset.univ.powersetCard 3
  have hsurj : Ω ⊆ Ω.image (paletteFinset (oddSumColoring n)) := by
    intro S hS
    obtain ⟨T, hT, hpal⟩ := exists_triangle_palette_eq_of_oddSumColoring hn
      (Finset.mem_powersetCard.mp hS).2
    refine Finset.mem_image.mpr
      ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT.card_eq⟩,
        Finset.coe_injective (by rw [coe_paletteFinset_of_isNClique _ hT, hpal])⟩
  have hinj : Set.InjOn (paletteFinset (oddSumColoring n)) (Ω : Set (Finset (ZMod n))) :=
    Finset.card_image_iff.mp
      (congrArg Finset.card (Finset.Subset.antisymm (image_paletteFinset_subset hprop) hsurj))
  rw [isSetTriangleDistinguishing_iff]
  intro T₁ T₂ h₁ h₂ hset
  exact hinj (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h₁.card_eq⟩)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h₂.card_eq⟩)
    (Finset.coe_injective (by
      rw [coe_paletteFinset_of_isNClique _ h₁, coe_paletteFinset_of_isNClique _ h₂, hset]))

/-- Every complete graph of odd order `n` admits a proper triangle-distinguishing
`n`-coloring. -/
theorem properTriangleColorable_odd {n : ℕ} (hn : Odd n) :
    ProperTriangleColorable (⊤ : SimpleGraph (Fin n)) n := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hcol : ProperTriangleColorable (⊤ : SimpleGraph (ZMod n)) (Fintype.card (ZMod n)) :=
    (isProperTriangleDistinguishing_oddSumColoring hn).colorable
  rw [ZMod.card n] at hcol
  exact (iso_properTriangleColorable_iff
    (Iso.completeGraph (Fintype.equivFinOfCardEq (ZMod.card n)))).mp hcol

/-- For every odd `n ≥ 3`, `τ'(K_n) = n`. -/
theorem tauPrimeComplete_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    tauPrimeComplete n = n :=
  le_antisymm
    (by rw [tauPrimeComplete_def, tauPrime_le_iff]; exact properTriangleColorable_odd hodd)
    (le_tauPrimeComplete n hn)

end OddConstruction

/-! ### Even-order impossibility and upper bound -/

section EvenCase

/-- The number of 3-element subsets of `Fin n` containing a fixed element `c0` is
`(n - 1).choose 2`. -/
private theorem card_powersetCard_three_mem {n : ℕ} (c0 : Fin n) :
    ((Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).filter (fun A ↦ c0 ∈ A)).card =
      (n - 1).choose 2 := by
  have hcard :
      ((Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).filter (fun A ↦ c0 ∈ A)).card =
        ((Finset.univ.erase c0).powersetCard 2).card := by
    refine Finset.card_bij (fun A _ ↦ A.erase c0) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAΩ, hc0⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
          by rw [Finset.card_erase_of_mem hc0, (Finset.mem_powersetCard.mp hAΩ).2]⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2, heq]
    · intro B hB
      obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
      have hc0_not : c0 ∉ B := fun h ↦ (Finset.mem_erase.mp (hBsub h)).1 rfl
      refine ⟨insert c0 B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hc0_not, hBcard]⟩,
        Finset.mem_insert_self _ _⟩, Finset.erase_insert hc0_not⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ c0),
    Finset.card_univ, Fintype.card_fin]

/-- Under a proper edge coloring of `K_n`, two edges in the same triangle that receive the same
color must coincide. -/
private theorem eq_of_mem_cliqueEdgeFinset_of_isProper {V K : Type*}
    {c : TopEdgeLabeling V K} (hc : (⊤ : SimpleGraph V).IsProperEdgeColoring c)
    {T : Finset V} (hT : (⊤ : SimpleGraph V).IsNClique 3 T)
    {e₁ e₂ : (⊤ : SimpleGraph V).edgeSet}
    (he₁ : e₁ ∈ cliqueEdgeFinset (⊤ : SimpleGraph V) T hT.isClique)
    (he₂ : e₂ ∈ cliqueEdgeFinset (⊤ : SimpleGraph V) T hT.isClique)
    (hcol : c e₁ = c e₂) : e₁ = e₂ := by
  classical
  obtain ⟨x₁, hx₁⟩ := e₁; obtain ⟨x₂, hx₂⟩ := e₂
  induction x₁ using Sym2.ind with
  | _ a b =>
    induction x₂ using Sym2.ind with
    | _ u v =>
      have hab : (⊤ : SimpleGraph V).Adj a b := hx₁
      have huv : (⊤ : SimpleGraph V).Adj u v := hx₂
      obtain ⟨ha, hb⟩ := (mem_cliqueEdgeFinset_mk_iff hab).mp he₁
      obtain ⟨hu, hv⟩ := (mem_cliqueEdgeFinset_mk_iff huv).mp he₂
      have hshare : a = u ∨ a = v ∨ b = u ∨ b = v := by
        by_contra! hne
        obtain ⟨hau, hav, hbu, hbv⟩ := hne
        have hsub : ({a, b, u, v} : Finset V) ⊆ T := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({a, b, u, v} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hab.ne, hau, hav]),
            Finset.card_insert_of_notMem (by simp [hbu, hbv]),
            Finset.card_insert_of_notMem (by simp [huv.ne]), Finset.card_singleton]
        have := Finset.card_le_card hsub; have := hT.card_eq; omega
      have hprop := isProperEdgeColoring_iff_forall_adj.mp hc
      rcases hshare with rfl | rfl | rfl | rfl
      · have hbv := hprop a b v hab huv hcol; subst hbv; rfl
      · have hbu := hprop a b u hab huv.symm (by simpa [Sym2.eq_swap] using hcol)
        subst hbu; exact Subtype.ext Sym2.eq_swap
      · have hav := hprop b a v hab.symm huv (by simpa [Sym2.eq_swap] using hcol)
        subst hav; exact Subtype.ext Sym2.eq_swap
      · have hau := hprop b a u hab.symm huv.symm (by simpa [Sym2.eq_swap] using hcol)
        subst hau; rfl

/-- Every edge of `K_n` is contained in exactly `n - 2` triangles. -/
private theorem card_trianglesContainingEdge {n : ℕ} (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    ((Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).filter
      (fun T ↦ ∀ v ∈ (e : Sym2 (Fin n)), v ∈ T)).card = n - 2 := by
  obtain ⟨x, hx⟩ := e
  induction x using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := hx
    have hcard :
        ((Finset.univ.erase u).erase v).card =
          ((Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).filter
            (fun T ↦ ∀ w ∈ s(u, v), w ∈ T)).card := by
      refine Finset.card_bij (fun w _ ↦ ({u, v, w} : Finset (Fin n))) ?_ ?_ ?_
      · intro w hw
        obtain ⟨hwv, hwu'⟩ := Finset.mem_erase.mp hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_eq_three.mpr
            ⟨u, v, w, huv, (Finset.mem_erase.mp hwu').1.symm, hwv.symm, rfl⟩⟩, fun z hz ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
      · intro w₁ hw₁ w₂ _ heq
        obtain ⟨hw₁v, hw₁u'⟩ := Finset.mem_erase.mp hw₁
        have hmem : w₁ ∈ ({u, v, w₂} : Finset (Fin n)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact absurd rfl (Finset.mem_erase.mp hw₁u').1
        · exact absurd rfl hw₁v
        · rfl
      · intro T hT
        obtain ⟨hTΩ, hsub⟩ := Finset.mem_filter.mp hT
        have hu : u ∈ T := hsub u (Sym2.mem_mk_left u v)
        have hv' : v ∈ T.erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, hsub v (Sym2.mem_mk_right u v)⟩
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu,
            (Finset.mem_powersetCard.mp hTΩ).2] : ((T.erase u).erase v).card = 1)
        obtain ⟨hwv, hwu'⟩ := Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)
        refine ⟨w, Finset.mem_erase.mpr ⟨hwv,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwu').1, Finset.mem_univ _⟩⟩, ?_⟩
        rw [← Finset.insert_erase hu, ← Finset.insert_erase hv', hw]
    have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← hcard, Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
    omega

/-- For every even `n ≥ 4`, the complete graph `K_n` admits no proper triangle-distinguishing
coloring with `n` colors. -/
theorem not_properTriangleColorable_even_self {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ¬ ProperTriangleColorable (⊤ : SimpleGraph (Fin n)) n := by
  classical
  intro hcol
  obtain ⟨c, hc⟩ := properTriangleColorable_iff.mp hcol
  have hprop := (isProperTriangleDistinguishing_iff.mp hc).1
  let Ω : Finset (Finset (Fin n)) := Finset.univ.powersetCard 3
  have himg_sub := image_paletteFinset_subset hprop
  have hinj : Set.InjOn (paletteFinset c) (Ω : Set (Finset (Fin n))) :=
    injOn_paletteFinset_of_distinguishing hc
  have himg_eq : Ω.image (paletteFinset c) = Ω :=
    Finset.eq_of_subset_of_card_le himg_sub (Finset.card_image_of_injOn hinj).ge
  let c0 : Fin n := ⟨0, by omega⟩
  let Ω₀ : Finset (Finset (Fin n)) := Ω.filter (fun A ↦ c0 ∈ A)
  let S : Finset (Finset (Fin n)) := Ω.filter (fun T ↦ c0 ∈ paletteFinset c T)
  have hS_img : S.image (paletteFinset c) = Ω₀ := by
    ext A
    simp only [Finset.mem_image, Finset.mem_filter, S, Ω₀]
    refine ⟨fun ⟨T, ⟨hTΩ, hc0⟩, hEq⟩ ↦ hEq ▸ ⟨himg_sub (Finset.mem_image_of_mem _ hTΩ), hc0⟩,
      fun ⟨hAΩ, hc0⟩ ↦ ?_⟩
    obtain ⟨T, hTΩ, rfl⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hAΩ)
    exact ⟨T, ⟨hTΩ, hc0⟩, rfl⟩
  have hS_card₁ : S.card = (n - 1).choose 2 := by
    have hinjS : Set.InjOn (paletteFinset c) (S : Set (Finset (Fin n))) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    rw [← Finset.card_image_of_injOn hinjS, hS_img]
    exact card_powersetCard_three_mem c0
  let E0 : Finset (⊤ : SimpleGraph (Fin n)).edgeSet := Finset.univ.filter (fun e ↦ c e = c0)
  let tri : (⊤ : SimpleGraph (Fin n)).edgeSet → Finset (Finset (Fin n)) :=
    fun e ↦ Ω.filter (fun T ↦ ∀ v ∈ (e : Sym2 (Fin n)), v ∈ T)
  have hS_eq_biUnion : S = E0.biUnion tri := by
    ext T
    simp only [S, E0, tri, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hTΩ, hc0⟩
      rw [paletteFinset_of_isNClique c (isNClique_three_of_mem_powersetCard hTΩ),
        Multiset.mem_toFinset, mem_triangleMultisetPalette_iff] at hc0
      obtain ⟨e, he_clique, he_col⟩ := hc0
      exact ⟨e, he_col, hTΩ, mem_cliqueEdgeFinset_iff.mp he_clique⟩
    · rintro ⟨e, he_col, hTΩ, hsub⟩
      refine ⟨hTΩ, ?_⟩
      rw [paletteFinset_of_isNClique c (isNClique_three_of_mem_powersetCard hTΩ),
        Multiset.mem_toFinset, mem_triangleMultisetPalette_iff]
      exact ⟨e, mem_cliqueEdgeFinset_iff.mpr hsub, he_col⟩
  have hdisj : (E0 : Set (⊤ : SimpleGraph (Fin n)).edgeSet).PairwiseDisjoint tri := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (tri e₁) (tri e₂)
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    obtain ⟨hTΩ, hsub₁⟩ := Finset.mem_filter.mp hT₁
    exact hne (eq_of_mem_cliqueEdgeFinset_of_isProper hprop
      (isNClique_three_of_mem_powersetCard hTΩ) (mem_cliqueEdgeFinset_iff.mpr hsub₁)
      (mem_cliqueEdgeFinset_iff.mpr (Finset.mem_filter.mp hT₂).2)
      ((Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2.symm))
  have heq_cnt : E0.card * (n - 2) = (n - 1).choose 2 := by
    rw [← hS_card₁, hS_eq_biUnion, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun e _ ↦ card_trianglesContainingEdge e,
      Finset.sum_const, smul_eq_mul]
  obtain ⟨m, rfl⟩ := heven
  have hchoose_eq : (m + m - 1).choose 2 = (m + m - 1) * (m - 1) := by
    rw [Nat.choose_two_right, show m + m - 1 - 1 = 2 * (m - 1) by omega,
      show (m + m - 1) * (2 * (m - 1)) = 2 * ((m + m - 1) * (m - 1)) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  have hlhs : E0.card * (m + m - 2) = (2 * E0.card) * (m - 1) := by
    rw [show m + m - 2 = 2 * (m - 1) by omega]; ring
  rw [hchoose_eq, hlhs] at heq_cnt
  have hcancel := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m - 1) heq_cnt
  omega

/-- Every complete graph of even order `n` admits a proper triangle-distinguishing coloring with
`n + 1` colors, obtained by deleting one vertex from the modular sum coloring of `K_{n+1}`. -/
theorem properTriangleColorable_even_succ {n : ℕ} (heven : Even n) :
    ProperTriangleColorable (⊤ : SimpleGraph (Fin n)) (n + 1) :=
  (properTriangleColorable_odd heven.add_one).pullback_of_injective
    ⟨Fin.castSucc, fun h ↦ (Fin.castSucc_injective n).ne h⟩ (Fin.castSucc_injective n)

/-- For every even `n ≥ 4`, `τ'(K_n) = n + 1`. -/
theorem tauPrimeComplete_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    tauPrimeComplete n = ((n + 1 : ℕ) : ℕ∞) := by
  rw [tauPrimeComplete_def, tauPrime_eq_succ_iff]
  exact ⟨properTriangleColorable_even_succ heven, not_properTriangleColorable_even_self hn heven⟩

end EvenCase

/-! ### Exact formula for `τ'(K_n)` and bounds for general finite graphs -/

section MainResults

/-- Exact determination of the proper triangle-distinguishing index of `K_n` for `n ≥ 3`:
`τ'(K_n) = n` if `n` is odd and `τ'(K_n) = n + 1` if `n` is even. -/
theorem tauPrimeComplete_eq {n : ℕ} (hn : 3 ≤ n) :
    tauPrimeComplete n = if Odd n then (n : ℕ∞) else ((n + 1 : ℕ) : ℕ∞) := by
  split_ifs with hodd
  · exact tauPrimeComplete_of_odd hn hodd
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    exact tauPrimeComplete_of_even (by obtain ⟨m, rfl⟩ := heven; omega) heven

/-- Every finite simple graph `G` of odd order satisfies `τ'(G) ≤ |V(G)|`, generalizing the
upper bound for connected graphs of order at least 4 to all finite simple graphs. -/
theorem tauPrime_le_card_of_odd {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hodd : Odd (Fintype.card V)) : tauPrime G ≤ Fintype.card V :=
  (tauPrime_le_tauPrimeComplete G).trans (by
    rw [tauPrimeComplete_def, tauPrime_le_iff]; exact properTriangleColorable_odd hodd)

/-- Every finite simple graph `G` of even order satisfies `τ'(G) ≤ |V(G)| + 1`, generalizing the
upper bound for connected graphs of order at least 4 to all finite simple graphs. -/
theorem tauPrime_le_card_add_one_of_even {V : Type*} [Fintype V] (G : SimpleGraph V)
    (heven : Even (Fintype.card V)) : tauPrime G ≤ ((Fintype.card V + 1 : ℕ) : ℕ∞) :=
  (tauPrime_le_tauPrimeComplete G).trans (by
    rw [tauPrimeComplete_def, tauPrime_le_iff]; exact properTriangleColorable_even_succ heven)

/-- Every finite simple graph `G` satisfies `τ'(G) ≤ |V(G)| + 1`. -/
theorem tauPrime_le_card_add_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    tauPrime G ≤ ((Fintype.card V + 1 : ℕ) : ℕ∞) := by
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · exact tauPrime_le_card_add_one_of_even G heven
  · exact (tauPrime_le_card_of_odd G hodd).trans (by exact_mod_cast Nat.le_succ (Fintype.card V))

/-- Every finite simple graph `G` satisfies `τ_m(G) ≤ |V(G)| + 1`. -/
theorem tauMultiset_le_card_add_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    tauMultiset G ≤ ((Fintype.card V + 1 : ℕ) : ℕ∞) :=
  (tauMultiset_le_tauPrime G).trans (tauPrime_le_card_add_one G)

end MainResults

end Papers.arxiv_2407_19050
