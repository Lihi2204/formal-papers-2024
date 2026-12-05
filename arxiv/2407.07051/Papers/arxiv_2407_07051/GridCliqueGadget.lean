module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ParameterizedComplexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grid-Clique Gadget (`#ParClique ≤_parsim #ParColSub(rectGrid)`)

This module formalizes Curticapean (2015) Lemma 5.7 (`gridCliqueGadget`,
`encColSubCount_gridCliqueGadget`, `parsimonious_parClique_to_gridColSub`): an exact
parsimonious strongly uniform parameterized reduction from `#ParClique` to `#ParColSub` on square
grids `rectGridEnc k`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

/-! ### Curticapean (2015) Lemma 5.7: `#ParClique ≤_parsim #ParColSub(rectGrid)` -/

section GridCliqueGadget

/-- Canonical edge list of the `k × k` square grid on `Fin (k * k)` via `(i, j) ↦ i * k + j`. -/
def rectGridEdges (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i =>
    (List.range k).flatMap fun j =>
      (if j + 1 < k then [(i * k + j, i * k + (j + 1))] else []) ++
      (if i + 1 < k then [(i * k + j, (i + 1) * k + j)] else [])

/-- Canonical `EncSimpleGraph` representation of the `k × k` square grid. -/
abbrev rectGridEnc (k : ℕ) : EncSimpleGraph := (k * k, rectGridEdges k)

/-- The class `ℋ_⊞` of all square grid graphs. -/
@[expose] def gridClass : Set EncSimpleGraph := Set.range rectGridEnc

theorem mem_rectGridEdges_iff {k a b : ℕ} :
    (a, b) ∈ rectGridEdges k ↔
      ∃ i < k, ∃ j < k,
        (j + 1 < k ∧ a = i * k + j ∧ b = i * k + (j + 1)) ∨
        (i + 1 < k ∧ a = i * k + j ∧ b = (i + 1) * k + j) := by
  simp only [rectGridEdges, List.mem_flatMap, List.mem_range, List.mem_append]
  constructor
  · rintro ⟨i, hi, j, hj, h | h⟩
    · split_ifs at h with hj1
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        exact ⟨i, hi, j, hj, Or.inl ⟨hj1, h.1, h.2⟩⟩
      · simp at h
    · split_ifs at h with hi1
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        exact ⟨i, hi, j, hj, Or.inr ⟨hi1, h.1, h.2⟩⟩
      · simp at h
  · rintro ⟨i, hi, j, hj, ⟨hj1, rfl, rfl⟩ | ⟨hi1, rfl, rfl⟩⟩
    · exact ⟨i, hi, j, hj, Or.inl (by simp [hj1])⟩
    · exact ⟨i, hi, j, hj, Or.inr (by simp [hi1])⟩

private theorem div_mod_unique {k i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < k) (hj₂ : j₂ < k)
    (h : i₁ * k + j₁ = i₂ * k + j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hk : 0 < k := by omega
  have h1 : (i₁ * k + j₁) / k = i₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj₁, zero_add]
  have h2 : (i₂ * k + j₂) / k = i₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj₂, zero_add]
  have hi : i₁ = i₂ := by rw [← h1, ← h2, h]
  subst hi
  exact ⟨rfl, by omega⟩

/-- The canonical `k × k` square grid simple graph on `Fin k × Fin k`. -/
def squareGridGraph (k : ℕ) : SimpleGraph (Fin k × Fin k) where
  Adj u v :=
    (u.1 = v.1 ∧ (u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1)) ∨
    (u.2 = v.2 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1))
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> simp_all⟩
  loopless := ⟨fun _ h => by rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> omega⟩

theorem squareGridGraph_adj_iff {k : ℕ} (u v : Fin k × Fin k) :
    (squareGridGraph k).Adj u v ↔
      (u.1 = v.1 ∧ (u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1)) ∨
      (u.2 = v.2 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1)) := by rfl

/-- Isomorphism between `(rectGridEnc k).toSimpleGraph` and `squareGridGraph k`. -/
def rectGridEnc_iso (k : ℕ) :
    (rectGridEnc k).toSimpleGraph ≃g squareGridGraph k where
  toFun v :=
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (Nat.not_lt_zero _ v.2).elim
      · exact hk
    (⟨v.1 / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact v.2)⟩, ⟨v.1 % k, Nat.mod_lt _ hk⟩)
  invFun u :=
    ⟨u.1.1 * k + u.2.1, by
      change u.1.1 * k + u.2.1 < k * k
      have h1 : (u.1.1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k u.1.2
      rw [Nat.add_mul, one_mul] at h1; omega⟩
  left_inv v := by
    apply Fin.ext
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (Nat.not_lt_zero _ v.2).elim
      · exact hk
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv u := by
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) u.1.2
    apply Prod.ext <;> apply Fin.ext
    · dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt u.2.2, zero_add]
    · dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2.2]
  map_rel_iff' := by
    intro u v
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (Nat.not_lt_zero _ u.2).elim
      · exact hk
    rw [squareGridGraph_adj_iff, EncSimpleGraph.toSimpleGraph_adj]
    dsimp only [rectGridEnc, Equiv.coe_fn_mk]
    rw [EncColoredGraph.memEdgeList_eq_true_iff]
    simp only [mem_rectGridEdges_iff]
    set ui := u.1 / k; set uj := u.1 % k; set vi := v.1 / k; set vj := v.1 % k
    have hu_eq : ui * k + uj = u.1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod u.1 k
    have hv_eq : vi * k + vj = v.1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod v.1 k
    have hui : ui < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact u.2)
    have huj : uj < k := Nat.mod_lt _ hk
    have hvi : vi < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact v.2)
    have hvj : vj < k := Nat.mod_lt _ hk
    constructor
    · rintro (⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩)
      · have hr : ui = vi := congrArg Fin.val hrow
        have hc : uj + 1 = vj := hcol
        refine ⟨by intro heq; rw [← hu_eq, ← hv_eq, hr] at heq; omega,
          Or.inl ⟨ui, hui, uj, huj, Or.inl ⟨by omega, hu_eq.symm, by
            rw [← hv_eq, ← hr, ← hc]⟩⟩⟩
      · have hr : ui = vi := congrArg Fin.val hrow
        have hc : vj + 1 = uj := hcol
        refine ⟨by intro heq; rw [← hu_eq, ← hv_eq, hr] at heq; omega,
          Or.inr ⟨vi, hvi, vj, hvj, Or.inl ⟨by omega, hv_eq.symm, by
            rw [← hu_eq, hr, ← hc]⟩⟩⟩
      · have hc : uj = vj := congrArg Fin.val hcol
        have hr : ui + 1 = vi := hrow
        refine ⟨by intro heq; rw [← hu_eq, ← hv_eq, hc, ← hr] at heq; nlinarith,
          Or.inl ⟨ui, hui, uj, huj, Or.inr ⟨by omega, hu_eq.symm, by
            rw [← hv_eq, ← hc, ← hr]⟩⟩⟩
      · have hc : uj = vj := congrArg Fin.val hcol
        have hr : vi + 1 = ui := hrow
        refine ⟨by intro heq; rw [← hu_eq, ← hv_eq, hc, ← hr] at heq; nlinarith,
          Or.inr ⟨vi, hvi, vj, hvj, Or.inr ⟨by omega, hv_eq.symm, by
            rw [← hu_eq, hc, ← hr]⟩⟩⟩
    · rintro ⟨_, ⟨i, hi, j, hj, hcase⟩ | ⟨i, hi, j, hj, hcase⟩⟩
      · rcases hcase with ⟨hj1, ha, hb⟩ | ⟨hi1, ha, hb⟩
        · obtain ⟨h1, h2⟩ := div_mod_unique huj hj (hu_eq.trans ha)
          obtain ⟨h3, h4⟩ := div_mod_unique hvj hj1 (hv_eq.trans hb)
          exact Or.inl ⟨Fin.ext (h1.trans h3.symm), Or.inl (by change uj + 1 = vj; omega)⟩
        · obtain ⟨h1, h2⟩ := div_mod_unique huj hj (hu_eq.trans ha)
          obtain ⟨h3, h4⟩ := div_mod_unique hvj hj (hv_eq.trans hb)
          exact Or.inr ⟨Fin.ext (h2.trans h4.symm), Or.inl (by change ui + 1 = vi; omega)⟩
      · rcases hcase with ⟨hj1, ha, hb⟩ | ⟨hi1, ha, hb⟩
        · obtain ⟨h1, h2⟩ := div_mod_unique hvj hj (hv_eq.trans ha)
          obtain ⟨h3, h4⟩ := div_mod_unique huj hj1 (hu_eq.trans hb)
          exact Or.inl ⟨Fin.ext (h3.trans h1.symm), Or.inr (by change vj + 1 = uj; omega)⟩
        · obtain ⟨h1, h2⟩ := div_mod_unique hvj hj (hv_eq.trans ha)
          obtain ⟨h3, h4⟩ := div_mod_unique huj hj (hu_eq.trans hb)
          exact Or.inr ⟨Fin.ext (h4.trans h2.symm), Or.inr (by change vi + 1 = ui; omega)⟩

/-- Unique vertex label `((i * k + j) * n + a) * n + b` in `gridCliqueGadget`. -/
def gridVID (k n i j a b : ℕ) : ℕ :=
  ((i * k + j) * n + a) * n + b

private theorem gridVID_injective {k n i₁ j₁ a₁ b₁ i₂ j₂ a₂ b₂ : ℕ}
    (hj₁ : j₁ < k) (hj₂ : j₂ < k) (ha₁ : a₁ < n) (ha₂ : a₂ < n) (hb₁ : b₁ < n) (hb₂ : b₂ < n)
    (h : gridVID k n i₁ j₁ a₁ b₁ = gridVID k n i₂ j₂ a₂ b₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  unfold gridVID at h
  obtain ⟨h1, rfl⟩ := div_mod_unique hb₁ hb₂ h
  obtain ⟨h2, rfl⟩ := div_mod_unique ha₁ ha₂ h1
  obtain ⟨rfl, rfl⟩ := div_mod_unique hj₁ hj₂ h2
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Grid-clique gadget** (Curticapean 2015, Lemma 5.7): given `k` and `G`, constructs a
`(k * k)`-colored graph whose colorful `(rectGridEnc k)`-subgraphs are in exact 1-to-1
correspondence with the `k`-cliques of `G.induced`. -/
def gridCliqueGadget (k : ℕ) (G : Cslib.Complexity.Graph) : EncColoredGraph :=
  let V := G.distinctVertices
  let n := V.length
  let cvs := (List.range k).flatMap fun i =>
    (List.range k).flatMap fun j =>
      (List.range n).flatMap fun a =>
        (List.range n).flatMap fun b =>
          let ok :=
            if i = j then decide (a = b)
            else if i < j then decide (a < b) && G.adjBool (V.getD a 0) (V.getD b 0)
            else true
          if ok then [(gridVID k n i j a b, i * k + j)] else []
  let hEdges := (List.range k).flatMap fun i =>
    (List.range (k - 1)).flatMap fun j =>
      (List.range n).flatMap fun a =>
        (List.range n).flatMap fun b₁ =>
          (List.range n).map fun b₂ =>
            (gridVID k n i j a b₁, gridVID k n i (j + 1) a b₂)
  let vEdges := (List.range (k - 1)).flatMap fun i =>
    (List.range k).flatMap fun j =>
      (List.range n).flatMap fun a₁ =>
        (List.range n).flatMap fun a₂ =>
          (List.range n).map fun b =>
            (gridVID k n i j a₁ b, gridVID k n (i + 1) j a₂ b)
  ⟨cvs, hEdges ++ vEdges⟩

/-- Exact bijection (Curticapean 2015, Lemma 5.7): colorful `(rectGridEnc k)`-subgraphs in
`gridCliqueGadget k G` equal `parCliqueCount (k, G)`. -/
theorem encColSubCount_gridCliqueGadget (k : ℕ) (G : Cslib.Complexity.Graph) :
    EncColoredGraph.encColSubCount (rectGridEnc k).toSimpleGraph (gridCliqueGadget k G) =
      parCliqueCount (k, G) := by
  classical
  let V := G.distinctVertices
  let n := V.length
  let Gg := gridCliqueGadget k G
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [EncColoredGraph.encColSubCount_eq_card_hom, parCliqueCount_eq]
    have h1 : Nat.card {φ : Fin (0 * 0) → ℕ //
        (∀ i, φ i ∈ Gg.toGraph.vertices) ∧
        (∀ i, Gg.colorOf (φ i) = i.1) ∧
        ∀ i j, (rectGridEnc 0).toSimpleGraph.Adj i j → Gg.toGraph.toSimpleGraph.Adj (φ i) (φ j)} =
        1 := by
      let _ : Unique {φ : Fin 0 → ℕ //
          (∀ i, φ i ∈ Gg.toGraph.vertices) ∧
          (∀ i, Gg.colorOf (φ i) = i.1) ∧
          ∀ i j, (rectGridEnc 0).toSimpleGraph.Adj i j →
            Gg.toGraph.toSimpleGraph.Adj (φ i) (φ j)} :=
        ⟨⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩,
         fun ⟨φ, _⟩ => Subtype.ext (funext fun i => i.elim0)⟩
      exact Nat.card_unique
    have h2 : (G.induced.cliqueFinset 0).card = 1 := by
      have heq : G.induced.cliqueFinset 0 = {∅} := by
        ext s
        simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
          Finset.mem_singleton, Finset.card_eq_zero]
        exact ⟨fun h => h.2, fun h => ⟨by subst h; simp, h⟩⟩
      rw [heq, Finset.card_singleton]
    simpa only [Nat.zero_mul] using h1.trans h2.symm
  -- Nonzero `k`: characterize vertices, colors, and edges of `Gg`.
  have hmem_cvs (v c : ℕ) : (v, c) ∈ Gg.coloredVertices ↔
      ∃ i < k, ∃ j < k, ∃ a < n, ∃ b < n,
        (i = j → a = b) ∧
        (i < j → a < b ∧ G.adjBool (V.getD a 0) (V.getD b 0) = true) ∧
        v = gridVID k n i j a b ∧ c = i * k + j := by
    simp only [Gg, gridCliqueGadget, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨i, hi, j, hj, a, ha, b, hb, hm⟩
      set cond := (if i = j then decide (a = b)
        else if i < j then decide (a < b) && G.adjBool (V.getD a 0) (V.getD b 0) else true)
      by_cases hcond : cond = true
      · simp only [hcond, ↓reduceIte] at hm
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        refine ⟨i, hi, j, hj, a, ha, b, hb, ?_, ?_, hm.1, hm.2⟩
        · intro hij
          dsimp only [cond] at hcond
          simp only [hij, ↓reduceIte, decide_eq_true_eq] at hcond
          exact hcond
        · intro hij
          dsimp only [cond] at hcond
          simp only [Nat.ne_of_lt hij, ↓reduceIte, hij, Bool.and_eq_true,
            decide_eq_true_eq] at hcond
          exact hcond
      · have hcf : cond = false := Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hm
    · rintro ⟨i, hi, j, hj, a, ha, b, hb, hdiag, hlt, rfl, rfl⟩
      refine ⟨i, hi, j, hj, a, ha, b, hb, ?_⟩
      have hok : (if i = j then decide (a = b)
          else if i < j then decide (a < b) && G.adjBool (V.getD a 0) (V.getD b 0)
          else true) = true := by
        split_ifs with heq hlt'
        · exact decide_eq_true (hdiag heq)
        · simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hlt hlt'
        · rfl
      dsimp only [V, n] at hok ⊢
      simp only [hok, ↓reduceIte]
      exact List.mem_singleton_self _
  have hnd : (Gg.coloredVertices.map Prod.fst).Nodup := by
    have hite_nd : ∀ (P : Prop) [Decidable P] (x : ℕ × ℕ), (if P then [x] else []).Nodup := by
      intro P _ x; by_cases h : P <;> simp [h]
    have hite_mem : ∀ {P : Prop} [Decidable P] {x y : ℕ × ℕ},
        y ∈ (if P then [x] else []) → y = x := by
      intro P _ x y hy; by_cases h : P
      · simp only [h, ↓reduceIte, List.mem_singleton] at hy; exact hy
      · simp only [h, ↓reduceIte, List.not_mem_nil] at hy
    have hcv_nd : Gg.coloredVertices.Nodup := by
      dsimp only [Gg, gridCliqueGadget]
      refine List.nodup_flatMap.mpr ⟨fun i hi => ?_, ?_⟩
      · refine List.nodup_flatMap.mpr ⟨fun j hj => ?_, ?_⟩
        · refine List.nodup_flatMap.mpr ⟨fun a ha => ?_, ?_⟩
          · refine List.nodup_flatMap.mpr ⟨fun b _ => hite_nd _ _, ?_⟩
            exact List.nodup_range.pairwise_of_forall_ne fun b₁ hb₁ b₂ hb₂ hne x hx₁ hx₂ => by
              have h1 := hite_mem hx₁
              have h2 := hite_mem hx₂
              have hv : gridVID k n i j a b₁ = gridVID k n i j a b₂ :=
                congrArg Prod.fst (h1.symm.trans h2)
              exact hne (gridVID_injective (List.mem_range.mp hj) (List.mem_range.mp hj)
                (List.mem_range.mp ha) (List.mem_range.mp ha)
                (List.mem_range.mp hb₁) (List.mem_range.mp hb₂) hv).2.2.2
          · exact List.nodup_range.pairwise_of_forall_ne fun a₁ ha₁ a₂ ha₂ hne x hx₁ hx₂ => by
              simp only [List.mem_flatMap, List.mem_range] at hx₁ hx₂
              rcases hx₁ with ⟨b₁, hb₁, hm₁⟩; rcases hx₂ with ⟨b₂, hb₂, hm₂⟩
              have hv : gridVID k n i j a₁ b₁ = gridVID k n i j a₂ b₂ :=
                congrArg Prod.fst ((hite_mem hm₁).symm.trans (hite_mem hm₂))
              exact hne (gridVID_injective (List.mem_range.mp hj) (List.mem_range.mp hj)
                (List.mem_range.mp ha₁) (List.mem_range.mp ha₂) hb₁ hb₂ hv).2.2.1
        · exact List.nodup_range.pairwise_of_forall_ne fun j₁ hj₁ j₂ hj₂ hne x hx₁ hx₂ => by
            simp only [List.mem_flatMap, List.mem_range] at hx₁ hx₂
            rcases hx₁ with ⟨a₁, ha₁, b₁, hb₁, hm₁⟩; rcases hx₂ with ⟨a₂, ha₂, b₂, hb₂, hm₂⟩
            have hv : gridVID k n i j₁ a₁ b₁ = gridVID k n i j₂ a₂ b₂ :=
              congrArg Prod.fst ((hite_mem hm₁).symm.trans (hite_mem hm₂))
            exact hne (gridVID_injective (List.mem_range.mp hj₁) (List.mem_range.mp hj₂)
              ha₁ ha₂ hb₁ hb₂ hv).2.1
      · exact List.nodup_range.pairwise_of_forall_ne fun i₁ hi₁ i₂ hi₂ hne x hx₁ hx₂ => by
          simp only [List.mem_flatMap, List.mem_range] at hx₁ hx₂
          rcases hx₁ with ⟨j₁, hj₁, a₁, ha₁, b₁, hb₁, hm₁⟩
          rcases hx₂ with ⟨j₂, hj₂, a₂, ha₂, b₂, hb₂, hm₂⟩
          have hv : gridVID k n i₁ j₁ a₁ b₁ = gridVID k n i₂ j₂ a₂ b₂ :=
            congrArg Prod.fst ((hite_mem hm₁).symm.trans (hite_mem hm₂))
          exact hne (gridVID_injective hj₁ hj₂ ha₁ ha₂ hb₁ hb₂ hv).1
    rw [List.nodup_map_iff_inj_on hcv_nd]
    intro p₁ hp₁ p₂ hp₂ hfst
    rcases p₁ with ⟨v₁, c₁⟩; rcases p₂ with ⟨v₂, c₂⟩
    dsimp only at hfst; subst hfst
    obtain ⟨i₁, hi₁, j₁, hj₁, a₁, ha₁, b₁, hb₁, _, _, hv₁, rfl⟩ := (hmem_cvs v₁ c₁).mp hp₁
    obtain ⟨i₂, hi₂, j₂, hj₂, a₂, ha₂, b₂, hb₂, _, _, hv₂, rfl⟩ := (hmem_cvs v₁ c₂).mp hp₂
    obtain ⟨rfl, rfl, _, _⟩ := gridVID_injective hj₁ hj₂ ha₁ ha₂ hb₁ hb₂ (hv₁.symm.trans hv₂)
    rfl
  have hmem_e (u v : ℕ) : (u, v) ∈ Gg.edges ↔
      (∃ i < k, ∃ j < k - 1, ∃ a < n, ∃ b₁ < n, ∃ b₂ < n,
        u = gridVID k n i j a b₁ ∧ v = gridVID k n i (j + 1) a b₂) ∨
      (∃ i < k - 1, ∃ j < k, ∃ a₁ < n, ∃ a₂ < n, ∃ b < n,
        u = gridVID k n i j a₁ b ∧ v = gridVID k n (i + 1) j a₂ b) := by
    simp only [Gg, gridCliqueGadget, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range, Prod.mk.injEq]
    constructor
    · rintro (⟨i, hi, j, hj, a, ha, b₁, hb₁, b₂, hb₂, h1, h2⟩ |
        ⟨i, hi, j, hj, a₁, ha₁, a₂, ha₂, b, hb, h1, h2⟩)
      · exact Or.inl ⟨i, hi, j, hj, a, ha, b₁, hb₁, b₂, hb₂, h1.symm, h2.symm⟩
      · exact Or.inr ⟨i, hi, j, hj, a₁, ha₁, a₂, ha₂, b, hb, h1.symm, h2.symm⟩
    · rintro (⟨i, hi, j, hj, a, ha, b₁, hb₁, b₂, hb₂, rfl, rfl⟩ |
        ⟨i, hi, j, hj, a₁, ha₁, a₂, ha₂, b, hb, rfl, rfl⟩)
      · exact Or.inl ⟨i, hi, j, hj, a, ha, b₁, hb₁, b₂, hb₂, rfl, rfl⟩
      · exact Or.inr ⟨i, hi, j, hj, a₁, ha₁, a₂, ha₂, b, hb, rfl, rfl⟩
  -- Build the exact bijection between valid homomorphisms and strictly monotone `k`-cliques in `Fin
  -- n`
  rw [EncColoredGraph.encColSubCount_eq_card_hom, parCliqueCount_eq]
  let HomType := {φ : Fin (k * k) → ℕ //
    (∀ u, φ u ∈ Gg.toGraph.vertices) ∧
    (∀ u, Gg.colorOf (φ u) = u.1) ∧
    ∀ u v, (rectGridEnc k).toSimpleGraph.Adj u v → Gg.toGraph.toSimpleGraph.Adj (φ u) (φ v)}
  let CliqueSeq := {r : Fin k → Fin n //
    StrictMono r ∧ ∀ i j : Fin k, i < j → G.adjBool (V.getD (r i).1 0) (V.getD (r j).1 0) = true}
  have h1 : Nat.card HomType = Nat.card CliqueSeq := by
    -- Extract `(a, b)` for each `(i, j)` from `φ`
    have hextract (φ : HomType) (i j : Fin k) :
        ∃ a : Fin n, ∃ b : Fin n,
          (i = j → a = b) ∧
          (i < j → a < b ∧ G.adjBool (V.getD a.1 0) (V.getD b.1 0) = true) ∧
          φ.1 ⟨i.1 * k + j.1, by
            have hle : (i.1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k i.2
            rw [Nat.add_mul, one_mul] at hle; omega⟩ = gridVID k n i.1 j.1 a.1 b.1 := by
      let u : Fin (k * k) := ⟨i.1 * k + j.1, by
        have hle : (i.1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k i.2
        rw [Nat.add_mul, one_mul] at hle; omega⟩
      have hv : φ.1 u ∈ Gg.toGraph.vertices := φ.2.1 u
      simp only [EncColoredGraph.toGraph_vertices, List.mem_map] at hv
      obtain ⟨⟨v', c'⟩, hmem, hfst⟩ := hv
      dsimp only at hfst; subst hfst
      have hcol : c' = u.1 := by
        rw [← EncColoredGraph.colorOf_eq_of_nodup hnd hmem]; exact φ.2.2.1 u
      obtain ⟨i', hi', j', hj', a, ha, b, hb, hdiag, hlt, hv_eq, hc_eq⟩ :=
        (hmem_cvs _ c').mp hmem
      obtain ⟨rfl, rfl⟩ := div_mod_unique j.2 hj' (hcol.symm.trans hc_eq)
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun hij => Fin.ext (hdiag (congrArg Fin.val hij)),
        fun hij => hlt hij, hv_eq⟩
    let toSeq (φ : HomType) : CliqueSeq := by
      let a : Fin k → Fin k → Fin n := fun i j => (hextract φ i j).choose
      let b : Fin k → Fin k → Fin n := fun i j => (hextract φ i j).choose_spec.choose
      have hspec (i j : Fin k) := (hextract φ i j).choose_spec.choose_spec
      have ha_const : ∀ i (j : Fin k), a i j = a i ⟨0, hk⟩ := by
        intro i ⟨j, hj⟩
        induction j with
        | zero => rfl
        | succ j ih =>
          have hj_lt : j < k := Nat.lt_of_succ_lt hj
          let u1 : Fin (k * k) := ⟨i.1 * k + j, by
            have hle : (i.1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k i.2
            rw [Nat.add_mul, one_mul] at hle; omega⟩
          let u2 : Fin (k * k) := ⟨i.1 * k + (j + 1), by
            have hle : (i.1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k i.2
            rw [Nat.add_mul, one_mul] at hle; omega⟩
          have hadj_g : (rectGridEnc k).toSimpleGraph.Adj u1 u2 := by
            rw [EncSimpleGraph.toSimpleGraph_adj]
            dsimp only [rectGridEnc]
            rw [EncColoredGraph.memEdgeList_eq_true_iff]
            exact ⟨by dsimp only [u1, u2]; omega,
              Or.inl (mem_rectGridEdges_iff.mpr ⟨i.1, i.2, j, hj_lt, Or.inl ⟨hj, rfl, rfl⟩⟩)⟩
          have hadj_e := φ.2.2.2 u1 u2 hadj_g
          rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj_e
          have hφ1 := (hspec i ⟨j, hj_lt⟩).2.2
          have hφ2 := (hspec i ⟨j + 1, hj⟩).2.2
          rcases hadj_e.2 with he | he
          · rw [hφ1, hφ2, EncColoredGraph.toGraph_edges, hmem_e] at he
            rcases he with ⟨i', hi', j', hj', a', ha', b₁, hb₁, b₂, hb₂, hL, hR⟩ |
              ⟨i', hi', j', hj', a₁, ha₁, a₂, ha₂, b', hb', hL, hR⟩
            · obtain ⟨_, _, ha_eq1, _⟩ := gridVID_injective hj_lt (by omega)
                (a i ⟨j, hj_lt⟩).2 ha' (b i ⟨j, hj_lt⟩).2 hb₁ hL
              obtain ⟨_, _, ha_eq2, _⟩ := gridVID_injective hj (by omega)
                (a i ⟨j + 1, hj⟩).2 ha' (b i ⟨j + 1, hj⟩).2 hb₂ hR
              exact (Fin.ext (ha_eq2.trans ha_eq1.symm)).trans (ih hj_lt)
            · obtain ⟨rfl, rfl, _, _⟩ := gridVID_injective hj_lt hj' (a i ⟨j, hj_lt⟩).2 ha₁
                (b i ⟨j, hj_lt⟩).2 hb' hL
              obtain ⟨hi_bad, _, _, _⟩ := gridVID_injective hj hj' (a i ⟨j + 1, hj⟩).2 ha₂
                (b i ⟨j + 1, hj⟩).2 hb' hR
              omega
          · rw [hφ1, hφ2, EncColoredGraph.toGraph_edges, hmem_e] at he
            rcases he with ⟨i', hi', j', hj', a', ha', b₁, hb₁, b₂, hb₂, hL, hR⟩ |
              ⟨i', hi', j', hj', a₁, ha₁, a₂, ha₂, b', hb', hL, hR⟩
            · obtain ⟨_, hj_eq1, _, _⟩ := gridVID_injective hj (by omega)
                (a i ⟨j + 1, hj⟩).2 ha' (b i ⟨j + 1, hj⟩).2 hb₁ hL
              obtain ⟨_, hj_eq2, _, _⟩ := gridVID_injective hj_lt (by omega)
                (a i ⟨j, hj_lt⟩).2 ha' (b i ⟨j, hj_lt⟩).2 hb₂ hR
              omega
            · obtain ⟨hi_eq1, _, _, _⟩ := gridVID_injective hj hj'
                (a i ⟨j + 1, hj⟩).2 ha₁ (b i ⟨j + 1, hj⟩).2 hb' hL
              obtain ⟨hi_eq2, _, _, _⟩ := gridVID_injective hj_lt hj'
                (a i ⟨j, hj_lt⟩).2 ha₂ (b i ⟨j, hj_lt⟩).2 hb' hR
              omega
      have hb_const : ∀ (i : Fin k) j, b i j = b ⟨0, hk⟩ j := by
        intro ⟨i, hi⟩ j
        induction i with
        | zero => rfl
        | succ i ih =>
          have hi_lt : i < k := Nat.lt_of_succ_lt hi
          let u1 : Fin (k * k) := ⟨i * k + j.1, by
            have hle : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi_lt
            rw [Nat.add_mul, one_mul] at hle; omega⟩
          let u2 : Fin (k * k) := ⟨(i + 1) * k + j.1, by
            have hle : (i + 1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
            rw [Nat.add_mul, one_mul] at hle; omega⟩
          have hadj_g : (rectGridEnc k).toSimpleGraph.Adj u1 u2 := by
            rw [EncSimpleGraph.toSimpleGraph_adj]
            dsimp only [rectGridEnc]
            rw [EncColoredGraph.memEdgeList_eq_true_iff]
            exact ⟨by dsimp only [u1, u2]; nlinarith,
              Or.inl (mem_rectGridEdges_iff.mpr ⟨i, hi_lt, j.1, j.2, Or.inr ⟨hi, rfl, rfl⟩⟩)⟩
          have hadj_e := φ.2.2.2 u1 u2 hadj_g
          rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj_e
          have hφ1 := (hspec ⟨i, hi_lt⟩ j).2.2
          have hφ2 := (hspec ⟨i + 1, hi⟩ j).2.2
          rcases hadj_e.2 with he | he
          · rw [hφ1, hφ2, EncColoredGraph.toGraph_edges, hmem_e] at he
            rcases he with ⟨i', hi', j', hj', a', ha', b₁, hb₁, b₂, hb₂, hL, hR⟩ |
              ⟨i', hi', j', hj', a₁, ha₁, a₂, ha₂, b', hb', hL, hR⟩
            · obtain ⟨hi1, _, _, _⟩ := gridVID_injective j.2 (by omega)
                (a ⟨i, hi_lt⟩ j).2 ha' (b ⟨i, hi_lt⟩ j).2 hb₁ hL
              obtain ⟨hi2, _, _, _⟩ := gridVID_injective j.2 (by omega)
                (a ⟨i + 1, hi⟩ j).2 ha' (b ⟨i + 1, hi⟩ j).2 hb₂ hR
              omega
            · obtain ⟨_, _, _, hb_eq1⟩ := gridVID_injective j.2 hj' (a ⟨i, hi_lt⟩ j).2 ha₁
                (b ⟨i, hi_lt⟩ j).2 hb' hL
              obtain ⟨_, _, _, hb_eq2⟩ := gridVID_injective j.2 hj' (a ⟨i + 1, hi⟩ j).2 ha₂
                (b ⟨i + 1, hi⟩ j).2 hb' hR
              exact (Fin.ext (hb_eq2.trans hb_eq1.symm)).trans (ih hi_lt)
          · rw [hφ1, hφ2, EncColoredGraph.toGraph_edges, hmem_e] at he
            rcases he with ⟨i', hi', j', hj', a', ha', b₁, hb₁, b₂, hb₂, hL, hR⟩ |
              ⟨i', hi', j', hj', a₁, ha₁, a₂, ha₂, b', hb', hL, hR⟩
            · obtain ⟨hi1, _, _, _⟩ := gridVID_injective j.2 (by omega)
                (a ⟨i + 1, hi⟩ j).2 ha' (b ⟨i + 1, hi⟩ j).2 hb₁ hL
              obtain ⟨hi2, _, _, _⟩ := gridVID_injective j.2 (by omega)
                (a ⟨i, hi_lt⟩ j).2 ha' (b ⟨i, hi_lt⟩ j).2 hb₂ hR
              omega
            · obtain ⟨hi1, _, _, _⟩ := gridVID_injective j.2 hj'
                (a ⟨i + 1, hi⟩ j).2 ha₁ (b ⟨i + 1, hi⟩ j).2 hb' hL
              obtain ⟨hi2, _, _, _⟩ := gridVID_injective j.2 hj'
                (a ⟨i, hi_lt⟩ j).2 ha₂ (b ⟨i, hi_lt⟩ j).2 hb' hR
              dsimp only at hi1 hi2; omega
      have hab_diag (i : Fin k) : a i ⟨0, hk⟩ = b ⟨0, hk⟩ i := by
        rw [← ha_const i i, ← hb_const i i]
        exact (hspec i i).1 rfl
      refine ⟨fun i => a i ⟨0, hk⟩, fun i j hij => ?_, fun i j hij => ?_⟩
      · have hlt : a i j < b i j := ((hspec i j).2.1 hij).1
        rw [ha_const i j, hb_const i j, ← hab_diag j] at hlt
        exact hlt
      · have hadj : G.adjBool (V.getD (a i j).1 0) (V.getD (b i j).1 0) = true :=
          ((hspec i j).2.1 hij).2
        rw [ha_const i j, hb_const i j, ← hab_diag j] at hadj
        exact hadj
    let fromSeq (r : CliqueSeq) : HomType :=
      ⟨fun u => gridVID k n (u.1 / k) (u.1 % k)
          (r.1 ⟨u.1 / k, Nat.div_lt_of_lt_mul u.2⟩).1
          (r.1 ⟨u.1 % k, Nat.mod_lt _ hk⟩).1,
       by
         refine ⟨fun u => ?_, fun u => ?_, fun u v huv => ?_⟩
         · have hui : u.1 / k < k := Nat.div_lt_of_lt_mul u.2
           have huj : u.1 % k < k := Nat.mod_lt _ hk
           have hu_eq : u.1 / k * k + u.1 % k = u.1 := Nat.div_add_mod' u.1 k
           have hmem : (gridVID k n (u.1 / k) (u.1 % k) (r.1 ⟨u.1 / k, hui⟩).1
               (r.1 ⟨u.1 % k, huj⟩).1, u.1) ∈ Gg.coloredVertices :=
             (hmem_cvs _ _).mpr ⟨u.1 / k, hui, u.1 % k, huj, (r.1 ⟨u.1 / k, hui⟩).1,
               (r.1 ⟨u.1 / k, hui⟩).2, (r.1 ⟨u.1 % k, huj⟩).1, (r.1 ⟨u.1 % k, huj⟩).2,
               fun heq => by exact congrArg (fun x => (r.1 x).1) (Fin.ext heq),
               fun hlt => ⟨r.2.1 hlt, r.2.2 ⟨u.1 / k, hui⟩ ⟨u.1 % k, huj⟩ hlt⟩, rfl, hu_eq.symm⟩
           simp only [EncColoredGraph.toGraph_vertices, List.mem_map]
           exact ⟨_, hmem, rfl⟩
         · have hui : u.1 / k < k := Nat.div_lt_of_lt_mul u.2
           have huj : u.1 % k < k := Nat.mod_lt _ hk
           have hu_eq : u.1 / k * k + u.1 % k = u.1 := Nat.div_add_mod' u.1 k
           have hmem : (gridVID k n (u.1 / k) (u.1 % k) (r.1 ⟨u.1 / k, hui⟩).1
               (r.1 ⟨u.1 % k, huj⟩).1, u.1) ∈ Gg.coloredVertices :=
             (hmem_cvs _ _).mpr ⟨u.1 / k, hui, u.1 % k, huj, (r.1 ⟨u.1 / k, hui⟩).1,
               (r.1 ⟨u.1 / k, hui⟩).2, (r.1 ⟨u.1 % k, huj⟩).1, (r.1 ⟨u.1 % k, huj⟩).2,
               fun heq => by exact congrArg (fun x => (r.1 x).1) (Fin.ext heq),
               fun hlt => ⟨r.2.1 hlt, r.2.2 ⟨u.1 / k, hui⟩ ⟨u.1 % k, huj⟩ hlt⟩, rfl, hu_eq.symm⟩
           exact EncColoredGraph.colorOf_eq_of_nodup hnd hmem
         · have huv' := (rectGridEnc_iso k).map_rel_iff.mpr huv
           rw [squareGridGraph_adj_iff] at huv'
           rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
           have hui : u.1 / k < k := Nat.div_lt_of_lt_mul u.2
           have huj : u.1 % k < k := Nat.mod_lt _ hk
           have hvi : v.1 / k < k := Nat.div_lt_of_lt_mul v.2
           have hvj : v.1 % k < k := Nat.mod_lt _ hk
           have hne : gridVID k n (u.1 / k) (u.1 % k) (r.1 ⟨u.1 / k, hui⟩).1
               (r.1 ⟨u.1 % k, huj⟩).1 ≠
               gridVID k n (v.1 / k) (v.1 % k) (r.1 ⟨v.1 / k, hvi⟩).1
               (r.1 ⟨v.1 % k, hvj⟩).1 := fun h => by
             obtain ⟨hi, hj, _, _⟩ := gridVID_injective huj hvj (r.1 _).2 (r.1 _).2
               (r.1 _).2 (r.1 _).2 h
             have hu_eq : u.1 / k * k + u.1 % k = u.1 := by
               rw [Nat.mul_comm]; exact Nat.div_add_mod u.1 k
             have hv_eq : v.1 / k * k + v.1 % k = v.1 := by
               rw [Nat.mul_comm]; exact Nat.div_add_mod v.1 k
             exact huv.ne (Fin.ext (by rw [← hu_eq, ← hv_eq, hi, hj]))
           refine ⟨hne, ?_⟩
           rw [EncColoredGraph.toGraph_edges]
           rcases huv' with ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
           · have hr : u.1 / k = v.1 / k := congrArg Fin.val hrow
             have hc : u.1 % k + 1 = v.1 % k := hcol
             refine Or.inl ((hmem_e _ _).mpr (Or.inl ⟨u.1 / k, hui, u.1 % k, by omega,
               (r.1 ⟨u.1 / k, hui⟩).1, (r.1 _).2, (r.1 ⟨u.1 % k, huj⟩).1, (r.1 _).2,
               (r.1 ⟨v.1 % k, hvj⟩).1, (r.1 _).2, rfl, ?_⟩))
             simp only [hr, hc]
           · have hr : u.1 / k = v.1 / k := congrArg Fin.val hrow
             have hc : v.1 % k + 1 = u.1 % k := hcol
             refine Or.inr ((hmem_e _ _).mpr (Or.inl ⟨v.1 / k, hvi, v.1 % k, by omega,
               (r.1 ⟨v.1 / k, hvi⟩).1, (r.1 _).2, (r.1 ⟨v.1 % k, hvj⟩).1, (r.1 _).2,
               (r.1 ⟨u.1 % k, huj⟩).1, (r.1 _).2, rfl, ?_⟩))
             simp only [← hr, hc]
           · have hc : u.1 % k = v.1 % k := congrArg Fin.val hcol
             have hr : u.1 / k + 1 = v.1 / k := hrow
             refine Or.inl ((hmem_e _ _).mpr (Or.inr ⟨u.1 / k, by omega, u.1 % k, huj,
               (r.1 ⟨u.1 / k, hui⟩).1, (r.1 _).2, (r.1 ⟨v.1 / k, hvi⟩).1, (r.1 _).2,
               (r.1 ⟨u.1 % k, huj⟩).1, (r.1 _).2, rfl, ?_⟩))
             simp only [hr, hc]
           · have hc : u.1 % k = v.1 % k := congrArg Fin.val hcol
             have hr : v.1 / k + 1 = u.1 / k := hrow
             refine Or.inr ((hmem_e _ _).mpr (Or.inr ⟨v.1 / k, by omega, v.1 % k, hvj,
               (r.1 ⟨v.1 / k, hvi⟩).1, (r.1 _).2, (r.1 ⟨u.1 / k, hui⟩).1, (r.1 _).2,
               (r.1 ⟨v.1 % k, hvj⟩).1, (r.1 _).2, rfl, ?_⟩))
             simp only [hr, ← hc]⟩
    refine Nat.card_congr ⟨toSeq, fromSeq, fun φ => ?_, fun r => ?_⟩
    · apply Subtype.ext; funext u
      have hui : u.1 / k < k := Nat.div_lt_of_lt_mul u.2
      have huj : u.1 % k < k := Nat.mod_lt _ hk
      have hu_eq : u.1 / k * k + u.1 % k = u.1 := Nat.div_add_mod' u.1 k
      have hspec := (hextract φ ⟨u.1 / k, hui⟩ ⟨u.1 % k, huj⟩).choose_spec.choose_spec
      -- Show `toSeq φ` recovers both coordinates `(a, b)` of `φ u`
      have ha_eq : (toSeq φ).1 ⟨u.1 / k, hui⟩ =
          (hextract φ ⟨u.1 / k, hui⟩ ⟨u.1 % k, huj⟩).choose := by
        -- Prove `a i j = a i 0` using the same constancy property
        let f := toSeq φ
        have h1 : f.1 ⟨u.1 / k, hui⟩ = (hextract φ ⟨u.1 / k, hui⟩ ⟨0, hk⟩).choose := rfl
        rw [h1]
        -- Re-derive horizontal constancy directly for this `j`
        clear hspec hu_eq
        revert huj; generalize u.1 % k = j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro huj
          have hj_lt : j < k := Nat.lt_of_succ_lt huj
          have hφ1 := (hextract φ ⟨u.1 / k, hui⟩ ⟨j, hj_lt⟩).choose_spec.choose_spec.2.2
          have hφ2 := (hextract φ ⟨u.1 / k, hui⟩ ⟨j + 1, huj⟩).choose_spec.choose_spec.2.2
          let u1 : Fin (k * k) := ⟨u.1 / k * k + j, by
            have hle : (u.1 / k + 1) * k ≤ k * k := Nat.mul_le_mul_right k hui
            rw [Nat.add_mul, one_mul] at hle; omega⟩
          let u2 : Fin (k * k) := ⟨u.1 / k * k + (j + 1), by
            have hle : (u.1 / k + 1) * k ≤ k * k := Nat.mul_le_mul_right k hui
            rw [Nat.add_mul, one_mul] at hle; omega⟩
          have hadj_g : (rectGridEnc k).toSimpleGraph.Adj u1 u2 := by
            rw [EncSimpleGraph.toSimpleGraph_adj]
            dsimp only [rectGridEnc]
            rw [EncColoredGraph.memEdgeList_eq_true_iff]
            exact ⟨by dsimp only [u1, u2]; omega,
              Or.inl (mem_rectGridEdges_iff.mpr ⟨u.1 / k, hui, j, hj_lt, Or.inl ⟨huj, rfl, rfl⟩⟩)⟩
          have hadj_e := φ.2.2.2 u1 u2 hadj_g
          rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj_e
          rcases hadj_e.2 with he | he <;> rw [hφ1, hφ2, EncColoredGraph.toGraph_edges,
            hmem_e] at he
          · rcases he with ⟨i', hi', j', hj', a', ha', b₁, hb₁, b₂, hb₂, hL, hR⟩ |
              ⟨i', hi', j', hj', a₁, ha₁, a₂, ha₂, b', hb', hL, hR⟩
            · obtain ⟨_, _, ha1, _⟩ :=
              gridVID_injective hj_lt (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₁ hL
              obtain ⟨_, _, ha2, _⟩ :=
                gridVID_injective huj (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₂ hR
              exact (ih hj_lt).trans (Fin.ext (ha1.trans ha2.symm))
            · obtain ⟨rfl, _, _, _⟩ :=
              gridVID_injective hj_lt hj' (Fin.isLt _) ha₁ (Fin.isLt _) hb' hL
              obtain ⟨hbad, _, _, _⟩ :=
                gridVID_injective huj hj' (Fin.isLt _) ha₂ (Fin.isLt _) hb' hR
              omega
          · rcases he with ⟨i', hi', j', hj', a', ha', b₁, hb₁, b₂, hb₂, hL, hR⟩ |
              ⟨i', hi', j', hj', a₁, ha₁, a₂, ha₂, b', hb', hL, hR⟩
            · obtain ⟨_, hj1, _, _⟩ :=
              gridVID_injective huj (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₁ hL
              obtain ⟨_, hj2, _, _⟩ :=
                gridVID_injective hj_lt (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₂ hR
              omega
            · obtain ⟨hi1, _, _, _⟩ :=
              gridVID_injective huj hj' (Fin.isLt _) ha₁ (Fin.isLt _) hb' hL
              obtain ⟨hi2, _, _, _⟩ :=
                gridVID_injective hj_lt hj' (Fin.isLt _) ha₂ (Fin.isLt _) hb' hR
              omega
      have hb_eq : (toSeq φ).1 ⟨u.1 % k, huj⟩ =
          (hextract φ ⟨u.1 / k, hui⟩ ⟨u.1 % k, huj⟩).choose_spec.choose := by
        have hdiag : (toSeq φ).1 ⟨u.1 % k, huj⟩ =
            (hextract φ ⟨u.1 % k, huj⟩ ⟨u.1 % k, huj⟩).choose_spec.choose := by
          have h1 : (toSeq φ).1 ⟨u.1 % k, huj⟩ =
              (hextract φ ⟨u.1 % k, huj⟩ ⟨u.1 % k, huj⟩).choose := by
            -- horizontal constancy at row `u.1 % k`
            have hrow : ∀ (j : ℕ) (hj : j < k),
                (hextract φ ⟨u.1 % k, huj⟩ ⟨0, hk⟩).choose =
                  (hextract φ ⟨u.1 % k, huj⟩ ⟨j, hj⟩).choose := by
              intro j hj
              induction j with
              | zero => rfl
              | succ j ih =>
                have hj_lt : j < k := Nat.lt_of_succ_lt hj
                have hφ1 := (hextract φ ⟨u.1 % k, huj⟩ ⟨j, hj_lt⟩).choose_spec.choose_spec.2.2
                have hφ2 := (hextract φ ⟨u.1 % k, huj⟩ ⟨j + 1, hj⟩).choose_spec.choose_spec.2.2
                let u1 : Fin (k * k) := ⟨u.1 % k * k + j, by
                  have hle : (u.1 % k + 1) * k ≤ k * k := Nat.mul_le_mul_right k huj
                  rw [Nat.add_mul, one_mul] at hle; omega⟩
                let u2 : Fin (k * k) := ⟨u.1 % k * k + (j + 1), by
                  have hle : (u.1 % k + 1) * k ≤ k * k := Nat.mul_le_mul_right k huj
                  rw [Nat.add_mul, one_mul] at hle; omega⟩
                have hadj_g : (rectGridEnc k).toSimpleGraph.Adj u1 u2 := by
                  rw [EncSimpleGraph.toSimpleGraph_adj]
                  dsimp only [rectGridEnc]
                  rw [EncColoredGraph.memEdgeList_eq_true_iff]
                  exact ⟨by dsimp only [u1, u2]; omega,
                    Or.inl (mem_rectGridEdges_iff.mpr ⟨u.1 % k, huj, j, hj_lt,
                      Or.inl ⟨hj, rfl, rfl⟩⟩)⟩
                have hadj_e := φ.2.2.2 u1 u2 hadj_g
                rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj_e
                rcases hadj_e.2 with he | he <;> rw [hφ1, hφ2, EncColoredGraph.toGraph_edges,
                  hmem_e] at he
                · rcases he with ⟨i', hi', j', hj', a', ha', b₁, hb₁, b₂, hb₂, hL, hR⟩ |
                    ⟨i', hi', j', hj', a₁, ha₁, a₂, ha₂, b', hb', hL, hR⟩
                  · obtain ⟨_, _, ha1, _⟩ :=
                    gridVID_injective hj_lt (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₁ hL
                    obtain ⟨_, _, ha2, _⟩ :=
                      gridVID_injective hj (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₂ hR
                    exact (ih hj_lt).trans (Fin.ext (ha1.trans ha2.symm))
                  · obtain ⟨rfl, _, _, _⟩ :=
                    gridVID_injective hj_lt hj' (Fin.isLt _) ha₁ (Fin.isLt _) hb' hL
                    obtain ⟨hbad, _, _, _⟩ :=
                      gridVID_injective hj hj' (Fin.isLt _) ha₂ (Fin.isLt _) hb' hR
                    omega
                · rcases he with ⟨i', hi', j', hj', a', ha', b₁, hb₁, b₂, hb₂, hL, hR⟩ |
                    ⟨i', hi', j', hj', a₁, ha₁, a₂, ha₂, b', hb', hL, hR⟩
                  · obtain ⟨_, hj1, _, _⟩ :=
                    gridVID_injective hj (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₁ hL
                    obtain ⟨_, hj2, _, _⟩ :=
                      gridVID_injective hj_lt (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₂ hR
                    omega
                  · obtain ⟨hi1, _, _, _⟩ :=
                    gridVID_injective hj hj' (Fin.isLt _) ha₁ (Fin.isLt _) hb' hL
                    obtain ⟨hi2, _, _, _⟩ :=
                      gridVID_injective hj_lt hj' (Fin.isLt _) ha₂ (Fin.isLt _) hb' hR
                    omega
            exact hrow (u.1 % k) huj
          rw [h1]; exact (hextract φ ⟨u.1 % k, huj⟩ ⟨u.1 % k, huj⟩).choose_spec.choose_spec.1 rfl
        have hcol : ∀ (i : ℕ) (hi : i < k),
            (hextract φ ⟨i, hi⟩ ⟨u.1 % k, huj⟩).choose_spec.choose =
              (hextract φ ⟨0, hk⟩ ⟨u.1 % k, huj⟩).choose_spec.choose := by
          intro i hi
          induction i with
          | zero => rfl
          | succ i ih =>
            have hi_lt : i < k := Nat.lt_of_succ_lt hi
            have hφ1 := (hextract φ ⟨i, hi_lt⟩ ⟨u.1 % k, huj⟩).choose_spec.choose_spec.2.2
            have hφ2 := (hextract φ ⟨i + 1, hi⟩ ⟨u.1 % k, huj⟩).choose_spec.choose_spec.2.2
            let u1 : Fin (k * k) := ⟨i * k + u.1 % k, by
              have hle : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi_lt
              rw [Nat.add_mul, one_mul] at hle; omega⟩
            let u2 : Fin (k * k) := ⟨(i + 1) * k + u.1 % k, by
              have hle : (i + 1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
              rw [Nat.add_mul, one_mul] at hle; omega⟩
            have hadj_g : (rectGridEnc k).toSimpleGraph.Adj u1 u2 := by
              rw [EncSimpleGraph.toSimpleGraph_adj]
              dsimp only [rectGridEnc]
              rw [EncColoredGraph.memEdgeList_eq_true_iff]
              exact ⟨by dsimp only [u1, u2]; nlinarith,
                Or.inl (mem_rectGridEdges_iff.mpr ⟨i, hi_lt, u.1 % k, huj,
                  Or.inr ⟨hi, rfl, rfl⟩⟩)⟩
            have hadj_e := φ.2.2.2 u1 u2 hadj_g
            rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj_e
            rcases hadj_e.2 with he | he <;> rw [hφ1, hφ2, EncColoredGraph.toGraph_edges,
              hmem_e] at he
            · rcases he with ⟨i', hi', j', hj', a', ha', b₁, hb₁, b₂, hb₂, hL, hR⟩ |
                ⟨i', hi', j', hj', a₁, ha₁, a₂, ha₂, b', hb', hL, hR⟩
              · obtain ⟨hi1, _, _, _⟩ :=
                gridVID_injective huj (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₁ hL
                obtain ⟨hi2, _, _, _⟩ :=
                  gridVID_injective huj (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₂ hR
                omega
              · obtain ⟨_, _, _, hb1⟩ :=
                gridVID_injective huj hj' (Fin.isLt _) ha₁ (Fin.isLt _) hb' hL
                obtain ⟨_, _, _, hb2⟩ :=
                  gridVID_injective huj hj' (Fin.isLt _) ha₂ (Fin.isLt _) hb' hR
                exact (Fin.ext (hb2.trans hb1.symm)).trans (ih hi_lt)
            · rcases he with ⟨i', hi', j', hj', a', ha', b₁, hb₁, b₂, hb₂, hL, hR⟩ |
                ⟨i', hi', j', hj', a₁, ha₁, a₂, ha₂, b', hb', hL, hR⟩
              · obtain ⟨hi1, _, _, _⟩ :=
                gridVID_injective huj (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₁ hL
                obtain ⟨hi2, _, _, _⟩ :=
                  gridVID_injective huj (by omega) (Fin.isLt _) ha' (Fin.isLt _) hb₂ hR
                omega
              · obtain ⟨hi1, _, _, _⟩ :=
                gridVID_injective huj hj' (Fin.isLt _) ha₁ (Fin.isLt _) hb' hL
                obtain ⟨hi2, _, _, _⟩ :=
                  gridVID_injective huj hj' (Fin.isLt _) ha₂ (Fin.isLt _) hb' hR
                dsimp only at hi1 hi2; omega
        rw [hdiag, hcol (u.1 % k) huj, ← hcol (u.1 / k) hui]
      change gridVID k n (u.1 / k) (u.1 % k) ((toSeq φ).1 ⟨u.1 / k, hui⟩).1
        ((toSeq φ).1 ⟨u.1 % k, huj⟩).1 = φ.1 u
      rw [ha_eq, hb_eq]
      have hfu : (⟨u.1 / k * k + u.1 % k, hu_eq.symm ▸ u.2⟩ : Fin (k * k)) = u := Fin.ext hu_eq
      simpa only [hfu] using hspec.2.2.symm
    · apply Subtype.ext; funext i
      set c1 := (hextract (fromSeq r) i ⟨0, hk⟩).choose
      set c2 := (hextract (fromSeq r) i ⟨0, hk⟩).choose_spec.choose
      have hsp : (fromSeq r).1 ⟨i.1 * k + 0, by
          have hle : (i.1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k i.2
          rw [Nat.add_mul, one_mul] at hle; omega⟩ = gridVID k n i.1 0 c1.1 c2.1 :=
        (hextract (fromSeq r) i ⟨0, hk⟩).choose_spec.choose_spec.2.2
      change c1 = r.1 i
      have hdiv : (i.1 * k + 0) / k = i.1 := by simp [Nat.mul_div_cancel _ hk]
      have hmod : (i.1 * k + 0) % k = 0 := by simp
      dsimp only [fromSeq] at hsp
      simp only [hdiv, hmod, Fin.eta] at hsp
      obtain ⟨_, _, ha_eq, _⟩ := gridVID_injective hk hk (r.1 i).2 c1.2 (r.1 ⟨0, hk⟩).2 c2.2 hsp
      exact Fin.ext ha_eq.symm
  -- Bijection between `CliqueSeq` and `G.induced.cliqueFinset k`
  rw [h1, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  let Vidx : Fin n ≃ {v : ℕ // v ∈ G.vertices} :=
    { toFun := fun i => ⟨V[i.1], Cslib.Complexity.Graph.mem_distinctVertices.mp
        (List.getElem_mem i.2)⟩
      invFun := fun v =>
        have hmem : v.1 ∈ V := Cslib.Complexity.Graph.mem_distinctVertices.mpr v.2
        ⟨V.idxOf v.1, List.idxOf_lt_length_iff.mpr hmem⟩
      left_inv := fun i => Fin.ext (by
        have hlt : V.idxOf V[i.1] < V.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem i.2)
        have hget : V[V.idxOf V[i.1]] = V[i.1] := List.getElem_idxOf hlt
        exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hget)
      right_inv := fun v => Subtype.ext (List.getElem_idxOf _) }
  have hadj_iff_idx (a b : Fin n) :
      G.adjBool (V.getD a.1 0) (V.getD b.1 0) = true ↔ G.induced.Adj (Vidx a) (Vidx b) := by
    have hget_a : V.getD a.1 0 = V[a.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.2]; rfl
    have hget_b : V.getD b.1 0 = V[b.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.2]; rfl
    rw [hget_a, hget_b, Cslib.Complexity.Graph.adjBool_eq_true_iff]
    rfl
  refine Fintype.card_congr
    { toFun := fun r =>
        ⟨Finset.univ.image fun i => Vidx (r.1 i), by
          rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
          refine ⟨?_, ?_⟩
          · intro x hx y hy hne
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
            have hij : i ≠ j := fun h => hne (by subst h; rfl)
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact (hadj_iff_idx (r.1 i) (r.1 j)).mp (r.2.2 i j hlt)
            · exact ((hadj_iff_idx (r.1 j) (r.1 i)).mp (r.2.2 j i hgt)).symm
          · have hinj : Function.Injective (fun i : Fin k => Vidx (r.1 i)) :=
              Vidx.injective.comp r.2.1.injective
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
      invFun := fun s =>
        let Sidx : Finset (Fin n) := s.1.image Vidx.symm
        have hcard : Sidx.card = k := by
          rw [Finset.card_image_of_injective _ Vidx.symm.injective]
          exact (SimpleGraph.mem_cliqueFinset_iff.mp s.2).2
        let emb := Sidx.orderEmbOfFin hcard
        ⟨fun i => emb i, emb.strictMono, fun i j hij => by
          have hi : emb i ∈ Sidx := Sidx.orderEmbOfFin_mem hcard i
          have hj : emb j ∈ Sidx := Sidx.orderEmbOfFin_mem hcard j
          rcases Finset.mem_image.mp hi with ⟨x, hx, hxi⟩
          rcases Finset.mem_image.mp hj with ⟨y, hy, hyj⟩
          have hxy : x ≠ y := fun h => by
            subst h
            exact hij.ne (emb.injective (hxi.symm.trans hyj))
          have hadj := (SimpleGraph.mem_cliqueFinset_iff.mp s.2).1 hx hy hxy
          have hVx : Vidx (emb i) = x := by rw [← hxi, Equiv.apply_symm_apply]
          have hVy : Vidx (emb j) = y := by rw [← hyj, Equiv.apply_symm_apply]
          exact (hadj_iff_idx (emb i) (emb j)).mpr (by rw [hVx, hVy]; exact hadj)⟩
      left_inv := fun r => by
        apply Subtype.ext
        have hS : (Finset.univ.image fun i => Vidx (r.1 i)).image Vidx.symm =
            Finset.univ.image r.1 := by
          ext a; simp
        have hc : ((Finset.univ.image fun i => Vidx (r.1 i)).image Vidx.symm).card = k := by
          rw [hS, Finset.card_image_of_injective _ r.2.1.injective, Finset.card_fin]
        exact (Finset.orderEmbOfFin_unique hc
          (fun i => by rw [hS]; exact Finset.mem_image_of_mem r.1 (Finset.mem_univ i))
          r.2.1).symm
      right_inv := fun s => by
        apply Subtype.ext
        let Sidx : Finset (Fin n) := s.1.image Vidx.symm
        have hcard : Sidx.card = k := by
          rw [Finset.card_image_of_injective _ Vidx.symm.injective]
          exact (SimpleGraph.mem_cliqueFinset_iff.mp s.2).2
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          have hm := Sidx.orderEmbOfFin_mem hcard i
          rcases Finset.mem_image.mp hm with ⟨y, hy, hyi⟩
          rw [← hyi, Equiv.apply_symm_apply]; exact hy
        · intro hx
          have hm : Vidx.symm x ∈ Sidx := Finset.mem_image_of_mem _ hx
          have hrg : Vidx.symm x ∈ Set.range (Sidx.orderEmbOfFin hcard) := by
            rw [Finset.range_orderEmbOfFin]; exact hm
          rcases hrg with ⟨i, hi⟩
          exact ⟨i, by rw [hi, Equiv.apply_symm_apply]⟩ }

@[fun_prop]
private theorem computableInPolyTime_gridVID_comp {γ : Type} {enc : γ ↪ List Bool}
    {k n i j a b : γ → ℕ}
    (hk : ComputableInPolyTime k enc encNat) (hn : ComputableInPolyTime n enc encNat)
    (hi : ComputableInPolyTime i enc encNat) (hj : ComputableInPolyTime j enc encNat)
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => gridVID (k x) (n x) (i x) (j x) (a x) (b x)) enc encNat := by
  unfold gridVID
  fun_prop

/-- `gridCliqueGadget` is polynomial-time computable when `k` is given in unary. -/
theorem computableInPolyTime_gridCliqueGadget_unary :
    ComputableInPolyTime (fun p : ℕ × Cslib.Complexity.Graph => gridCliqueGadget p.1 p.2)
      (encPair encUnary encGraph) encColoredGraph := by
  have hk_u : ComputableInPolyTime (fun p : ℕ × Cslib.Complexity.Graph => p.1)
      (encPair encUnary encGraph) encUnary := ComputableInPolyTime.fst _ _
  have hV : ComputableInPolyTime (fun p : ℕ × Cslib.Complexity.Graph => p.2.distinctVertices)
      (encPair encUnary encGraph) (encList encNat) := by fun_prop
  have hn_u : ComputableInPolyTime
      (fun p : ℕ × Cslib.Complexity.Graph => p.2.distinctVertices.length)
      (encPair encUnary encGraph) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hrange_k : ComputableInPolyTime (fun p : ℕ × Cslib.Complexity.Graph => List.range p.1)
      (encPair encUnary encGraph) (encList encUnary) :=
    ComputableInPolyTime.unary_range' hk_u
  have hrange_km1 : ComputableInPolyTime
      (fun p : ℕ × Cslib.Complexity.Graph => List.range (p.1 - 1))
      (encPair encUnary encGraph) (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.unary_sub' hk_u (.const 1))
  have hrange_n : ComputableInPolyTime
      (fun p : ℕ × Cslib.Complexity.Graph => List.range p.2.distinctVertices.length)
      (encPair encUnary encGraph) (encList encUnary) :=
    ComputableInPolyTime.unary_range' hn_u
  have hu2b {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
      (hf : ComputableInPolyTime f enc encUnary) : ComputableInPolyTime f enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hf
  -- Step 1: `cvs`
  have hcvs : ComputableInPolyTime (fun p : ℕ × Cslib.Complexity.Graph =>
      (gridCliqueGadget p.1 p.2).coloredVertices)
      (encPair encUnary encGraph) (encList (encPair encNat encNat)) := by
    unfold gridCliqueGadget
    dsimp only
    refine ComputableInPolyTime.flatMapWithInput hrange_k ?_
    refine ComputableInPolyTime.flatMapWithInput (hrange_k.comp (ComputableInPolyTime.fst _ _)) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrange_n.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrange_n.comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) ?_
    -- Inner body on `((((k, G), i), j), a), b`
    let eIn := encPair (encPair (encPair (encPair (encPair encUnary encGraph) encUnary) encUnary)
      encUnary) encUnary
    have hP : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1)
        eIn (encPair encUnary encGraph) := by fun_prop
    have hG : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.2)
        eIn encGraph := (ComputableInPolyTime.snd _ _).comp hP
    have hkb : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1)
        eIn encNat := hu2b ((ComputableInPolyTime.fst _ _).comp hP)
    have hnb : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
          q.1.1.1.1.2.distinctVertices.length) eIn encNat := hu2b (hn_u.comp hP)
    have hib : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
        eIn encNat := hu2b (by fun_prop)
    have hjb : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2)
        eIn encNat := hu2b (by fun_prop)
    have hab : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ => q.1.2)
        eIn encNat := hu2b (by fun_prop)
    have hbb : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ => q.2)
        eIn encNat := hu2b (by fun_prop)
    have hVa : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
          q.1.1.1.1.2.distinctVertices.getD q.1.2 0) eIn encNat :=
      ComputableInPolyTime.listGetD_binary 0 (hV.comp hP) hab
    have hVb : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
          q.1.1.1.1.2.distinctVertices.getD q.2 0) eIn encNat :=
      ComputableInPolyTime.listGetD_binary 0 (hV.comp hP) hbb
    have hok : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
          if q.1.1.1.2 = q.1.1.2 then decide (q.1.2 = q.2)
          else if q.1.1.1.2 < q.1.1.2 then
            decide (q.1.2 < q.2) && q.1.1.1.1.2.adjBool
              (q.1.1.1.1.2.distinctVertices.getD q.1.2 0)
              (q.1.1.1.1.2.distinctVertices.getD q.2 0)
          else true) eIn encBool := by
      have heq_ij : ComputableInPolyTime
          (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
            decide (q.1.1.1.2 = q.1.1.2)) eIn encBool := by fun_prop
      have hlt_ij : ComputableInPolyTime
          (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
            decide (q.1.1.1.2 < q.1.1.2)) eIn encBool :=
        ComputableInPolyTime.binary_lt' hib hjb
      have heq_ab : ComputableInPolyTime
          (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
            decide (q.1.2 = q.2)) eIn encBool := by fun_prop
      have hlt_ab : ComputableInPolyTime
          (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
            decide (q.1.2 < q.2)) eIn encBool :=
        ComputableInPolyTime.binary_lt' hab hbb
      have hadj_ab : ComputableInPolyTime
          (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
            q.1.1.1.1.2.adjBool (q.1.1.1.1.2.distinctVertices.getD q.1.2 0)
              (q.1.1.1.1.2.distinctVertices.getD q.2 0)) eIn encBool := by
        exact Cslib.Complexity.Graph.computableInPolyTime_adjBool.comp ((hG.prod hVa).prod hVb)
      have hlt_adj : ComputableInPolyTime
          (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
            decide (q.1.2 < q.2) && q.1.1.1.1.2.adjBool
              (q.1.1.1.1.2.distinctVertices.getD q.1.2 0)
              (q.1.1.1.1.2.distinctVertices.getD q.2 0)) eIn encBool := by
        exact (hlt_ab.ite hadj_ab (.const false)).of_enc_eq fun q => by
          congr 1; cases decide (q.1.2 < q.2) <;> rfl
      exact (heq_ij.ite heq_ab (hlt_ij.ite hlt_adj (.const true))).of_enc_eq fun q => by
        congr 1
        by_cases h1 : q.1.1.1.2 = q.1.1.2
        · simp [h1]
        · by_cases h2 : q.1.1.1.2 < q.1.1.2 <;> simp [h1, h2]
    have hcolor : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
          q.1.1.1.2 * q.1.1.1.1.1 + q.1.1.2) eIn encNat :=
      ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hib hkb) hjb
    have hsingleton : ∀ {β : Type} {encOut : β ↪ List Bool} {f : _ → β},
        ComputableInPolyTime f eIn encOut →
        ComputableInPolyTime (fun q => [f q]) eIn (encList encOut) :=
      fun {β} {encOut} {f} hf => (ComputableInPolyTime.cons encOut).comp (hf.prod (.const []))
    have hpair_vc : ComputableInPolyTime
        (fun q : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
          [(gridVID q.1.1.1.1.1 q.1.1.1.1.2.distinctVertices.length q.1.1.1.2 q.1.1.2 q.1.2 q.2,
            q.1.1.1.2 * q.1.1.1.1.1 + q.1.1.2)]) eIn (encList (encPair encNat encNat)) :=
      hsingleton ((computableInPolyTime_gridVID_comp hkb hnb hib hjb hab hbb).prod hcolor)
    exact hok.ite hpair_vc (.const [])
  -- Step 2: `hEdges` and `vEdges`
  have hhEdges : ComputableInPolyTime
      (fun p : ℕ × Cslib.Complexity.Graph =>
        (List.range p.1).flatMap fun i =>
          (List.range (p.1 - 1)).flatMap fun j =>
            (List.range p.2.distinctVertices.length).flatMap fun a =>
              (List.range p.2.distinctVertices.length).flatMap fun b₁ =>
                (List.range p.2.distinctVertices.length).map fun b₂ =>
                  (gridVID p.1 p.2.distinctVertices.length i j a b₁,
                    gridVID p.1 p.2.distinctVertices.length i (j + 1) a b₂))
      (encPair encUnary encGraph) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrange_k ?_
    refine ComputableInPolyTime.flatMapWithInput (hrange_km1.comp (ComputableInPolyTime.fst _ _)) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrange_n.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrange_n.comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) ?_
    let eH := encPair (encPair (encPair (encPair (encPair (encPair encUnary encGraph) encUnary)
      encUnary) encUnary) encUnary) encUnary
    have hP : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1)
        eH (encPair encUnary encGraph) := by fun_prop
    have hkb := hu2b ((ComputableInPolyTime.fst _ _).comp hP)
    have hnb := hu2b (hn_u.comp hP)
    have hib : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.2)
        eH encNat := hu2b (by fun_prop)
    have hjb : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
        eH encNat := hu2b (by fun_prop)
    have hab : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2)
        eH encNat := hu2b (by fun_prop)
    have hb1 : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.2)
        eH encNat := hu2b (by fun_prop)
    have hb2 : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.2)
        eH encNat := hu2b (by fun_prop)
    have hjb1 := ComputableInPolyTime.binary_add' hjb (.const 1)
    have hbody := (computableInPolyTime_gridVID_comp hkb hnb hib hjb hab hb1).prod
      (computableInPolyTime_gridVID_comp hkb hnb hib hjb1 hab hb2)
    have hlist : ComputableInPolyTime
        (fun p : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
          List.range p.1.1.1.1.2.distinctVertices.length)
        (encPair (encPair (encPair (encPair (encPair encUnary encGraph) encUnary) encUnary)
          encUnary) encUnary) (encList encUnary) :=
      hrange_n.comp ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    exact ComputableInPolyTime.mapWith hbody .id' hlist
  have hvEdges : ComputableInPolyTime
      (fun p : ℕ × Cslib.Complexity.Graph =>
        (List.range (p.1 - 1)).flatMap fun i =>
          (List.range p.1).flatMap fun j =>
            (List.range p.2.distinctVertices.length).flatMap fun a₁ =>
              (List.range p.2.distinctVertices.length).flatMap fun a₂ =>
                (List.range p.2.distinctVertices.length).map fun b =>
                  (gridVID p.1 p.2.distinctVertices.length i j a₁ b,
                    gridVID p.1 p.2.distinctVertices.length (i + 1) j a₂ b))
      (encPair encUnary encGraph) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrange_km1 ?_
    refine ComputableInPolyTime.flatMapWithInput (hrange_k.comp (ComputableInPolyTime.fst _ _)) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrange_n.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrange_n.comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) ?_
    let eV := encPair (encPair (encPair (encPair (encPair (encPair encUnary encGraph) encUnary)
      encUnary) encUnary) encUnary) encUnary
    have hP : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1)
        eV (encPair encUnary encGraph) := by fun_prop
    have hkb := hu2b ((ComputableInPolyTime.fst _ _).comp hP)
    have hnb := hu2b (hn_u.comp hP)
    have hib : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.2)
        eV encNat := hu2b (by fun_prop)
    have hjb : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
        eV encNat := hu2b (by fun_prop)
    have ha1 : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2)
        eV encNat := hu2b (by fun_prop)
    have ha2 : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.2)
        eV encNat := hu2b (by fun_prop)
    have hbb : ComputableInPolyTime
        (fun q : (((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.2)
        eV encNat := hu2b (by fun_prop)
    have hib1 := ComputableInPolyTime.binary_add' hib (.const 1)
    have hbody := (computableInPolyTime_gridVID_comp hkb hnb hib hjb ha1 hbb).prod
      (computableInPolyTime_gridVID_comp hkb hnb hib1 hjb ha2 hbb)
    have hlist : ComputableInPolyTime
        (fun p : ((((ℕ × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
          List.range p.1.1.1.1.2.distinctVertices.length)
        (encPair (encPair (encPair (encPair (encPair encUnary encGraph) encUnary) encUnary)
          encUnary) encUnary) (encList encUnary) :=
      hrange_n.comp ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    exact ComputableInPolyTime.mapWith hbody .id' hlist
  have hedges := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (hhEdges.prod hvEdges)
  exact (encColoredGraph_mk_polyTime.comp (hcvs.prod hedges)).of_enc_eq fun _ => rfl

/-- `rectGridEnc` is computable (`IsComputable`). -/
theorem isComputable_rectGridEnc : IsComputable rectGridEnc encNat encSimpleGraph := by
  have h1 : Primrec rectGridEdges := by
    have hinner : Primrec₂ (fun (k : ℕ) (p : ℕ × ℕ) =>
        (if p.2 + 1 < k then [(p.1 * k + p.2, p.1 * k + (p.2 + 1))] else []) ++
        (if p.1 + 1 < k then [(p.1 * k + p.2, (p.1 + 1) * k + p.2)] else [])) := by
      have hi : Primrec (fun q : ℕ × (ℕ × ℕ) => q.2.1) := Primrec.fst.comp Primrec.snd
      have hj : Primrec (fun q : ℕ × (ℕ × ℕ) => q.2.2) := Primrec.snd.comp Primrec.snd
      have hk : Primrec (fun q : ℕ × (ℕ × ℕ) => q.1) := Primrec.fst
      have hv : Primrec (fun q : ℕ × (ℕ × ℕ) => q.2.1 * q.1 + q.2.2) :=
        Primrec.nat_add.comp (Primrec.nat_mul.comp hi hk) hj
      have hright : Primrec (fun q : ℕ × (ℕ × ℕ) => q.2.1 * q.1 + (q.2.2 + 1)) :=
        Primrec.nat_add.comp (Primrec.nat_mul.comp hi hk) (Primrec.succ.comp hj)
      have hdown : Primrec (fun q : ℕ × (ℕ × ℕ) => (q.2.1 + 1) * q.1 + q.2.2) :=
        Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.succ.comp hi) hk) hj
      have hA := Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp hj) hk)
        (Primrec.list_cons.comp (Primrec.pair hv hright) (Primrec.const [])) (Primrec.const [])
      have hB := Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp hi) hk)
        (Primrec.list_cons.comp (Primrec.pair hv hdown) (Primrec.const [])) (Primrec.const [])
      exact (Primrec.list_append.comp hA hB).to₂
    have hrow : Primrec₂ (fun (k : ℕ) (i : ℕ) =>
        (List.range k).flatMap fun j =>
          (if j + 1 < k then [(i * k + j, i * k + (j + 1))] else []) ++
          (if i + 1 < k then [(i * k + j, (i + 1) * k + j)] else [])) :=
      Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
        (hinner.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    exact Primrec.list_flatMap Primrec.list_range hrow
  have hrec : Primrec rectGridEnc := Primrec.pair (Primrec.nat_mul.comp Primrec.id Primrec.id) h1
  exact isComputable_of_computable_enc
    ((primrec_encPair primrec_encNat (primrec_encList (primrec_encPair primrec_encNat
      primrec_encNat))).comp hrec).to_comp

/-- **Curticapean (2015) Lemma 5.7**: `#ParClique` parsimoniously reduces to
`#ParColSub(gridClass)`. -/
theorem parsimonious_parClique_to_gridColSub :
    ParsimoniousParamReducible parCliqueCount (parColSub gridClass)
      (encPair encNat encGraph) (encColSubInst gridClass) Prod.fst colSubParam := by
  let red : ℕ × Cslib.Complexity.Graph → ColSubInst gridClass :=
    fun p => ⟨(rectGridEnc p.1, gridCliqueGadget p.1 p.2), ⟨p.1, rfl⟩⟩
  have h1 : IsCountingFPT (fun p : ℕ × Cslib.Complexity.Graph => rectGridEnc p.1)
      (encPair encNat encGraph) encSimpleGraph Prod.fst :=
    IsCountingFPT.of_computable_on_param (ComputableInPolyTime.fst encNat encGraph)
      isComputable_rectGridEnc
  have h2 : IsCountingFPT (fun p : ℕ × Cslib.Complexity.Graph => gridCliqueGadget p.1 p.2)
      (encPair encNat encGraph) encColoredGraph Prod.fst := by
    have hu : IsCountingFPT (fun p : ℕ × Cslib.Complexity.Graph => (p.1, p.2))
        (encPair encNat encGraph) (encPair encUnary encGraph) Prod.fst :=
      (IsCountingFPT.of_computable_on_param (ComputableInPolyTime.fst encNat encGraph)
        (isComputable_of_computable_enc computable_encUnary)).prod
        (IsCountingFPT.of_polyTime (ComputableInPolyTime.snd encNat encGraph) Prod.fst)
    exact (IsCountingFPT.of_polyTime computableInPolyTime_gridCliqueGadget_unary Prod.fst).comp
      hu ComputableInPolyTime.id'.isComputable (fun _ => le_rfl)
  have hred_fpt : IsCountingFPT red (encPair encNat encGraph)
    (encColSubInst gridClass) Prod.fst := by
    obtain ⟨F, c, hF, hO⟩ := h1.prod h2
    exact ⟨F, c, hF, hO.of_enc_eq fun p => encColSubInst_apply gridClass (red p)⟩
  refine ⟨red, fun k => k * k, hred_fpt,
    isComputable_of_computable_enc (computable_encNat.comp
      (Primrec.nat_mul.comp Primrec.id Primrec.id).to_comp),
    fun p => le_rfl, fun p => by
      rw [parColSub_eq]; exact (encColSubCount_gridCliqueGadget p.1 p.2).symm⟩

end GridCliqueGadget

end Papers.arxiv_2407_07051
