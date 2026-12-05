module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MurphyKate Montee,
   "Finding Fibonacci in the Hyperbolic Plane", arXiv:2404.04389 (v1),
   https://arxiv.org/abs/2404.04389v1. Original paper copyright (c) 2024 MurphyKate Montee,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2404_04389.HyperbolicComplex

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Triangle Distinctness and Edge-Incident Classification in $X_7$

This module proves injectivity and cross-family disjointness of the generating triangles of `X7`,
introduces `shellParent` and `x7RingInnerTri`, and classifies all triangles incident to ring and
radial edges of `X7`.

## Main declarations

- `Papers.arxiv_2404_04389.shellParent`: the unique parent index on shell `k` of a vertex
  `j : Fin (shellLen (k + 1))`.
- `Papers.arxiv_2404_04389.centerTri_inj`, `Papers.arxiv_2404_04389.bridgeTri_inj`:
  injectivity of the central and bridge triangle families.
- `Papers.arxiv_2404_04389.x7RingInnerTri`,
  `Papers.arxiv_2404_04389.mem_triangles_X7_of_shell_succ_edge`,
  `Papers.arxiv_2404_04389.mem_triangles_X7_of_radial_edge`: classification of triangles of `X7`
  incident to ring edges and radial edges.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`), Sections 1–2
(lines 67–75, 122–137).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04389

open Finset Set

/-! ### 1. Cyclic `Fin` Helpers and `shellParent` -/

private lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    (a + 1).1 = (a.1 + 1) % n := by
  have h1 : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt hn
  rw [Fin.val_add, h1]

/-- In `Fin n` with `2 ≤ n`, `a ≠ a + 1`. -/
theorem fin_ne_add_one_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) : a ≠ a + 1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [fin_val_add_one hn] at hv
  by_cases ha : a.1 + 1 = n
  · rw [ha, Nat.mod_self] at hv; omega
  · have hlt : a.1 + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at hv; omega

/-- In `Fin n` with `2 ≤ n`, `a ≠ a - 1`. -/
theorem fin_ne_sub_one_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) : a ≠ a - 1 := by
  intro h
  exact fin_ne_add_one_of_two_le hn (a - 1) (by rw [sub_add_cancel]; exact h.symm)

/-- In `Fin n` with `3 ≤ n`, consecutive pairs `{a, a + 1}` uniquely determine `a`. -/
theorem fin_eq_of_pair_succ_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a b : Fin n}
    (h : ({a, a + 1} : Finset (Fin n)) = {b, b + 1}) : a = b := by
  have h1 : a ∈ ({b, b + 1} : Finset (Fin n)) := h ▸ Finset.mem_insert_self a {a + 1}
  have h2 : a + 1 ∈ ({b, b + 1} : Finset (Fin n)) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (a + 1))
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl
  · rfl
  · rcases h2 with hba | hbb
    · exfalso
      have hv := congrArg Fin.val hba
      rw [fin_val_add_one (by omega), fin_val_add_one (by omega)] at hv
      by_cases hb1 : b.1 + 1 = n
      · rw [hb1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hlt1 : b.1 + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt1] at hv
        by_cases hb2 : b.1 + 1 + 1 = n
        · rw [hb2, Nat.mod_self] at hv; omega
        · have hlt2 : b.1 + 1 + 1 < n := by omega
          rw [Nat.mod_eq_of_lt hlt2] at hv; omega
    · exfalso
      exact fin_ne_add_one_of_two_le (by omega) (b + 1) hbb.symm

/-- If `{a, a + 1} ⊆ {b, b + 1}` in `Fin n` (`3 ≤ n`), then `a = b`. -/
theorem eq_of_mem_pair_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a b : Fin n}
    (ha : a ∈ ({b, b + 1} : Finset (Fin n)))
    (ha1 : a + 1 ∈ ({b, b + 1} : Finset (Fin n))) : a = b := by
  have hsub : ({a, a + 1} : Finset (Fin n)) ⊆ {b, b + 1} :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr ha1⟩
  have hc1 : ({a, a + 1} : Finset (Fin n)).card = 2 :=
    Finset.card_pair (fin_ne_add_one_of_two_le (by omega) a)
  have hc2 : ({b, b + 1} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  exact fin_eq_of_pair_succ_eq hn (Finset.eq_of_subset_of_card_le hsub (by omega))

/-- Every `2`-element subset of `{a, b, c}` is `{a, b}`, `{a, c}`, or `{b, c}`. -/
theorem subset_triple_card_two {α : Type*} [DecidableEq α] {a b c : α} {ρ : Finset α}
    (hsub : ρ ⊆ {a, b, c}) (hcard : ρ.card = 2) :
    ρ = {a, b} ∨ ρ = {a, c} ∨ ρ = {b, c} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  have hx := hsub (Finset.mem_insert_self x {y})
  have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl) | exact Or.inl (Finset.pair_comm _ _)
    | exact Or.inr (Or.inl (Finset.pair_comm _ _)) | exact Or.inr (Or.inr (Finset.pair_comm _ _))

/-- Adding `1` to `m` inside `Fin (shellLen (k + 1))` when `m + 1 < shellLen (k + 1)`. -/
theorem fin_mk_add_one_eq {k m : ℕ} (hm : m + 1 < shellLen (k + 1)) :
    (⟨m, by omega⟩ : Fin (shellLen (k + 1))) + 1 = ⟨m + 1, hm⟩ := by
  ext; dsimp
  rw [fin_val_add_one (by have := fourteen_le_shellLen_succ k; omega)]
  exact Nat.mod_eq_of_lt hm

/-- The unique parent on shell `k` owning vertex `j` on shell `k + 1`. -/
noncomputable def shellParent (k : ℕ) (j : Fin (shellLen (k + 1))) : Fin (shellLen k) :=
  (exists_unique_parentOf k j).choose

theorem shellParent_spec (k : ℕ) (j : Fin (shellLen (k + 1))) :
    childStart k (shellParent k j).1 ≤ j.1 ∧ j.1 < childStart k ((shellParent k j).1 + 1) :=
  (exists_unique_parentOf k j).choose_spec.1

theorem shellParent_eq_iff (k : ℕ) (j : Fin (shellLen (k + 1))) (i : Fin (shellLen k)) :
    shellParent k j = i ↔ childStart k i.1 ≤ j.1 ∧ j.1 < childStart k (i.1 + 1) :=
  ⟨fun h ↦ h ▸ shellParent_spec k j,
   fun h ↦ ((exists_unique_parentOf k j).choose_spec.2 i h).symm⟩

theorem shellParent_rightBridge (k : ℕ) (i : Fin (shellLen k)) :
    shellParent k (rightBridge k i) = i := by
  rw [shellParent_eq_iff, rightBridge_val, childStart_succ k i.2]
  have h2 := two_le_stepLen (shellColor k i)
  change childStart k i.1 ≤ childStart k i.1 + stepLen (shellColor k i) - 1 ∧
    childStart k i.1 + stepLen (shellColor k i) - 1 <
      childStart k i.1 + stepLen (shellColor k i)
  omega

theorem shellParent_childStart (k : ℕ) (i : Fin (shellLen k)) :
    shellParent k ⟨childStart k i.1, childStart_lt_shellLen k i⟩ = i := by
  rw [shellParent_eq_iff, childStart_succ k i.2]
  have h2 := two_le_stepLen (shellColor k i)
  exact ⟨le_rfl, by change childStart k i.1 < childStart k i.1 + stepLen (shellColor k i); omega⟩

theorem shellParent_childStart_add_one (k : ℕ) (i : Fin (shellLen k)) :
    shellParent k ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ = i := by
  rw [shellParent_eq_iff, childStart_succ k i.2]
  have h2 := two_le_stepLen (shellColor k i)
  change childStart k i.1 ≤ childStart k i.1 + 1 ∧
    childStart k i.1 + 1 < childStart k i.1 + stepLen (shellColor k i)
  omega

theorem childStart_eq_of_childStart_eq {k : ℕ} {i₁ i₂ : Fin (shellLen k)}
    (h : childStart k i₁.1 = childStart k i₂.1) : i₁ = i₂ := by
  have h1 := shellParent_childStart k i₁
  have h2 := shellParent_childStart k i₂
  have hfin : (⟨childStart k i₁.1, childStart_lt_shellLen k i₁⟩ : Fin (shellLen (k + 1))) =
      ⟨childStart k i₂.1, childStart_lt_shellLen k i₂⟩ := Fin.ext h
  rw [hfin] at h1
  exact h1.symm.trans h2

theorem childStart_ne_childStart_add_one {k : ℕ} {i₁ i₂ : Fin (shellLen k)}
    (h : childStart k i₁.1 = childStart k i₂.1 + 1) : False := by
  have h1 := shellParent_childStart k i₁
  have h2 := shellParent_childStart_add_one k i₂
  have hfin : (⟨childStart k i₁.1, childStart_lt_shellLen k i₁⟩ : Fin (shellLen (k + 1))) =
      ⟨childStart k i₂.1 + 1, childStart_add_one_lt_shellLen k i₂⟩ := Fin.ext h
  rw [hfin] at h1
  have heq : i₁ = i₂ := h1.symm.trans h2
  rw [heq] at h; omega

theorem eq_rightBridge_of_shellColor_eq_false {k : ℕ} {j : Fin (shellLen (k + 1))}
    (hf : shellColor (k + 1) j = false) :
    j = rightBridge k (shellParent k j) := by
  obtain ⟨i, hi⟩ := (shellColor_eq_false_iff_exists_rightBridge k j).mp hf
  rw [hi, shellParent_rightBridge]

/-- If `j` on shell `k + 1` is not yellow (`false`) and not `childStart k (shellParent k j)`,
then its parent is blue (`shellColor k (shellParent k j) = true`) and `j` is the middle child. -/
theorem shellParent_blue_and_middle_of_ne {k : ℕ} {j : Fin (shellLen (k + 1))}
    (hnt : shellColor (k + 1) j ≠ false) (hne : j.1 ≠ childStart k (shellParent k j).1) :
    shellColor k (shellParent k j) = true ∧
      j = ⟨childStart k (shellParent k j).1 + 1,
        childStart_add_one_lt_shellLen k (shellParent k j)⟩ := by
  set i := shellParent k j
  have hspec := shellParent_spec k j
  have hlo : childStart k i.1 ≤ j.1 := hspec.1
  have hhi : j.1 < childStart k (i.1 + 1) := hspec.2
  rw [childStart_succ k i.2] at hhi
  change j.1 < childStart k i.1 + stepLen (shellColor k i) at hhi
  cases hc : shellColor k i
  · exfalso
    rw [hc, stepLen_false] at hhi
    rcases (by omega : j.1 = childStart k i.1 ∨ j.1 = childStart k i.1 + 1) with h0 | h1
    · exact hne h0
    · have hjr : j = rightBridge k i := by
        ext; rw [rightBridge_val, hc, stepLen_false]; exact h1
      exact hnt (hjr ▸ shellColor_rightBridge_eq_false k i)
  · refine ⟨rfl, Fin.ext ?_⟩
    rw [hc, stepLen_true] at hhi
    rcases (by omega : j.1 = childStart k i.1 ∨ j.1 = childStart k i.1 + 1 ∨
        j.1 = childStart k i.1 + 2) with h0 | h1 | h2
    · exact absurd h0 hne
    · exact h1
    · exfalso
      have hjr : j = rightBridge k i := by
        ext; rw [rightBridge_val, hc, stepLen_true]; exact h2
      exact hnt (hjr ▸ shellColor_rightBridge_eq_false k i)

/-! ### 2. Triangle Radius Bounds, Level Membership, and Injectivity -/

theorem shell_ne_of_ne {k : ℕ} {i j : Fin (shellLen k)} (h : i ≠ j) :
    X7Vertex.shell k i ≠ X7Vertex.shell k j := fun h' ↦
  h (eq_of_heq (X7Vertex.shell.inj h').2)

theorem mem_centerTri_radius {i : Fin (shellLen 0)} {v : X7Vertex} (hv : v ∈ centerTri i) :
    v = .center ∨ v.radius = 1 := by
  rw [centerTri_def] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> [left; right; right] <;> rfl

theorem mem_bridgeTri_radius {k : ℕ} {i : Fin (shellLen k)} {v : X7Vertex}
    (hv : v ∈ bridgeTri k i) : v.radius = k + 1 ∨ v.radius = k + 2 := by
  rw [bridgeTri_def] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> [left; left; right] <;> rfl

theorem mem_fanTri1_radius {k : ℕ} {i : Fin (shellLen k)} {v : X7Vertex}
    (hv : v ∈ fanTri1 k i) : v.radius = k + 1 ∨ v.radius = k + 2 := by
  rw [fanTri1_def] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> [left; right; right] <;> rfl

theorem mem_fanTri2_radius {k : ℕ} {i : Fin (shellLen k)} {v : X7Vertex}
    (hv : v ∈ fanTri2 k i) : v.radius = k + 1 ∨ v.radius = k + 2 := by
  rw [fanTri2_def] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> [left; right; right] <;> rfl

theorem mem_fanTri3_radius {k : ℕ} {i : Fin (shellLen k)} {hb : shellColor k i = true}
    {v : X7Vertex} (hv : v ∈ fanTri3 k i hb) : v.radius = k + 1 ∨ v.radius = k + 2 := by
  rw [fanTri3_def] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> [left; right; right] <;> rfl

theorem shell_level_mem_bridgeTri {k m : ℕ} {i : Fin (shellLen k)} {j : Fin (shellLen m)}
    (h : X7Vertex.shell m j ∈ bridgeTri k i) :
    (m = k ∧ (HEq j i ∨ HEq j (i + 1))) ∨ (m = k + 1 ∧ HEq j (rightBridge k i)) := by
  rw [bridgeTri_def] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h1 | h1 | h1
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inl ⟨rfl, Or.inl hj⟩
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inl ⟨rfl, Or.inr hj⟩
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inr ⟨rfl, hj⟩

theorem shell_level_mem_fanTri1 {k m : ℕ} {i : Fin (shellLen k)} {j : Fin (shellLen m)}
    (h : X7Vertex.shell m j ∈ fanTri1 k i) :
    (m = k ∧ HEq j i) ∨
      (m = k + 1 ∧ (HEq j (leftBridge k i) ∨
        HEq j (⟨childStart k i.1, childStart_lt_shellLen k i⟩ : Fin (shellLen (k + 1))))) := by
  rw [fanTri1_def] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h1 | h1 | h1
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inl ⟨rfl, hj⟩
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inr ⟨rfl, Or.inl hj⟩
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inr ⟨rfl, Or.inr hj⟩

theorem shell_level_mem_fanTri2 {k m : ℕ} {i : Fin (shellLen k)} {j : Fin (shellLen m)}
    (h : X7Vertex.shell m j ∈ fanTri2 k i) :
    (m = k ∧ HEq j i) ∨
      (m = k + 1 ∧
        (HEq j (⟨childStart k i.1, childStart_lt_shellLen k i⟩ : Fin (shellLen (k + 1))) ∨
         HEq j (⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ :
           Fin (shellLen (k + 1))))) := by
  rw [fanTri2_def] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h1 | h1 | h1
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inl ⟨rfl, hj⟩
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inr ⟨rfl, Or.inl hj⟩
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inr ⟨rfl, Or.inr hj⟩

theorem shell_level_mem_fanTri3 {k m : ℕ} {i : Fin (shellLen k)}
    {hb : shellColor k i = true} {j : Fin (shellLen m)}
    (h : X7Vertex.shell m j ∈ fanTri3 k i hb) :
    (m = k ∧ HEq j i) ∨
      (m = k + 1 ∧
        (HEq j (⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ :
           Fin (shellLen (k + 1))) ∨
         HEq j (⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hb⟩ :
           Fin (shellLen (k + 1))))) := by
  rw [fanTri3_def] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h1 | h1 | h1
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inl ⟨rfl, hj⟩
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inr ⟨rfl, Or.inl hj⟩
  · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; exact Or.inr ⟨rfl, Or.inr hj⟩

/-- Injectivity of `centerTri`. -/
theorem centerTri_inj : Function.Injective centerTri := fun i j h ↦ by
  have hm : ∀ a : Fin (shellLen 0), X7Vertex.shell 0 a ∈ centerTri i →
      a ∈ ({j, j + 1} : Finset (Fin (shellLen 0))) := fun a ha ↦ by
    have hm' : X7Vertex.shell 0 a ∈ centerTri j := h ▸ ha
    rw [centerTri_def] at hm'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
    rcases hm' with h1 | h1 | h1
    · cases h1
    · rw [eq_of_heq (X7Vertex.shell.inj h1).2]; exact Finset.mem_insert_self _ _
    · rw [eq_of_heq (X7Vertex.shell.inj h1).2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact eq_of_mem_pair_succ (by decide)
    (hm i (by rw [centerTri_def]; simp)) (hm (i + 1) (by rw [centerTri_def]; simp))

/-- Injectivity of `bridgeTri` in `(k, i)`. -/
theorem bridgeTri_inj {k₁ k₂ : ℕ} {i₁ : Fin (shellLen k₁)} {i₂ : Fin (shellLen k₂)}
    (h : bridgeTri k₁ i₁ = bridgeTri k₂ i₂) : k₁ = k₂ ∧ HEq i₁ i₂ := by
  have h1 := shell_level_mem_bridgeTri (h ▸ (by rw [bridgeTri_def]; simp :
    X7Vertex.shell k₁ i₁ ∈ bridgeTri k₁ i₁))
  have h2 := shell_level_mem_bridgeTri (h.symm ▸ (by rw [bridgeTri_def]; simp :
    X7Vertex.shell k₂ i₂ ∈ bridgeTri k₂ i₂))
  have hk : k₁ = k₂ := by omega
  subst hk
  refine ⟨rfl, heq_of_eq ?_⟩
  have ha := shell_level_mem_bridgeTri (h ▸ (by rw [bridgeTri_def]; simp :
    X7Vertex.shell k₁ i₁ ∈ bridgeTri k₁ i₁))
  have hb := shell_level_mem_bridgeTri (h ▸ (by rw [bridgeTri_def]; simp :
    X7Vertex.shell k₁ (i₁ + 1) ∈ bridgeTri k₁ i₁))
  rcases ha with ⟨_, ha1 | ha1⟩ | ⟨hbad, _⟩
  · rcases hb with ⟨_, hb1 | hb1⟩ | ⟨hbad, _⟩
    · exact eq_of_mem_pair_succ (by have := seven_le_shellLen k₁; omega)
        (by simp [eq_of_heq ha1]) (by simp [eq_of_heq hb1])
    · exact eq_of_mem_pair_succ (by have := seven_le_shellLen k₁; omega)
        (by simp [eq_of_heq ha1]) (by simp [eq_of_heq hb1])
    · omega
  · rcases hb with ⟨_, hb1 | hb1⟩ | ⟨hbad, _⟩
    · exact eq_of_mem_pair_succ (by have := seven_le_shellLen k₁; omega)
        (by simp [eq_of_heq ha1]) (by simp [eq_of_heq hb1])
    · exact eq_of_mem_pair_succ (by have := seven_le_shellLen k₁; omega)
        (by simp [eq_of_heq ha1]) (by simp [eq_of_heq hb1])
    · omega
  · omega

/-- Any two fan triangles with the same parent form agree in `(k, i)`. -/
theorem fanTri_unique_parent {k₁ k₂ : ℕ} {i₁ : Fin (shellLen k₁)} {i₂ : Fin (shellLen k₂)}
    {T₁ T₂ : Finset X7Vertex}
    (h1 : ∀ v ∈ T₁, v = .shell k₁ i₁ ∨ v.radius = k₁ + 2) (h1m : X7Vertex.shell k₁ i₁ ∈ T₁)
    (h2 : ∀ v ∈ T₂, v = .shell k₂ i₂ ∨ v.radius = k₂ + 2) (h2m : X7Vertex.shell k₂ i₂ ∈ T₂)
    (heq : T₁ = T₂) : k₁ = k₂ ∧ HEq i₁ i₂ := by
  have ha := h2 _ (heq ▸ h1m)
  have hb := h1 _ (heq.symm ▸ h2m)
  rcases ha with ha | ha
  · obtain ⟨rfl, hi⟩ := X7Vertex.shell.inj ha; exact ⟨rfl, hi⟩
  · rcases hb with hb | hb
    · obtain ⟨rfl, hi⟩ := X7Vertex.shell.inj hb; exact ⟨rfl, hi.symm⟩
    · simp at ha hb; omega

/-- No fan triangle equals any bridge triangle. -/
theorem fanTri_ne_bridgeTri {k₁ k₂ : ℕ} {i₁ : Fin (shellLen k₁)} {i₂ : Fin (shellLen k₂)}
    {T : Finset X7Vertex}
    (hT : ∀ v ∈ T, v = .shell k₁ i₁ ∨ v.radius = k₁ + 2)
    (h1m : X7Vertex.shell k₁ i₁ ∈ T) {u : X7Vertex} (hu : u ∈ T) (hur : u.radius = k₁ + 2)
    (heq : T = bridgeTri k₂ i₂) : False := by
  have hk1 := mem_bridgeTri_radius (heq ▸ h1m)
  have hk2 := mem_bridgeTri_radius (heq ▸ hu)
  have hkk : k₁ = k₂ := by
    have hr1 : (X7Vertex.shell k₁ i₁).radius = k₁ + 1 := rfl
    omega
  subst hkk
  have h1 := hT (.shell k₁ i₂) (heq ▸ (by rw [bridgeTri_def]; simp))
  have h2 := hT (.shell k₁ (i₂ + 1)) (heq ▸ (by rw [bridgeTri_def]; simp))
  have hne : X7Vertex.shell k₁ i₂ ≠ X7Vertex.shell k₁ (i₂ + 1) :=
    shell_ne_of_ne (fin_ne_add_one_of_two_le (by have := seven_le_shellLen k₁; omega) i₂)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hne (h1.trans h2.symm)
  · simp at h1 h2
  · simp at h1 h2
  · have : (X7Vertex.shell k₁ i₂).radius = k₁ + 1 := rfl
    omega

theorem fanTri1_ne_fanTri2 {k₁ k₂ : ℕ} {i₁ : Fin (shellLen k₁)} {i₂ : Fin (shellLen k₂)} :
    fanTri1 k₁ i₁ ≠ fanTri2 k₂ i₂ := fun h ↦ by
  obtain ⟨rfl, hi⟩ := fanTri_unique_parent (fun _ hv ↦ by
    rcases (Finset.mem_insert.mp (fanTri1_def k₁ i₁ ▸ hv)) with rfl | hv
    · left; rfl
    · rcases Finset.mem_insert.mp hv with rfl | hv <;> [right; right] <;>
        [rfl; (have hv' := Finset.mem_singleton.mp hv; rw [hv']; rfl)])
    (by rw [fanTri1_def]; simp)
    (fun _ hv ↦ by
      rcases (Finset.mem_insert.mp (fanTri2_def k₂ i₂ ▸ hv)) with rfl | hv
      · left; rfl
      · rcases Finset.mem_insert.mp hv with rfl | hv <;> [right; right] <;>
          [rfl; (have hv' := Finset.mem_singleton.mp hv; rw [hv']; rfl)])
    (by rw [fanTri2_def]; simp) h
  obtain rfl := eq_of_heq hi
  have hmem : X7Vertex.shell (k₁ + 1) (leftBridge k₁ i₁) ∈ fanTri2 k₁ i₁ :=
    h ▸ (by rw [fanTri1_def]; simp)
  rcases shell_level_mem_fanTri2 hmem with ⟨hbad, _⟩ | ⟨_, hc | hc⟩
  · omega
  · have := shellColor_leftBridge_eq_false k₁ i₁
    rw [eq_of_heq hc, shellColor_childStart_eq_true] at this; cases this
  · have hval := congrArg Fin.val (eq_of_heq hc)
    rw [leftBridge_val] at hval
    have hc1val :
        (⟨childStart k₁ i₁.1 + 1, childStart_add_one_lt_shellLen k₁ i₁⟩ :
          Fin (shellLen (k₁ + 1))).1 = childStart k₁ i₁.1 + 1 := rfl
    rw [hc1val] at hval
    have h14 := fourteen_le_shellLen_succ k₁
    have hcl := childStart_lt_shellLen k₁ i₁
    have hc1 := childStart_add_one_lt_shellLen k₁ i₁
    by_cases hc0 : childStart k₁ i₁.1 = 0
    · rw [hc0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · have hmod : (childStart k₁ i₁.1 + shellLen (k₁ + 1) - 1) % shellLen (k₁ + 1) =
          childStart k₁ i₁.1 - 1 := by
        have heq : childStart k₁ i₁.1 + shellLen (k₁ + 1) - 1 =
            (childStart k₁ i₁.1 - 1) + shellLen (k₁ + 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval; omega

theorem fanTri1_ne_fanTri3 {k₁ k₂ : ℕ} {i₁ : Fin (shellLen k₁)} {i₂ : Fin (shellLen k₂)}
    {hb : shellColor k₂ i₂ = true} : fanTri1 k₁ i₁ ≠ fanTri3 k₂ i₂ hb := fun h ↦ by
  obtain ⟨rfl, hi⟩ := fanTri_unique_parent (fun _ hv ↦ by
    rcases (Finset.mem_insert.mp (fanTri1_def k₁ i₁ ▸ hv)) with rfl | hv
    · left; rfl
    · rcases Finset.mem_insert.mp hv with rfl | hv <;> [right; right] <;>
        [rfl; (have hv' := Finset.mem_singleton.mp hv; rw [hv']; rfl)])
    (by rw [fanTri1_def]; simp)
    (fun _ hv ↦ by
      rcases (Finset.mem_insert.mp (fanTri3_def k₂ i₂ hb ▸ hv)) with rfl | hv
      · left; rfl
      · rcases Finset.mem_insert.mp hv with rfl | hv <;> [right; right] <;>
          [rfl; (have hv' := Finset.mem_singleton.mp hv; rw [hv']; rfl)])
    (by rw [fanTri3_def]; simp) h
  obtain rfl := eq_of_heq hi
  have hmem : X7Vertex.shell (k₁ + 1) ⟨childStart k₁ i₁.1, childStart_lt_shellLen k₁ i₁⟩ ∈
      fanTri3 k₁ i₁ hb := h ▸ (by rw [fanTri1_def]; simp)
  rcases shell_level_mem_fanTri3 hmem with ⟨hbad, _⟩ | ⟨_, hc | hc⟩
  · omega
  · have := congrArg Fin.val (eq_of_heq hc); dsimp at this; omega
  · have := congrArg Fin.val (eq_of_heq hc); dsimp at this; omega

theorem fanTri2_ne_fanTri3 {k₁ k₂ : ℕ} {i₁ : Fin (shellLen k₁)} {i₂ : Fin (shellLen k₂)}
    {hb : shellColor k₂ i₂ = true} : fanTri2 k₁ i₁ ≠ fanTri3 k₂ i₂ hb := fun h ↦ by
  obtain ⟨rfl, hi⟩ := fanTri_unique_parent (fun _ hv ↦ by
    rcases (Finset.mem_insert.mp (fanTri2_def k₁ i₁ ▸ hv)) with rfl | hv
    · left; rfl
    · rcases Finset.mem_insert.mp hv with rfl | hv <;> [right; right] <;>
        [rfl; (have hv' := Finset.mem_singleton.mp hv; rw [hv']; rfl)])
    (by rw [fanTri2_def]; simp)
    (fun _ hv ↦ by
      rcases (Finset.mem_insert.mp (fanTri3_def k₂ i₂ hb ▸ hv)) with rfl | hv
      · left; rfl
      · rcases Finset.mem_insert.mp hv with rfl | hv <;> [right; right] <;>
          [rfl; (have hv' := Finset.mem_singleton.mp hv; rw [hv']; rfl)])
    (by rw [fanTri3_def]; simp) h
  obtain rfl := eq_of_heq hi
  have hmem : X7Vertex.shell (k₁ + 1) ⟨childStart k₁ i₁.1, childStart_lt_shellLen k₁ i₁⟩ ∈
      fanTri3 k₁ i₁ hb := h ▸ (by rw [fanTri2_def]; simp)
  rcases shell_level_mem_fanTri3 hmem with ⟨hbad, _⟩ | ⟨_, hc | hc⟩
  · omega
  · have := congrArg Fin.val (eq_of_heq hc); dsimp at this; omega
  · have := congrArg Fin.val (eq_of_heq hc); dsimp at this; omega

private lemma mem_fanTri1_cases {k : ℕ} {i : Fin (shellLen k)} {v : X7Vertex}
    (hv : v ∈ fanTri1 k i) : v = .shell k i ∨ v.radius = k + 2 := by
  rw [fanTri1_def] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> [left; right; right] <;> rfl

private lemma mem_fanTri2_cases {k : ℕ} {i : Fin (shellLen k)} {v : X7Vertex}
    (hv : v ∈ fanTri2 k i) : v = .shell k i ∨ v.radius = k + 2 := by
  rw [fanTri2_def] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> [left; right; right] <;> rfl

private lemma mem_fanTri3_cases {k : ℕ} {i : Fin (shellLen k)} {hb : shellColor k i = true}
    {v : X7Vertex} (hv : v ∈ fanTri3 k i hb) : v = .shell k i ∨ v.radius = k + 2 := by
  rw [fanTri3_def] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> [left; right; right] <;> rfl

theorem fanTri1_ne_bridgeTri {k₁ k₂ : ℕ} {i₁ : Fin (shellLen k₁)} {i₂ : Fin (shellLen k₂)} :
    fanTri1 k₁ i₁ ≠ bridgeTri k₂ i₂ := fun h ↦
  fanTri_ne_bridgeTri (fun _ hv ↦ mem_fanTri1_cases hv) (by rw [fanTri1_def]; simp)
    (by rw [fanTri1_def]; simp : X7Vertex.shell (k₁ + 1) (leftBridge k₁ i₁) ∈ fanTri1 k₁ i₁)
    rfl h

theorem fanTri2_ne_bridgeTri {k₁ k₂ : ℕ} {i₁ : Fin (shellLen k₁)} {i₂ : Fin (shellLen k₂)} :
    fanTri2 k₁ i₁ ≠ bridgeTri k₂ i₂ := fun h ↦
  fanTri_ne_bridgeTri (fun _ hv ↦ mem_fanTri2_cases hv) (by rw [fanTri2_def]; simp)
    (by rw [fanTri2_def]; simp :
      X7Vertex.shell (k₁ + 1) ⟨childStart k₁ i₁.1, childStart_lt_shellLen k₁ i₁⟩ ∈
        fanTri2 k₁ i₁)
    rfl h

theorem fanTri3_ne_bridgeTri {k₁ k₂ : ℕ} {i₁ : Fin (shellLen k₁)} {i₂ : Fin (shellLen k₂)}
    {hb : shellColor k₁ i₁ = true} : fanTri3 k₁ i₁ hb ≠ bridgeTri k₂ i₂ := fun h ↦
  fanTri_ne_bridgeTri (fun _ hv ↦ mem_fanTri3_cases hv) (by rw [fanTri3_def]; simp)
    (by rw [fanTri3_def]; simp :
      X7Vertex.shell (k₁ + 1) ⟨childStart k₁ i₁.1 + 1, childStart_add_one_lt_shellLen k₁ i₁⟩ ∈
        fanTri3 k₁ i₁ hb)
    rfl h

theorem fanTri1_inj_right {k : ℕ} {i₁ i₂ : Fin (shellLen k)}
    (h : fanTri1 k i₁ = fanTri1 k i₂) : i₁ = i₂ :=
  eq_of_heq (fanTri_unique_parent (fun _ hv ↦ mem_fanTri1_cases hv) (by rw [fanTri1_def]; simp)
    (fun _ hv ↦ mem_fanTri1_cases hv) (by rw [fanTri1_def]; simp) h).2

theorem fanTri2_inj_right {k : ℕ} {i₁ i₂ : Fin (shellLen k)}
    (h : fanTri2 k i₁ = fanTri2 k i₂) : i₁ = i₂ :=
  eq_of_heq (fanTri_unique_parent (fun _ hv ↦ mem_fanTri2_cases hv) (by rw [fanTri2_def]; simp)
    (fun _ hv ↦ mem_fanTri2_cases hv) (by rw [fanTri2_def]; simp) h).2

theorem fanTri3_inj_right {k : ℕ} {i₁ i₂ : Fin (shellLen k)}
    {hb₁ : shellColor k i₁ = true} {hb₂ : shellColor k i₂ = true}
    (h : fanTri3 k i₁ hb₁ = fanTri3 k i₂ hb₂) : i₁ = i₂ :=
  eq_of_heq (fanTri_unique_parent (fun _ hv ↦ mem_fanTri3_cases hv) (by rw [fanTri3_def]; simp)
    (fun _ hv ↦ mem_fanTri3_cases hv) (by rw [fanTri3_def]; simp) h).2

theorem fanTri1_ne_fanTri2_same {k : ℕ} {i₁ i₂ : Fin (shellLen k)} :
    fanTri1 k i₁ ≠ fanTri2 k i₂ := fanTri1_ne_fanTri2

theorem fanTri1_ne_fanTri3_same {k : ℕ} {i₁ i₂ : Fin (shellLen k)}
    {hb : shellColor k i₂ = true} : fanTri1 k i₁ ≠ fanTri3 k i₂ hb := fanTri1_ne_fanTri3

theorem fanTri2_ne_fanTri3_same {k : ℕ} {i₁ i₂ : Fin (shellLen k)}
    {hb : shellColor k i₂ = true} : fanTri2 k i₁ ≠ fanTri3 k i₂ hb := fanTri2_ne_fanTri3

/-! ### 3. Ring-Edge Inner Triangles and Edge Classification -/

/-- The unique triangle between shell `k` and shell `k + 1` incident to the ring edge
`{.shell (k + 1) j, .shell (k + 1) (j + 1)}`. -/
noncomputable def x7RingInnerTri (k : ℕ) (j : Fin (shellLen (k + 1))) : Finset X7Vertex :=
  if h1 : shellColor (k + 1) j = false then
    fanTri1 k (shellParent k j + 1)
  else if h2 : j.1 = childStart k (shellParent k j).1 then
    fanTri2 k (shellParent k j)
  else
    fanTri3 k (shellParent k j) (shellParent_blue_and_middle_of_ne h1 h2).1

theorem x7RingInnerTri_def (k : ℕ) (j : Fin (shellLen (k + 1))) :
    x7RingInnerTri k j =
      if h1 : shellColor (k + 1) j = false then
        fanTri1 k (shellParent k j + 1)
      else if h2 : j.1 = childStart k (shellParent k j).1 then
        fanTri2 k (shellParent k j)
      else
        fanTri3 k (shellParent k j) (shellParent_blue_and_middle_of_ne h1 h2).1 := by rfl

theorem x7RingInnerTri_eq_cases (k : ℕ) (j : Fin (shellLen (k + 1))) :
    x7RingInnerTri k j = fanTri1 k (shellParent k j + 1) ∨
      x7RingInnerTri k j = fanTri2 k (shellParent k j) ∨
      ∃ hb, x7RingInnerTri k j = fanTri3 k (shellParent k j) hb := by
  rw [x7RingInnerTri_def]
  split_ifs with h1 h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨(shellParent_blue_and_middle_of_ne h1 h2).1, rfl⟩)

theorem x7RingInnerTri_mem_triangles (k : ℕ) (j : Fin (shellLen (k + 1))) :
    x7RingInnerTri k j ∈ triangles X7 := by
  dsimp only [x7RingInnerTri]
  split_ifs
  · exact mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr
      (Or.inr (Or.inr (Or.inl ⟨k, shellParent k j + 1, rfl⟩))))
  · exact mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, shellParent k j, rfl⟩)))))
  · exact mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, shellParent k j, _, rfl⟩)))))

theorem pair_subset_x7RingInnerTri (k : ℕ) (j : Fin (shellLen (k + 1))) :
    ({X7Vertex.shell (k + 1) j, X7Vertex.shell (k + 1) (j + 1)} : Finset X7Vertex) ⊆
      x7RingInnerTri k j := by
  dsimp only [x7RingInnerTri]
  split_ifs with hf hpos
  · have hjr : j = rightBridge k (shellParent k j) :=
      eq_rightBridge_of_shellColor_eq_false hf
    have hjl : j = leftBridge k (shellParent k j + 1) := by
      rw [leftBridge_def, add_sub_cancel_right]; exact hjr
    have hj1 : j + 1 =
        ⟨childStart k (shellParent k j + 1).1, childStart_lt_shellLen k (shellParent k j + 1)⟩ :=
      (congrArg (· + 1) hjr).trans (rightBridge_add_one k (shellParent k j))
    refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
    · have h1 : X7Vertex.shell (k + 1) (leftBridge k (shellParent k j + 1)) ∈
          fanTri1 k (shellParent k j + 1) := by rw [fanTri1_def]; simp
      rwa [← congrArg (X7Vertex.shell (k + 1)) hjl] at h1
    · have h2 : X7Vertex.shell (k + 1)
          ⟨childStart k (shellParent k j + 1).1,
            childStart_lt_shellLen k (shellParent k j + 1)⟩ ∈
          fanTri1 k (shellParent k j + 1) := by rw [fanTri1_def]; simp
      rwa [← congrArg (X7Vertex.shell (k + 1)) hj1] at h2
  · have hj : j =
        ⟨childStart k (shellParent k j).1, childStart_lt_shellLen k (shellParent k j)⟩ :=
      Fin.ext hpos
    have hj1 : j + 1 =
        ⟨childStart k (shellParent k j).1 + 1,
          childStart_add_one_lt_shellLen k (shellParent k j)⟩ :=
      (congrArg (· + 1) hj).trans
        (fin_mk_add_one_eq (childStart_add_one_lt_shellLen k (shellParent k j)))
    refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
    · have h1 : X7Vertex.shell (k + 1)
          ⟨childStart k (shellParent k j).1, childStart_lt_shellLen k (shellParent k j)⟩ ∈
          fanTri2 k (shellParent k j) := by rw [fanTri2_def]; simp
      rwa [← congrArg (X7Vertex.shell (k + 1)) hj] at h1
    · have h2 : X7Vertex.shell (k + 1)
          ⟨childStart k (shellParent k j).1 + 1,
            childStart_add_one_lt_shellLen k (shellParent k j)⟩ ∈
          fanTri2 k (shellParent k j) := by rw [fanTri2_def]; simp
      rwa [← congrArg (X7Vertex.shell (k + 1)) hj1] at h2
  · obtain ⟨hblue, hj⟩ := shellParent_blue_and_middle_of_ne hf hpos
    have hj1 : j + 1 =
        ⟨childStart k (shellParent k j).1 + 2,
          childStart_add_two_lt_shellLen k (shellParent k j) hblue⟩ :=
      (congrArg (· + 1) hj).trans
        (fin_mk_add_one_eq (childStart_add_two_lt_shellLen k (shellParent k j) hblue))
    refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
    · have h1 : X7Vertex.shell (k + 1)
          ⟨childStart k (shellParent k j).1 + 1,
            childStart_add_one_lt_shellLen k (shellParent k j)⟩ ∈
          fanTri3 k (shellParent k j) hblue := by rw [fanTri3_def]; simp
      rwa [← congrArg (X7Vertex.shell (k + 1)) hj] at h1
    · have h2 : X7Vertex.shell (k + 1)
          ⟨childStart k (shellParent k j).1 + 2,
            childStart_add_two_lt_shellLen k (shellParent k j) hblue⟩ ∈
          fanTri3 k (shellParent k j) hblue := by rw [fanTri3_def]; simp
      rwa [← congrArg (X7Vertex.shell (k + 1)) hj1] at h2

theorem x7RingInnerTri_ne_bridgeTri (k : ℕ) (j : Fin (shellLen (k + 1)))
    (m : ℕ) (i : Fin (shellLen m)) : x7RingInnerTri k j ≠ bridgeTri m i := by
  dsimp only [x7RingInnerTri]
  split_ifs
  · exact fanTri1_ne_bridgeTri
  · exact fanTri2_ne_bridgeTri
  · exact fanTri3_ne_bridgeTri

private lemma eq_x7RingInnerTri_of_fanTri1 {k : ℕ} {j : Fin (shellLen (k + 1))}
    {i : Fin (shellLen k)}
    (hj1 : j = leftBridge k i ∨ j = ⟨childStart k i.1, childStart_lt_shellLen k i⟩)
    (hj2 : j + 1 = leftBridge k i ∨ j + 1 = ⟨childStart k i.1, childStart_lt_shellLen k i⟩) :
    fanTri1 k i = x7RingInnerTri k j := by
  have h14 : 3 ≤ shellLen (k + 1) := by have := fourteen_le_shellLen_succ k; omega
  have hcs : (⟨childStart k i.1, childStart_lt_shellLen k i⟩ : Fin (shellLen (k + 1))) =
      leftBridge k i + 1 := by rw [leftBridge_eq_childStart_sub_one, sub_add_cancel]
  have hj : j = leftBridge k i := by
    rw [hcs] at hj1 hj2
    exact eq_of_mem_pair_succ h14
      (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hj1)
      (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hj2)
  have hp : shellParent k j = i - 1 := by rw [hj, leftBridge_def, shellParent_rightBridge]
  dsimp only [x7RingInnerTri]
  split_ifs with h1
  · rw [hp, sub_add_cancel]
  · exfalso; apply h1; rw [hj, shellColor_leftBridge_eq_false]
  · exfalso; apply h1; rw [hj, shellColor_leftBridge_eq_false]

private lemma eq_x7RingInnerTri_of_fanTri2 {k : ℕ} {j : Fin (shellLen (k + 1))}
    {i : Fin (shellLen k)}
    (hj1 : j = ⟨childStart k i.1, childStart_lt_shellLen k i⟩ ∨
      j = ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩)
    (hj2 : j + 1 = ⟨childStart k i.1, childStart_lt_shellLen k i⟩ ∨
      j + 1 = ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩) :
    fanTri2 k i = x7RingInnerTri k j := by
  have h14 : 3 ≤ shellLen (k + 1) := by have := fourteen_le_shellLen_succ k; omega
  have hsucc : (⟨childStart k i.1, childStart_lt_shellLen k i⟩ : Fin (shellLen (k + 1))) + 1 =
      ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ :=
    fin_mk_add_one_eq (childStart_add_one_lt_shellLen k i)
  have hj : j = ⟨childStart k i.1, childStart_lt_shellLen k i⟩ := by
    refine eq_of_mem_pair_succ h14 ?_ ?_ <;> rw [hsucc]
    · simpa only [Finset.mem_insert, Finset.mem_singleton] using hj1
    · simpa only [Finset.mem_insert, Finset.mem_singleton] using hj2
  have hp : shellParent k j = i := by rw [hj, shellParent_childStart]
  dsimp only [x7RingInnerTri]
  split_ifs with h1 h2
  · have hct : shellColor (k + 1) j = true := by rw [hj, shellColor_childStart_eq_true]
    rw [hct] at h1; cases h1
  · rw [hp]
  · exfalso; apply h2; rw [hp, hj]

private lemma eq_x7RingInnerTri_of_fanTri3 {k : ℕ} {j : Fin (shellLen (k + 1))}
    {i : Fin (shellLen k)} {hb : shellColor k i = true}
    (hj1 : j = ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ ∨
      j = ⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hb⟩)
    (hj2 : j + 1 = ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ ∨
      j + 1 = ⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hb⟩) :
    fanTri3 k i hb = x7RingInnerTri k j := by
  have h14 : 3 ≤ shellLen (k + 1) := by have := fourteen_le_shellLen_succ k; omega
  have hsucc : (⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ :
      Fin (shellLen (k + 1))) + 1 =
      ⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hb⟩ :=
    fin_mk_add_one_eq (childStart_add_two_lt_shellLen k i hb)
  have hj : j = ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ := by
    refine eq_of_mem_pair_succ h14 ?_ ?_ <;> rw [hsucc]
    · simpa only [Finset.mem_insert, Finset.mem_singleton] using hj1
    · simpa only [Finset.mem_insert, Finset.mem_singleton] using hj2
  have hp : shellParent k j = i := by rw [hj, shellParent_childStart_add_one]
  dsimp only [x7RingInnerTri]
  split_ifs with h1 h2
  · have hct : shellColor (k + 1) j = true := by
      rw [hj, shellColor_childStart_add_one_eq_true k i hb]
    rw [hct] at h1; cases h1
  · exfalso; rw [hp, hj] at h2; dsimp at h2; omega
  · congr 1; exact hp.symm

/-- Every triangle of `X7` containing `{.shell (k + 1) j, .shell (k + 1) (j + 1)}` is either
`x7RingInnerTri k j` or `bridgeTri (k + 1) j`. -/
theorem mem_triangles_X7_of_shell_succ_edge {k : ℕ} {j : Fin (shellLen (k + 1))}
    {T : Finset X7Vertex} (hT : T ∈ triangles X7)
    (hsub : ({X7Vertex.shell (k + 1) j, X7Vertex.shell (k + 1) (j + 1)} : Finset X7Vertex) ⊆ T) :
    T = x7RingInnerTri k j ∨ T = bridgeTri (k + 1) j := by
  have hj1 := hsub (Finset.mem_insert_self _ _)
  have hj2 := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne : j ≠ j + 1 := fin_ne_add_one_of_two_le (by have := fourteen_le_shellLen_succ k; omega) j
  rcases mem_x7Triangles_iff.mp (mem_triangles_X7_iff.mp hT) with
      ⟨i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, hb, rfl⟩
  · have h := mem_centerTri_radius hj1; simp at h
  · rcases shell_level_mem_bridgeTri hj1 with ⟨rfl, h1⟩ | ⟨hm1, h1⟩ <;>
        rcases shell_level_mem_bridgeTri hj2 with ⟨hm2, h2⟩ | ⟨hm2, h2⟩
    · exact Or.inr (congrArg (bridgeTri (k + 1)) (eq_of_mem_pair_succ
        (by have := fourteen_le_shellLen_succ k; omega)
        (h1.elim (fun h ↦ by simp [eq_of_heq h]) (fun h ↦ by simp [eq_of_heq h]))
        (h2.elim (fun h ↦ by simp [eq_of_heq h]) (fun h ↦ by simp [eq_of_heq h]))).symm)
    · omega
    · omega
    · exact absurd (eq_of_heq (h1.trans h2.symm)) hne
  · rcases shell_level_mem_fanTri1 hj1 with ⟨hm1, h1⟩ | ⟨hm1, h1⟩ <;>
        rcases shell_level_mem_fanTri1 hj2 with ⟨hm2, h2⟩ | ⟨hm2, h2⟩
    · exact absurd (eq_of_heq (h1.trans h2.symm)) hne
    · omega
    · omega
    · have rfl_m : m = k := by omega
      subst rfl_m
      exact Or.inl (eq_x7RingInnerTri_of_fanTri1
        (h1.imp eq_of_heq eq_of_heq) (h2.imp eq_of_heq eq_of_heq))
  · rcases shell_level_mem_fanTri2 hj1 with ⟨hm1, h1⟩ | ⟨hm1, h1⟩ <;>
        rcases shell_level_mem_fanTri2 hj2 with ⟨hm2, h2⟩ | ⟨hm2, h2⟩
    · exact absurd (eq_of_heq (h1.trans h2.symm)) hne
    · omega
    · omega
    · have rfl_m : m = k := by omega
      subst rfl_m
      exact Or.inl (eq_x7RingInnerTri_of_fanTri2
        (h1.imp eq_of_heq eq_of_heq) (h2.imp eq_of_heq eq_of_heq))
  · rcases shell_level_mem_fanTri3 hj1 with ⟨hm1, h1⟩ | ⟨hm1, h1⟩ <;>
        rcases shell_level_mem_fanTri3 hj2 with ⟨hm2, h2⟩ | ⟨hm2, h2⟩
    · exact absurd (eq_of_heq (h1.trans h2.symm)) hne
    · omega
    · omega
    · have rfl_m : m = k := by omega
      subst rfl_m
      exact Or.inl (eq_x7RingInnerTri_of_fanTri3
        (h1.imp eq_of_heq eq_of_heq) (h2.imp eq_of_heq eq_of_heq))

/-- Classification of triangles of `X7` containing a radial edge
`{.shell k i, .shell (k + 1) c}`. -/
theorem mem_triangles_X7_of_radial_edge {k : ℕ} {i : Fin (shellLen k)}
    {c : Fin (shellLen (k + 1))} {T : Finset X7Vertex} (hT : T ∈ triangles X7)
    (hi : X7Vertex.shell k i ∈ T) (hc : X7Vertex.shell (k + 1) c ∈ T) :
    (c = leftBridge k i ∧ (T = bridgeTri k (i - 1) ∨ T = fanTri1 k i)) ∨
    (c = ⟨childStart k i.1, childStart_lt_shellLen k i⟩ ∧ (T = fanTri1 k i ∨ T = fanTri2 k i)) ∨
    (c = ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ ∧
      ((∃ _ : shellColor k i = false, T = fanTri2 k i ∨ T = bridgeTri k i) ∨
       (∃ hbt : shellColor k i = true, T = fanTri2 k i ∨ T = fanTri3 k i hbt))) ∨
    (∃ hbt : shellColor k i = true,
      c = ⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hbt⟩ ∧
      (T = fanTri3 k i hbt ∨ T = bridgeTri k i)) := by
  rcases mem_x7Triangles_iff.mp (mem_triangles_X7_iff.mp hT) with
      ⟨a, rfl⟩ | ⟨m, a, rfl⟩ | ⟨m, a, rfl⟩ | ⟨m, a, rfl⟩ | ⟨m, a, hb, rfl⟩
  · have h := mem_centerTri_radius hc; simp at h
  · rcases shell_level_mem_bridgeTri hi with ⟨rfl, ha1 | ha1⟩ | ⟨hm, _⟩
    · obtain rfl := eq_of_heq ha1
      rcases shell_level_mem_bridgeTri hc with ⟨hm, _⟩ | ⟨_, hc1⟩
      · omega
      · obtain rfl := eq_of_heq hc1
        rcases Bool.dichotomy (shellColor k i) with hcol | hcol
        · right; right; left
          refine ⟨?_, Or.inl ⟨hcol, Or.inr rfl⟩⟩
          ext; dsimp; rw [rightBridge_val, hcol, stepLen_false]; omega
        · right; right; right
          refine ⟨hcol, ?_, Or.inr rfl⟩
          ext; dsimp; rw [rightBridge_val, hcol, stepLen_true]; omega
    · have ha2 := eq_of_heq ha1
      have hia : a = i - 1 := eq_sub_of_add_eq ha2.symm
      subst hia
      rcases shell_level_mem_bridgeTri hc with ⟨hm, _⟩ | ⟨_, hc1⟩
      · omega
      · obtain rfl := eq_of_heq hc1
        left; exact ⟨(leftBridge_def k i).symm, Or.inl rfl⟩
    · have := shell_level_mem_bridgeTri hc; omega
  · rcases shell_level_mem_fanTri1 hi with ⟨rfl, ha1⟩ | ⟨hm, _⟩
    · obtain rfl := eq_of_heq ha1
      rcases shell_level_mem_fanTri1 hc with ⟨hm, _⟩ | ⟨_, hc1 | hc1⟩
      · omega
      · left; exact ⟨eq_of_heq hc1, Or.inr rfl⟩
      · right; left; exact ⟨eq_of_heq hc1, Or.inl rfl⟩
    · have := shell_level_mem_fanTri1 hc; omega
  · rcases shell_level_mem_fanTri2 hi with ⟨rfl, ha1⟩ | ⟨hm, _⟩
    · obtain rfl := eq_of_heq ha1
      rcases shell_level_mem_fanTri2 hc with ⟨hm, _⟩ | ⟨_, hc1 | hc1⟩
      · omega
      · right; left; exact ⟨eq_of_heq hc1, Or.inr rfl⟩
      · right; right; left
        rcases Bool.dichotomy (shellColor k i) with hcol | hcol
        · exact ⟨eq_of_heq hc1, Or.inl ⟨hcol, Or.inl rfl⟩⟩
        · exact ⟨eq_of_heq hc1, Or.inr ⟨hcol, Or.inl rfl⟩⟩
    · have := shell_level_mem_fanTri2 hc; omega
  · rcases shell_level_mem_fanTri3 hi with ⟨rfl, ha1⟩ | ⟨hm, _⟩
    · obtain rfl := eq_of_heq ha1
      rcases shell_level_mem_fanTri3 hc with ⟨hm, _⟩ | ⟨_, hc1 | hc1⟩
      · omega
      · right; right; left; exact ⟨eq_of_heq hc1, Or.inr ⟨hb, Or.inr rfl⟩⟩
      · right; right; right; exact ⟨hb, eq_of_heq hc1, Or.inl rfl⟩
    · have := shell_level_mem_fanTri3 hc; omega

end Papers.arxiv_2404_04389
