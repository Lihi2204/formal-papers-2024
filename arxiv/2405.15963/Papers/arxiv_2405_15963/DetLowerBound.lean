module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2405_15963.Deterministic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Lower Bound for `DET` (`thm:lb-det`)

This module formalizes Section 5.2 (`thm:lb-det`, `main.tex:1100-1103`) of Julien Dallot,
Maciej Pacut, Marcin Bienkowski, Darya Melnyk, and Stefan Schmid, *Learning Minimum Linear
Arrangement of Cliques and Lines* (`arXiv:2405.15963`).

## Main results

* `lb_det_clique`, `lb_det_line` (`thm:lb-det`): for every `n ≥ 3`, every deterministic online
  algorithm in the `DET` family incurs cost at least `m^2 - m + 1` against an offline schedule of
  cost `m = (n - 1) / 2`.
* `lb_det_clique_ratio`, `lb_det_line_ratio`: any real competitive ratio `c` of a `DET` algorithm
  satisfies `(n : ℝ) / 4 ≤ c` and `((n : ℝ) - 4) / 2 ≤ c` for every `n ≥ 3`.
-/

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.Online
open Cslib.DataStructure.ListUpdate

/-! ### Shared adversarial block, permutations, and distance bounds -/

/-- Set `Y(m, a, b) = [m - a, m - 1] ∪ [m + 1, m + b]` of vertices surrounding node `m`. -/
private def midBlock (n m a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦
    (m - a ≤ v.val ∧ v.val < m) ∨ (m < v.val ∧ v.val ≤ m + b)

/-- Permutation placing `m` immediately to the left of `midBlock n m a b` (at position `m - a`),
leaving all other vertices in identity order; its Kendall distance from `1` is `a`. -/
private def placeMidLeftPerm (n m a : ℕ) (hm : m < n) (ha : a ≤ m) : Equiv.Perm (Fin n) where
  toFun v :=
    if h1 : m - a ≤ v.val ∧ v.val < m then ⟨v.val + 1, by omega⟩
    else if v.val = m then ⟨m - a, by omega⟩
    else v
  invFun p :=
    if p.val = m - a then ⟨m, hm⟩
    else if h2 : m - a < p.val ∧ p.val ≤ m then ⟨p.val - 1, by omega⟩
    else p
  left_inv v := by
    let f : Fin n → Fin n := fun v ↦
      if h1 : m - a ≤ v.val ∧ v.val < m then ⟨v.val + 1, by omega⟩
      else if v.val = m then ⟨m - a, by omega⟩ else v
    let g : Fin n → Fin n := fun p ↦
      if p.val = m - a then ⟨m, hm⟩
      else if h2 : m - a < p.val ∧ p.val ≤ m then ⟨p.val - 1, by omega⟩ else p
    change g (f v) = v
    by_cases h1 : m - a ≤ v.val ∧ v.val < m
    · have hf : f v = ⟨v.val + 1, by omega⟩ := by
        dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true h1)]
      have h0 : v.val + 1 ≠ m - a := by omega
      have h2 : m - a < v.val + 1 ∧ v.val + 1 ≤ m := by omega
      have hg : g ⟨v.val + 1, by omega⟩ = ⟨v.val + 1 - 1, by omega⟩ := by
        dsimp only [g]
        rw [ite_eq_right_of_eq_false _ _ (eq_false h0), dite_eq_left_of_eq_true (eq_true h2)]
      rw [hf, hg]; apply Fin.ext; dsimp only; omega
    · by_cases h2 : v.val = m
      · have hf : f v = ⟨m - a, by omega⟩ := by simp [f, h2]
        have hg : g ⟨m - a, by omega⟩ = ⟨m, hm⟩ := by simp [g]
        rw [hf, hg]; apply Fin.ext; dsimp only; omega
      · have hf : f v = v := by
          dsimp only [f]
          rw [dite_eq_right_of_eq_false (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        have h0 : v.val ≠ m - a := by omega
        have h3 : ¬ (m - a < v.val ∧ v.val ≤ m) := by omega
        have hg : g v = v := by
          dsimp only [g]
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0), dite_eq_right_of_eq_false (eq_false h3)]
        rw [hf, hg]
  right_inv p := by
    let f : Fin n → Fin n := fun v ↦
      if h1 : m - a ≤ v.val ∧ v.val < m then ⟨v.val + 1, by omega⟩
      else if v.val = m then ⟨m - a, by omega⟩ else v
    let g : Fin n → Fin n := fun p ↦
      if p.val = m - a then ⟨m, hm⟩
      else if h2 : m - a < p.val ∧ p.val ≤ m then ⟨p.val - 1, by omega⟩ else p
    change f (g p) = p
    by_cases h1 : p.val = m - a
    · have hg : g p = ⟨m, hm⟩ := by simp [g, h1]
      have hf : f ⟨m, hm⟩ = ⟨m - a, by omega⟩ := by simp [f]
      rw [hg, hf]; apply Fin.ext; dsimp only; omega
    · by_cases h2 : m - a < p.val ∧ p.val ≤ m
      · have hg : g p = ⟨p.val - 1, by omega⟩ := by
          dsimp only [g]
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
        have h3 : m - a ≤ p.val - 1 ∧ p.val - 1 < m := by omega
        have hf : f ⟨p.val - 1, by omega⟩ = ⟨p.val - 1 + 1, by omega⟩ := by
          dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true h3)]
        rw [hg, hf]; apply Fin.ext; dsimp only; omega
      · have hg : g p = p := by
          dsimp only [g]
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        have h3 : ¬ (m - a ≤ p.val ∧ p.val < m) := by omega
        have h4 : p.val ≠ m := by omega
        have hf : f p = p := by
          dsimp only [f]
          rw [dite_eq_right_of_eq_false (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4)]
        rw [hg, hf]

/-- Permutation shifting vertex `m` to position `0` and shifting `[0, m - 1]` right by `1`. -/
private def shiftLeftPerm (n m : ℕ) (hm : m < n) : Equiv.Perm (Fin n) :=
  placeMidLeftPerm n m m hm le_rfl

/-- Permutation placing `m` immediately to the right of `midBlock n m a b` (at position `m + b`),
leaving all other vertices in identity order; its Kendall distance from `1` is `b`. -/
private def placeMidRightPerm (n m b : ℕ) (hmb : m + b < n) : Equiv.Perm (Fin n) where
  toFun v :=
    if h1 : m < v.val ∧ v.val ≤ m + b then ⟨v.val - 1, by omega⟩
    else if v.val = m then ⟨m + b, hmb⟩
    else v
  invFun p :=
    if p.val = m + b then ⟨m, by omega⟩
    else if h2 : m ≤ p.val ∧ p.val < m + b then ⟨p.val + 1, by omega⟩
    else p
  left_inv v := by
    let f : Fin n → Fin n := fun v ↦
      if h1 : m < v.val ∧ v.val ≤ m + b then ⟨v.val - 1, by omega⟩
      else if v.val = m then ⟨m + b, hmb⟩ else v
    let g : Fin n → Fin n := fun p ↦
      if p.val = m + b then ⟨m, by omega⟩
      else if h2 : m ≤ p.val ∧ p.val < m + b then ⟨p.val + 1, by omega⟩ else p
    change g (f v) = v
    by_cases h1 : m < v.val ∧ v.val ≤ m + b
    · have hf : f v = ⟨v.val - 1, by omega⟩ := by
        dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true h1)]
      have h0 : v.val - 1 ≠ m + b := by omega
      have h2 : m ≤ v.val - 1 ∧ v.val - 1 < m + b := by omega
      have hg : g ⟨v.val - 1, by omega⟩ = ⟨v.val - 1 + 1, by omega⟩ := by
        dsimp only [g]
        rw [ite_eq_right_of_eq_false _ _ (eq_false h0), dite_eq_left_of_eq_true (eq_true h2)]
      rw [hf, hg]; apply Fin.ext; dsimp only; omega
    · by_cases h2 : v.val = m
      · have hf : f v = ⟨m + b, hmb⟩ := by simp [f, h2]
        have hg : g ⟨m + b, hmb⟩ = ⟨m, by omega⟩ := by simp [g]
        rw [hf, hg]; apply Fin.ext; dsimp only; omega
      · have hf : f v = v := by
          dsimp only [f]
          rw [dite_eq_right_of_eq_false (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        have h0 : v.val ≠ m + b := by omega
        have h3 : ¬ (m ≤ v.val ∧ v.val < m + b) := by omega
        have hg : g v = v := by
          dsimp only [g]
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0), dite_eq_right_of_eq_false (eq_false h3)]
        rw [hf, hg]
  right_inv p := by
    let f : Fin n → Fin n := fun v ↦
      if h1 : m < v.val ∧ v.val ≤ m + b then ⟨v.val - 1, by omega⟩
      else if v.val = m then ⟨m + b, hmb⟩ else v
    let g : Fin n → Fin n := fun p ↦
      if p.val = m + b then ⟨m, by omega⟩
      else if h2 : m ≤ p.val ∧ p.val < m + b then ⟨p.val + 1, by omega⟩ else p
    change f (g p) = p
    by_cases h1 : p.val = m + b
    · have hg : g p = ⟨m, by omega⟩ := by simp [g, h1]
      have hf : f ⟨m, by omega⟩ = ⟨m + b, hmb⟩ := by simp [f]
      rw [hg, hf]; apply Fin.ext; dsimp only; omega
    · by_cases h2 : m ≤ p.val ∧ p.val < m + b
      · have hg : g p = ⟨p.val + 1, by omega⟩ := by
          dsimp only [g]
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
        have h3 : m < p.val + 1 ∧ p.val + 1 ≤ m + b := by omega
        have hf : f ⟨p.val + 1, by omega⟩ = ⟨p.val + 1 - 1, by omega⟩ := by
          dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true h3)]
        rw [hg, hf]; apply Fin.ext; dsimp only; omega
      · have hg : g p = p := by
          dsimp only [g]
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        have h3 : ¬ (m < p.val ∧ p.val ≤ m + b) := by omega
        have h4 : p.val ≠ m := by omega
        have hf : f p = p := by
          dsimp only [f]
          rw [dite_eq_right_of_eq_false (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4)]
        rw [hg, hf]

private theorem card_left_interval {n m a : ℕ} (hm : m < n) (ha : a ≤ m) :
    (Finset.univ.filter fun u : Fin n ↦ m - a ≤ u.val ∧ u.val < m).card = a := by
  have hbij : (Finset.univ.filter fun u : Fin n ↦ m - a ≤ u.val ∧ u.val < m) =
      (Finset.range a).attach.image fun ⟨k, hk⟩ ↦
        (⟨m - a + k, by rw [Finset.mem_range] at hk; omega⟩ : Fin n) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hu; exact ⟨u.val - (m - a), by omega, Fin.ext (by dsimp only; omega)⟩
    · rintro ⟨k, hk, rfl⟩; dsimp only; omega
  rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ by
    have hv := congr_arg Fin.val h; dsimp only at hv; exact Subtype.ext (by omega)),
    Finset.card_attach, Finset.card_range]

private theorem card_right_interval {n m b : ℕ} (hmb : m + b < n) :
    (Finset.univ.filter fun v : Fin n ↦ m < v.val ∧ v.val ≤ m + b).card = b := by
  have hbij : (Finset.univ.filter fun v : Fin n ↦ m < v.val ∧ v.val ≤ m + b) =
      (Finset.range b).attach.image fun ⟨k, hk⟩ ↦
        (⟨m + 1 + k, by rw [Finset.mem_range] at hk; omega⟩ : Fin n) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hv; exact ⟨v.val - (m + 1), by omega, Fin.ext (by dsimp only; omega)⟩
    · rintro ⟨k, hk, rfl⟩; dsimp only; omega
  rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ by
    have hv := congr_arg Fin.val h; dsimp only at hv; exact Subtype.ext (by omega)),
    Finset.card_attach, Finset.card_range]

private theorem kendallDist_one_placeMidLeftPerm {n m a : ℕ} (hm : m < n) (ha : a ≤ m) :
    kendallDist (1 : Equiv.Perm (Fin n)) (placeMidLeftPerm n m a hm ha) = a := by
  have hset : leftOfSet (1 : Equiv.Perm (Fin n)) \ leftOfSet (placeMidLeftPerm n m a hm ha) =
      (Finset.univ.filter fun u : Fin n ↦ m - a ≤ u.val ∧ u.val < m).image
        (fun u ↦ (u, (⟨m, hm⟩ : Fin n))) := by
    ext ⟨u, v⟩
    simp only [mem_leftOfSet_sdiff, Equiv.Perm.coe_one, id_eq, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : u.val < v.val := h1
      have h2' : (placeMidLeftPerm n m a hm ha v).val < (placeMidLeftPerm n m a hm ha u).val := h2
      simp only [placeMidLeftPerm, Equiv.coe_fn_mk] at h2'
      split_ifs at h2' <;> (try simp only at h2') <;>
        first | omega | exact ⟨u, by omega, rfl, Fin.ext (by simp only; omega)⟩
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl, rfl⟩
      refine ⟨Fin.mk_lt_mk.mpr hw2, ?_⟩
      change (placeMidLeftPerm n m a hm ha ⟨m, hm⟩).val < (placeMidLeftPerm n m a hm ha w).val
      simp only [placeMidLeftPerm, Equiv.coe_fn_mk]
      split_ifs <;> simp only <;> omega
  rw [kendallDist_eq_card_sdiff, hset,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), card_left_interval hm ha]

private theorem kendallDist_one_placeMidRightPerm {n m b : ℕ} (hmb : m + b < n) :
    kendallDist (1 : Equiv.Perm (Fin n)) (placeMidRightPerm n m b hmb) = b := by
  have hset : leftOfSet (1 : Equiv.Perm (Fin n)) \ leftOfSet (placeMidRightPerm n m b hmb) =
      (Finset.univ.filter fun v : Fin n ↦ m < v.val ∧ v.val ≤ m + b).image
        (fun v ↦ ((⟨m, by omega⟩ : Fin n), v)) := by
    ext ⟨u, v⟩
    simp only [mem_leftOfSet_sdiff, Equiv.Perm.coe_one, id_eq, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : u.val < v.val := h1
      have h2' : (placeMidRightPerm n m b hmb v).val < (placeMidRightPerm n m b hmb u).val := h2
      simp only [placeMidRightPerm, Equiv.coe_fn_mk] at h2'
      split_ifs at h2' <;> (try simp only at h2') <;>
        first | omega | exact ⟨v, by omega, Fin.ext (by simp only; omega), rfl⟩
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl, rfl⟩
      refine ⟨Fin.mk_lt_mk.mpr hw1, ?_⟩
      change (placeMidRightPerm n m b hmb w).val < (placeMidRightPerm n m b hmb ⟨m, by omega⟩).val
      simp only [placeMidRightPerm, Equiv.coe_fn_mk]
      split_ifs <;> simp only <;> omega
  rw [kendallDist_eq_card_sdiff, hset,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_right_interval hmb]

private theorem kendallDist_one_shiftLeftPerm {n m : ℕ} (hm : m < n) :
    kendallDist (1 : Equiv.Perm (Fin n)) (shiftLeftPerm n m hm) = m :=
  kendallDist_one_placeMidLeftPerm hm le_rfl

/-- Lower bound on `kendallDist 1 π` when `m` is to one side of `midBlock n m a b`. -/
private theorem midBlock_dist_ge {n m a b : ℕ} (hm : m < n) (ha : a ≤ m) (hmb : m + b < n)
    (π : Equiv.Perm (Fin n)) :
    let x : Fin n := ⟨m, hm⟩
    ((∀ y ∈ midBlock n m a b, π x < π y) → a ≤ kendallDist (1 : Equiv.Perm (Fin n)) π) ∧
    ((∀ y ∈ midBlock n m a b, π y < π x) → b ≤ kendallDist (1 : Equiv.Perm (Fin n)) π) := by
  dsimp only
  constructor
  · intro hleft
    let S := (Finset.univ.filter fun u : Fin n ↦ m - a ≤ u.val ∧ u.val < m).image
      (fun u ↦ (u, (⟨m, hm⟩ : Fin n)))
    have hsub : S ⊆ leftOfSet (1 : Equiv.Perm (Fin n)) \ leftOfSet π := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter] at hu
      rw [mem_leftOfSet_sdiff]
      refine ⟨Fin.mk_lt_mk.mpr hu.2.2, hleft u ?_⟩
      simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl hu.2
    have hcard : S.card = a := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        card_left_interval hm ha]
    rw [kendallDist_eq_card_sdiff]
    exact hcard ▸ Finset.card_le_card hsub
  · intro hright
    let S := (Finset.univ.filter fun v : Fin n ↦ m < v.val ∧ v.val ≤ m + b).image
      (fun v ↦ ((⟨m, hm⟩ : Fin n), v))
    have hsub : S ⊆ leftOfSet (1 : Equiv.Perm (Fin n)) \ leftOfSet π := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter] at hv
      rw [mem_leftOfSet_sdiff]
      refine ⟨Fin.mk_lt_mk.mpr hv.2.1, hright v ?_⟩
      simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr hv.2
    have hcard : S.card = b := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        card_right_interval hmb]
    rw [kendallDist_eq_card_sdiff]
    exact hcard ▸ Finset.card_le_card hsub

/-- When `x` crosses every vertex of `midBlock n m a b` between `π₁` and `π₂`, the Kendall distance
is at least `a + b`. -/
private theorem kendallDist_ge_card_midBlock {n m a b : ℕ} (hm : m < n) (ha : a ≤ m)
    (hmb : m + b < n) {π₁ π₂ : Equiv.Perm (Fin n)}
    (hcross : ((∀ y ∈ midBlock n m a b, π₁ ⟨m, hm⟩ < π₁ y) ∧
               (∀ y ∈ midBlock n m a b, π₂ y < π₂ ⟨m, hm⟩)) ∨
              ((∀ y ∈ midBlock n m a b, π₁ y < π₁ ⟨m, hm⟩) ∧
               (∀ y ∈ midBlock n m a b, π₂ ⟨m, hm⟩ < π₂ y))) :
    a + b ≤ kendallDist π₁ π₂ := by
  have hcard_mid : (midBlock n m a b).card = a + b := by
    have hdisj : Disjoint
        (Finset.univ.filter fun u : Fin n ↦ m - a ≤ u.val ∧ u.val < m)
        (Finset.univ.filter fun v : Fin n ↦ m < v.val ∧ v.val ≤ m + b) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      rw [Finset.mem_filter] at h1 h2; omega
    have hunion : midBlock n m a b =
        (Finset.univ.filter fun u : Fin n ↦ m - a ≤ u.val ∧ u.val < m) ∪
        (Finset.univ.filter fun v : Fin n ↦ m < v.val ∧ v.val ≤ m + b) := by
      ext w; simp [midBlock]
    rw [hunion, Finset.card_union_of_disjoint hdisj, card_left_interval hm ha,
      card_right_interval hmb]
  rw [kendallDist_eq_card_sdiff]
  rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hsub : (midBlock n m a b).image (fun y ↦ ((⟨m, hm⟩ : Fin n), y)) ⊆
        leftOfSet π₁ \ leftOfSet π₂ := by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      exact mem_leftOfSet_sdiff.mpr ⟨h1 y hy, h2 y hy⟩
    calc a + b = (midBlock n m a b).card := hcard_mid.symm
      _ = ((midBlock n m a b).image fun y ↦ ((⟨m, hm⟩ : Fin n), y)).card :=
          (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
      _ ≤ (leftOfSet π₁ \ leftOfSet π₂).card := Finset.card_le_card hsub
  · have hsub : (midBlock n m a b).image (fun y ↦ (y, (⟨m, hm⟩ : Fin n))) ⊆
        leftOfSet π₁ \ leftOfSet π₂ := by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      exact mem_leftOfSet_sdiff.mpr ⟨h1 y hy, h2 y hy⟩
    calc a + b = (midBlock n m a b).card := hcard_mid.symm
      _ = ((midBlock n m a b).image fun y ↦ (y, (⟨m, hm⟩ : Fin n))).card :=
          (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1).symm
      _ ≤ (leftOfSet π₁ \ leftOfSet π₂).card := Finset.card_le_card hsub

/-- Target clique graph whose sole non-singleton component is `midBlock n m a b`. -/
private def midCliqueGraph (n m a b : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u ∈ midBlock n m a b ∧ v ∈ midBlock n m a b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Target line graph whose sole non-singleton component is the increasing path on
`midBlock n m a b`. -/
private def midLineGraph (n m a b : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ∈ midBlock n m a b ∧ v ∈ midBlock n m a b ∧
      ((u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
       (u.val + 1 = m ∧ v.val = m + 1) ∨
       (v.val + 1 = m ∧ u.val = m + 1))
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h.2.2 with (h1 | h1) | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private theorem isMinLA_midCliqueGraph_perms {n m a b : ℕ} (hm : m < n) (ham : a ≤ m)
    (hmb : m + b < n) :
    IsMinLA (midCliqueGraph n m a b) (placeMidLeftPerm n m a hm ham) ∧
    IsMinLA (midCliqueGraph n m a b) (placeMidRightPerm n m b hmb) ∧
    IsMinLA (midCliqueGraph n m a b) (shiftLeftPerm n m hm) := by
  have hcl : IsCliqueGraph (midCliqueGraph n m a b) := by
    rw [isCliqueGraph_iff]
    intro u v huv hne
    obtain ⟨p⟩ := huv
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ _ _ huw q =>
      have hu_in : u ∈ midBlock n m a b := huw.2.1
      have hv_in : v ∈ midBlock n m a b := by
        have hlast := huw.2.2
        clear huw hu_in hne
        induction q with
        | nil => exact hlast
        | @cons _ _ _ hxy _ ih => exact ih hxy.2.2
      exact ⟨hne, hu_in, hv_in⟩
  have hcomps : ∀ C ∈ components (midCliqueGraph n m a b),
      C = midBlock n m a b ∨ ∃ v : Fin n, C = {v} := by
    intro C hC
    obtain ⟨v, rfl⟩ := mem_components_iff.mp hC
    by_cases hv : v ∈ midBlock n m a b
    · left
      ext w
      simp only [mem_compFinset]
      constructor
      · rintro ⟨p⟩
        cases p with
        | nil => exact hv
        | cons h1 q =>
          have hlast := h1.2.2
          clear h1
          induction q with
          | nil => exact hlast
          | cons h2 _ ih => exact ih h2.2.2
      · intro hw
        by_cases hvw : v = w
        · subst hvw; exact SimpleGraph.Reachable.refl v
        · exact SimpleGraph.Adj.reachable ⟨hvw, hv, hw⟩
    · right
      refine ⟨v, ?_⟩
      ext w
      simp only [mem_compFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨p⟩
        cases p with
        | nil => rfl
        | cons h1 _ => exact absurd h1.2.1 hv
      · intro hw; rw [hw]
  have hcontig_of : ∀ (π : Equiv.Perm (Fin n)), IsContiguous π (midBlock n m a b) →
      IsMinLA (midCliqueGraph n m a b) π := by
    intro π hcon
    rw [isMinLA_cliqueGraph_iff hcl]
    intro C hC
    rcases hcomps C hC with rfl | ⟨v, rfl⟩
    · exact hcon
    · exact isContiguous_singleton π v
  have haux : ∀ (c : ℕ) (hc : c ≤ m), a ≤ c →
      IsContiguous (placeMidLeftPerm n m c hm hc) (midBlock n m a b) := by
    intro c hc hac
    rw [isContiguous_iff]
    intro x hx y hy z hxz hzy
    simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    change (placeMidLeftPerm n m c hm hc x).val < (placeMidLeftPerm n m c hm hc z).val at hxz
    change (placeMidLeftPerm n m c hm hc z).val < (placeMidLeftPerm n m c hm hc y).val at hzy
    simp only [placeMidLeftPerm, Equiv.coe_fn_mk] at hxz hzy
    split_ifs at hxz hzy <;> (try simp only at hxz hzy) <;> omega
  refine ⟨hcontig_of _ (haux a ham le_rfl), hcontig_of _ ?_, hcontig_of _ (haux m le_rfl ham)⟩
  rw [isContiguous_iff]
  intro x hx y hy z hxz hzy
  simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  change (placeMidRightPerm n m b hmb x).val < (placeMidRightPerm n m b hmb z).val at hxz
  change (placeMidRightPerm n m b hmb z).val < (placeMidRightPerm n m b hmb y).val at hzy
  simp only [placeMidRightPerm, Equiv.coe_fn_mk] at hxz hzy
  split_ifs at hxz hzy <;> (try simp only at hxz hzy) <;> omega

private theorem isMinLA_midLineGraph_perms {n m a b : ℕ} (hm : m < n) (ham : a ≤ m)
    (hmb : m + b < n) (hL : IsLineGraph (midLineGraph n m a b)) :
    IsMinLA (midLineGraph n m a b) (placeMidLeftPerm n m a hm ham) ∧
    IsMinLA (midLineGraph n m a b) (placeMidRightPerm n m b hmb) ∧
    IsMinLA (midLineGraph n m a b) (shiftLeftPerm n m hm) := by
  have hleft_min : ∀ (c : ℕ) (hc : c ≤ m), a ≤ c →
      IsMinLA (midLineGraph n m a b) (placeMidLeftPerm n m c hm hc) := by
    intro c hc hac
    rw [isMinLA_lineGraph_iff hL]
    intro u v huv
    obtain ⟨hu, hv, hrel⟩ := huv
    simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rw [edgeStretch_eq_one_iff]
    simp only [placeMidLeftPerm, Equiv.coe_fn_mk]
    split_ifs <;> (try simp only) <;>
      rcases hrel with (h1 | h1) | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  refine ⟨hleft_min a ham le_rfl, (isMinLA_lineGraph_iff hL _).mpr ?_, hleft_min m le_rfl ham⟩
  intro u v huv
  obtain ⟨hu, hv, hrel⟩ := huv
  simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  rw [edgeStretch_eq_one_iff]
  simp only [placeMidRightPerm, Equiv.coe_fn_mk]
  split_ifs <;> (try simp only) <;>
    rcases hrel with (h1 | h1) | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Every vertex in `midBlock n m a b` is reachable from `⟨m - 1, _⟩` in `midLineGraph n m a b`. -/
private theorem midLineGraph_comp_eq {n m a b : ℕ} (hm : m < n) (ha : 1 ≤ a) (ham : a ≤ m)
    (hb : 1 ≤ b) (hmb : m + b < n) :
    compFinset (midLineGraph n m a b) ⟨m - 1, by omega⟩ = midBlock n m a b := by
  have hyL : (⟨m - 1, by omega⟩ : Fin n) ∈ midBlock n m a b := by
    simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hyR : (⟨m + 1, by omega⟩ : Fin n) ∈ midBlock n m a b := by
    simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hleft : ∀ (d : ℕ) (_ : d < a),
      (midLineGraph n m a b).Reachable ⟨m - 1, by omega⟩ ⟨m - 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro hd
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      refine ⟨?_, ?_, Or.inl (Or.inr (by dsimp only; omega))⟩ <;>
        (simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
  have hright : ∀ (d : ℕ) (_ : d < b),
      (midLineGraph n m a b).Reachable ⟨m + 1, by omega⟩ ⟨m + 1 + d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro hd
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      refine ⟨?_, ?_, Or.inl (Or.inl (by dsimp only; omega))⟩ <;>
        (simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
  have hbridge : (midLineGraph n m a b).Reachable ⟨m - 1, by omega⟩ ⟨m + 1, by omega⟩ :=
    SimpleGraph.Adj.reachable ⟨hyL, hyR, Or.inr (Or.inl ⟨by dsimp only; omega, rfl⟩)⟩
  ext w
  simp only [mem_compFinset]
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => exact hyL
    | cons h1 q =>
      have hlast := h1.2.1
      clear h1
      induction q with
      | nil => exact hlast
      | cons h2 _ ih => exact ih h2.2.1
  · intro hw
    simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
    · have h := hleft (m - 1 - w.val) (by omega)
      convert h using 1; exact Fin.ext (by dsimp only; omega)
    · have h := hbridge.trans (hright (w.val - (m + 1)) (by omega))
      convert h using 1; exact Fin.ext (by dsimp only; omega)

/-! ### Theorem 16 (`thm:lb-det`, `main.tex:1100-1103`) for cliques -/

/-- **Theorem 16 (`thm:lb-det`, `main.tex:1100-1103`) for cliques**: for every `n ≥ 3`, every
deterministic online strategy `A` in the `DET` family faces a valid request sequence with offline
cost `m = (n - 1) / 2` on which `A` incurs cost at least `m^2 - m + 1`. -/
theorem lb_det_clique {n : ℕ} (hn : 3 ≤ n) {A : DetStrategy (cliqueProblem n)}
    (hA : IsDetMinDistClique A) :
    let m := (n - 1) / 2
    ∃ (reqs : List (Fin n × Fin n)) (offStates : List (cliqueProblem n).State),
      (cliqueProblem n).ValidSchedule (⊥, (1 : Equiv.Perm (Fin n))) reqs offStates ∧
      (cliqueProblem n).scheduleCost (⊥, (1 : Equiv.Perm (Fin n))) reqs offStates = m ∧
      m * m - m + 1 ≤ A.cost (⊥, (1 : Equiv.Perm (Fin n))) reqs := by
  classical
  set m : ℕ := (n - 1) / 2
  have hm_pos : 1 ≤ m := by omega
  have h2m : 2 * m < n := by omega
  have hm_lt : m < n := by omega
  set s₀ : (cliqueProblem n).State := (⊥, (1 : Equiv.Perm (Fin n)))
  have hs₀ : (cliqueProblem n).ValidInit s₀ := rfl
  set x : Fin n := ⟨m, hm_lt⟩
  set yL0 : Fin n := ⟨m - 1, by omega⟩
  set yR0 : Fin n := ⟨m + 1, by omega⟩
  have hstep_graph : ∀ {a b : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hb : 1 ≤ b) (hbm : b ≤ m),
      (∀ (ha' : a < m),
        ¬ (midCliqueGraph n m a b).Reachable ⟨m - a - 1, by omega⟩ ⟨m - a, by omega⟩ ∧
        cliqueMergeStep (midCliqueGraph n m a b) (⟨m - a - 1, by omega⟩, ⟨m - a, by omega⟩) =
          midCliqueGraph n m (a + 1) b) ∧
      (∀ (hb' : b < m),
        ¬ (midCliqueGraph n m a b).Reachable ⟨m + b, by omega⟩ ⟨m + b + 1, by omega⟩ ∧
        cliqueMergeStep (midCliqueGraph n m a b) (⟨m + b, by omega⟩, ⟨m + b + 1, by omega⟩) =
          midCliqueGraph n m a (b + 1)) := by
    intro a b ha ham hb hbm
    have hreach_iff : ∀ u v : Fin n,
        (midCliqueGraph n m a b).Reachable u v ↔
          u = v ∨ (u ∈ midBlock n m a b ∧ v ∈ midBlock n m a b) := by
      intro u v
      constructor
      · rintro ⟨p⟩
        cases p with
        | nil => exact Or.inl rfl
        | @cons _ _ _ h1 q =>
          right
          refine ⟨h1.2.1, ?_⟩
          have hlast := h1.2.2
          clear h1
          induction q with
          | nil => exact hlast
          | cons h2 _ ih => exact ih h2.2.2
      · rintro (rfl | ⟨hu, hv⟩)
        · exact SimpleGraph.Reachable.refl u
        · by_cases huv : u = v
          · subst huv; exact SimpleGraph.Reachable.refl u
          · exact SimpleGraph.Adj.reachable ⟨huv, hu, hv⟩
    constructor
    · intro ha'
      have hnot_in : (⟨m - a - 1, by omega⟩ : Fin n) ∉ midBlock n m a b := by
        simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hnr : ¬ (midCliqueGraph n m a b).Reachable ⟨m - a - 1, by omega⟩ ⟨m - a, by omega⟩ := by
        rw [hreach_iff]; rintro (heq | ⟨h1, _⟩)
        · have := congr_arg Fin.val heq; dsimp only at this; omega
        · exact hnot_in h1
      refine ⟨hnr, ?_⟩
      ext u v
      rw [adj_cliqueMergeStep_iff hnr, hreach_iff, hreach_iff, hreach_iff, hreach_iff]
      simp only [midCliqueGraph, midBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hne, hu, hv⟩ | ⟨hne, hu, hv⟩ | ⟨hne, hu, hv⟩)
        · exact ⟨hne, by omega, by omega⟩
        · rcases hu with rfl | ⟨hu, _⟩ <;> rcases hv with rfl | ⟨hv, _⟩ <;>
            exact ⟨hne, by (try simp only); omega,
              by (try simp only); omega⟩
        · rcases hu with rfl | ⟨hu, _⟩ <;> rcases hv with rfl | ⟨hv, _⟩ <;>
            exact ⟨hne, by (try simp only); omega,
              by (try simp only); omega⟩
      · rintro ⟨hne, hu, hv⟩
        by_cases hu_new : u.val = m - a - 1
        · right; left
          exact ⟨hne, Or.inl (Fin.ext (by dsimp only; omega)), Or.inr ⟨by omega, by omega⟩⟩
        · by_cases hv_new : v.val = m - a - 1
          · right; right
            exact ⟨hne, Or.inr ⟨by omega, by omega⟩, Or.inl (Fin.ext (by dsimp only; omega))⟩
          · left; exact ⟨hne, by omega, by omega⟩
    · intro hb'
      have hnot_in : (⟨m + b + 1, by omega⟩ : Fin n) ∉ midBlock n m a b := by
        simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hnr : ¬ (midCliqueGraph n m a b).Reachable ⟨m + b, by omega⟩ ⟨m + b + 1, by omega⟩ := by
        rw [hreach_iff]; rintro (heq | ⟨_, h2⟩)
        · have := congr_arg Fin.val heq; dsimp only at this; omega
        · exact hnot_in h2
      refine ⟨hnr, ?_⟩
      ext u v
      rw [adj_cliqueMergeStep_iff hnr, hreach_iff, hreach_iff, hreach_iff, hreach_iff]
      simp only [midCliqueGraph, midBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hne, hu, hv⟩ | ⟨hne, hu, hv⟩ | ⟨hne, hu, hv⟩)
        · exact ⟨hne, by omega, by omega⟩
        · rcases hu with rfl | ⟨hu, _⟩ <;> rcases hv with rfl | ⟨hv, _⟩ <;>
            exact ⟨hne, by (try simp only); omega,
              by (try simp only); omega⟩
        · rcases hu with rfl | ⟨hu, _⟩ <;> rcases hv with rfl | ⟨hv, _⟩ <;>
            exact ⟨hne, by (try simp only); omega,
              by (try simp only); omega⟩
      · rintro ⟨hne, hu, hv⟩
        by_cases hu_new : u.val = m + b + 1
        · right; right
          exact ⟨hne, Or.inl (Fin.ext (by dsimp only; omega)), Or.inr ⟨by omega, by omega⟩⟩
        · by_cases hv_new : v.val = m + b + 1
          · right; left
            exact ⟨hne, Or.inr ⟨by omega, by omega⟩, Or.inl (Fin.ext (by dsimp only; omega))⟩
          · left; exact ⟨hne, by omega, by omega⟩
  have hmid_comp : ∀ {a b : ℕ}, 1 ≤ a → a ≤ m → 1 ≤ b → b ≤ m →
      midBlock n m a b ∈ components (midCliqueGraph n m a b) := by
    intro a b ha ham hb hbm
    have heq : compFinset (midCliqueGraph n m a b) yL0 = midBlock n m a b := by
      ext w; simp only [mem_compFinset]
      have hyL : yL0 ∈ midBlock n m a b := by
        simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, yL0]; omega
      constructor
      · rintro ⟨p⟩; cases p with
        | nil => exact hyL
        | cons h1 q =>
          have hlast := h1.2.2; clear h1
          induction q with
          | nil => exact hlast
          | cons h2 _ ih => exact ih h2.2.2
      · intro hw; by_cases hvw : yL0 = w
        · subst hvw; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ⟨hvw, hyL, hw⟩
    exact heq ▸ compFinset_mem_components _ yL0
  have hind : ∀ k : ℕ, k ≤ 2 * m - 2 →
      ∃ (reqs : List (Fin n × Fin n)) (offStates : List (cliqueProblem n).State) (a b : ℕ),
        1 ≤ a ∧ a ≤ m ∧ 1 ≤ b ∧ b ≤ m ∧ a + b = k + 2 ∧ (a ≤ b + 1 ∧ b ≤ a + 1) ∧
        cliqueGraphAfter (⊥ : SimpleGraph (Fin n)) reqs = midCliqueGraph n m a b ∧
        (cliqueProblem n).ValidSchedule s₀ reqs offStates ∧
        (cliqueProblem n).scheduleCost s₀ reqs offStates = m ∧
        ((cliqueProblem n).finalState s₀ offStates) =
          (midCliqueGraph n m a b, shiftLeftPerm n m hm_lt) ∧
        kendallDist (1 : Equiv.Perm (Fin n)) (A.project (A.runMem (A.init s₀) reqs)).2 ≤ min a b ∧
        1 + ((k + 1) / 2) * (((k + 1) / 2) + 1) ≤ A.cost s₀ reqs := by
    intro k
    induction k with
    | zero =>
      intro _
      have hnr0 : ¬ (⊥ : SimpleGraph (Fin n)).Reachable yL0 yR0 := by
        rw [SimpleGraph.reachable_bot]
        intro heq; have := congr_arg Fin.val heq; simp only [yL0, yR0] at this; omega
      have hG1 : cliqueMergeStep (⊥ : SimpleGraph (Fin n)) (yL0, yR0) = midCliqueGraph n m 1 1 := by
        ext u v
        rw [adj_cliqueMergeStep_iff hnr0]
        simp only [SimpleGraph.bot_adj, SimpleGraph.reachable_bot, false_or, midCliqueGraph,
          midBlock, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hne, rfl, rfl⟩ | ⟨hne, rfl, rfl⟩) <;>
            (simp only [yL0, yR0]; refine ⟨hne, ?_, ?_⟩ <;> omega)
        · rintro ⟨hne, hu, hv⟩
          have hu' : u = yL0 ∨ u = yR0 := by
            rcases hu with ⟨_, _⟩ | ⟨_, _⟩
            · left; exact Fin.ext (by simp [yL0]; omega)
            · right; exact Fin.ext (by simp [yR0]; omega)
          have hv' : v = yL0 ∨ v = yR0 := by
            rcases hv with ⟨_, _⟩ | ⟨_, _⟩
            · left; exact Fin.ext (by simp [yL0]; omega)
            · right; exact Fin.ext (by simp [yR0]; omega)
          rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
          · exact absurd rfl hne
          · exact Or.inl ⟨hne, rfl, rfl⟩
          · exact Or.inr ⟨hne, rfl, rfl⟩
          · exact absurd rfl hne
      have hmin1 := isMinLA_midCliqueGraph_perms hm_lt hm_pos (by omega : m + 1 < n)
      have hstep := (A.valid_step (yL0, yR0) (A.valid_init hs₀).1).2
      rw [(A.valid_init hs₀).2] at hstep
      have hG1_on : (A.project (A.step (A.init s₀) (yL0, yR0))).1 = midCliqueGraph n m 1 1 := by
        rw [hstep.2.1, hG1]
      have hdist_le_1 : kendallDist (1 : Equiv.Perm (Fin n))
          (A.project (A.runMem (A.init s₀) [(yL0, yR0)])).2 ≤ min 1 1 := by
        rw [DetStrategy.runMem_cons, DetStrategy.runMem_nil, min_self]
        have hnr_on : ¬ (A.project (A.runMem (A.init s₀) [])).1.Reachable yL0 yR0 := by
          rw [DetStrategy.runMem_nil, (A.valid_init hs₀).2]; exact hnr0
        have hle := hA.le hs₀ [] (yL0, yR0) hnr_on
          (by rw [DetStrategy.runMem_nil, hG1_on]; exact hmin1.1)
        rw [DetStrategy.runMem_nil, kendallDist_one_placeMidLeftPerm hm_lt hm_pos] at hle
        exact hle
      refine ⟨[(yL0, yR0)], [(midCliqueGraph n m 1 1, shiftLeftPerm n m hm_lt)], 1, 1,
        le_rfl, hm_pos, le_rfl, hm_pos, rfl, ⟨by omega, by omega⟩, ?_, ?_, ?_, rfl,
        hdist_le_1, ?_⟩
      · rw [cliqueGraphAfter_cons, cliqueGraphAfter_nil, hG1]
      · refine ⟨⟨isCliqueGraph_bot, hG1.symm, fun _ ↦ hmin1.2.2, fun hr ↦ absurd hr hnr0⟩, trivial⟩
      · rw [Problem.scheduleCost_cons, Problem.scheduleCost_nil, add_zero]
        exact kendallDist_one_shiftLeftPerm hm_lt
      · have hmin_on : IsMinLA (midCliqueGraph n m 1 1)
            (A.project (A.step (A.init s₀) (yL0, yR0))).2 := hG1_on ▸ hstep.2.2.1 hnr0
        have hcl1 : IsCliqueGraph (midCliqueGraph n m 1 1) :=
          hG1 ▸ isCliqueGraph_cliqueMergeStep isCliqueGraph_bot _
        have hcontig1 : IsContiguous (A.project (A.step (A.init s₀) (yL0, yR0))).2
            (midBlock n m 1 1) :=
          (isMinLA_cliqueGraph_iff hcl1 _).mp hmin_on _ (hmid_comp le_rfl hm_pos le_rfl hm_pos)
        have hdisj_x : Disjoint ({x} : Finset (Fin n)) (midBlock n m 1 1) := by
          rw [Finset.disjoint_singleton_left]
          simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, x]; omega
        have hdist1 : 1 ≤ kendallDist (1 : Equiv.Perm (Fin n))
            (A.project (A.step (A.init s₀) (yL0, yR0))).2 := by
          have hd := midBlock_dist_ge hm_lt hm_pos (by omega : m + 1 < n)
            (A.project (A.step (A.init s₀) (yL0, yR0))).2
          rcases block_left_or_right (isContiguous_singleton _ x) hcontig1 hdisj_x with hL | hR
          · exact hd.1 fun y hy ↦ hL x (Finset.mem_singleton_self x) y hy
          · exact hd.2 fun y hy ↦ hR y hy x (Finset.mem_singleton_self x)
        rw [A.cost_eq_costFrom hs₀, DetStrategy.costFrom_cons, DetStrategy.costFrom_nil, add_zero,
          (A.valid_init hs₀).2]
        change 1 + 0 ≤ kendallDist (1 : Equiv.Perm (Fin n))
          (A.project (A.step (A.init s₀) (yL0, yR0))).2
        omega
    | succ k ih =>
      intro hk
      obtain ⟨reqs, offStates, a, b, ha, ham, hb, hbm, hab_sum, hab_diff, hG_after, hv_pre,
        hcost_pre, hfin_pre, hdist_cur_le, hACost_pre⟩ := ih (by omega)
      set mMem := A.runMem (A.init s₀) reqs
      set πCur := (A.project mMem).2
      have hG_on : (A.project mMem).1 = midCliqueGraph n m a b := by
        rw [detClique_graph_eq A hs₀ reqs]; exact hG_after
      have hcl_cur : IsCliqueGraph (midCliqueGraph n m a b) := by
        rw [← hG_after]
        have haux : ∀ (G : SimpleGraph (Fin n)) (rs : List (Fin n × Fin n)),
            IsCliqueGraph G → IsCliqueGraph (cliqueGraphAfter G rs) := by
          intro G rs
          induction rs generalizing G with
          | nil => rw [cliqueGraphAfter_nil]; exact id
          | cons r' rs' ih' =>
            intro h; rw [cliqueGraphAfter_cons]
            exact ih' _ (isCliqueGraph_cliqueMergeStep h r')
        exact haux ⊥ reqs isCliqueGraph_bot
      have hmin_cur : IsMinLA (midCliqueGraph n m a b) πCur := by
        have hsched := A.validSchedule_states hs₀ reqs
        have haux_min : ∀ (s : (cliqueProblem n).State) (rs : List (Fin n × Fin n))
            (st : List (cliqueProblem n).State),
            IsMinLA s.1 s.2 → (cliqueProblem n).ValidSchedule s rs st →
            IsMinLA ((cliqueProblem n).finalState s st).1
              ((cliqueProblem n).finalState s st).2 := by
          intro s rs st hms hv'
          induction hv' using Problem.ValidSchedule.induction (P := cliqueProblem n) with
          | nil _ => exact hms
          | cons a' req' _ b' _ hst _ ih' =>
            apply ih'
            by_cases hmr : ¬ a'.1.Reachable req'.1 req'.2
            · exact hst.2.2.1 hmr
            · have hr := not_not.mp hmr
              have hg : b'.1 = a'.1 := by rw [hst.2.1, cliqueMergeStep_of_reachable hr]
              rw [hg, hst.2.2.2 hr]; exact hms
        have hfin_eq : (cliqueProblem n).finalState s₀ (A.states s₀ reqs) = A.project mMem := by
          have := A.finalState_statesFrom (A.init s₀) reqs
          rwa [(A.valid_init hs₀).2] at this
        have hm' := haux_min s₀ reqs (A.states s₀ reqs) (isMinLA_bot _) hsched
        rw [hfin_eq, hG_on] at hm'
        exact hm'
      have hcontig_cur : IsContiguous πCur (midBlock n m a b) :=
        (isMinLA_cliqueGraph_iff hcl_cur πCur).mp hmin_cur _ (hmid_comp ha ham hb hbm)
      have hdisj_x : Disjoint ({x} : Finset (Fin n)) (midBlock n m a b) := by
        rw [Finset.disjoint_singleton_left]
        simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, x]; omega
      have hcost_append : ∀ r_next : Fin n × Fin n,
          A.cost s₀ (reqs ++ [r_next]) =
            A.cost s₀ reqs + kendallDist πCur (A.project (A.step mMem r_next)).2 := by
        intro r_next
        rw [A.cost_eq_costFrom hs₀, A.cost_eq_costFrom hs₀]
        have haux : ∀ (m₀ : A.Mem) (l : List (cliqueProblem n).Req),
            A.costFrom m₀ (l ++ [r_next]) =
              A.costFrom m₀ l +
                kendallDist (A.project (A.runMem m₀ l)).2
                  (A.project (A.step (A.runMem m₀ l) r_next)).2 := by
          intro m₀ l
          induction l generalizing m₀ with
          | nil =>
            rw [List.nil_append, DetStrategy.costFrom_cons, DetStrategy.costFrom_nil,
              DetStrategy.costFrom_nil, add_zero, zero_add, DetStrategy.runMem_nil]
          | cons r' rs' ihl =>
            rw [List.cons_append, DetStrategy.costFrom_cons, DetStrategy.costFrom_cons,
              DetStrategy.runMem_cons, ihl (A.step m₀ r'), Nat.add_assoc]
        exact haux (A.init s₀) reqs
      have hrun_app : ∀ r_next : Fin n × Fin n,
          A.runMem (A.init s₀) (reqs ++ [r_next]) = A.step mMem r_next := by
        intro r_next
        have haux : ∀ (m₀ : A.Mem) (l : List (cliqueProblem n).Req),
            A.runMem m₀ (l ++ [r_next]) = A.step (A.runMem m₀ l) r_next := by
          intro m₀ l; induction l generalizing m₀ with
          | nil => rfl
          | cons a' as' ihl => exact ihl (A.step m₀ a')
        exact haux (A.init s₀) reqs
      have hG_app_fn : ∀ r_next : Fin n × Fin n,
          cliqueGraphAfter (⊥ : SimpleGraph (Fin n)) (reqs ++ [r_next]) =
            cliqueMergeStep (midCliqueGraph n m a b) r_next := by
        intro r_next
        rw [cliqueGraphAfter_append, cliqueGraphAfter_cons, cliqueGraphAfter_nil, hG_after]
      rcases block_left_or_right (isContiguous_singleton πCur x) hcontig_cur hdisj_x with hL | hR
      · have ha_le_b : a ≤ b := by
          have hd := (midBlock_dist_ge hm_lt ham (by omega) πCur).1
            fun y hy ↦ hL x (Finset.mem_singleton_self x) y hy
          omega
        have ha_lt_m : a < m := by omega
        set r_next : Fin n × Fin n := (⟨m - a - 1, by omega⟩, ⟨m - a, by omega⟩)
        obtain ⟨hnr, hG_next⟩ := (hstep_graph ha ham hb hbm).1 ha_lt_m
        have hmin_next := isMinLA_midCliqueGraph_perms hm_lt (by omega : a + 1 ≤ m)
          (by omega : m + b < n)
        have hnr_on : ¬ (A.project mMem).1.Reachable r_next.1 r_next.2 := hG_on.symm ▸ hnr
        have hstep_on := (A.valid_step r_next (A.validMem_runMem (A.valid_init hs₀).1 reqs)).2
        have hG_next_on : (A.project (A.step mMem r_next)).1 = midCliqueGraph n m (a + 1) b := by
          rw [hstep_on.2.1, hG_on, hG_next]
        have hdist_next_min : kendallDist (1 : Equiv.Perm (Fin n))
            (A.project (A.runMem (A.init s₀) (reqs ++ [r_next]))).2 ≤ min (a + 1) b := by
          rw [hrun_app, le_min_iff]
          constructor
          · have hle := hA.le hs₀ reqs r_next hnr_on (hG_next_on.symm ▸ hmin_next.1)
            rwa [kendallDist_one_placeMidLeftPerm hm_lt (by omega)] at hle
          · have hle := hA.le hs₀ reqs r_next hnr_on (hG_next_on.symm ▸ hmin_next.2.1)
            rwa [kendallDist_one_placeMidRightPerm (by omega)] at hle
        have hstep_off : (cliqueProblem n).ValidStep
            (midCliqueGraph n m a b, shiftLeftPerm n m hm_lt) r_next
            (midCliqueGraph n m (a + 1) b, shiftLeftPerm n m hm_lt) :=
          ⟨hcl_cur, hG_next.symm, fun _ ↦ hmin_next.2.2, fun hr ↦ absurd hr hnr⟩
        refine ⟨reqs ++ [r_next],
          offStates ++ [(midCliqueGraph n m (a + 1) b, shiftLeftPerm n m hm_lt)],
          a + 1, b, by omega, by omega, hb, hbm, by omega, ⟨by omega, by omega⟩,
          by rw [hG_app_fn, hG_next], ?_, ?_, ?_, hdist_next_min, ?_⟩
        · exact Problem.validSchedule_append _ hv_pre (by rw [hfin_pre]; exact ⟨hstep_off, trivial⟩)
        · rw [Problem.scheduleCost_append _ hv_pre.length_eq, hcost_pre, hfin_pre,
            Problem.scheduleCost_cons, Problem.scheduleCost_nil, add_zero]
          change m + kendallDist (shiftLeftPerm n m hm_lt) (shiftLeftPerm n m hm_lt) = m
          rw [kendallDist_self, add_zero]
        · rw [Problem.finalState_append, hfin_pre]; rfl
        · rw [hcost_append r_next]
          by_cases hab_eq : a = b
          · set πNext := (A.project (A.step mMem r_next)).2
            have hdist_next_le : kendallDist (1 : Equiv.Perm (Fin n)) πNext ≤ b := by
              rw [hrun_app] at hdist_next_min; exact hdist_next_min.trans (min_le_right _ _)
            have hcl_next : IsCliqueGraph (midCliqueGraph n m (a + 1) b) :=
              hG_next ▸ isCliqueGraph_cliqueMergeStep hcl_cur r_next
            have hmin_next_on : IsMinLA (midCliqueGraph n m (a + 1) b) πNext :=
              hG_next_on ▸ hstep_on.2.2.1 hnr_on
            have hcontig_next : IsContiguous πNext (midBlock n m (a + 1) b) :=
              (isMinLA_cliqueGraph_iff hcl_next πNext).mp hmin_next_on _
                (hmid_comp (by omega) (by omega) hb hbm)
            have hdisj_x' : Disjoint ({x} : Finset (Fin n)) (midBlock n m (a + 1) b) := by
              rw [Finset.disjoint_singleton_left]
              simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, x]; omega
            have hR_next : ∀ y ∈ midBlock n m (a + 1) b, πNext y < πNext x := by
              rcases block_left_or_right (isContiguous_singleton πNext x) hcontig_next hdisj_x' with
                hL' | hR'
              · exfalso
                have hd := (midBlock_dist_ge hm_lt (by omega : a + 1 ≤ m) (by omega) πNext).1
                  fun y hy ↦ hL' x (Finset.mem_singleton_self x) y hy
                omega
              · exact fun y hy ↦ hR' y hy x (Finset.mem_singleton_self x)
            have hcross_ab : kendallDist πCur πNext ≥ a + b := by
              refine kendallDist_ge_card_midBlock hm_lt ham (by omega) (Or.inl ⟨?_, ?_⟩)
              · exact fun y hy ↦ hL x (Finset.mem_singleton_self x) y hy
              · intro y hy
                refine hR_next y ?_
                simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; omega
            have harith : ((k + 1 + 1) / 2) * (((k + 1 + 1) / 2) + 1) =
                ((k + 1) / 2) * (((k + 1) / 2) + 1) + (a + b) := by
              have h1 : (k + 1 + 1) / 2 = a := by omega
              have h2 : (k + 1) / 2 = a - 1 := by omega
              rw [h1, h2, ← hab_eq]; zify [ha]; ring
            omega
          · have hsame : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
            rw [hsame]; omega
      · have hb_le_a : b ≤ a := by
          have hd := (midBlock_dist_ge hm_lt ham (by omega) πCur).2
            fun y hy ↦ hR y hy x (Finset.mem_singleton_self x)
          omega
        have hb_lt_m : b < m := by omega
        set r_next : Fin n × Fin n := (⟨m + b, by omega⟩, ⟨m + b + 1, by omega⟩)
        obtain ⟨hnr, hG_next⟩ := (hstep_graph ha ham hb hbm).2 hb_lt_m
        have hmin_next := isMinLA_midCliqueGraph_perms hm_lt ham (by omega : m + (b + 1) < n)
        have hnr_on : ¬ (A.project mMem).1.Reachable r_next.1 r_next.2 := hG_on.symm ▸ hnr
        have hstep_on := (A.valid_step r_next (A.validMem_runMem (A.valid_init hs₀).1 reqs)).2
        have hG_next_on : (A.project (A.step mMem r_next)).1 = midCliqueGraph n m a (b + 1) := by
          rw [hstep_on.2.1, hG_on, hG_next]
        have hdist_next_min : kendallDist (1 : Equiv.Perm (Fin n))
            (A.project (A.runMem (A.init s₀) (reqs ++ [r_next]))).2 ≤ min a (b + 1) := by
          rw [hrun_app, le_min_iff]
          constructor
          · have hle := hA.le hs₀ reqs r_next hnr_on (hG_next_on.symm ▸ hmin_next.1)
            rwa [kendallDist_one_placeMidLeftPerm hm_lt ham] at hle
          · have hle := hA.le hs₀ reqs r_next hnr_on (hG_next_on.symm ▸ hmin_next.2.1)
            rwa [kendallDist_one_placeMidRightPerm (by omega)] at hle
        have hstep_off : (cliqueProblem n).ValidStep
            (midCliqueGraph n m a b, shiftLeftPerm n m hm_lt) r_next
            (midCliqueGraph n m a (b + 1), shiftLeftPerm n m hm_lt) :=
          ⟨hcl_cur, hG_next.symm, fun _ ↦ hmin_next.2.2, fun hr ↦ absurd hr hnr⟩
        refine ⟨reqs ++ [r_next],
          offStates ++ [(midCliqueGraph n m a (b + 1), shiftLeftPerm n m hm_lt)],
          a, b + 1, ha, ham, by omega, by omega, by omega, ⟨by omega, by omega⟩,
          by rw [hG_app_fn, hG_next], ?_, ?_, ?_, hdist_next_min, ?_⟩
        · exact Problem.validSchedule_append _ hv_pre (by rw [hfin_pre]; exact ⟨hstep_off, trivial⟩)
        · rw [Problem.scheduleCost_append _ hv_pre.length_eq, hcost_pre, hfin_pre,
            Problem.scheduleCost_cons, Problem.scheduleCost_nil, add_zero]
          change m + kendallDist (shiftLeftPerm n m hm_lt) (shiftLeftPerm n m hm_lt) = m
          rw [kendallDist_self, add_zero]
        · rw [Problem.finalState_append, hfin_pre]; rfl
        · rw [hcost_append r_next]
          by_cases hab_eq : a = b
          · set πNext := (A.project (A.step mMem r_next)).2
            have hdist_next_le : kendallDist (1 : Equiv.Perm (Fin n)) πNext ≤ a := by
              rw [hrun_app] at hdist_next_min; exact hdist_next_min.trans (min_le_left _ _)
            have hcl_next : IsCliqueGraph (midCliqueGraph n m a (b + 1)) :=
              hG_next ▸ isCliqueGraph_cliqueMergeStep hcl_cur r_next
            have hmin_next_on : IsMinLA (midCliqueGraph n m a (b + 1)) πNext :=
              hG_next_on ▸ hstep_on.2.2.1 hnr_on
            have hcontig_next : IsContiguous πNext (midBlock n m a (b + 1)) :=
              (isMinLA_cliqueGraph_iff hcl_next πNext).mp hmin_next_on _
                (hmid_comp ha ham (by omega) (by omega))
            have hdisj_x' : Disjoint ({x} : Finset (Fin n)) (midBlock n m a (b + 1)) := by
              rw [Finset.disjoint_singleton_left]
              simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, x]; omega
            have hL_next : ∀ y ∈ midBlock n m a (b + 1), πNext x < πNext y := by
              rcases block_left_or_right (isContiguous_singleton πNext x) hcontig_next hdisj_x' with
                hL' | hR'
              · exact fun y hy ↦ hL' x (Finset.mem_singleton_self x) y hy
              · exfalso
                have hd := (midBlock_dist_ge hm_lt ham (by omega : m + (b + 1) < n) πNext).2
                  fun y hy ↦ hR' y hy x (Finset.mem_singleton_self x)
                omega
            have hcross_ab : kendallDist πCur πNext ≥ a + b := by
              refine kendallDist_ge_card_midBlock hm_lt ham (by omega) (Or.inr ⟨?_, ?_⟩)
              · exact fun y hy ↦ hR y hy x (Finset.mem_singleton_self x)
              · intro y hy
                refine hL_next y ?_
                simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; omega
            have harith : ((k + 1 + 1) / 2) * (((k + 1 + 1) / 2) + 1) =
                ((k + 1) / 2) * (((k + 1) / 2) + 1) + (a + b) := by
              have h1 : (k + 1 + 1) / 2 = a := by omega
              have h2 : (k + 1) / 2 = a - 1 := by omega
              rw [h1, h2, ← hab_eq]; zify [ha]; ring
            omega
          · have hsame : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
            rw [hsame]; omega
  obtain ⟨reqs, offStates, _, _, _, _, _, _, _, _, _, hv, hcost, _, _, hAcost⟩ :=
    hind (2 * m - 2) le_rfl
  refine ⟨reqs, offStates, hv, hcost, ?_⟩
  have hq : (2 * m - 2 + 1) / 2 = m - 1 := by omega
  rw [hq] at hAcost
  have hm_eq : 1 + (m - 1) * (m - 1 + 1) = m * m - m + 1 := by
    have hmm : m ≤ m * m := by nlinarith
    zify [hm_pos, hmm]; ring
  omega

/-! ### Theorem 16 (`thm:lb-det`, `main.tex:1100-1103`) for lines -/

/-- **Theorem 16 (`thm:lb-det`, `main.tex:1100-1103`) for lines**: for every `n ≥ 3`, every
deterministic online strategy `A` in the `DET` family faces a valid request sequence with offline
cost `m = (n - 1) / 2` on which `A` incurs cost at least `m^2 - m + 1`. -/
theorem lb_det_line {n : ℕ} (hn : 3 ≤ n) {A : DetStrategy (lineProblem n)}
    (hA : IsDetMinDistLine A) :
    let m := (n - 1) / 2
    ∃ (reqs : List (Fin n × Fin n)) (offStates : List (lineProblem n).State),
      (lineProblem n).ValidSchedule (⊥, (1 : Equiv.Perm (Fin n))) reqs offStates ∧
      (lineProblem n).scheduleCost (⊥, (1 : Equiv.Perm (Fin n))) reqs offStates = m ∧
      m * m - m + 1 ≤ A.cost (⊥, (1 : Equiv.Perm (Fin n))) reqs := by
  classical
  set m : ℕ := (n - 1) / 2
  have hm_pos : 1 ≤ m := by omega
  have h2m : 2 * m < n := by omega
  have hm_lt : m < n := by omega
  set s₀ : (lineProblem n).State := (⊥, (1 : Equiv.Perm (Fin n)))
  have hs₀ : (lineProblem n).ValidInit s₀ := rfl
  set x : Fin n := ⟨m, hm_lt⟩
  set yL0 : Fin n := ⟨m - 1, by omega⟩
  set yR0 : Fin n := ⟨m + 1, by omega⟩
  have hstep_graph : ∀ {a b : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hb : 1 ≤ b) (hbm : b ≤ m),
      (∀ (ha' : a < m),
        IsValidLineMerge (midLineGraph n m a b) (⟨m - a - 1, by omega⟩, ⟨m - a, by omega⟩) ∧
        lineMergeStep (midLineGraph n m a b) (⟨m - a - 1, by omega⟩, ⟨m - a, by omega⟩) =
          midLineGraph n m (a + 1) b) ∧
      (∀ (hb' : b < m),
        IsValidLineMerge (midLineGraph n m a b) (⟨m + b, by omega⟩, ⟨m + b + 1, by omega⟩) ∧
        lineMergeStep (midLineGraph n m a b) (⟨m + b, by omega⟩, ⟨m + b + 1, by omega⟩) =
          midLineGraph n m a (b + 1)) := by
    intro a b ha ham hb hbm
    have hdeg_out : ∀ v : Fin n, v ∉ midBlock n m a b →
        vertexDegree (midLineGraph n m a b) v = 0 := by
      intro v hv
      rw [vertexDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hadj; exact hv hadj.1
    have hnot_reach_out : ∀ u v : Fin n, u ∉ midBlock n m a b → v ∈ midBlock n m a b →
        ¬ (midLineGraph n m a b).Reachable u v := by
      intro u v hu hv ⟨p⟩
      cases p with
      | nil => exact hu hv
      | cons h1 _ => exact hu h1.1
    constructor
    · intro ha'
      set uL : Fin n := ⟨m - a - 1, by omega⟩
      set vL : Fin n := ⟨m - a, by omega⟩
      have huL_out : uL ∉ midBlock n m a b := by
        simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, uL]; omega
      have hvL_in : vL ∈ midBlock n m a b := by
        simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, vL]; omega
      have hdeg_uL : vertexDegree (midLineGraph n m a b) uL ≤ 1 := by
        rw [hdeg_out uL huL_out]; omega
      have hdeg_vL : vertexDegree (midLineGraph n m a b) vL ≤ 1 := by
        rw [vertexDegree_eq_card_filter]
        let nxt : Fin n := if a = 1 then ⟨m + 1, by omega⟩ else ⟨m - a + 1, by omega⟩
        have hsub : (Finset.univ.filter fun w : Fin n ↦ (midLineGraph n m a b).Adj vL w) ⊆
            {nxt} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨_, hw_in, hrel⟩ := hw.2
          simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hw_in
          rw [Finset.mem_singleton]
          apply Fin.ext
          simp only [nxt, vL] at hrel ⊢
          split_ifs <;> simp only <;>
            rcases hrel with (h1 | h1) | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have hvalid : IsValidLineMerge (midLineGraph n m a b) (uL, vL) := by
        rw [isValidLineMerge_iff]
        exact ⟨hnot_reach_out uL vL huL_out hvL_in, hdeg_uL, hdeg_vL⟩
      refine ⟨hvalid, ?_⟩
      ext u v
      rw [adj_lineMergeStep_iff hvalid]
      simp only [midLineGraph, midBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hu, hv, hrel⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨by omega, by omega, hrel⟩
        · refine ⟨by simp [uL]; omega, by simp [vL]; omega,
            Or.inl (Or.inl (by simp [uL, vL]; omega))⟩
        · refine ⟨by simp [vL]; omega, by simp [uL]; omega,
            Or.inl (Or.inr (by simp [uL, vL]; omega))⟩
      · rintro ⟨hu, hv, hrel⟩
        by_cases hu_new : u.val = m - a - 1
        · right; left
          refine ⟨Fin.ext (by simp [uL]; omega), Fin.ext (by
            simp only [vL]
            rcases hrel with (h1 | h1) | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)⟩
        · by_cases hv_new : v.val = m - a - 1
          · right; right
            refine ⟨Fin.ext (by
              simp only [vL]
              rcases hrel with (h1 | h1) | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega),
              Fin.ext (by simp [uL]; omega)⟩
          · left; exact ⟨by omega, by omega, hrel⟩
    · intro hb'
      set uR : Fin n := ⟨m + b, by omega⟩
      set vR : Fin n := ⟨m + b + 1, by omega⟩
      have hvR_out : vR ∉ midBlock n m a b := by
        simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, vR]; omega
      have huR_in : uR ∈ midBlock n m a b := by
        simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, uR]; omega
      have hdeg_vR : vertexDegree (midLineGraph n m a b) vR ≤ 1 := by
        rw [hdeg_out vR hvR_out]; omega
      have hdeg_uR : vertexDegree (midLineGraph n m a b) uR ≤ 1 := by
        rw [vertexDegree_eq_card_filter]
        let prv : Fin n := if b = 1 then ⟨m - 1, by omega⟩ else ⟨m + b - 1, by omega⟩
        have hsub : (Finset.univ.filter fun w : Fin n ↦ (midLineGraph n m a b).Adj uR w) ⊆
            {prv} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨_, hw_in, hrel⟩ := hw.2
          simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hw_in
          rw [Finset.mem_singleton]
          apply Fin.ext
          simp only [prv, uR] at hrel ⊢
          split_ifs <;> simp only <;>
            rcases hrel with (h1 | h1) | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have hvalid : IsValidLineMerge (midLineGraph n m a b) (uR, vR) := by
        rw [isValidLineMerge_iff]
        refine ⟨fun h ↦ hnot_reach_out vR uR hvR_out huR_in h.symm, hdeg_uR, hdeg_vR⟩
      refine ⟨hvalid, ?_⟩
      ext u v
      rw [adj_lineMergeStep_iff hvalid]
      simp only [midLineGraph, midBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hu, hv, hrel⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨by omega, by omega, hrel⟩
        · refine ⟨by simp [uR]; omega, by simp [vR], Or.inl (Or.inl (by simp [uR, vR]))⟩
        · refine ⟨by simp [vR], by simp [uR]; omega, Or.inl (Or.inr (by simp [uR, vR]))⟩
      · rintro ⟨hu, hv, hrel⟩
        by_cases hv_new : v.val = m + b + 1
        · right; left
          refine ⟨Fin.ext (by
            simp only [uR]
            rcases hrel with (h1 | h1) | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega),
            Fin.ext (by simp [vR]; omega)⟩
        · by_cases hu_new : u.val = m + b + 1
          · right; right
            refine ⟨Fin.ext (by simp [vR]; omega), Fin.ext (by
              simp only [uR]
              rcases hrel with (h1 | h1) | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)⟩
          · left; exact ⟨by omega, by omega, hrel⟩
  have hind : ∀ k : ℕ, k ≤ 2 * m - 2 →
      ∃ (reqs : List (Fin n × Fin n)) (offStates : List (lineProblem n).State) (a b : ℕ),
        1 ≤ a ∧ a ≤ m ∧ 1 ≤ b ∧ b ≤ m ∧ a + b = k + 2 ∧ (a ≤ b + 1 ∧ b ≤ a + 1) ∧
        IsLineGraph (midLineGraph n m a b) ∧
        lineGraphAfter (⊥ : SimpleGraph (Fin n)) reqs = midLineGraph n m a b ∧
        (lineProblem n).ValidSchedule s₀ reqs offStates ∧
        (lineProblem n).scheduleCost s₀ reqs offStates = m ∧
        ((lineProblem n).finalState s₀ offStates) =
          (midLineGraph n m a b, shiftLeftPerm n m hm_lt) ∧
        kendallDist (1 : Equiv.Perm (Fin n)) (A.project (A.runMem (A.init s₀) reqs)).2 ≤ min a b ∧
        1 + ((k + 1) / 2) * (((k + 1) / 2) + 1) ≤ A.cost s₀ reqs := by
    intro k
    induction k with
    | zero =>
      intro _
      have hval0 : IsValidLineMerge (⊥ : SimpleGraph (Fin n)) (yL0, yR0) := by
        rw [isValidLineMerge_iff]
        refine ⟨?_, by rw [vertexDegree_bot]; omega, by rw [vertexDegree_bot]; omega⟩
        rw [SimpleGraph.reachable_bot]
        intro heq; have := congr_arg Fin.val heq; simp only [yL0, yR0] at this; omega
      have hG1 : lineMergeStep (⊥ : SimpleGraph (Fin n)) (yL0, yR0) = midLineGraph n m 1 1 := by
        ext u v
        rw [adj_lineMergeStep_iff hval0]
        simp only [SimpleGraph.bot_adj, false_or, midLineGraph, midBlock, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · refine ⟨by simp [yL0]; omega, by simp [yR0],
              Or.inr (Or.inl ⟨by simp [yL0]; omega, by simp [yR0]⟩)⟩
          · refine ⟨by simp [yR0], by simp [yL0]; omega,
              Or.inr (Or.inr ⟨by simp [yL0]; omega, by simp [yR0]⟩)⟩
        · rintro ⟨hu, hv, hrel⟩
          rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hv with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases hrel with (h1 | h1) | ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first | omega | exact Or.inl ⟨Fin.ext (by simp [yL0]; omega),
              Fin.ext (by simp [yR0]; omega)⟩ |
            exact Or.inr ⟨Fin.ext (by simp [yR0]; omega), Fin.ext (by simp [yL0]; omega)⟩
      have hL1 : IsLineGraph (midLineGraph n m 1 1) :=
        hG1 ▸ isLineGraph_lineMergeStep isLineGraph_bot (yL0, yR0)
      have hmin1 := isMinLA_midLineGraph_perms hm_lt hm_pos (by omega : m + 1 < n) hL1
      have hstep := (A.valid_step (yL0, yR0) (A.valid_init hs₀).1).2
      rw [(A.valid_init hs₀).2] at hstep
      have hG1_on : (A.project (A.step (A.init s₀) (yL0, yR0))).1 = midLineGraph n m 1 1 := by
        rw [hstep.2.1, hG1]
      have hdist_le_1 : kendallDist (1 : Equiv.Perm (Fin n))
          (A.project (A.runMem (A.init s₀) [(yL0, yR0)])).2 ≤ min 1 1 := by
        rw [DetStrategy.runMem_cons, DetStrategy.runMem_nil, min_self]
        have hval_on : IsValidLineMerge (A.project (A.runMem (A.init s₀) [])).1 (yL0, yR0) := by
          rw [DetStrategy.runMem_nil, (A.valid_init hs₀).2]; exact hval0
        have hle := hA.le hs₀ [] (yL0, yR0) hval_on
          (by rw [DetStrategy.runMem_nil, hG1_on]; exact hmin1.1)
        rw [DetStrategy.runMem_nil, kendallDist_one_placeMidLeftPerm hm_lt hm_pos] at hle
        exact hle
      refine ⟨[(yL0, yR0)], [(midLineGraph n m 1 1, shiftLeftPerm n m hm_lt)], 1, 1,
        le_rfl, hm_pos, le_rfl, hm_pos, rfl, ⟨by omega, by omega⟩, hL1, ?_, ?_, ?_, rfl,
        hdist_le_1, ?_⟩
      · rw [lineGraphAfter_cons, lineGraphAfter_nil, hG1]
      · refine ⟨⟨isLineGraph_bot, hG1.symm, fun _ ↦ hmin1.2.2, fun hnv ↦ absurd hval0 hnv⟩, trivial⟩
      · rw [Problem.scheduleCost_cons, Problem.scheduleCost_nil, add_zero]
        exact kendallDist_one_shiftLeftPerm hm_lt
      · have hmin_on : IsMinLA (midLineGraph n m 1 1)
            (A.project (A.step (A.init s₀) (yL0, yR0))).2 := hG1_on ▸ hstep.2.2.1 hval0
        have hmid_c1 : midBlock n m 1 1 ∈ components (midLineGraph n m 1 1) :=
          midLineGraph_comp_eq hm_lt le_rfl hm_pos le_rfl (by omega) ▸
            compFinset_mem_components _ yL0
        have hcontig1 : IsContiguous (A.project (A.step (A.init s₀) (yL0, yR0))).2
            (midBlock n m 1 1) :=
          isMinLA_lineGraph_contiguous hL1 hmin_on hmid_c1
        have hdisj_x : Disjoint ({x} : Finset (Fin n)) (midBlock n m 1 1) := by
          rw [Finset.disjoint_singleton_left]
          simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, x]; omega
        have hdist1 : 1 ≤ kendallDist (1 : Equiv.Perm (Fin n))
            (A.project (A.step (A.init s₀) (yL0, yR0))).2 := by
          have hd := midBlock_dist_ge hm_lt hm_pos (by omega : m + 1 < n)
            (A.project (A.step (A.init s₀) (yL0, yR0))).2
          rcases block_left_or_right (isContiguous_singleton _ x) hcontig1 hdisj_x with hL | hR
          · exact hd.1 fun y hy ↦ hL x (Finset.mem_singleton_self x) y hy
          · exact hd.2 fun y hy ↦ hR y hy x (Finset.mem_singleton_self x)
        rw [A.cost_eq_costFrom hs₀, DetStrategy.costFrom_cons, DetStrategy.costFrom_nil, add_zero,
          (A.valid_init hs₀).2]
        change 1 + 0 ≤ kendallDist (1 : Equiv.Perm (Fin n))
          (A.project (A.step (A.init s₀) (yL0, yR0))).2
        omega
    | succ k ih =>
      intro hk
      obtain ⟨reqs, offStates, a, b, ha, ham, hb, hbm, hab_sum, hab_diff, hL_cur, hG_after, hv_pre,
        hcost_pre, hfin_pre, hdist_cur_le, hACost_pre⟩ := ih (by omega)
      set mMem := A.runMem (A.init s₀) reqs
      set πCur := (A.project mMem).2
      have hG_on : (A.project mMem).1 = midLineGraph n m a b := by
        rw [detLine_graph_eq A hs₀ reqs]; exact hG_after
      have hmin_cur : IsMinLA (midLineGraph n m a b) πCur := by
        have hsched := A.validSchedule_states hs₀ reqs
        have haux_min : ∀ (s : (lineProblem n).State) (rs : List (Fin n × Fin n))
            (st : List (lineProblem n).State),
            IsMinLA s.1 s.2 → (lineProblem n).ValidSchedule s rs st →
            IsMinLA ((lineProblem n).finalState s st).1 ((lineProblem n).finalState s st).2 := by
          intro s rs st hms hv'
          induction hv' using Problem.ValidSchedule.induction (P := lineProblem n) with
          | nil _ => exact hms
          | cons a' req' _ b' _ hst _ ih' =>
            apply ih'
            by_cases hmr : IsValidLineMerge a'.1 req'
            · exact hst.2.2.1 hmr
            · have hg : b'.1 = a'.1 := by rw [hst.2.1, lineMergeStep_of_not_valid hmr]
              rw [hg, hst.2.2.2 hmr]; exact hms
        have hfin_eq : (lineProblem n).finalState s₀ (A.states s₀ reqs) = A.project mMem := by
          have := A.finalState_statesFrom (A.init s₀) reqs
          rwa [(A.valid_init hs₀).2] at this
        have hm' := haux_min s₀ reqs (A.states s₀ reqs) (isMinLA_bot _) hsched
        rw [hfin_eq, hG_on] at hm'
        exact hm'
      have hmid_c : midBlock n m a b ∈ components (midLineGraph n m a b) :=
        midLineGraph_comp_eq hm_lt ha ham hb (by omega) ▸ compFinset_mem_components _ yL0
      have hcontig_cur : IsContiguous πCur (midBlock n m a b) :=
        isMinLA_lineGraph_contiguous hL_cur hmin_cur hmid_c
      have hdisj_x : Disjoint ({x} : Finset (Fin n)) (midBlock n m a b) := by
        rw [Finset.disjoint_singleton_left]
        simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, x]; omega
      have hcost_append : ∀ r_next : Fin n × Fin n,
          A.cost s₀ (reqs ++ [r_next]) =
            A.cost s₀ reqs + kendallDist πCur (A.project (A.step mMem r_next)).2 := by
        intro r_next
        rw [A.cost_eq_costFrom hs₀, A.cost_eq_costFrom hs₀]
        have haux : ∀ (m₀ : A.Mem) (l : List (lineProblem n).Req),
            A.costFrom m₀ (l ++ [r_next]) =
              A.costFrom m₀ l +
                kendallDist (A.project (A.runMem m₀ l)).2
                  (A.project (A.step (A.runMem m₀ l) r_next)).2 := by
          intro m₀ l
          induction l generalizing m₀ with
          | nil =>
            rw [List.nil_append, DetStrategy.costFrom_cons, DetStrategy.costFrom_nil,
              DetStrategy.costFrom_nil, add_zero, zero_add, DetStrategy.runMem_nil]
          | cons r' rs' ihl =>
            rw [List.cons_append, DetStrategy.costFrom_cons, DetStrategy.costFrom_cons,
              DetStrategy.runMem_cons, ihl (A.step m₀ r'), Nat.add_assoc]
        exact haux (A.init s₀) reqs
      have hrun_app : ∀ r_next : Fin n × Fin n,
          A.runMem (A.init s₀) (reqs ++ [r_next]) = A.step mMem r_next := by
        intro r_next
        have haux : ∀ (m₀ : A.Mem) (l : List (lineProblem n).Req),
            A.runMem m₀ (l ++ [r_next]) = A.step (A.runMem m₀ l) r_next := by
          intro m₀ l; induction l generalizing m₀ with
          | nil => rfl
          | cons a' as' ihl => exact ihl (A.step m₀ a')
        exact haux (A.init s₀) reqs
      have hG_app_fn : ∀ r_next : Fin n × Fin n,
          lineGraphAfter (⊥ : SimpleGraph (Fin n)) (reqs ++ [r_next]) =
            lineMergeStep (midLineGraph n m a b) r_next := by
        intro r_next
        rw [lineGraphAfter_append, lineGraphAfter_cons, lineGraphAfter_nil, hG_after]
      rcases block_left_or_right (isContiguous_singleton πCur x) hcontig_cur hdisj_x with hL | hR
      · have ha_le_b : a ≤ b := by
          have hd := (midBlock_dist_ge hm_lt ham (by omega) πCur).1
            fun y hy ↦ hL x (Finset.mem_singleton_self x) y hy
          omega
        have ha_lt_m : a < m := by omega
        set r_next : Fin n × Fin n := (⟨m - a - 1, by omega⟩, ⟨m - a, by omega⟩)
        obtain ⟨hval, hG_next⟩ := (hstep_graph ha ham hb hbm).1 ha_lt_m
        have hL_next : IsLineGraph (midLineGraph n m (a + 1) b) :=
          hG_next ▸ isLineGraph_lineMergeStep hL_cur r_next
        have hmin_next := isMinLA_midLineGraph_perms hm_lt (by omega : a + 1 ≤ m) (by omega) hL_next
        have hval_on : IsValidLineMerge (A.project mMem).1 r_next := hG_on.symm ▸ hval
        have hstep_on := (A.valid_step r_next (A.validMem_runMem (A.valid_init hs₀).1 reqs)).2
        have hG_next_on : (A.project (A.step mMem r_next)).1 = midLineGraph n m (a + 1) b := by
          rw [hstep_on.2.1, hG_on, hG_next]
        have hdist_next_min : kendallDist (1 : Equiv.Perm (Fin n))
            (A.project (A.runMem (A.init s₀) (reqs ++ [r_next]))).2 ≤ min (a + 1) b := by
          rw [hrun_app, le_min_iff]
          constructor
          · have hle := hA.le hs₀ reqs r_next hval_on (hG_next_on.symm ▸ hmin_next.1)
            rwa [kendallDist_one_placeMidLeftPerm hm_lt (by omega)] at hle
          · have hle := hA.le hs₀ reqs r_next hval_on (hG_next_on.symm ▸ hmin_next.2.1)
            rwa [kendallDist_one_placeMidRightPerm (by omega)] at hle
        have hstep_off : (lineProblem n).ValidStep
            (midLineGraph n m a b, shiftLeftPerm n m hm_lt) r_next
            (midLineGraph n m (a + 1) b, shiftLeftPerm n m hm_lt) :=
          ⟨hL_cur, hG_next.symm, fun _ ↦ hmin_next.2.2, fun hnv ↦ absurd hval hnv⟩
        refine ⟨reqs ++ [r_next],
          offStates ++ [(midLineGraph n m (a + 1) b, shiftLeftPerm n m hm_lt)],
          a + 1, b, by omega, by omega, hb, hbm, by omega, ⟨by omega, by omega⟩, hL_next,
          by rw [hG_app_fn, hG_next], ?_, ?_, ?_, hdist_next_min, ?_⟩
        · exact Problem.validSchedule_append _ hv_pre (by rw [hfin_pre]; exact ⟨hstep_off, trivial⟩)
        · rw [Problem.scheduleCost_append _ hv_pre.length_eq, hcost_pre, hfin_pre,
            Problem.scheduleCost_cons, Problem.scheduleCost_nil, add_zero]
          change m + kendallDist (shiftLeftPerm n m hm_lt) (shiftLeftPerm n m hm_lt) = m
          rw [kendallDist_self, add_zero]
        · rw [Problem.finalState_append, hfin_pre]; rfl
        · rw [hcost_append r_next]
          by_cases hab_eq : a = b
          · set πNext := (A.project (A.step mMem r_next)).2
            have hdist_next_le : kendallDist (1 : Equiv.Perm (Fin n)) πNext ≤ b := by
              rw [hrun_app] at hdist_next_min; exact hdist_next_min.trans (min_le_right _ _)
            have hmin_next_on : IsMinLA (midLineGraph n m (a + 1) b) πNext :=
              hG_next_on ▸ hstep_on.2.2.1 hval_on
            have hmid_c' : midBlock n m (a + 1) b ∈ components (midLineGraph n m (a + 1) b) :=
              midLineGraph_comp_eq (a := a + 1) (b := b) hm_lt (by omega) (by omega) hb
                (by omega) ▸ compFinset_mem_components _ yL0
            have hcontig_next : IsContiguous πNext (midBlock n m (a + 1) b) :=
              isMinLA_lineGraph_contiguous hL_next hmin_next_on hmid_c'
            have hdisj_x' : Disjoint ({x} : Finset (Fin n)) (midBlock n m (a + 1) b) := by
              rw [Finset.disjoint_singleton_left]
              simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, x]; omega
            have hR_next : ∀ y ∈ midBlock n m (a + 1) b, πNext y < πNext x := by
              rcases block_left_or_right (isContiguous_singleton πNext x) hcontig_next hdisj_x' with
                hL' | hR'
              · exfalso
                have hd := (midBlock_dist_ge hm_lt (by omega : a + 1 ≤ m) (by omega) πNext).1
                  fun y hy ↦ hL' x (Finset.mem_singleton_self x) y hy
                omega
              · exact fun y hy ↦ hR' y hy x (Finset.mem_singleton_self x)
            have hcross_ab : kendallDist πCur πNext ≥ a + b := by
              refine kendallDist_ge_card_midBlock hm_lt ham (by omega) (Or.inl ⟨?_, ?_⟩)
              · exact fun y hy ↦ hL x (Finset.mem_singleton_self x) y hy
              · intro y hy
                refine hR_next y ?_
                simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; omega
            have harith : ((k + 1 + 1) / 2) * (((k + 1 + 1) / 2) + 1) =
                ((k + 1) / 2) * (((k + 1) / 2) + 1) + (a + b) := by
              have h1 : (k + 1 + 1) / 2 = a := by omega
              have h2 : (k + 1) / 2 = a - 1 := by omega
              rw [h1, h2, ← hab_eq]; zify [ha]; ring
            omega
          · have hsame : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
            rw [hsame]; omega
      · have hb_le_a : b ≤ a := by
          have hd := (midBlock_dist_ge hm_lt ham (by omega) πCur).2
            fun y hy ↦ hR y hy x (Finset.mem_singleton_self x)
          omega
        have hb_lt_m : b < m := by omega
        set r_next : Fin n × Fin n := (⟨m + b, by omega⟩, ⟨m + b + 1, by omega⟩)
        obtain ⟨hval, hG_next⟩ := (hstep_graph ha ham hb hbm).2 hb_lt_m
        have hL_next : IsLineGraph (midLineGraph n m a (b + 1)) :=
          hG_next ▸ isLineGraph_lineMergeStep hL_cur r_next
        have hmin_next := isMinLA_midLineGraph_perms hm_lt ham (by omega : m + (b + 1) < n) hL_next
        have hval_on : IsValidLineMerge (A.project mMem).1 r_next := hG_on.symm ▸ hval
        have hstep_on := (A.valid_step r_next (A.validMem_runMem (A.valid_init hs₀).1 reqs)).2
        have hG_next_on : (A.project (A.step mMem r_next)).1 = midLineGraph n m a (b + 1) := by
          rw [hstep_on.2.1, hG_on, hG_next]
        have hdist_next_min : kendallDist (1 : Equiv.Perm (Fin n))
            (A.project (A.runMem (A.init s₀) (reqs ++ [r_next]))).2 ≤ min a (b + 1) := by
          rw [hrun_app, le_min_iff]
          constructor
          · have hle := hA.le hs₀ reqs r_next hval_on (hG_next_on.symm ▸ hmin_next.1)
            rwa [kendallDist_one_placeMidLeftPerm hm_lt ham] at hle
          · have hle := hA.le hs₀ reqs r_next hval_on (hG_next_on.symm ▸ hmin_next.2.1)
            rwa [kendallDist_one_placeMidRightPerm (by omega)] at hle
        have hstep_off : (lineProblem n).ValidStep
            (midLineGraph n m a b, shiftLeftPerm n m hm_lt) r_next
            (midLineGraph n m a (b + 1), shiftLeftPerm n m hm_lt) :=
          ⟨hL_cur, hG_next.symm, fun _ ↦ hmin_next.2.2, fun hnv ↦ absurd hval hnv⟩
        refine ⟨reqs ++ [r_next],
          offStates ++ [(midLineGraph n m a (b + 1), shiftLeftPerm n m hm_lt)],
          a, b + 1, ha, ham, by omega, by omega, by omega, ⟨by omega, by omega⟩, hL_next,
          by rw [hG_app_fn, hG_next], ?_, ?_, ?_, hdist_next_min, ?_⟩
        · exact Problem.validSchedule_append _ hv_pre (by rw [hfin_pre]; exact ⟨hstep_off, trivial⟩)
        · rw [Problem.scheduleCost_append _ hv_pre.length_eq, hcost_pre, hfin_pre,
            Problem.scheduleCost_cons, Problem.scheduleCost_nil, add_zero]
          change m + kendallDist (shiftLeftPerm n m hm_lt) (shiftLeftPerm n m hm_lt) = m
          rw [kendallDist_self, add_zero]
        · rw [Problem.finalState_append, hfin_pre]; rfl
        · rw [hcost_append r_next]
          by_cases hab_eq : a = b
          · set πNext := (A.project (A.step mMem r_next)).2
            have hdist_next_le : kendallDist (1 : Equiv.Perm (Fin n)) πNext ≤ a := by
              rw [hrun_app] at hdist_next_min; exact hdist_next_min.trans (min_le_left _ _)
            have hmin_next_on : IsMinLA (midLineGraph n m a (b + 1)) πNext :=
              hG_next_on ▸ hstep_on.2.2.1 hval_on
            have hmid_c' : midBlock n m a (b + 1) ∈ components (midLineGraph n m a (b + 1)) :=
              midLineGraph_comp_eq (a := a) (b := b + 1) hm_lt ha ham (by omega) (by omega) ▸
                compFinset_mem_components _ yL0
            have hcontig_next : IsContiguous πNext (midBlock n m a (b + 1)) :=
              isMinLA_lineGraph_contiguous hL_next hmin_next_on hmid_c'
            have hdisj_x' : Disjoint ({x} : Finset (Fin n)) (midBlock n m a (b + 1)) := by
              rw [Finset.disjoint_singleton_left]
              simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and, x]; omega
            have hL_next' : ∀ y ∈ midBlock n m a (b + 1), πNext x < πNext y := by
              rcases block_left_or_right (isContiguous_singleton πNext x) hcontig_next hdisj_x' with
                hL' | hR'
              · exact fun y hy ↦ hL' x (Finset.mem_singleton_self x) y hy
              · exfalso
                have hd := (midBlock_dist_ge hm_lt ham (by omega : m + (b + 1) < n) πNext).2
                  fun y hy ↦ hR' y hy x (Finset.mem_singleton_self x)
                omega
            have hcross_ab : kendallDist πCur πNext ≥ a + b := by
              refine kendallDist_ge_card_midBlock hm_lt ham (by omega) (Or.inr ⟨?_, ?_⟩)
              · exact fun y hy ↦ hR y hy x (Finset.mem_singleton_self x)
              · intro y hy
                refine hL_next' y ?_
                simp only [midBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; omega
            have harith : ((k + 1 + 1) / 2) * (((k + 1 + 1) / 2) + 1) =
                ((k + 1) / 2) * (((k + 1) / 2) + 1) + (a + b) := by
              have h1 : (k + 1 + 1) / 2 = a := by omega
              have h2 : (k + 1) / 2 = a - 1 := by omega
              rw [h1, h2, ← hab_eq]; zify [ha]; ring
            omega
          · have hsame : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
            rw [hsame]; omega
  obtain ⟨reqs, offStates, _, _, _, _, _, _, _, _, _, _, hv, hcost, _, _, hAcost⟩ :=
    hind (2 * m - 2) le_rfl
  refine ⟨reqs, offStates, hv, hcost, ?_⟩
  have hq : (2 * m - 2 + 1) / 2 = m - 1 := by omega
  rw [hq] at hAcost
  have hm_eq : 1 + (m - 1) * (m - 1 + 1) = m * m - m + 1 := by
    have hmm : m ≤ m * m := by nlinarith
    zify [hm_pos, hmm]; ring
  omega

/-! ### Competitive-ratio corollaries (`Ω(n)`) -/

private theorem ratio_arith {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : ((((n - 1) / 2) * ((n - 1) / 2) - (n - 1) / 2 + 1 : ℕ) : ℝ) ≤
      c * (((n - 1) / 2 : ℕ) : ℝ)) :
    (n : ℝ) / 4 ≤ c ∧ ((n : ℝ) - 4) / 2 ≤ c := by
  set m : ℕ := (n - 1) / 2
  have hm1 : 1 ≤ m := by omega
  have hmn : n ≤ 2 * m + 2 := by omega
  have hmm : m ≤ m * m := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hnum : (((m * m - m + 1 : ℕ) : ℝ)) = (m : ℝ) * (m : ℝ) - (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hmm, Nat.cast_mul, Nat.cast_one]
  rw [hnum] at hc
  have hmn_r : (n : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast hmn
  constructor
  · by_cases hm2 : m ≤ 2
    · have hcase : m = 1 ∨ m = 2 := by omega
      rcases hcase with h1 | h2
      · have h1r : (m : ℝ) = 1 := by exact_mod_cast h1
        rw [h1r] at hc hmn_r; linarith
      · have h2r : (m : ℝ) = 2 := by exact_mod_cast h2
        rw [h2r] at hc hmn_r; linarith
    · have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
      nlinarith
  · nlinarith

/-- Competitive ratio lower bound (`thm:lb-det`) for cliques: for every `n ≥ 3`, any real
competitive ratio `c` of a `DET` strategy on `cliqueProblem n` satisfies `c ≥ n / 4` and
`c ≥ (n - 4) / 2`. -/
theorem lb_det_clique_ratio {n : ℕ} (hn : 3 ≤ n) {A : DetStrategy (cliqueProblem n)}
    (hA : IsDetMinDistClique A) {c : ℝ}
    (hcomp : ∀ (s₀ : (cliqueProblem n).State), (cliqueProblem n).ValidInit s₀ →
      ∀ (reqs : List (Fin n × Fin n)) (offStates : List (cliqueProblem n).State),
        (cliqueProblem n).ValidSchedule s₀ reqs offStates →
        (A.cost s₀ reqs : ℝ) ≤ c * ((cliqueProblem n).scheduleCost s₀ reqs offStates : ℝ)) :
    (n : ℝ) / 4 ≤ c ∧ ((n : ℝ) - 4) / 2 ≤ c := by
  obtain ⟨reqs, offStates, hv, hcost, hAcost⟩ := lb_det_clique hn hA
  have h := hcomp (⊥, 1) rfl reqs offStates hv
  rw [hcost] at h
  have hcast : ((((n - 1) / 2) * ((n - 1) / 2) - (n - 1) / 2 + 1 : ℕ) : ℝ) ≤
      (A.cost (⊥, 1) reqs : ℝ) := by exact_mod_cast hAcost
  exact ratio_arith hn (hcast.trans h)

/-- Competitive ratio lower bound (`thm:lb-det`) for lines: for every `n ≥ 3`, any real
competitive ratio `c` of a `DET` strategy on `lineProblem n` satisfies `c ≥ n / 4` and
`c ≥ (n - 4) / 2`. -/
theorem lb_det_line_ratio {n : ℕ} (hn : 3 ≤ n) {A : DetStrategy (lineProblem n)}
    (hA : IsDetMinDistLine A) {c : ℝ}
    (hcomp : ∀ (s₀ : (lineProblem n).State), (lineProblem n).ValidInit s₀ →
      ∀ (reqs : List (Fin n × Fin n)) (offStates : List (lineProblem n).State),
        (lineProblem n).ValidSchedule s₀ reqs offStates →
        (A.cost s₀ reqs : ℝ) ≤ c * ((lineProblem n).scheduleCost s₀ reqs offStates : ℝ)) :
    (n : ℝ) / 4 ≤ c ∧ ((n : ℝ) - 4) / 2 ≤ c := by
  obtain ⟨reqs, offStates, hv, hcost, hAcost⟩ := lb_det_line hn hA
  have h := hcomp (⊥, 1) rfl reqs offStates hv
  rw [hcost] at h
  have hcast : ((((n - 1) / 2) * ((n - 1) / 2) - (n - 1) / 2 + 1 : ℕ) : ℝ) ≤
      (A.cost (⊥, 1) reqs : ℝ) := by exact_mod_cast hAcost
  exact ratio_arith hn (hcast.trans h)

end Papers.arxiv_2405_15963
