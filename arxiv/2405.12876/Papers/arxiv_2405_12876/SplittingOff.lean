module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12876.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Directed Splitting-Off for Integer Preflows

Implements the submodularity, posimodularity, and directed splitting-off theorem for integer
`r`-preflows (Frank 1989; Bang-Jensen, Frank, and Jackson 1995), used in `PreflowDecomposition` to
prove Theorem 4 (`thm:bj`, `main.tex:179-182`) unconditionally under standard Lean axioms.

## Main definitions

- `inCutNat`, `outCutNat`, `inDegNat`, `outDegNat`, `connNat`: integer cut capacities, degrees,
  and `r`-`v` edge-connectivities for `cap : V × V → ℕ`.
- `IsNatPreflow`: loopless integer `r`-preflow (`∀ v, cap (v, v) = 0` and
  `∀ v ≠ r, outDegNat cap v ≤ inDegNat cap v`).

## Main results

- `inCutNat_submod`: exact submodularity identity for `inCutNat` with crossing-arc terms.
- `inCutNat_posimod`: exact posimodularity identity for `inCutNat` on `r`-preflows.
- `exists_admissible_split_off`: single-step directed splitting-off preserving all `r`-`v`
  connectivities (`v ≠ r, u`).
- `exists_complete_split_off`: complete splitting-off eliminating all outgoing arcs of `u` while
  preserving `r`-preflow structure, exact `r`-`v` connectivities, and capacity accounting.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators

section ArcSumBasic

variable {V : Type*}

/-- Total integer capacity of arcs from `A` to `B`. -/
def arcSumNat (cap : V × V → ℕ) (A B : Finset V) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, cap (a, b)

theorem arcSumNat_eq (cap : V × V → ℕ) (A B : Finset V) :
    arcSumNat cap A B = ∑ a ∈ A, ∑ b ∈ B, cap (a, b) := by
  unfold arcSumNat; rfl

theorem arcSumNat_union_left [DecidableEq V] (cap : V × V → ℕ) {A₁ A₂ B : Finset V}
    (h : Disjoint A₁ A₂) :
    arcSumNat cap (A₁ ∪ A₂) B = arcSumNat cap A₁ B + arcSumNat cap A₂ B := by
  simp only [arcSumNat_eq, Finset.sum_union h]

theorem arcSumNat_union_right [DecidableEq V] (cap : V × V → ℕ) {A B₁ B₂ : Finset V}
    (h : Disjoint B₁ B₂) :
    arcSumNat cap A (B₁ ∪ B₂) = arcSumNat cap A B₁ + arcSumNat cap A B₂ := by
  simp only [arcSumNat_eq, Finset.sum_union h, Finset.sum_add_distrib]

theorem single_le_arcSumNat (cap : V × V → ℕ) {A B : Finset V} {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) : cap (a, b) ≤ arcSumNat cap A B := by
  rw [arcSumNat_eq]
  have h1 : cap (a, b) ≤ ∑ y ∈ B, cap (a, y) :=
    Finset.single_le_sum (f := fun y ↦ cap (a, y)) (fun _ _ ↦ Nat.zero_le _) hb
  have h2 : (∑ y ∈ B, cap (a, y)) ≤ ∑ x ∈ A, ∑ y ∈ B, cap (x, y) :=
    Finset.single_le_sum (f := fun x ↦ ∑ y ∈ B, cap (x, y)) (fun _ _ ↦ Nat.zero_le _) ha
  exact h1.trans h2

end ArcSumBasic

section NatCutAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total integer capacity of arcs entering `S`. -/
def inCutNat (cap : V × V → ℕ) (S : Finset V) : ℕ :=
  arcSumNat cap (Finset.univ \ S) S

/-- Total integer capacity of arcs leaving `S`. -/
def outCutNat (cap : V × V → ℕ) (S : Finset V) : ℕ :=
  arcSumNat cap S (Finset.univ \ S)

/-- Total integer capacity entering vertex `v`. -/
def inDegNat (cap : V × V → ℕ) (v : V) : ℕ :=
  inCutNat cap {v}

/-- Total integer capacity leaving vertex `v`. -/
def outDegNat (cap : V × V → ℕ) (v : V) : ℕ :=
  outCutNat cap {v}

/-- Loopless integer `r`-preflow. -/
structure IsNatPreflow (r : V) (cap : V × V → ℕ) : Prop where
  /-- No self-loops carry positive capacity. -/
  loopless : ∀ v, cap (v, v) = 0
  /-- At every non-root vertex, outgoing capacity is at most incoming capacity. -/
  excess : ∀ v, v ≠ r → outDegNat cap v ≤ inDegNat cap v

/-- Integer `r`-`v` edge-connectivity `min_{v ∈ S, r ∉ S} inCutNat cap S` (returning `0` at `r`). -/
def connNat (cap : V × V → ℕ) (r v : V) : ℕ :=
  if h : v = r then 0
  else
    let cuts := (Finset.univ : Finset (Finset V)).filter fun S ↦ v ∈ S ∧ r ∉ S
    have hne : cuts.Nonempty :=
      ⟨{v}, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self v,
        by simp [Ne.symm h]⟩⟩
    (cuts.image (inCutNat cap)).min' (hne.image _)

theorem inCutNat_eq (cap : V × V → ℕ) (S : Finset V) :
    inCutNat cap S = arcSumNat cap (Finset.univ \ S) S := by
  unfold inCutNat; rfl

theorem outCutNat_eq (cap : V × V → ℕ) (S : Finset V) :
    outCutNat cap S = arcSumNat cap S (Finset.univ \ S) := by
  unfold outCutNat; rfl

theorem inDegNat_eq (cap : V × V → ℕ) (v : V) :
    inDegNat cap v = inCutNat cap {v} := by
  unfold inDegNat; rfl

theorem outDegNat_eq (cap : V × V → ℕ) (v : V) :
    outDegNat cap v = outCutNat cap {v} := by
  unfold outDegNat; rfl

theorem inDegNat_eq_sum (cap : V × V → ℕ) {v : V} (hloop : cap (v, v) = 0) :
    inDegNat cap v = ∑ a : V, cap (a, v) := by
  rw [inDegNat_eq, inCutNat_eq, arcSumNat_eq]
  simp only [Finset.sum_singleton]
  have h1 : (Finset.univ : Finset V) \ {v} = Finset.univ.erase v := by
    ext a; simp [and_comm]
  rw [h1]
  have hadd := Finset.add_sum_erase Finset.univ (fun a ↦ cap (a, v)) (Finset.mem_univ v)
  omega

theorem outDegNat_eq_sum (cap : V × V → ℕ) {v : V} (hloop : cap (v, v) = 0) :
    outDegNat cap v = ∑ b : V, cap (v, b) := by
  rw [outDegNat_eq, outCutNat_eq, arcSumNat_eq]
  simp only [Finset.sum_singleton]
  have h1 : (Finset.univ : Finset V) \ {v} = Finset.univ.erase v := by
    ext b; simp [and_comm]
  rw [h1]
  have hadd := Finset.add_sum_erase Finset.univ (fun b ↦ cap (v, b)) (Finset.mem_univ v)
  omega

theorem connNat_le_inCutNat (cap : V × V → ℕ) {r v : V} {S : Finset V} (hv : v ∈ S) (hr : r ∉ S) :
    connNat cap r v ≤ inCutNat cap S := by
  have hvr : v ≠ r := fun h ↦ hr (h ▸ hv)
  unfold connNat
  simp only [hvr, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image.2
    ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, hr⟩, rfl⟩)

theorem le_connNat_iff (cap : V × V → ℕ) {r v : V} (hvr : v ≠ r) (k : ℕ) :
    k ≤ connNat cap r v ↔ ∀ S : Finset V, v ∈ S → r ∉ S → k ≤ inCutNat cap S := by
  unfold connNat
  simp only [hvr, ↓reduceDIte, Finset.le_min'_iff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h S hv hr; exact h _ ⟨S, ⟨hv, hr⟩, rfl⟩
  · rintro h _ ⟨S, ⟨hv, hr⟩, rfl⟩; exact h S hv hr

theorem exists_min_cut_connNat (cap : V × V → ℕ) {r v : V} (hvr : v ≠ r) :
    ∃ S : Finset V, v ∈ S ∧ r ∉ S ∧ inCutNat cap S = connNat cap r v := by
  unfold connNat
  simp only [hvr, ↓reduceDIte]
  have hne : ((Finset.univ : Finset (Finset V)).filter fun S ↦ v ∈ S ∧ r ∉ S).Nonempty :=
    ⟨{v}, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self v,
      by simp [Ne.symm hvr]⟩⟩
  have hmem := Finset.min'_mem
    (((Finset.univ : Finset (Finset V)).filter fun S ↦ v ∈ S ∧ r ∉ S).image (inCutNat cap))
    (hne.image _)
  obtain ⟨S, hS, hEq⟩ := Finset.mem_image.1 hmem
  have hS' := (Finset.mem_filter.1 hS).2
  exact ⟨S, hS'.1, hS'.2, hEq⟩

/-- Cut balance identity: `outCutNat cap S + ∑ v ∈ S, inDegNat cap v =
inCutNat cap S + ∑ v ∈ S, outDegNat cap v`. -/
theorem outCutNat_add_sum_inDegNat {cap : V × V → ℕ} (hloop : ∀ v, cap (v, v) = 0)
    (S : Finset V) :
    outCutNat cap S + ∑ v ∈ S, inDegNat cap v = inCutNat cap S + ∑ v ∈ S, outDegNat cap v := by
  have hin : ∑ v ∈ S, inDegNat cap v = arcSumNat cap S S + inCutNat cap S := by
    calc
      ∑ v ∈ S, inDegNat cap v = ∑ v ∈ S, ∑ a : V, cap (a, v) :=
        Finset.sum_congr rfl fun v _ ↦ inDegNat_eq_sum cap (hloop v)
      _ = ∑ a : V, ∑ v ∈ S, cap (a, v) := Finset.sum_comm
      _ = arcSumNat cap Finset.univ S := rfl
      _ = arcSumNat cap (S ∪ (Finset.univ \ S)) S := by
        congr 1; ext a; simp
      _ = arcSumNat cap S S + inCutNat cap S := by
        rw [arcSumNat_union_left cap disjoint_sdiff_self_right, inCutNat_eq]
  have hout : ∑ v ∈ S, outDegNat cap v = arcSumNat cap S S + outCutNat cap S := by
    calc
      ∑ v ∈ S, outDegNat cap v = ∑ v ∈ S, ∑ b : V, cap (v, b) :=
        Finset.sum_congr rfl fun v _ ↦ outDegNat_eq_sum cap (hloop v)
      _ = arcSumNat cap S Finset.univ := rfl
      _ = arcSumNat cap S (S ∪ (Finset.univ \ S)) := by
        congr 1; ext b; simp
      _ = arcSumNat cap S S + outCutNat cap S := by
        rw [arcSumNat_union_right cap disjoint_sdiff_self_right, outCutNat_eq]
  omega

/-- For any `r`-preflow and any `S ⊆ V \ {r}`, `outCutNat cap S ≤ inCutNat cap S`. -/
theorem outCutNat_le_inCutNat {r : V} {cap : V × V → ℕ} (hp : IsNatPreflow r cap)
    {S : Finset V} (hr : r ∉ S) : outCutNat cap S ≤ inCutNat cap S := by
  have hbal := outCutNat_add_sum_inDegNat hp.loopless S
  have hsum : (∑ v ∈ S, outDegNat cap v) ≤ ∑ v ∈ S, inDegNat cap v :=
    Finset.sum_le_sum fun v hv ↦ hp.excess v (fun h ↦ hr (h ▸ hv))
  omega

/-- Exact submodularity identity for `inCutNat`:
`inCutNat (X ∩ Y) + inCutNat (X ∪ Y) + arcSumNat (X \ Y) (Y \ X) + arcSumNat (Y \ X) (X \ Y) =
inCutNat X + inCutNat Y`. -/
theorem inCutNat_submod (cap : V × V → ℕ) (X Y : Finset V) :
    inCutNat cap (X ∩ Y) + inCutNat cap (X ∪ Y) +
      arcSumNat cap (X \ Y) (Y \ X) + arcSumNat cap (Y \ X) (X \ Y) =
    inCutNat cap X + inCutNat cap Y := by
  let A := X \ Y
  let B := Y \ X
  let C := X ∩ Y
  let D := Finset.univ \ (X ∪ Y)
  have hAB : Disjoint A B := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
  have hAC : Disjoint A C := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).2
  have hBC : Disjoint B C := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).1
  have hDA : Disjoint D A := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_left Y (Finset.mem_sdiff.1 h2).1)
  have hDB : Disjoint D B := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_right X (Finset.mem_sdiff.1 h2).1)
  have hDC : Disjoint D C := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_left Y (Finset.mem_inter.1 h2).1)
  have hX : X = A ∪ C := by
    ext z; simp only [A, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hY : Y = B ∪ C := by
    ext z; simp only [B, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hcX : Finset.univ \ X = D ∪ B := by
    ext z; simp only [D, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  have hcY : Finset.univ \ Y = D ∪ A := by
    ext z; simp only [D, A, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  have hXY : X ∪ Y = A ∪ B ∪ C := by
    ext z; simp only [A, B, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hcC : Finset.univ \ C = D ∪ A ∪ B := by
    ext z; simp only [D, A, B, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      Finset.mem_univ, true_and]; tauto
  have h1 : inCutNat cap X =
      arcSumNat cap D A + arcSumNat cap D C + arcSumNat cap B A + arcSumNat cap B C := by
    rw [inCutNat_eq, hcX, hX, arcSumNat_union_left cap hDB, arcSumNat_union_right cap hAC,
      arcSumNat_union_right cap hAC]
    omega
  have h2 : inCutNat cap Y =
      arcSumNat cap D B + arcSumNat cap D C + arcSumNat cap A B + arcSumNat cap A C := by
    rw [inCutNat_eq, hcY, hY, arcSumNat_union_left cap hDA, arcSumNat_union_right cap hBC,
      arcSumNat_union_right cap hBC]
    omega
  have h3 : inCutNat cap (X ∩ Y) =
      arcSumNat cap D C + arcSumNat cap A C + arcSumNat cap B C := by
    change inCutNat cap C = _
    rw [inCutNat_eq, hcC, arcSumNat_union_left cap (Finset.disjoint_union_left.2 ⟨hDB, hAB⟩),
      arcSumNat_union_left cap hDA]
  have h4 : inCutNat cap (X ∪ Y) =
      arcSumNat cap D A + arcSumNat cap D B + arcSumNat cap D C := by
    rw [inCutNat_eq, show Finset.univ \ (X ∪ Y) = D from rfl, hXY,
      arcSumNat_union_right cap (Finset.disjoint_union_left.2 ⟨hAC, hBC⟩),
      arcSumNat_union_right cap hAB]
  change inCutNat cap (X ∩ Y) + inCutNat cap (X ∪ Y) + arcSumNat cap A B + arcSumNat cap B A = _
  omega

/-- Exact posimodularity identity for `inCutNat` on any `r`-preflow:
`inCutNat (X \ Y) + inCutNat (Y \ X) + arcSumNat (V \ (X ∪ Y)) (X ∩ Y) +
arcSumNat (X ∩ Y) (V \ (X ∪ Y)) ≤ inCutNat X + inCutNat Y` whenever `r ∉ X ∩ Y`. -/
theorem inCutNat_posimod {r : V} {cap : V × V → ℕ} (hp : IsNatPreflow r cap)
    {X Y : Finset V} (hr : r ∉ X ∩ Y) :
    inCutNat cap (X \ Y) + inCutNat cap (Y \ X) +
      arcSumNat cap (Finset.univ \ (X ∪ Y)) (X ∩ Y) +
      arcSumNat cap (X ∩ Y) (Finset.univ \ (X ∪ Y)) ≤
    inCutNat cap X + inCutNat cap Y := by
  let A := X \ Y
  let B := Y \ X
  let C := X ∩ Y
  let D := Finset.univ \ (X ∪ Y)
  have hAB : Disjoint A B := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
  have hAC : Disjoint A C := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).2
  have hBC : Disjoint B C := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).1
  have hDA : Disjoint D A := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_left Y (Finset.mem_sdiff.1 h2).1)
  have hDB : Disjoint D B := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_right X (Finset.mem_sdiff.1 h2).1)
  have hDC : Disjoint D C := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_left Y (Finset.mem_inter.1 h2).1)
  have hX : X = A ∪ C := by
    ext z; simp only [A, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hY : Y = B ∪ C := by
    ext z; simp only [B, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hcX : Finset.univ \ X = D ∪ B := by
    ext z; simp only [D, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  have hcY : Finset.univ \ Y = D ∪ A := by
    ext z; simp only [D, A, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  have hcA : Finset.univ \ A = D ∪ B ∪ C := by
    ext z; simp only [D, A, B, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      Finset.mem_univ, true_and]; tauto
  have hcB : Finset.univ \ B = D ∪ A ∪ C := by
    ext z; simp only [D, A, B, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      Finset.mem_univ, true_and]; tauto
  have hcC : Finset.univ \ C = D ∪ A ∪ B := by
    ext z; simp only [D, A, B, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      Finset.mem_univ, true_and]; tauto
  have h1 : inCutNat cap X =
      arcSumNat cap D A + arcSumNat cap D C + arcSumNat cap B A + arcSumNat cap B C := by
    rw [inCutNat_eq, hcX, hX, arcSumNat_union_left cap hDB, arcSumNat_union_right cap hAC,
      arcSumNat_union_right cap hAC]
    omega
  have h2 : inCutNat cap Y =
      arcSumNat cap D B + arcSumNat cap D C + arcSumNat cap A B + arcSumNat cap A C := by
    rw [inCutNat_eq, hcY, hY, arcSumNat_union_left cap hDA, arcSumNat_union_right cap hBC,
      arcSumNat_union_right cap hBC]
    omega
  have hA : inCutNat cap A = arcSumNat cap D A + arcSumNat cap B A + arcSumNat cap C A := by
    rw [inCutNat_eq, hcA, arcSumNat_union_left cap (Finset.disjoint_union_left.2 ⟨hDC, hBC⟩),
      arcSumNat_union_left cap hDB]
  have hB : inCutNat cap B = arcSumNat cap D B + arcSumNat cap A B + arcSumNat cap C B := by
    rw [inCutNat_eq, hcB, arcSumNat_union_left cap (Finset.disjoint_union_left.2 ⟨hDC, hAC⟩),
      arcSumNat_union_left cap hDA]
  have hCin : inCutNat cap C = arcSumNat cap D C + arcSumNat cap A C + arcSumNat cap B C := by
    rw [inCutNat_eq, hcC, arcSumNat_union_left cap (Finset.disjoint_union_left.2 ⟨hDB, hAB⟩),
      arcSumNat_union_left cap hDA]
  have hCout : outCutNat cap C = arcSumNat cap C D + arcSumNat cap C A + arcSumNat cap C B := by
    rw [outCutNat_eq, hcC, arcSumNat_union_right cap (Finset.disjoint_union_left.2 ⟨hDB, hAB⟩),
      arcSumNat_union_right cap hDA]
  have hprefC : outCutNat cap C ≤ inCutNat cap C := outCutNat_le_inCutNat hp hr
  change inCutNat cap A + inCutNat cap B + arcSumNat cap D C + arcSumNat cap C D ≤ _
  omega

/-- Adding `u ∉ X` to `X` changes `inCutNat` by
`+ arcSumNat (V \ (X ∪ {u})) {u} - arcSumNat {u} X`. -/
theorem inCutNat_insert_eq (cap : V × V → ℕ) {X : Finset V} {u : V} (hu : u ∉ X) :
    inCutNat cap (insert u X) + arcSumNat cap {u} X =
      inCutNat cap X + arcSumNat cap (Finset.univ \ insert u X) {u} := by
  have hdisj1 : Disjoint ({u} : Finset V) X := Finset.disjoint_singleton_left.2 hu
  have hdisj2 : Disjoint (Finset.univ \ insert u X) {u} := by
    rw [Finset.disjoint_singleton_right]; simp
  have hcomp : Finset.univ \ X = (Finset.univ \ insert u X) ∪ {u} := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hzu : z = u
    · subst hzu; simp [hu]
    · simp [hzu]
  have h1 : inCutNat cap (insert u X) =
      arcSumNat cap (Finset.univ \ insert u X) {u} +
        arcSumNat cap (Finset.univ \ insert u X) X := by
    rw [inCutNat_eq, show insert u X = {u} ∪ X by ext z; simp,
      arcSumNat_union_right cap hdisj1]
  have h2 : inCutNat cap X =
      arcSumNat cap (Finset.univ \ insert u X) X + arcSumNat cap {u} X := by
    rw [inCutNat_eq, hcomp, arcSumNat_union_left cap hdisj2]
  omega

/-- Removing `u ∈ Y` from `Y` changes `inCutNat` by
`+ arcSumNat {u} (Y.erase u) - arcSumNat (V \ Y) {u}`. -/
theorem inCutNat_erase_eq (cap : V × V → ℕ) {Y : Finset V} {u : V} (hu : u ∈ Y) :
    inCutNat cap (Y.erase u) + arcSumNat cap (Finset.univ \ Y) {u} =
      inCutNat cap Y + arcSumNat cap {u} (Y.erase u) := by
  have h1 := inCutNat_insert_eq cap (X := Y.erase u) (u := u) (Finset.notMem_erase u Y)
  rw [Finset.insert_erase hu] at h1
  omega

end NatCutAPI

section SplittingOff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Split off one unit of the pair `(a, u)` and `(u, b)` into `(a, b)` (or simply drop the 2-cycle
when `a = b`). -/
def splitOffCap (cap : V × V → ℕ) (u a b : V) : V × V → ℕ :=
  fun p ↦
    if a = b then
      if p = (a, u) ∨ p = (u, b) then cap p - 1 else cap p
    else
      if p = (a, u) ∨ p = (u, b) then cap p - 1
      else if p = (a, b) then cap p + 1
      else cap p

/-- Effect of `splitOffCap` on `inCutNat cap S` for any `S : Finset V`. -/
private theorem inCutNat_splitOffCap {cap : V × V → ℕ} {u a b : V}
    (hau : a ≠ u) (hbu : b ≠ u) (hcap_au : 1 ≤ cap (a, u)) (hcap_ub : 1 ≤ cap (u, b))
    (S : Finset V) :
    inCutNat (splitOffCap cap u a b) S +
      (if (u ∉ S ∧ a ∈ S ∧ b ∈ S) ∨ (u ∈ S ∧ a ∉ S ∧ b ∉ S) then 1 else 0) =
    inCutNat cap S := by
  -- Express `inCutNat f S` as `∑ p : V × V, if p.1 ∉ S ∧ p.2 ∈ S then f p else 0`.
  have hsum : ∀ f : V × V → ℕ,
      inCutNat f S = ∑ p : V × V, if p.1 ∉ S ∧ p.2 ∈ S then f p else 0 := by
    intro f
    rw [inCutNat_eq, arcSumNat_eq, Fintype.sum_prod_type]
    have h1 : ∀ x : V,
        (∑ y : V, if x ∉ S ∧ y ∈ S then f (x, y) else 0) =
        if x ∈ Finset.univ \ S then ∑ y ∈ S, f (x, y) else 0 := by
      intro x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hx, not_false_eq_true,
          ↓reduceIte, true_and, Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext x; simp
  rw [hsum, hsum]
  -- Compare pointwise at `(a, u)`, `(u, b)`, `(a, b)`, and all other pairs!
  have hne_au_ub : (a, u) ≠ (u, b) := fun h ↦ hau (congrArg Prod.fst h)
  have hne_au_ab : (a, u) ≠ (a, b) := fun h ↦ hbu (congrArg Prod.snd h).symm
  have hne_ub_ab : (u, b) ≠ (a, b) := fun h ↦ hau (congrArg Prod.fst h).symm
  let g : V × V → ℕ := fun p ↦ if p.1 ∉ S ∧ p.2 ∈ S then cap p else 0
  let g' : V × V → ℕ := fun p ↦ if p.1 ∉ S ∧ p.2 ∈ S then splitOffCap cap u a b p else 0
  change (∑ p : V × V, g' p) + _ = ∑ p : V × V, g p
  by_cases hab : a = b
  · subst hab
    let E : Finset (V × V) := {(a, u), (u, a)}
    have hrest : ∀ p : V × V, p ∉ E → g' p = g p := by
      intro p hp
      simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [g', g, splitOffCap, hp.1, hp.2]
    have hE1 : ∑ p : V × V, g' p = (∑ p ∈ E, g' p) + ∑ p ∈ Finset.univ \ E, g' p := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ E)]
    have hE2 : ∑ p : V × V, g p = (∑ p ∈ E, g p) + ∑ p ∈ Finset.univ \ E, g p := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ E)]
    have hEq_rest : ∑ p ∈ Finset.univ \ E, g' p = ∑ p ∈ Finset.univ \ E, g p :=
      Finset.sum_congr rfl fun p hp ↦ hrest p (Finset.mem_sdiff.1 hp).2
    rw [hE1, hE2, hEq_rest]
    have hpair1 : ∑ p ∈ E, g' p = g' (a, u) + g' (u, a) := Finset.sum_pair hne_au_ub
    have hpair2 : ∑ p ∈ E, g p = g (a, u) + g (u, a) := Finset.sum_pair hne_au_ub
    rw [hpair1, hpair2]
    simp only [g', g, splitOffCap, ↓reduceIte, true_or, or_true]
    by_cases huS : u ∈ S <;> by_cases haS : a ∈ S <;> simp [huS, haS] <;> omega
  · let E : Finset (V × V) := {(a, u), (u, b), (a, b)}
    have hrest : ∀ p : V × V, p ∉ E → g' p = g p := by
      intro p hp
      simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [g', g, splitOffCap, hab, hp.1, hp.2.1, hp.2.2]
    have hE1 : ∑ p : V × V, g' p = (∑ p ∈ E, g' p) + ∑ p ∈ Finset.univ \ E, g' p := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ E)]
    have hE2 : ∑ p : V × V, g p = (∑ p ∈ E, g p) + ∑ p ∈ Finset.univ \ E, g p := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ E)]
    have hEq_rest : ∑ p ∈ Finset.univ \ E, g' p = ∑ p ∈ Finset.univ \ E, g p :=
      Finset.sum_congr rfl fun p hp ↦ hrest p (Finset.mem_sdiff.1 hp).2
    rw [hE1, hE2, hEq_rest]
    have htr1 : ∑ p ∈ E, g' p = g' (a, u) + (g' (u, b) + g' (a, b)) := by
      rw [Finset.sum_insert (by simp [hne_au_ub, hne_au_ab]), Finset.sum_pair hne_ub_ab]
    have htr2 : ∑ p ∈ E, g p = g (a, u) + (g (u, b) + g (a, b)) := by
      rw [Finset.sum_insert (by simp [hne_au_ub, hne_au_ab]), Finset.sum_pair hne_ub_ab]
    rw [htr1, htr2]
    have hval1 : splitOffCap cap u a b (a, u) = cap (a, u) - 1 := by simp [splitOffCap, hab]
    have hval2 : splitOffCap cap u a b (u, b) = cap (u, b) - 1 := by simp [splitOffCap, hab]
    have hval3 : splitOffCap cap u a b (a, b) = cap (a, b) + 1 := by
      simp [splitOffCap, hab, hne_au_ab.symm, hne_ub_ab.symm]
    simp only [g', g, hval1, hval2, hval3]
    by_cases huS : u ∈ S <;> by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
      simp [huS, haS, hbS] <;> omega

/-- `splitOffCap` preserves `IsNatPreflow` and decreases `outDegNat u` by `1`. -/
private theorem isNatPreflow_splitOffCap {r u a b : V} {cap : V × V → ℕ}
    (hp : IsNatPreflow r cap) (hau : a ≠ u) (hbu : b ≠ u)
    (hcap_au : 1 ≤ cap (a, u)) (hcap_ub : 1 ≤ cap (u, b)) :
    IsNatPreflow r (splitOffCap cap u a b) ∧
      outDegNat (splitOffCap cap u a b) u + 1 = outDegNat cap u := by
  have hloop : ∀ v, splitOffCap cap u a b (v, v) = 0 := by
    intro v
    have h1 : (v, v) ≠ (a, u) :=
      fun h ↦ hau ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
    have h2 : (v, v) ≠ (u, b) :=
      fun h ↦ hbu ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h))
    by_cases hab : a = b
    · simp [splitOffCap, hab, h2, hp.loopless]
    · have h3 : (v, v) ≠ (a, b) :=
        fun h ↦ hab ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
      simp [splitOffCap, hab, h1, h2, h3, hp.loopless]
  have hne_au_ub : (a, u) ≠ (u, b) := fun h ↦ hau (congrArg Prod.fst h)
  have hne_au_ab : (a, u) ≠ (a, b) := fun h ↦ hbu (congrArg Prod.snd h).symm
  have hne_ub_ab : (u, b) ≠ (a, b) := fun h ↦ hau (congrArg Prod.fst h).symm
  have hout_v : ∀ v : V,
      outDegNat (splitOffCap cap u a b) v + (if v = u then 1 else 0) +
        (if a = b ∧ v = a then 1 else 0) =
      outDegNat cap v := by
    intro v
    rw [outDegNat_eq_sum _ (hloop v), outDegNat_eq_sum _ (hp.loopless v)]
    by_cases hab : a = b
    · subst hab
      by_cases hvu : v = u
      · subst hvu
        have h1 : (∑ y : V, splitOffCap cap v a a (v, y)) + 1 = ∑ y : V, cap (v, y) := by
          have ha_mem : a ∈ (Finset.univ : Finset V) := Finset.mem_univ a
          rw [← Finset.add_sum_erase Finset.univ _ ha_mem,
            ← Finset.add_sum_erase Finset.univ _ ha_mem]
          have hrest : ∑ y ∈ Finset.univ.erase a, splitOffCap cap v a a (v, y) =
              ∑ y ∈ Finset.univ.erase a, cap (v, y) := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hya : y ≠ a := (Finset.mem_erase.1 hy).1
            simp [splitOffCap, hau.symm, hya]
          rw [hrest]
          have hv : splitOffCap cap v a a (v, a) = cap (v, a) - 1 := by simp [splitOffCap]
          rw [hv]; omega
        simp [hau.symm]; omega
      · by_cases hva : v = a
        · subst hva
          have h1 : (∑ y : V, splitOffCap cap u v v (v, y)) + 1 = ∑ y : V, cap (v, y) := by
            have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
            rw [← Finset.add_sum_erase Finset.univ _ hu_mem,
              ← Finset.add_sum_erase Finset.univ _ hu_mem]
            have hrest : ∑ y ∈ Finset.univ.erase u, splitOffCap cap u v v (v, y) =
                ∑ y ∈ Finset.univ.erase u, cap (v, y) := by
              refine Finset.sum_congr rfl fun y hy ↦ ?_
              have hyu : y ≠ u := (Finset.mem_erase.1 hy).1
              simp [splitOffCap, hvu, hyu]
            rw [hrest]
            have hv : splitOffCap cap u v v (v, u) = cap (v, u) - 1 := by simp [splitOffCap]
            rw [hv]; omega
          simp [hvu]; omega
        · simp only [hvu, hva, ↓reduceIte, and_false, add_zero]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp [splitOffCap, hvu, hva]
    · simp only [hab, false_and, ↓reduceIte, add_zero]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        have hb_mem : b ∈ (Finset.univ : Finset V) := Finset.mem_univ b
        rw [← Finset.add_sum_erase Finset.univ _ hb_mem,
          ← Finset.add_sum_erase Finset.univ _ hb_mem]
        have hrest : ∑ y ∈ Finset.univ.erase b, splitOffCap cap v a b (v, y) =
            ∑ y ∈ Finset.univ.erase b, cap (v, y) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hyb : y ≠ b := (Finset.mem_erase.1 hy).1
          simp [splitOffCap, hab, hau.symm, hyb]
        rw [hrest]
        have hv : splitOffCap cap v a b (v, b) = cap (v, b) - 1 := by simp [splitOffCap, hab]
        rw [hv]; omega
      · simp only [hvu, ↓reduceIte, add_zero]
        by_cases hva : v = a
        · subst hva
          have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
          have hb_mem : b ∈ (Finset.univ : Finset V).erase u :=
            Finset.mem_erase.2 ⟨hbu, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase Finset.univ _ hu_mem,
            ← Finset.add_sum_erase (Finset.univ.erase u) _ hb_mem,
            ← Finset.add_sum_erase Finset.univ _ hu_mem,
            ← Finset.add_sum_erase (Finset.univ.erase u) _ hb_mem]
          have hrest : ∑ y ∈ (Finset.univ.erase u).erase b, splitOffCap cap u v b (v, y) =
              ∑ y ∈ (Finset.univ.erase u).erase b, cap (v, y) := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hyb : y ≠ b := (Finset.mem_erase.1 hy).1
            have hyu : y ≠ u := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hy)).1
            simp [splitOffCap, hab, hvu, hyu, hyb]
          rw [hrest]
          have h1 : splitOffCap cap u v b (v, u) = cap (v, u) - 1 := by simp [splitOffCap, hab]
          have h2 : splitOffCap cap u v b (v, b) = cap (v, b) + 1 := by
            simp [splitOffCap, hab, hne_au_ab.symm, hne_ub_ab.symm]
          rw [h1, h2]; omega
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp [splitOffCap, hab, hvu, hva]
  have hin_v : ∀ v : V,
      inDegNat (splitOffCap cap u a b) v + (if v = u then 1 else 0) +
        (if a = b ∧ v = a then 1 else 0) =
      inDegNat cap v := by
    intro v
    have h := inCutNat_splitOffCap hau hbu hcap_au hcap_ub {v}
    rw [← inDegNat_eq, ← inDegNat_eq] at h
    simp only [Finset.mem_singleton] at h
    by_cases hvu : v = u
    · subst hvu
      simp only [hau, hbu, not_false_eq_true, and_self, or_true, ↓reduceIte] at h
      simp only [↓reduceIte, hau.symm, and_false, add_zero]
      exact h
    · by_cases hab : a = b
      · subst hab
        have hvu' : u ≠ v := Ne.symm hvu
        by_cases hva : v = a
        · subst hva
          simp only [hvu', not_false_eq_true, and_self, true_or, ↓reduceIte] at h
          simp only [hvu, ↓reduceIte, add_zero, and_self]
          exact h
        · have hva' : a ≠ v := Ne.symm hva
          simp only [hvu', hva', not_false_eq_true, and_false, false_and, or_self,
            ↓reduceIte, add_zero] at h
          simp only [hvu, hva, ↓reduceIte, and_false, add_zero]
          exact h
      · have hnot : ¬ ((u ≠ v ∧ a = v ∧ b = v) ∨ (u = v ∧ a ≠ v ∧ b ≠ v)) := by
          rintro (⟨_, rfl, h2⟩ | ⟨h1, _, _⟩)
          · exact hab h2.symm
          · exact hvu h1.symm
        simp only [hnot, ↓reduceIte, add_zero] at h
        simp only [hvu, hab, ↓reduceIte, false_and, add_zero]
        exact h
  refine ⟨⟨hloop, fun v hvr ↦ ?_⟩, ?_⟩
  · have h1 := hout_v v
    have h2 := hin_v v
    have h3 := hp.excess v hvr
    omega
  · have h1 := hout_v u
    simp only [↓reduceIte, hau.symm, and_false, add_zero] at h1
    exact h1

/-- **Single-Step Directed Splitting-Off Lemma** (Frank 1989; Bang-Jensen–Frank–Jackson 1995):
If `cap` is a loopless `r`-preflow, `u ≠ r`, and `cap (u, b) ≥ 1`, then there exists `a ≠ u` with
`cap (a, u) ≥ 1` such that `splitOffCap cap u a b` preserves `connNat r v` for every `v ≠ r, u`. -/
theorem exists_admissible_split_off {r u b : V} {cap : V × V → ℕ}
    (hp : IsNatPreflow r cap) (hur : u ≠ r) (hcap_ub : 1 ≤ cap (u, b)) :
    ∃ a : V, a ≠ u ∧ 1 ≤ cap (a, u) ∧
      ∀ v : V, v ≠ r → v ≠ u → connNat cap r v ≤ connNat (splitOffCap cap u a b) r v := by
  have hbu : b ≠ u := fun h ↦ by subst h; have := hp.loopless b; omega
  let Aset : Finset (Finset V) :=
    Finset.univ.filter fun X ↦ r ∉ X ∧ u ∉ X ∧ b ∈ X ∧ ∃ v ∈ X, inCutNat cap X = connNat cap r v
  let Bset : Finset (Finset V) :=
    Finset.univ.filter fun Y ↦
      r ∉ Y ∧ u ∈ Y ∧ b ∉ Y ∧ ∃ v ∈ Y, v ≠ u ∧ inCutNat cap Y = connNat cap r v
  -- Uncrossing helper for any two tight sets `X, Y ⊆ V \ {r}` with witnesses `v₁ ∈ X, v₂ ∈ Y`.
  have huncross : ∀ {X Y : Finset V} {v₁ v₂ : V},
      r ∉ X → r ∉ Y → v₁ ∈ X → v₂ ∈ Y →
      inCutNat cap X = connNat cap r v₁ → inCutNat cap Y = connNat cap r v₂ →
      ((v₁ ∈ X ∩ Y ∨ v₂ ∈ X ∩ Y) ∧
        inCutNat cap (X ∩ Y) + inCutNat cap (X ∪ Y) = connNat cap r v₁ + connNat cap r v₂ ∧
        arcSumNat cap (X \ Y) (Y \ X) = 0 ∧ arcSumNat cap (Y \ X) (X \ Y) = 0 ∧
        (v₁ ∈ X ∩ Y → inCutNat cap (X ∩ Y) = connNat cap r v₁ ∧
          inCutNat cap (X ∪ Y) = connNat cap r v₂) ∧
        (v₂ ∈ X ∩ Y → inCutNat cap (X ∩ Y) = connNat cap r v₂ ∧
          inCutNat cap (X ∪ Y) = connNat cap r v₁)) ∨
      (v₁ ∈ X \ Y ∧ v₂ ∈ Y \ X ∧
        inCutNat cap (X \ Y) = connNat cap r v₁ ∧
        inCutNat cap (Y \ X) = connNat cap r v₂ ∧
        arcSumNat cap (Finset.univ \ (X ∪ Y)) (X ∩ Y) = 0 ∧
        arcSumNat cap (X ∩ Y) (Finset.univ \ (X ∪ Y)) = 0) := by
    intro X Y v₁ v₂ hrX hrY hv₁ hv₂ htX htY
    have hr_inter : r ∉ X ∩ Y := fun h ↦ hrX (Finset.mem_inter.1 h).1
    have hr_union : r ∉ X ∪ Y := fun h ↦ (Finset.mem_union.1 h).elim hrX hrY
    by_cases h1 : v₁ ∈ X ∩ Y
    · left
      have hge1 : connNat cap r v₁ ≤ inCutNat cap (X ∩ Y) := connNat_le_inCutNat cap h1 hr_inter
      have hge2 : connNat cap r v₂ ≤ inCutNat cap (X ∪ Y) :=
        connNat_le_inCutNat cap (Finset.mem_union_right X hv₂) hr_union
      have hsub := inCutNat_submod cap X Y
      refine ⟨Or.inl h1, by omega, by omega, by omega, fun _ ↦ ⟨by omega, by omega⟩, fun h2 ↦ ?_⟩
      have hge1' : connNat cap r v₂ ≤ inCutNat cap (X ∩ Y) := connNat_le_inCutNat cap h2 hr_inter
      have hge2' : connNat cap r v₁ ≤ inCutNat cap (X ∪ Y) :=
        connNat_le_inCutNat cap (Finset.mem_union_left Y hv₁) hr_union
      exact ⟨by omega, by omega⟩
    · by_cases h2 : v₂ ∈ X ∩ Y
      · left
        have hge1' : connNat cap r v₂ ≤ inCutNat cap (X ∩ Y) := connNat_le_inCutNat cap h2 hr_inter
        have hge2' : connNat cap r v₁ ≤ inCutNat cap (X ∪ Y) :=
          connNat_le_inCutNat cap (Finset.mem_union_left Y hv₁) hr_union
        have hsub := inCutNat_submod cap X Y
        exact ⟨Or.inr h2, by omega, by omega, by omega, fun h1' ↦ (h1 h1').elim,
          fun _ ↦ ⟨by omega, by omega⟩⟩
      · right
        have hv₁_sdiff : v₁ ∈ X \ Y :=
          Finset.mem_sdiff.2 ⟨hv₁, fun hv₁Y ↦ h1 (Finset.mem_inter.2 ⟨hv₁, hv₁Y⟩)⟩
        have hv₂_sdiff : v₂ ∈ Y \ X :=
          Finset.mem_sdiff.2 ⟨hv₂, fun hv₂X ↦ h2 (Finset.mem_inter.2 ⟨hv₂X, hv₂⟩)⟩
        have hge1 : connNat cap r v₁ ≤ inCutNat cap (X \ Y) :=
          connNat_le_inCutNat cap hv₁_sdiff (fun h ↦ hrX (Finset.mem_sdiff.1 h).1)
        have hge2 : connNat cap r v₂ ≤ inCutNat cap (Y \ X) :=
          connNat_le_inCutNat cap hv₂_sdiff (fun h ↦ hrY (Finset.mem_sdiff.1 h).1)
        have hpos := inCutNat_posimod hp hr_inter
        exact ⟨hv₁_sdiff, hv₂_sdiff, by omega, by omega, by omega, by omega⟩
  -- If an `a ≠ u` with `cap (a, u) ≥ 1` avoids all `Aset` and belongs to all `Bset`, it is
  -- admissible!
  have hsuff : ∀ a : V, a ≠ u → 1 ≤ cap (a, u) →
      (∀ X ∈ Aset, a ∉ X) → (∀ Y ∈ Bset, a ∈ Y) →
      ∀ v : V, v ≠ r → v ≠ u → connNat cap r v ≤ connNat (splitOffCap cap u a b) r v := by
    intro a hau hcap_au hA hB v hvr hvu
    rw [le_connNat_iff _ hvr]
    intro S hvS hrS
    have heq := inCutNat_splitOffCap hau hbu hcap_au hcap_ub S
    have hge : connNat cap r v ≤ inCutNat cap S := connNat_le_inCutNat cap hvS hrS
    by_cases hcond : (u ∉ S ∧ a ∈ S ∧ b ∈ S) ∨ (u ∈ S ∧ a ∉ S ∧ b ∉ S)
    · simp only [hcond, ↓reduceIte] at heq
      have hne : inCutNat cap S ≠ connNat cap r v := by
        intro htight
        rcases hcond with ⟨huS, haS, hbS⟩ | ⟨huS, haS, hbS⟩
        · exact hA S (Finset.mem_filter.2 ⟨Finset.mem_univ _, hrS, huS, hbS, v, hvS, htight⟩) haS
        · exact haS (hB S (Finset.mem_filter.2
            ⟨Finset.mem_univ _, hrS, huS, hbS, v, hvS, hvu, htight⟩))
      omega
    · simp only [hcond, ↓reduceIte, add_zero] at heq
      omega
  -- Prove by contradiction that such an `a` exists!
  by_contra hno
  push Not at hno
  have hbad : ∀ a : V, a ≠ u → 1 ≤ cap (a, u) → (∃ X ∈ Aset, a ∈ X) ∨ (∃ Y ∈ Bset, a ∉ Y) := by
    intro a hau hcap_au
    by_contra hgood
    push Not at hgood
    obtain ⟨v, hvr, hvu, hlt⟩ := hno a hau hcap_au
    exact not_le_of_gt hlt (hsuff a hau hcap_au hgood.1 hgood.2 v hvr hvu)
  -- `Aset` has a unique maximum element `X*` whenever nonempty!
  have hA_max : Aset.Nonempty → ∃ Xstar ∈ Aset, ∀ X ∈ Aset, X ⊆ Xstar := by
    intro hAne
    obtain ⟨Xstar, hXstar_mem, hXstar_max⟩ := Finset.exists_max_image Aset Finset.card hAne
    refine ⟨Xstar, hXstar_mem, fun X hX ↦ ?_⟩
    obtain ⟨hrX, huX, hbX, v₁, hv₁, htX⟩ := (Finset.mem_filter.1 hX).2
    obtain ⟨hrXs, huXs, hbXs, v₂, hv₂, htXs⟩ := (Finset.mem_filter.1 hXstar_mem).2
    rcases huncross hrX hrXs hv₁ hv₂ htX htXs with
      ⟨hinter, _, _, _, himp1, himp2⟩ | ⟨_, _, _, _, hzero_in, _⟩
    · have hunion_mem : X ∪ Xstar ∈ Aset := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
          fun h ↦ (Finset.mem_union.1 h).elim hrX hrXs,
          fun h ↦ (Finset.mem_union.1 h).elim huX huXs,
          Finset.mem_union_left Xstar hbX, ?_⟩
        rcases hinter with h1 | h2
        · exact ⟨v₂, Finset.mem_union_right X hv₂, (himp1 h1).2⟩
        · exact ⟨v₁, Finset.mem_union_left Xstar hv₁, (himp2 h2).2⟩
      have hcard_le := hXstar_max (X ∪ Xstar) hunion_mem
      have heq_union : Xstar = X ∪ Xstar :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right hcard_le
      rw [heq_union]
      exact Finset.subset_union_left
    · exfalso
      have hu_out : u ∈ Finset.univ \ (X ∪ Xstar) :=
        Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_union.1 h).elim huX huXs⟩
      have hb_in : b ∈ X ∩ Xstar := Finset.mem_inter.2 ⟨hbX, hbXs⟩
      have hle := single_le_arcSumNat cap hu_out hb_in
      omega
  -- `Bset` has a unique minimum element `Y*` whenever nonempty!
  have hB_min : Bset.Nonempty → ∃ Ystar ∈ Bset, ∀ Y ∈ Bset, Ystar ⊆ Y := by
    intro hBne
    obtain ⟨Ystar, hYstar_mem, hYstar_min⟩ := Finset.exists_min_image Bset Finset.card hBne
    refine ⟨Ystar, hYstar_mem, fun Y hY ↦ ?_⟩
    obtain ⟨hrY, huY, hbY, v₁, hv₁, hv₁u, htY⟩ := (Finset.mem_filter.1 hY).2
    obtain ⟨hrYs, huYs, hbYs, v₂, hv₂, hv₂u, htYs⟩ := (Finset.mem_filter.1 hYstar_mem).2
    rcases huncross hrY hrYs hv₁ hv₂ htY htYs with
      ⟨hinter, _, _, _, himp1, himp2⟩ | ⟨_, _, _, _, _, hzero_out⟩
    · have hinter_mem : Y ∩ Ystar ∈ Bset := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
          fun h ↦ hrY (Finset.mem_inter.1 h).1,
          Finset.mem_inter.2 ⟨huY, huYs⟩,
          fun h ↦ hbY (Finset.mem_inter.1 h).1, ?_⟩
        rcases hinter with h1 | h2
        · exact ⟨v₁, h1, hv₁u, (himp1 h1).1⟩
        · exact ⟨v₂, h2, hv₂u, (himp2 h2).1⟩
      have hcard_le := hYstar_min (Y ∩ Ystar) hinter_mem
      have heq_inter : Y ∩ Ystar = Ystar :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard_le
      rw [← heq_inter]
      exact Finset.inter_subset_left
    · exfalso
      have hu_in : u ∈ Y ∩ Ystar := Finset.mem_inter.2 ⟨huY, huYs⟩
      have hb_out : b ∈ Finset.univ \ (Y ∪ Ystar) :=
        Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_union.1 h).elim hbY hbYs⟩
      have hle := single_le_arcSumNat cap hu_in hb_out
      omega
  -- Helper contradiction when `arcSumNat cap Ystar {u} = 0` for `Ystar ∈ Bset`.
  have hB_contra : ∀ Ystar ∈ Bset, arcSumNat cap Ystar {u} = 0 → False := by
    intro Ystar hYstar hzero
    obtain ⟨hrY, huY, hbY, v₂, hv₂, hv₂u, htY⟩ := (Finset.mem_filter.1 hYstar).2
    have hbal := inCutNat_erase_eq cap huY
    have hin_eq : arcSumNat cap (Finset.univ \ Ystar) {u} = inDegNat cap u := by
      rw [inDegNat_eq_sum cap (hp.loopless u), arcSumNat_eq]
      simp only [Finset.sum_singleton]
      have hsplit := Finset.sum_sdiff (Finset.subset_univ Ystar) (f := fun a ↦ cap (a, u))
      have hzero' : ∑ a ∈ Ystar, cap (a, u) = 0 := by
        simpa [arcSumNat_eq] using hzero
      omega
    have hout_le : arcSumNat cap {u} (Ystar.erase u) + cap (u, b) ≤ outDegNat cap u := by
      rw [outDegNat_eq_sum cap (hp.loopless u), arcSumNat_eq]
      simp only [Finset.sum_singleton]
      have hb_not : b ∉ Ystar.erase u := fun h ↦ hbY (Finset.mem_of_mem_erase h)
      have hsub : insert b (Ystar.erase u) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun y ↦ cap (u, y))
      rw [Finset.sum_insert hb_not] at hle
      omega
    have hv₂_er : v₂ ∈ Ystar.erase u := Finset.mem_erase.2 ⟨hv₂u, hv₂⟩
    have hr_er : r ∉ Ystar.erase u := fun h ↦ hrY (Finset.mem_of_mem_erase h)
    have hcut_ge : connNat cap r v₂ ≤ inCutNat cap (Ystar.erase u) :=
      connNat_le_inCutNat cap hv₂_er hr_er
    have hexcess := hp.excess u hur
    omega
  -- Split into the 4 cases on `Aset.Nonempty` and `Bset.Nonempty`!
  by_cases hA : Aset.Nonempty
  · obtain ⟨Xstar, hXstar_mem, hXstar_max⟩ := hA_max hA
    by_cases hB : Bset.Nonempty
    · obtain ⟨Ystar, hYstar_mem, hYstar_min⟩ := hB_min hB
      -- Every `a ≠ u` with `cap (a, u) ≥ 1` has `a ∈ Xstar` or `a ∉ Ystar`, so `cap(Y* \ X*, u) =
      -- 0`!
      have hzero_sdiff : arcSumNat cap (Ystar \ Xstar) {u} = 0 := by
        rw [arcSumNat_eq]
        simp only [Finset.sum_singleton]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        obtain ⟨haY, haX⟩ := Finset.mem_sdiff.1 ha
        by_cases hau : a = u
        · subst hau; exact hp.loopless a
        · by_contra hpos
          have h1 : 1 ≤ cap (a, u) := Nat.pos_of_ne_zero hpos
          rcases hbad a hau h1 with ⟨X, hX, haX'⟩ | ⟨Y, hY, haY'⟩
          · exact haX (hXstar_max X hX haX')
          · exact haY' (hYstar_min Y hY haY)
      obtain ⟨hrX, huX, hbX, v₁, hv₁, htX⟩ := (Finset.mem_filter.1 hXstar_mem).2
      obtain ⟨hrY, huY, hbY, v₂, hv₂, hv₂u, htY⟩ := (Finset.mem_filter.1 hYstar_mem).2
      rcases huncross hrX hrY hv₁ hv₂ htX htY with
        ⟨_, _, _, hzero_YX, _, _⟩ | ⟨_, hv₂_YX, _, htYX, _, _⟩
      · -- Subcase B: `arcSumNat (Y* \ X*) (X* \ Y*) = 0`, contradicting `u ∈ Y* \ X*, b ∈ X* \ Y*`!
        have hu_YX : u ∈ Ystar \ Xstar := Finset.mem_sdiff.2 ⟨huY, huX⟩
        have hb_XY : b ∈ Xstar \ Ystar := Finset.mem_sdiff.2 ⟨hbX, hbY⟩
        have hle := single_le_arcSumNat cap hu_YX hb_XY
        omega
      · -- Subcase A: `Y* \ X* ∈ Bset`, so `Y* ⊆ Y* \ X*`, hence `cap(Y*, u) = 0`.
        have hYX_mem : Ystar \ Xstar ∈ Bset := Finset.mem_filter.2
          ⟨Finset.mem_univ _, fun h ↦ hrY (Finset.mem_sdiff.1 h).1,
            Finset.mem_sdiff.2 ⟨huY, huX⟩, fun h ↦ hbY (Finset.mem_sdiff.1 h).1,
            v₂, hv₂_YX, hv₂u, htYX⟩
        have hsub : Ystar ⊆ Ystar \ Xstar := hYstar_min (Ystar \ Xstar) hYX_mem
        have heq : Ystar \ Xstar = Ystar := Finset.Subset.antisymm Finset.sdiff_subset hsub
        rw [heq] at hzero_sdiff
        exact hB_contra Ystar hYstar_mem hzero_sdiff
    · -- `Aset` nonempty, `Bset` empty: all arcs entering `u` come from `X*`.
      obtain ⟨hrX, huX, hbX, v₁, hv₁, htX⟩ := (Finset.mem_filter.1 hXstar_mem).2
      have hzero_out : arcSumNat cap (Finset.univ \ insert u Xstar) {u} = 0 := by
        rw [arcSumNat_eq]
        simp only [Finset.sum_singleton]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have ha' : a ≠ u ∧ a ∉ Xstar := by
          simpa [Finset.mem_sdiff, Finset.mem_insert, not_or] using ha
        by_contra hpos
        have h1 : 1 ≤ cap (a, u) := Nat.pos_of_ne_zero hpos
        rcases hbad a ha'.1 h1 with ⟨X, hX, haX⟩ | ⟨Y, hY, _⟩
        · exact ha'.2 (hXstar_max X hX haX)
        · exact hB ⟨Y, hY⟩
      have hbal := inCutNat_insert_eq cap huX
      have hge_b : cap (u, b) ≤ arcSumNat cap {u} Xstar :=
        single_le_arcSumNat cap (Finset.mem_singleton_self u) hbX
      have hv₁_ins : v₁ ∈ insert u Xstar := Finset.mem_insert_of_mem hv₁
      have hr_ins : r ∉ insert u Xstar := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hur.symm, hrX⟩
      have hcut_ge : connNat cap r v₁ ≤ inCutNat cap (insert u Xstar) :=
        connNat_le_inCutNat cap hv₁_ins hr_ins
      omega
  · by_cases hB : Bset.Nonempty
    · -- `Aset` empty, `Bset` nonempty: every `a` entering `u` lies outside `Y*`!
      obtain ⟨Ystar, hYstar_mem, hYstar_min⟩ := hB_min hB
      have hzero_Y : arcSumNat cap Ystar {u} = 0 := by
        rw [arcSumNat_eq]
        simp only [Finset.sum_singleton]
        refine Finset.sum_eq_zero fun a haY ↦ ?_
        by_cases hau : a = u
        · subst hau; exact hp.loopless a
        · by_contra hpos
          have h1 : 1 ≤ cap (a, u) := Nat.pos_of_ne_zero hpos
          rcases hbad a hau h1 with ⟨X, hX, _⟩ | ⟨Y, hY, haY'⟩
          · exact hA ⟨X, hX⟩
          · exact haY' (hYstar_min Y hY haY)
      exact hB_contra Ystar hYstar_mem hzero_Y
    · -- Both `Aset` and `Bset` empty: since `inDeg u ≥ outDeg u ≥ 1`, some `a ≠ u` enters `u`!
      have hout_pos : 1 ≤ outDegNat cap u := by
        rw [outDegNat_eq_sum cap (hp.loopless u)]
        exact hcap_ub.trans
          (Finset.single_le_sum (f :=
            fun y ↦ cap (u, y)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))
      have hin_pos : 1 ≤ inDegNat cap u := hout_pos.trans (hp.excess u hur)
      rw [inDegNat_eq_sum cap (hp.loopless u)] at hin_pos
      have hex_a : ∃ a : V, 1 ≤ cap (a, u) := by
        by_contra hall
        push Not at hall
        have hz : ∑ a : V, cap (a, u) = 0 := Finset.sum_eq_zero fun a _ ↦ by have := hall a; omega
        omega
      obtain ⟨a, hcap_au⟩ := hex_a
      have hau : a ≠ u := fun h ↦ by subst h; have := hp.loopless a; omega
      rcases hbad a hau hcap_au with ⟨X, hX, _⟩ | ⟨Y, hY, _⟩
      · exact hA ⟨X, hX⟩
      · exact hB ⟨Y, hY⟩

/-- **Complete Directed Splitting-Off at `u`**: Repeatedly splits off every outgoing arc of `u`
until `outDegNat cap_red u = 0`, producing `cap_red` and `splitCap : V × V → ℕ` tracking all
non-loop shortcut arcs `(a, b)` created via `a → u → b`, while preserving `IsNatPreflow` and
exact `r`-`v` connectivities (`v ≠ r, u`). -/
theorem exists_complete_split_off {r u : V} {cap : V × V → ℕ}
    (hp : IsNatPreflow r cap) (hur : u ≠ r) :
    ∃ (cap_red splitCap : V × V → ℕ),
      IsNatPreflow r cap_red ∧
      outDegNat cap_red u = 0 ∧
      (∀ v, splitCap (v, v) = 0) ∧
      (∀ v, splitCap (u, v) = 0 ∧ splitCap (v, u) = 0) ∧
      (∀ a b, a ≠ u → b ≠ u → cap_red (a, b) = cap (a, b) + splitCap (a, b)) ∧
      (∀ a, a ≠ u → (∑ b ∈ (Finset.univ : Finset V).erase u, splitCap (a, b)) ≤ cap (a, u)) ∧
      (∀ b, b ≠ u → (∑ a ∈ (Finset.univ : Finset V).erase u, splitCap (a, b)) ≤ cap (u, b)) ∧
      (∀ v, v ≠ r → v ≠ u → connNat cap_red r v = connNat cap r v) := by
  -- Induct on `d = outDegNat cap_cur u`, maintaining exact capacity accounting!
  have haux : ∀ d : ℕ, ∀ (cap_cur split_cur : V × V → ℕ),
      IsNatPreflow r cap_cur → outDegNat cap_cur u = d →
      (∀ v, split_cur (v, v) = 0) →
      (∀ v, split_cur (u, v) = 0 ∧ split_cur (v, u) = 0) →
      (∀ a b, a ≠ u → b ≠ u → cap_cur (a, b) = cap (a, b) + split_cur (a, b)) →
      (∀ a, a ≠ u → cap_cur (a, u) +
        (∑ b ∈ (Finset.univ : Finset V).erase u, split_cur (a, b)) ≤ cap (a, u)) →
      (∀ b, b ≠ u → cap_cur (u, b) +
        (∑ a ∈ (Finset.univ : Finset V).erase u, split_cur (a, b)) ≤ cap (u, b)) →
      (∀ v, v ≠ r → v ≠ u → connNat cap_cur r v = connNat cap r v) →
      ∃ (cap_red splitCap : V × V → ℕ),
        IsNatPreflow r cap_red ∧ outDegNat cap_red u = 0 ∧
        (∀ v, splitCap (v, v) = 0) ∧ (∀ v, splitCap (u, v) = 0 ∧ splitCap (v, u) = 0) ∧
        (∀ a b, a ≠ u → b ≠ u → cap_red (a, b) = cap (a, b) + splitCap (a, b)) ∧
        (∀ a, a ≠ u → (∑ b ∈ (Finset.univ : Finset V).erase u, splitCap (a, b)) ≤ cap (a, u)) ∧
        (∀ b, b ≠ u → (∑ a ∈ (Finset.univ : Finset V).erase u, splitCap (a, b)) ≤ cap (u, b)) ∧
        (∀ v, v ≠ r → v ≠ u → connNat cap_red r v = connNat cap r v) := by
    intro d
    induction d with
    | zero =>
      intro cap_cur split_cur hp_cur hd0 hsl hsu hadd hin hout hconn
      exact ⟨cap_cur, split_cur, hp_cur, hd0, hsl, hsu, hadd,
        fun a ha ↦ le_trans (Nat.le_add_left _ _) (hin a ha),
        fun b hb ↦ le_trans (Nat.le_add_left _ _) (hout b hb), hconn⟩
    | succ d ih =>
      intro cap_cur split_cur hp_cur hd hsl hsu hadd hin hout hconn
      -- Pick any `b` with `cap_cur (u, b) ≥ 1`.
      have hex_b : ∃ b : V, 1 ≤ cap_cur (u, b) := by
        by_contra hall
        push Not at hall
        have hz : outDegNat cap_cur u = 0 := by
          rw [outDegNat_eq_sum _ (hp_cur.loopless u)]
          exact Finset.sum_eq_zero fun b _ ↦ by have := hall b; omega
        omega
      obtain ⟨b, hcap_ub⟩ := hex_b
      have hbu : b ≠ u := fun h ↦ by subst h; have := hp_cur.loopless b; omega
      obtain ⟨a, hau, hcap_au, hadm⟩ := exists_admissible_split_off hp_cur hur hcap_ub
      set cap_next := splitOffCap cap_cur u a b
      let split_next : V × V → ℕ := fun p ↦
        if a ≠ b ∧ p = (a, b) then split_cur p + 1 else split_cur p
      obtain ⟨hp_next, hd_next⟩ := isNatPreflow_splitOffCap hp_cur hau hbu hcap_au hcap_ub
      have hd_next' : outDegNat cap_next u + 1 = outDegNat cap_cur u := hd_next
      have hconn_next : ∀ v, v ≠ r → v ≠ u → connNat cap_next r v = connNat cap r v := by
        intro v hvr hvu
        have hge : connNat cap_cur r v ≤ connNat cap_next r v := hadm v hvr hvu
        have hle : connNat cap_next r v ≤ connNat cap_cur r v := by
          obtain ⟨S, hvS, hrS, hSmin⟩ := exists_min_cut_connNat cap_cur hvr
          have h1 := connNat_le_inCutNat cap_next hvS hrS
          have h2 : inCutNat cap_next S +
              (if (u ∉ S ∧ a ∈ S ∧ b ∈ S) ∨ (u ∈ S ∧ a ∉ S ∧ b ∉ S) then 1 else 0) =
              inCutNat cap_cur S := inCutNat_splitOffCap hau hbu hcap_au hcap_ub S
          omega
        have hprev := hconn v hvr hvu
        omega
      refine ih cap_next split_next hp_next (by omega) ?_ ?_ ?_ ?_ ?_ hconn_next
      · intro v
        dsimp [split_next]
        split_ifs with h
        · exact (h.1 ((congrArg Prod.fst h.2).symm.trans (congrArg Prod.snd h.2))).elim
        · exact hsl v
      · intro v
        dsimp [split_next]
        constructor
        · split_ifs with h
          · exact (hau (congrArg Prod.fst h.2).symm).elim
          · exact (hsu v).1
        · split_ifs with h
          · exact (hbu (congrArg Prod.snd h.2).symm).elim
          · exact (hsu v).2
      · intro x y hxu hyu
        have h1 := hadd x y hxu hyu
        dsimp [cap_next, splitOffCap, split_next]
        have hne1 : (x, y) ≠ (a, u) := fun h ↦ hyu (congrArg Prod.snd h)
        have hne2 : (x, y) ≠ (u, b) := fun h ↦ hxu (congrArg Prod.fst h)
        by_cases hab : a = b
        · simp [hab, hne2, h1, hyu]
        · by_cases hxy : (x, y) = (a, b)
          · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
            simp [hab, hxu, hyu, h1]; omega
          · simp [hab, hxy, hne1, hne2, h1]
      · intro x hxu
        have h1 := hin x hxu
        by_cases hxa : x = a
        · subst hxa
          have hcap_dec : cap_next (x, u) + 1 = cap_cur (x, u) := by
            have : cap_next (x, u) = cap_cur (x, u) - 1 := by
              by_cases hab : x = b <;> simp [cap_next, splitOffCap, hab]
            omega
          by_cases hab : x = b
          · subst hab
            have hsum_eq : ∑ y ∈ (Finset.univ : Finset V).erase u, split_next (x, y) =
                ∑ y ∈ (Finset.univ : Finset V).erase u, split_cur (x, y) :=
              Finset.sum_congr rfl fun y _ ↦ by simp [split_next]
            rw [hsum_eq]; omega
          · have hb_mem : b ∈ (Finset.univ : Finset V).erase u :=
              Finset.mem_erase.2 ⟨hbu, Finset.mem_univ b⟩
            have hsum_inc : ∑ y ∈ (Finset.univ : Finset V).erase u, split_next (x, y) =
                (∑ y ∈ (Finset.univ : Finset V).erase u, split_cur (x, y)) + 1 := by
              rw [← Finset.add_sum_erase _ _ hb_mem, ← Finset.add_sum_erase _ _ hb_mem]
              have hrest : ∑ y ∈ ((Finset.univ : Finset V).erase u).erase b, split_next (x, y) =
                  ∑ y ∈ ((Finset.univ : Finset V).erase u).erase b, split_cur (x, y) :=
                Finset.sum_congr rfl fun y hy ↦ by
                  have hyb : y ≠ b := (Finset.mem_erase.1 hy).1
                  simp [split_next, hyb]
              rw [hrest]
              simp [split_next, hab]; omega
            rw [hsum_inc]; omega
        · have hcap_eq : cap_next (x, u) = cap_cur (x, u) := by
            dsimp [cap_next, splitOffCap]
            have hne1 : (x, u) ≠ (a, u) := fun h ↦ hxa (congrArg Prod.fst h)
            have hne2 : (x, u) ≠ (u, b) := fun h ↦ hxu (congrArg Prod.fst h)
            have hne3 : (x, u) ≠ (a, b) := fun h ↦ hxa (congrArg Prod.fst h)
            simp [hne1, hne2, hne3]
          have hsum_eq : ∑ y ∈ (Finset.univ : Finset V).erase u, split_next (x, y) =
              ∑ y ∈ (Finset.univ : Finset V).erase u, split_cur (x, y) :=
            Finset.sum_congr rfl fun y _ ↦ by simp [split_next, hxa]
          rw [hcap_eq, hsum_eq]; exact h1
      · intro y hyu
        have h1 := hout y hyu
        by_cases hyb : y = b
        · subst hyb
          have hcap_dec : cap_next (u, y) + 1 = cap_cur (u, y) := by
            have : cap_next (u, y) = cap_cur (u, y) - 1 := by
              by_cases hab : a = y <;> simp [cap_next, splitOffCap, hab]
            omega
          by_cases hab : a = y
          · subst hab
            have hsum_eq : ∑ x ∈ (Finset.univ : Finset V).erase u, split_next (x, a) =
                ∑ x ∈ (Finset.univ : Finset V).erase u, split_cur (x, a) :=
              Finset.sum_congr rfl fun x _ ↦ by simp [split_next]
            rw [hsum_eq]; omega
          · have ha_mem : a ∈ (Finset.univ : Finset V).erase u :=
              Finset.mem_erase.2 ⟨hau, Finset.mem_univ a⟩
            have hsum_inc : ∑ x ∈ (Finset.univ : Finset V).erase u, split_next (x, y) =
                (∑ x ∈ (Finset.univ : Finset V).erase u, split_cur (x, y)) + 1 := by
              rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ ha_mem]
              have hrest : ∑ x ∈ ((Finset.univ : Finset V).erase u).erase a, split_next (x, y) =
                  ∑ x ∈ ((Finset.univ : Finset V).erase u).erase a, split_cur (x, y) :=
                Finset.sum_congr rfl fun x hx ↦ by
                  have hxa : x ≠ a := (Finset.mem_erase.1 hx).1
                  simp [split_next, hxa]
              rw [hrest]
              simp [split_next, hab]; omega
            rw [hsum_inc]; omega
        · have hcap_eq : cap_next (u, y) = cap_cur (u, y) := by
            dsimp [cap_next, splitOffCap]
            have hne1 : (u, y) ≠ (a, u) := fun h ↦ hau (congrArg Prod.fst h).symm
            have hne2 : (u, y) ≠ (u, b) := fun h ↦ hyb (congrArg Prod.snd h)
            have hne3 : (u, y) ≠ (a, b) := fun h ↦ hyb (congrArg Prod.snd h)
            simp [hne1, hne2, hne3]
          have hsum_eq : ∑ x ∈ (Finset.univ : Finset V).erase u, split_next (x, y) =
              ∑ x ∈ (Finset.univ : Finset V).erase u, split_cur (x, y) :=
            Finset.sum_congr rfl fun x _ ↦ by simp [split_next, hyb]
          rw [hcap_eq, hsum_eq]; exact h1
  exact haux (outDegNat cap u) cap (fun _ ↦ 0) hp rfl (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
    (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ _ ↦ rfl)

end SplittingOff

end Papers.arxiv_2405_12876
