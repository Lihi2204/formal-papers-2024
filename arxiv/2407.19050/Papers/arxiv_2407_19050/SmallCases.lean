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

public import Papers.arxiv_2407_19050.GeneralColoring
public import Papers.arxiv_2407_19050.ProperColoring

import Mathlib.Data.Finset.Sort

/-!
# Small-Order Constructions and Exact Values for `K_4` and `K_6`

This module formalizes the explicit edge colorings of `K_4` (using 3 colors) and `K_6` (using 5
colors) exhibited in Figure 1 of the paper, proving that both distinguish all triangles by sets
(and hence also by multisets) and therefore establish the exact values
`τ_m(4) = τ_s(4) = 3` and `τ_m(6) = τ_s(6) = 5`. It also records concrete small-order evaluations
of `τ'(n)` as intended-domain non-vacuity checks.

## Main declarations

- **Figure 1 `K_4` coloring**: `figOneK4Coloring`, `isSetTriangleDistinguishing_figOneK4Coloring`,
  `setTriangleColorable_four_three`, `tauSetComplete_four`, `tauMultisetComplete_four`,
  `tauMultisetComplete_four_eq_tauSetComplete_four`.
- **Figure 1 `K_6` coloring**: `figOneK6Coloring`, `isSetTriangleDistinguishing_figOneK6Coloring`,
  `setTriangleColorable_six_five`, `tauSetComplete_six`, `tauMultisetComplete_six`,
  `tauMultisetComplete_six_eq_tauSetComplete_six`.
- **Small-order proper-coloring evaluations**: `tauPrimeComplete_three`, `tauPrimeComplete_four`,
  `tauPrimeComplete_five`, `tauPrimeComplete_six`.

## Source correspondence

- `main.tex` (`arXiv:2407.19050`), Section 3, Figure 1
  (`\label{rys}`, lines 250–346): explicit edge colorings establishing `τ_m(4) = τ_s(4) = 3` and
  `τ_m(6) = τ_s(6) = 5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19050

open SimpleGraph

/-! ### Ordered-triple bitmask verification helper -/

section BitmaskHelper

/-- Bitmask encoding the set of colors on the three edges of a triple `(u, v, w)` under a symmetric
color table `f : Fin n → Fin n → Fin k`. -/
private def triplePaletteMask {n k : ℕ} (f : Fin n → Fin n → Fin k)
    (t : Fin n × Fin n × Fin n) : ℕ :=
  (2 ^ (f t.1 t.2.1).val) ||| (2 ^ (f t.2.1 t.2.2).val) ||| (2 ^ (f t.1 t.2.2).val)

/-- Bit `m` of `triplePaletteMask f (u, v, w)` is set iff `m` is the value of one of the three
colors `f u v`, `f v w`, `f u w`. -/
private theorem testBit_triplePaletteMask {n k : ℕ} (f : Fin n → Fin n → Fin k)
    (u v w : Fin n) (m : ℕ) :
    (triplePaletteMask f (u, v, w)).testBit m = true ↔
      (f u v).val = m ∨ (f v w).val = m ∨ (f u w).val = m := by
  simp only [triplePaletteMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, or_assoc]

/-- Equal set palettes on two triples under a symmetric edge coloring force equal palette
bitmasks. -/
private theorem triplePaletteMask_eq_of_set_eq {n k : ℕ} (f : Fin n → Fin n → Fin k)
    {u₁ v₁ w₁ u₂ v₂ w₂ : Fin n}
    (hset : ({f u₁ v₁, f v₁ w₁, f u₁ w₁} : Set (Fin k)) = {f u₂ v₂, f v₂ w₂, f u₂ w₂}) :
    triplePaletteMask f (u₁, v₁, w₁) = triplePaletteMask f (u₂, v₂, w₂) := by
  apply Nat.eq_of_testBit_eq
  intro m
  apply Bool.eq_iff_iff.mpr
  rw [testBit_triplePaletteMask, testBit_triplePaletteMask]
  by_cases hm : m < k
  · let c : Fin k := ⟨m, hm⟩
    have hmem : c ∈ ({f u₁ v₁, f v₁ w₁, f u₁ w₁} : Set (Fin k)) ↔
        c ∈ ({f u₂ v₂, f v₂ w₂, f u₂ w₂} : Set (Fin k)) := by rw [hset]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, c] at hmem
    simpa only [eq_comm] using hmem
  · constructor <;> rintro (h | h | h) <;> exact absurd (h ▸ Fin.isLt _) hm

/-- Every 3-element finset of `Fin n` can be written uniquely in strictly increasing order
`{u, v, w}` with `u < v < w`. -/
private theorem exists_ordered_triple_of_card_three {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 3) :
    ∃ u v w : Fin n, u < v ∧ v < w ∧ T = {u, v, w} := by
  let L := T.sort (· ≤ ·)
  have hlen : L.length = 3 := by rw [Finset.length_sort, hT]
  have hle : L.Pairwise (· ≤ ·) := T.pairwise_sort (· ≤ ·)
  have hnd : L.Nodup := T.sort_nodup (· ≤ ·)
  match hL : L with
  | [u, v, w] =>
    have huv_le : u ≤ v := (List.pairwise_cons.mp hle).1 v (by simp)
    have hvw_le : v ≤ w := (List.pairwise_cons.mp (List.pairwise_cons.mp hle).2).1 w (by simp)
    have huv_ne : u ≠ v := (List.pairwise_cons.mp hnd).1 v (by simp)
    have hvw_ne : v ≠ w := (List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2).1 w (by simp)
    refine ⟨u, v, w, lt_of_le_of_ne huv_le huv_ne, lt_of_le_of_ne hvw_le hvw_ne, ?_⟩
    ext x
    have hmem : x ∈ T ↔ x ∈ L := (Finset.mem_sort (· ≤ ·)).symm
    rw [hmem, hL]
    simp
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp at hlen

/-- If a list `L` of ordered triples covers all strictly increasing triples in `Fin n` and
`L.map (triplePaletteMask f)` has no duplicates, then the symmetric edge labeling induced by `f`
distinguishes all triangles of `K_n` by sets. -/
private theorem isSetTriangleDistinguishing_of_nodup_mask {n k : ℕ}
    (f : Fin n → Fin n → Fin k) (hf : ∀ i j : Fin n, f j i = f i j)
    (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ u v w : Fin n, u < v → v < w → (u, v, w) ∈ L)
    (hnodup : (L.map (triplePaletteMask f)).Nodup) :
    IsSetTriangleDistinguishing (⊤ : SimpleGraph (Fin n))
      (EdgeLabeling.mk (fun i j _ ↦ f i j) (fun i j _ ↦ hf i j)) := by
  let c : TopEdgeLabeling (Fin n) (Fin k) :=
    EdgeLabeling.mk (fun i j _ ↦ f i j) (fun i j _ ↦ hf i j)
  rw [isSetTriangleDistinguishing_iff]
  intro T₁ T₂ h₁ h₂ hpal
  obtain ⟨u₁, v₁, w₁, huv₁, hvw₁, rfl⟩ := exists_ordered_triple_of_card_three h₁.card_eq
  obtain ⟨u₂, v₂, w₂, huv₂, hvw₂, rfl⟩ := exists_ordered_triple_of_card_three h₂.card_eq
  have huw₁ : u₁ < w₁ := lt_trans huv₁ hvw₁
  have huw₂ : u₂ < w₂ := lt_trans huv₂ hvw₂
  rw [triangleSetPalette_triple c huv₁.ne hvw₁.ne huw₁.ne h₁,
    triangleSetPalette_triple c huv₂.ne hvw₂.ne huw₂.ne h₂] at hpal
  have hget : ∀ (x y : Fin n) (h : x ≠ y), c.get x y h = f x y :=
    fun x y h ↦ EdgeLabeling.get_mk _ _ x y h
  simp only [hget] at hpal
  have hmask : triplePaletteMask f (u₁, v₁, w₁) = triplePaletteMask f (u₂, v₂, w₂) :=
    triplePaletteMask_eq_of_set_eq f hpal
  have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnodup)).mp hnodup
  have htEq : (u₁, v₁, w₁) = (u₂, v₂, w₂) :=
    hinj (u₁, v₁, w₁) (hcover u₁ v₁ w₁ huv₁ hvw₁) (u₂, v₂, w₂) (hcover u₂ v₂ w₂ huv₂ hvw₂) hmask
  cases htEq
  rfl

end BitmaskHelper

/-! ### Figure 1 coloring of `K_4` showing `τ_m(4) = τ_s(4) = 3` -/

section K4Witness

/-- Symmetric edge-color table on `Fin 4` realizing the left diagram of Figure 1
(`A = 0, B = 1, C = 2, X = 3`; colors `1, 2, 3` encoded as `0, 1, 2 : Fin 3`):
edges `AB, AC, BC, CX` receive color `0`, edge `AX` receives `1`, and edge `BX` receives `2`. -/
def figOneK4Fn (i j : Fin 4) : Fin 3 :=
  match i.val, j.val with
  | 0, 3 | 3, 0 => 1
  | 1, 3 | 3, 1 => 2
  | _, _ => 0

/-- Symmetry of the Figure 1 color table on `K_4`. -/
theorem figOneK4Fn_symm (i j : Fin 4) : figOneK4Fn j i = figOneK4Fn i j := by
  revert i j
  decide

/-- Explicit 3-edge-coloring of `K_4` from Figure 1. -/
def figOneK4Coloring : TopEdgeLabeling (Fin 4) (Fin 3) :=
  EdgeLabeling.mk (fun i j _ ↦ figOneK4Fn i j) (fun i j _ ↦ figOneK4Fn_symm i j)

lemma figOneK4Coloring_def :
    figOneK4Coloring =
      EdgeLabeling.mk (fun i j _ ↦ figOneK4Fn i j) (fun i j _ ↦ figOneK4Fn_symm i j) := by
  rfl

@[simp]
theorem figOneK4Coloring_get (i j : Fin 4) (h : i ≠ j) :
    figOneK4Coloring.get i j h = figOneK4Fn i j :=
  EdgeLabeling.get_mk _ _ i j h

/-- All 4 strictly increasing triples in `Fin 4`. -/
private def orderedTriples4 : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

private theorem mem_orderedTriples4 (u v w : Fin 4) (huv : u < v) (hvw : v < w) :
    (u, v, w) ∈ orderedTriples4 := by
  revert u v w huv hvw
  decide

/-- The explicit 3-coloring `figOneK4Coloring` of `K_4` distinguishes all 4 triangles by sets
(yielding set palettes `{0}`, `{0, 1, 2}`, `{0, 1}`, and `{0, 2}`). -/
theorem isSetTriangleDistinguishing_figOneK4Coloring :
    IsSetTriangleDistinguishing (⊤ : SimpleGraph (Fin 4)) figOneK4Coloring :=
  isSetTriangleDistinguishing_of_nodup_mask figOneK4Fn figOneK4Fn_symm orderedTriples4
    mem_orderedTriples4 (by decide)

/-- `K_4` admits a set-triangle-distinguishing 3-coloring. -/
theorem setTriangleColorable_four_three :
    SetTriangleColorable (⊤ : SimpleGraph (Fin 4)) 3 :=
  setTriangleColorable_iff.mpr ⟨figOneK4Coloring, isSetTriangleDistinguishing_figOneK4Coloring⟩

/-- Exact value `τ_s(4) = 3`. -/
theorem tauSetComplete_four : tauSetComplete 4 = 3 := by
  refine le_antisymm ?_ (sub_one_le_tauSetComplete (n := 4) (by decide))
  rw [tauSetComplete_def]
  exact tauSet_le_iff.mpr setTriangleColorable_four_three

/-- Exact value `τ_m(4) = 3`. -/
theorem tauMultisetComplete_four : tauMultisetComplete 4 = 3 := by
  refine le_antisymm ?_ (sub_one_le_tauMultisetComplete (n := 4) (by decide))
  exact (tauMultisetComplete_le_tauSetComplete_le_tauPrimeComplete 4).1.trans_eq
    tauSetComplete_four

/-- Combined Figure 1 identity `τ_m(4) = τ_s(4) = 3`. -/
theorem tauMultisetComplete_four_eq_tauSetComplete_four :
    tauMultisetComplete 4 = 3 ∧ tauSetComplete 4 = 3 :=
  ⟨tauMultisetComplete_four, tauSetComplete_four⟩

end K4Witness

/-! ### Figure 1 coloring of `K_6` showing `τ_m(6) = τ_s(6) = 5` -/

section K6Witness

/-- Symmetric edge-color table on `Fin 6` realizing the right diagram of Figure 1
(`A = 0, B = 1, C = 2, D = 3, E = 4, X = 5`; colors `1..5` encoded as `0..4 : Fin 5`):
- color `0` (`1`): `DE, BE, DX`
- color `1` (`2`): `CD, AD, CX`
- color `2` (`3`): `BC, CE, BX`
- color `3` (`4`): `AB, BD, AX`
- color `4` (`5`): `AE, AC, EX` -/
def figOneK6Fn (i j : Fin 6) : Fin 5 :=
  let a := min i.val j.val
  let b := max i.val j.val
  match a, b with
  | 0, 1 => 3
  | 0, 2 => 4
  | 0, 3 => 1
  | 0, 4 => 4
  | 0, 5 => 3
  | 1, 2 => 2
  | 1, 3 => 3
  | 1, 4 => 0
  | 1, 5 => 2
  | 2, 3 => 1
  | 2, 4 => 2
  | 2, 5 => 1
  | 3, 4 => 0
  | 3, 5 => 0
  | 4, 5 => 4
  | _, _ => 0

/-- Symmetry of the Figure 1 color table on `K_6`. -/
theorem figOneK6Fn_symm (i j : Fin 6) : figOneK6Fn j i = figOneK6Fn i j := by
  simp only [figOneK6Fn, min_comm, max_comm]

/-- Explicit 5-edge-coloring of `K_6` from Figure 1. -/
def figOneK6Coloring : TopEdgeLabeling (Fin 6) (Fin 5) :=
  EdgeLabeling.mk (fun i j _ ↦ figOneK6Fn i j) (fun i j _ ↦ figOneK6Fn_symm i j)

lemma figOneK6Coloring_def :
    figOneK6Coloring =
      EdgeLabeling.mk (fun i j _ ↦ figOneK6Fn i j) (fun i j _ ↦ figOneK6Fn_symm i j) := by
  rfl

@[simp]
theorem figOneK6Coloring_get (i j : Fin 6) (h : i ≠ j) :
    figOneK6Coloring.get i j h = figOneK6Fn i j :=
  EdgeLabeling.get_mk _ _ i j h

/-- All 20 strictly increasing triples in `Fin 6`. -/
private def orderedTriples6 : List (Fin 6 × Fin 6 × Fin 6) :=
  [ (0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 3),
    (0, 2, 4), (0, 2, 5), (0, 3, 4), (0, 3, 5), (0, 4, 5),
    (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 3, 4), (1, 3, 5),
    (1, 4, 5), (2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5) ]

private theorem mem_orderedTriples6 (u v w : Fin 6) (huv : u < v) (hvw : v < w) :
    (u, v, w) ∈ orderedTriples6 := by
  revert u v w huv hvw
  decide

/-- The explicit 5-coloring `figOneK6Coloring` of `K_6` distinguishes all 20 triangles by sets. -/
theorem isSetTriangleDistinguishing_figOneK6Coloring :
    IsSetTriangleDistinguishing (⊤ : SimpleGraph (Fin 6)) figOneK6Coloring :=
  isSetTriangleDistinguishing_of_nodup_mask figOneK6Fn figOneK6Fn_symm orderedTriples6
    mem_orderedTriples6 (by decide)

/-- `K_6` admits a set-triangle-distinguishing 5-coloring. -/
theorem setTriangleColorable_six_five :
    SetTriangleColorable (⊤ : SimpleGraph (Fin 6)) 5 :=
  setTriangleColorable_iff.mpr ⟨figOneK6Coloring, isSetTriangleDistinguishing_figOneK6Coloring⟩

/-- Exact value `τ_s(6) = 5`. -/
theorem tauSetComplete_six : tauSetComplete 6 = 5 := by
  refine le_antisymm ?_ (sub_one_le_tauSetComplete (n := 6) (by decide))
  rw [tauSetComplete_def]
  exact tauSet_le_iff.mpr setTriangleColorable_six_five

/-- Exact value `τ_m(6) = 5`. -/
theorem tauMultisetComplete_six : tauMultisetComplete 6 = 5 := by
  refine le_antisymm ?_ (sub_one_le_tauMultisetComplete (n := 6) (by decide))
  exact (tauMultisetComplete_le_tauSetComplete_le_tauPrimeComplete 6).1.trans_eq
    tauSetComplete_six

/-- Combined Figure 1 identity `τ_m(6) = τ_s(6) = 5`. -/
theorem tauMultisetComplete_six_eq_tauSetComplete_six :
    tauMultisetComplete 6 = 5 ∧ tauSetComplete 6 = 5 :=
  ⟨tauMultisetComplete_six, tauSetComplete_six⟩

end K6Witness

/-! ### Small-order proper-coloring evaluations -/

section SmallProperValues

/-- Concrete evaluation `τ'(3) = 3`. -/
theorem tauPrimeComplete_three : tauPrimeComplete 3 = 3 :=
  tauPrimeComplete_of_odd (by decide) ⟨1, rfl⟩

/-- Concrete evaluation `τ'(4) = 5`. -/
theorem tauPrimeComplete_four : tauPrimeComplete 4 = 5 :=
  tauPrimeComplete_of_even (by decide) ⟨2, rfl⟩

/-- Concrete evaluation `τ'(5) = 5`. -/
theorem tauPrimeComplete_five : tauPrimeComplete 5 = 5 :=
  tauPrimeComplete_of_odd (by decide) ⟨2, rfl⟩

/-- Concrete evaluation `τ'(6) = 7`. -/
theorem tauPrimeComplete_six : tauPrimeComplete 6 = 7 :=
  tauPrimeComplete_of_even (by decide) ⟨3, rfl⟩

end SmallProperValues

end Papers.arxiv_2407_19050
