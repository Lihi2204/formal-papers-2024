module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Simón Piga, Nicolás Sanhueza-Matamala,
and Mathias Schacht, "The codegree Turán density of 3-uniform tight cycles",
arXiv:2408.02588v1, https://arxiv.org/abs/2408.02588v1 (DOI: 10.1016/j.jctb.2025.07.007).
Original paper copyright (c) 2024 Simón Piga, Nicolás Sanhueza-Matamala, and Mathias Schacht,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2408_02588/README.md for full attribution details.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
public import PaperLib.Combinatorics.Hypergraph.TightPath
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import Mathlib.Data.ZMod.Basic

/-!
# Tight-Cycle Homomorphisms, Tripartite Cycles, and the Modulo-`3` Lower-Bound Construction

This module formalizes the structural and extremal constructions for `3`-uniform tight cycles from
Section 1 of Simón Piga, Nicolás Sanhueza-Matamala, and Mathias Schacht, *"The codegree Turán
density of 3-uniform tight cycles"* (`arXiv:2408.02588v1`), under standard Lean axioms:

1. **`3`-uniform tight-cycle arc and homomorphism characterizations**: explicit `3`-element arc
   formula `cyclicArcFinset_three_eq` and edgewise homomorphism criterion
   `isHom_tightCycle_three_iff` for `tightCycle 3 ℓ hℓ`.
2. **Tight-cycle homomorphisms**: the wrap-around map `tightCycleWrapMap` witnessing a hypergraph
   homomorphism $C_{\ell + 3} \to C_\ell$ (`isHom_tightCycleWrapMap`,
   `exists_isHom_tightCycle_add_three`), and the modular multi-traversal map `tightCycleMulMap`
   witnessing a hypergraph homomorphism $C_{t \ell} \to C_\ell$ (`isHom_tightCycleMulMap`,
   `exists_isHom_tightCycle_mul`).
3. **Tripartite structure and zero Turán density when `3 ∣ ℓ`**: homomorphism to $K_3^{(3)}$
   (`isHom_complete_three_of_three_dvd`), embedding into the balanced complete tripartite
   `3`-uniform hypergraph $K^{(3)}_{\ell/3, \ell/3, \ell/3}$
   (`embeds_completeMultipartite_tightCycle_of_three_dvd`), and $\pi(C_\ell) = 0$ via Erdős's
   complete-multipartite extremal bound (`singleTuranDensity_tightCycle_eq_zero_of_three_dvd`).
4. **Modulo-`3` residue-sum construction**: the hypergraph `modThreeSumOne c` of `3`-sets whose
   colors sum to `1 : ZMod 3`, the residue partition `modThreePart n r` of `Fin n`, the concrete
   `n`-vertex instance `modThreeExample n`, its pair-codegree lower bound `n / 3 - 1`
   (`codegree_pair_modThreeExample_ge`, `codegree_modThreeExample_ge`), and the double-counting
   obstruction showing that every tight cycle $C_\ell$ admitting a homomorphism into
   `modThreeSumOne c` has length divisible by `3` (`three_dvd_of_isHom_modThreeSumOne`,
   `three_dvd_of_embeds_modThreeSumOne`, `not_embeds_modThreeExample_of_not_three_dvd`).

## Main declarations

- `Papers.arxiv_2408_02588.cyclicArcFinset_three_eq`, `isHom_tightCycle_three_iff`
- `Papers.arxiv_2408_02588.tightCycleWrapMap`, `isHom_tightCycleWrapMap`,
  `exists_isHom_tightCycle_add_three`
- `Papers.arxiv_2408_02588.tightCycleMulMap`, `isHom_tightCycleMulMap`,
  `exists_isHom_tightCycle_mul`
- `Papers.arxiv_2408_02588.isHom_complete_three_of_three_dvd`,
  `embeds_completeMultipartite_tightCycle_of_three_dvd`,
  `singleTuranDensity_tightCycle_eq_zero_of_three_dvd`
- `Papers.arxiv_2408_02588.modThreeSumOne`, `modThreePart`, `modThreeExample`
- `Papers.arxiv_2408_02588.disjoint_modThreePart`, `biUnion_modThreePart_eq_univ`,
  `div_three_le_card_modThreePart`, `card_modThreePart_eq_div_three`
- `Papers.arxiv_2408_02588.codegree_pair_modThreeExample_ge`, `codegree_modThreeExample_ge`
- `Papers.arxiv_2408_02588.three_dvd_of_isHom_modThreeSumOne`,
  `three_dvd_of_embeds_modThreeSumOne`, `not_embeds_modThreeExample_of_not_three_dvd`

## Source correspondence

All references below point to `CodegC10.tex` (`arXiv:2408.02588v1`):

- Section 1, lines 490–491 (tight cycle $C_\ell$ and $3$-partite zero Turán density when
  $3 \mid \ell$): `cyclicArcFinset_three_eq`, `isHom_tightCycle_three_iff`,
  `isHom_complete_three_of_three_dvd`, `embeds_completeMultipartite_tightCycle_of_three_dvd`,
  `singleTuranDensity_tightCycle_eq_zero_of_three_dvd`.
- `\label{example}` (Example 1.1, lines 498–508): `modThreeSumOne`, `modThreePart`,
  `disjoint_modThreePart`, `biUnion_modThreePart_eq_univ`, `div_three_le_card_modThreePart`,
  `card_modThreePart_eq_div_three`, `modThreeExample`, `codegree_pair_modThreeExample_ge`,
  `codegree_modThreeExample_ge`, `three_dvd_of_isHom_modThreeSumOne`,
  `three_dvd_of_embeds_modThreeSumOne`, `not_embeds_modThreeExample_of_not_three_dvd`.
- Section 1, lines 528–531 (homomorphisms $C_{\ell + 3} \to C_\ell$ and $C_{t\ell} \to C_\ell$):
  `tightCycleWrapMap`, `isHom_tightCycleWrapMap`, `exists_isHom_tightCycle_add_three`,
  `tightCycleMulMap`, `isHom_tightCycleMulMap`, `exists_isHom_tightCycle_mul`.

-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2408_02588

/-! ### 1. `3`-Uniform Tight-Cycle Arc and Homomorphism Helpers -/

section TightCycleThree

/-- Explicit `3`-element presentation of the length-`3` cyclic arc starting at `i : Fin ℓ` when
`1 ≤ ℓ`. -/
theorem cyclicArcFinset_three_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : Fin ℓ) :
    cyclicArcFinset ℓ 3 i =
      {i, ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩, ⟨(i.1 + 2) % ℓ, Nat.mod_lt _ hℓ⟩} := by
  ext x
  simp only [mem_cyclicArcFinset_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j, hj, hx⟩
    rcases j with _ | _ | _ | j
    · left
      rw [Nat.add_zero, Nat.mod_eq_of_lt i.2] at hx
      exact Fin.ext hx.symm
    · right; left
      exact Fin.ext hx.symm
    · right; right
      exact Fin.ext hx.symm
    · omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, by rw [Nat.add_zero, Nat.mod_eq_of_lt x.2]⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩

/-- A map `φ : Fin ℓ → V` is a homomorphism out of the `3`-uniform tight cycle `tightCycle 3 ℓ hℓ`
into `H` if and only if every cyclic consecutive triple `{φ i, φ (i + 1 mod ℓ), φ (i + 2 mod ℓ)}`
is a hyperedge of `H`. -/
theorem isHom_tightCycle_three_iff {V : Type*} [DecidableEq V] {ℓ : ℕ} {hℓ : 3 ≤ ℓ}
    {H : UniformHypergraph 3 V} {φ : Fin ℓ → V} :
    (tightCycle 3 ℓ hℓ).IsHom H φ ↔
      ∀ i : Fin ℓ,
        {φ i, φ ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩,
          φ ⟨(i.1 + 2) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩} ∈ H.edges := by
  rw [isHom_iff]
  constructor
  · intro h i
    have he : cyclicArcFinset ℓ 3 i ∈ (tightCycle 3 ℓ hℓ).edges :=
      (mem_tightCycle_edges_iff hℓ).mpr ⟨i, rfl⟩
    have himg := h _ he
    rwa [cyclicArcFinset_three_eq (Fin.pos i) i, image_insert, image_insert, image_singleton]
      at himg
  · intro h e he
    rcases (mem_tightCycle_edges_iff hℓ).mp he with ⟨i, rfl⟩
    rw [cyclicArcFinset_three_eq (Fin.pos i) i, image_insert, image_insert, image_singleton]
    exact h i

end TightCycleThree

/-! ### 2. Wrap-Around and Multi-Traversal Tight-Cycle Homomorphisms -/

section CycleHomomorphisms

private lemma mod_eq_ite_of_lt_two_mul {m k : ℕ} (hk : k < 2 * m) :
    k % m = if k < m then k else k - m := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The **wrap-around vertex map** `Fin (ℓ + 3) → Fin ℓ` (`3 ≤ ℓ`), sending `0, …, ℓ - 1` to
themselves and wrapping the final three vertices `ℓ, ℓ + 1, ℓ + 2` onto `0, 1, 2`. -/
def tightCycleWrapMap {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin (ℓ + 3)) : Fin ℓ :=
  if h : i.1 < ℓ then ⟨i.1, h⟩ else ⟨i.1 - ℓ, by omega⟩

/-- Definitional unfolding of `tightCycleWrapMap`. -/
lemma tightCycleWrapMap_def {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin (ℓ + 3)) :
    tightCycleWrapMap hℓ i = if h : i.1 < ℓ then ⟨i.1, h⟩ else ⟨i.1 - ℓ, by omega⟩ := by
  rfl

/-- Evaluation of `tightCycleWrapMap hℓ i` on the non-wrapped range `i.1 < ℓ`. -/
@[simp, grind =]
lemma tightCycleWrapMap_of_lt {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {i : Fin (ℓ + 3)} (hi : i.1 < ℓ) :
    tightCycleWrapMap hℓ i = ⟨i.1, hi⟩ := by
  simp [tightCycleWrapMap_def, hi]

/-- Evaluation of `tightCycleWrapMap hℓ i` on the wrapped tail `ℓ ≤ i.1`. -/
@[simp, grind =]
lemma tightCycleWrapMap_of_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {i : Fin (ℓ + 3)} (hi : ℓ ≤ i.1) :
    tightCycleWrapMap hℓ i = ⟨i.1 - ℓ, by omega⟩ := by
  have hnot : ¬ i.1 < ℓ := not_lt.mpr hi
  simp [tightCycleWrapMap_def, hnot]

private lemma val_tightCycleWrapMap {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin (ℓ + 3)) :
    (tightCycleWrapMap hℓ i).1 = if i.1 < ℓ then i.1 else i.1 - ℓ := by
  rw [tightCycleWrapMap_def]
  split_ifs <;> rfl

/-- For every `ℓ ≥ 3`, `tightCycleWrapMap hℓ` is a hypergraph homomorphism from the `3`-uniform
tight cycle of length `ℓ + 3` to the `3`-uniform tight cycle of length `ℓ`. -/
theorem isHom_tightCycleWrapMap {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (tightCycle 3 (ℓ + 3) (by omega)).IsHom (tightCycle 3 ℓ hℓ) (tightCycleWrapMap hℓ) := by
  refine isHom_tightCycle_three_iff.mpr fun i ↦ ?_
  rw [mem_tightCycle_edges_iff hℓ]
  let b : Fin (ℓ + 3) := ⟨(i.1 + 1) % (ℓ + 3), Nat.mod_lt _ (Fin.pos i)⟩
  let c : Fin (ℓ + 3) := ⟨(i.1 + 2) % (ℓ + 3), Nat.mod_lt _ (Fin.pos i)⟩
  have hb : b.1 = if i.1 + 1 < ℓ + 3 then i.1 + 1 else i.1 + 1 - (ℓ + 3) :=
    mod_eq_ite_of_lt_two_mul (by omega)
  have hc : c.1 = if i.1 + 2 < ℓ + 3 then i.1 + 2 else i.1 + 2 - (ℓ + 3) :=
    mod_eq_ite_of_lt_two_mul (by omega)
  by_cases hi : i.1 < ℓ
  · let j : Fin ℓ := ⟨i.1, hi⟩
    refine ⟨j, ?_⟩
    rw [cyclicArcFinset_three_eq (by omega) j]
    have h0 : tightCycleWrapMap hℓ i = j := tightCycleWrapMap_of_lt hℓ hi
    have h1 : tightCycleWrapMap hℓ b = ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      dsimp only [j]
      rw [val_tightCycleWrapMap, hb, mod_eq_ite_of_lt_two_mul (by omega)]
      split_ifs <;> omega
    have h2 : tightCycleWrapMap hℓ c = ⟨(j.1 + 2) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      dsimp only [j]
      rw [val_tightCycleWrapMap, hc, mod_eq_ite_of_lt_two_mul (by omega)]
      split_ifs <;> omega
    change {tightCycleWrapMap hℓ i, tightCycleWrapMap hℓ b, tightCycleWrapMap hℓ c} = _
    rw [h0, h1, h2]
  · let j0 : Fin ℓ := ⟨0, by omega⟩
    let j1 : Fin ℓ := ⟨1, by omega⟩
    let j2 : Fin ℓ := ⟨2, by omega⟩
    refine ⟨j0, ?_⟩
    have harc : cyclicArcFinset ℓ 3 j0 = {j0, j1, j2} := by
      rw [cyclicArcFinset_three_eq (by omega) j0]
      have hj1 : (⟨(j0.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = j1 := by
        apply Fin.ext; dsimp only [j0, j1]; exact Nat.mod_eq_of_lt (by omega)
      have hj2 : (⟨(j0.1 + 2) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = j2 := by
        apply Fin.ext; dsimp only [j0, j2]; exact Nat.mod_eq_of_lt (by omega)
      rw [hj1, hj2]
    rw [harc]
    change {tightCycleWrapMap hℓ i, tightCycleWrapMap hℓ b, tightCycleWrapMap hℓ c} = _
    have hcases : i.1 = ℓ ∨ i.1 = ℓ + 1 ∨ i.1 = ℓ + 2 := by omega
    rcases hcases with hEq | hEq | hEq
    · have ha' : tightCycleWrapMap hℓ i = j0 := by
        rw [tightCycleWrapMap_of_le hℓ (by omega)]; apply Fin.ext; dsimp only [j0]; omega
      have hb' : tightCycleWrapMap hℓ b = j1 := by
        apply Fin.ext; dsimp only [j1]; rw [val_tightCycleWrapMap, hb]; split_ifs <;> omega
      have hc' : tightCycleWrapMap hℓ c = j2 := by
        apply Fin.ext; dsimp only [j2]; rw [val_tightCycleWrapMap, hc]; split_ifs <;> omega
      rw [ha', hb', hc']
    · have ha' : tightCycleWrapMap hℓ i = j1 := by
        rw [tightCycleWrapMap_of_le hℓ (by omega)]; apply Fin.ext; dsimp only [j1]; omega
      have hb' : tightCycleWrapMap hℓ b = j2 := by
        apply Fin.ext; dsimp only [j2]; rw [val_tightCycleWrapMap, hb]; split_ifs <;> omega
      have hc' : tightCycleWrapMap hℓ c = j0 := by
        apply Fin.ext; dsimp only [j0]; rw [val_tightCycleWrapMap, hc]; split_ifs <;> omega
      rw [ha', hb', hc']
      ext x; simp only [mem_insert, mem_singleton]; tauto
    · have ha' : tightCycleWrapMap hℓ i = j2 := by
        rw [tightCycleWrapMap_of_le hℓ (by omega)]; apply Fin.ext; dsimp only [j2]; omega
      have hb' : tightCycleWrapMap hℓ b = j0 := by
        apply Fin.ext; dsimp only [j0]; rw [val_tightCycleWrapMap, hb]; split_ifs <;> omega
      have hc' : tightCycleWrapMap hℓ c = j1 := by
        apply Fin.ext; dsimp only [j1]; rw [val_tightCycleWrapMap, hc]; split_ifs <;> omega
      rw [ha', hb', hc']
      ext x; simp only [mem_insert, mem_singleton]; tauto

/-- For every `ℓ ≥ 3`, there exists a hypergraph homomorphism from the `3`-uniform tight cycle of
length `ℓ + 3` to the `3`-uniform tight cycle of length `ℓ`. -/
theorem exists_isHom_tightCycle_add_three {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ φ : Fin (ℓ + 3) → Fin ℓ,
      (tightCycle 3 (ℓ + 3) (by omega)).IsHom (tightCycle 3 ℓ hℓ) φ :=
  ⟨tightCycleWrapMap hℓ, isHom_tightCycleWrapMap hℓ⟩

/-- The **multi-traversal vertex map** `Fin (t * ℓ) → Fin ℓ` (`3 ≤ ℓ`), reducing each vertex index
modulo `ℓ` so that `C_{t * ℓ}` winds around `C_ℓ` `t` times. -/
def tightCycleMulMap {ℓ t : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin (t * ℓ)) : Fin ℓ :=
  ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `tightCycleMulMap`. -/
lemma tightCycleMulMap_def {ℓ t : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin (t * ℓ)) :
    tightCycleMulMap hℓ i = ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩ := by
  rfl

/-- Underlying natural-number value of `tightCycleMulMap hℓ i`. -/
@[simp, grind =]
lemma val_tightCycleMulMap {ℓ t : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin (t * ℓ)) :
    (tightCycleMulMap hℓ i).1 = i.1 % ℓ := by
  rfl

/-- For every `ℓ ≥ 3` and `t ≥ 1`, `tightCycleMulMap hℓ` is a hypergraph homomorphism from
`tightCycle 3 (t * ℓ)` to `tightCycle 3 ℓ`. -/
theorem isHom_tightCycleMulMap {ℓ t : ℕ} (hℓ : 3 ≤ ℓ) (ht : 1 ≤ t) :
    (tightCycle 3 (t * ℓ) (by nlinarith)).IsHom (tightCycle 3 ℓ hℓ) (tightCycleMulMap hℓ) := by
  refine isHom_tightCycle_three_iff.mpr fun i ↦ ?_
  rw [mem_tightCycle_edges_iff hℓ]
  let j : Fin ℓ := tightCycleMulMap hℓ i
  refine ⟨j, ?_⟩
  rw [cyclicArcFinset_three_eq (by omega) j]
  have hdvd : ℓ ∣ t * ℓ := dvd_mul_left ℓ t
  have h1 : tightCycleMulMap hℓ ⟨(i.1 + 1) % (t * ℓ), Nat.mod_lt _ (Fin.pos i)⟩ =
      ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    simp only [val_tightCycleMulMap, j]
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_add_mod]
  have h2 : tightCycleMulMap hℓ ⟨(i.1 + 2) % (t * ℓ), Nat.mod_lt _ (Fin.pos i)⟩ =
      ⟨(j.1 + 2) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    simp only [val_tightCycleMulMap, j]
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_add_mod]
  rw [h1, h2]

/-- For every `ℓ ≥ 3` and `t ≥ 2`, there exists a hypergraph homomorphism from
`tightCycle 3 (t * ℓ)` to `tightCycle 3 ℓ`. -/
theorem exists_isHom_tightCycle_mul {ℓ t : ℕ} (hℓ : 3 ≤ ℓ) (ht : 2 ≤ t) :
    ∃ φ : Fin (t * ℓ) → Fin ℓ,
      (tightCycle 3 (t * ℓ) (by nlinarith)).IsHom (tightCycle 3 ℓ hℓ) φ :=
  ⟨tightCycleMulMap hℓ, isHom_tightCycleMulMap hℓ (by omega)⟩

end CycleHomomorphisms

/-! ### 3. Tripartite Structure and Zero Turán Density When `3 ∣ ℓ` -/

section ThreeDividesCycle

/-- Whenever `3 ≤ ℓ` and `3 ∣ ℓ`, the `3`-uniform tight cycle `tightCycle 3 ℓ hℓ` admits a
homomorphism into the single-edge complete `3`-uniform hypergraph `complete 3 (Fin 3)`
(equivalently, it is `3`-partite). -/
theorem isHom_complete_three_of_three_dvd {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hdvd : 3 ∣ ℓ) :
    ∃ φ : Fin ℓ → Fin 3, (tightCycle 3 ℓ hℓ).IsHom (complete 3 (Fin 3)) φ := by
  let φ : Fin ℓ → Fin 3 := fun i ↦ ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨φ, isHom_tightCycle_three_iff.mpr fun i ↦ ?_⟩
  rw [mem_edges_complete]
  let i1 : Fin ℓ := ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩
  let i2 : Fin ℓ := ⟨(i.1 + 2) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩
  have h1 : (φ i1).1 = (i.1 + 1) % 3 := Nat.mod_mod_of_dvd _ hdvd
  have h2 : (φ i2).1 = (i.1 + 2) % 3 := Nat.mod_mod_of_dvd _ hdvd
  have h01 : φ i ≠ φ i1 := fun hEq ↦ by
    have hv : i.1 % 3 = (i.1 + 1) % 3 := (congrArg Fin.val hEq).trans h1
    omega
  have h02 : φ i ≠ φ i2 := fun hEq ↦ by
    have hv : i.1 % 3 = (i.1 + 2) % 3 := (congrArg Fin.val hEq).trans h2
    omega
  have h12 : φ i1 ≠ φ i2 := fun hEq ↦ by
    have hv : (i.1 + 1) % 3 = (i.1 + 2) % 3 := h1.symm.trans ((congrArg Fin.val hEq).trans h2)
    omega
  change #{φ i, φ i1, φ i2} = 3
  rw [card_insert_of_notMem (by simp [h01, h02]), card_insert_of_notMem (by simp [h12]),
    card_singleton]

private lemma triple_mem_completeMultipartite_edges {s : Fin 3 → ℕ} (hs : ∀ r, 0 < s r)
    {p₀ p₁ p₂ : Σ r : Fin 3, Fin (s r)}
    (h01 : p₀.1 ≠ p₁.1) (h02 : p₀.1 ≠ p₂.1) (h12 : p₁.1 ≠ p₂.1) :
    ({p₀, p₁, p₂} : Finset (Σ r : Fin 3, Fin (s r))) ∈ (completeMultipartite s).edges := by
  rw [mem_completeMultipartite_edges_iff]
  let g : (r : Fin 3) → Fin (s r) := fun r ↦
    if h0 : r = p₀.1 then h0 ▸ p₀.2
    else if h1 : r = p₁.1 then h1 ▸ p₁.2
    else if h2 : r = p₂.1 then h2 ▸ p₂.2
    else ⟨0, hs r⟩
  have hguniv : ({p₀.1, p₁.1, p₂.1} : Finset (Fin 3)) = univ :=
    eq_univ_of_card _ (by
      rw [card_insert_of_notMem (by simp [h01, h02]), card_insert_of_notMem (by simp [h12]),
        card_singleton, Fintype.card_fin])
  have hg0 : (⟨p₀.1, g p₀.1⟩ : Σ r, Fin (s r)) = p₀ := by simp [g]
  have hg1 : (⟨p₁.1, g p₁.1⟩ : Σ r, Fin (s r)) = p₁ := by simp [g, h01.symm]
  have hg2 : (⟨p₂.1, g p₂.1⟩ : Σ r, Fin (s r)) = p₂ := by simp [g, h02.symm, h12.symm]
  refine ⟨g, ?_⟩
  rw [← hguniv, image_insert, image_insert, image_singleton, hg0, hg1, hg2]

/-- Whenever `3 ≤ ℓ` and `3 ∣ ℓ`, the `3`-uniform tight cycle `tightCycle 3 ℓ hℓ` embeds into the
balanced complete tripartite `3`-uniform hypergraph
`completeMultipartite ![ℓ / 3, ℓ / 3, ℓ / 3]`. -/
theorem embeds_completeMultipartite_tightCycle_of_three_dvd {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hdvd : 3 ∣ ℓ) :
    (tightCycle 3 ℓ hℓ).Embeds (completeMultipartite ![ℓ / 3, ℓ / 3, ℓ / 3]) := by
  let s : Fin 3 → ℕ := ![ℓ / 3, ℓ / 3, ℓ / 3]
  have hs_eq : ∀ r : Fin 3, s r = ℓ / 3 := fun r ↦ by fin_cases r <;> rfl
  have hs_pos : ∀ r : Fin 3, 0 < s r := fun r ↦ by rw [hs_eq r]; omega
  let partOf (i : Fin ℓ) : Fin 3 := ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩
  let f (i : Fin ℓ) : Σ r : Fin 3, Fin (s r) :=
    ⟨partOf i, Fin.cast (hs_eq (partOf i)).symm ⟨i.1 / 3, by have := i.2; omega⟩⟩
  let decode (p : Σ r : Fin 3, Fin (s r)) : ℕ := 3 * p.2.1 + p.1.1
  have hdecode : ∀ i : Fin ℓ, decode (f i) = i.1 := fun i ↦ by
    dsimp [decode, f, partOf]
    exact Nat.div_add_mod i.1 3
  have hfinj : Function.Injective f := fun i₁ i₂ hEq ↦
    Fin.ext ((hdecode i₁).symm.trans ((congrArg decode hEq).trans (hdecode i₂)))
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_tightCycle_three_iff.mpr fun i ↦ ?_⟩⟩
  let i1 : Fin ℓ := ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩
  let i2 : Fin ℓ := ⟨(i.1 + 2) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩
  have h1 : (f i1).1.1 = (i.1 + 1) % 3 := Nat.mod_mod_of_dvd _ hdvd
  have h2 : (f i2).1.1 = (i.1 + 2) % 3 := Nat.mod_mod_of_dvd _ hdvd
  have h01 : (f i).1 ≠ (f i1).1 := fun hEq ↦ by
    have hv : i.1 % 3 = (i.1 + 1) % 3 := (congrArg Fin.val hEq).trans h1
    omega
  have h02 : (f i).1 ≠ (f i2).1 := fun hEq ↦ by
    have hv : i.1 % 3 = (i.1 + 2) % 3 := (congrArg Fin.val hEq).trans h2
    omega
  have h12 : (f i1).1 ≠ (f i2).1 := fun hEq ↦ by
    have hv : (i.1 + 1) % 3 = (i.1 + 2) % 3 := h1.symm.trans ((congrArg Fin.val hEq).trans h2)
    omega
  exact triple_mem_completeMultipartite_edges hs_pos h01 h02 h12

private lemma tendsto_rpow_neg_natCast_atTop {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-δ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := (max ε⁻¹ 1) ^ (1 / δ)
  rcases exists_nat_gt (max 1 B) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_cast : max 1 B < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left 1 B).trans hn_cast.le)
  have hB_lt : B < (n : ℝ) := lt_of_le_of_lt (le_max_right 1 B) hn_cast
  have hmax_pos : (0 : ℝ) < max ε⁻¹ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_nonneg : 0 ≤ B := Real.rpow_nonneg hmax_pos.le _
  have hrpow : B ^ δ < (n : ℝ) ^ δ := Real.rpow_lt_rpow hB_nonneg hB_lt hδ
  have hBpow : B ^ δ = max ε⁻¹ 1 := by
    dsimp [B]
    rw [← Real.rpow_mul hmax_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
  have hinv_lt : ε⁻¹ < (n : ℝ) ^ δ := lt_of_le_of_lt (le_max_left _ _) (hBpow ▸ hrpow)
  have hrpow_pos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
  have hlt : (n : ℝ) ^ (-δ) < ε := by
    rw [Real.rpow_neg hn_pos.le]
    exact (inv_lt_comm₀ hrpow_pos hε).mpr hinv_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  exact hlt

/-- Whenever `3 ≤ ℓ` and `3 ∣ ℓ`, the `3`-uniform tight cycle `tightCycle 3 ℓ hℓ` has Turán density
`0`. -/
theorem singleTuranDensity_tightCycle_eq_zero_of_three_dvd {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hdvd : 3 ∣ ℓ) :
    singleTuranDensity (tightCycle 3 ℓ hℓ) = 0 := by
  refine le_antisymm ?_ (singleTuranDensity_nonneg _)
  refine (singleTuranDensity_mono_of_embeds
    (embeds_completeMultipartite_tightCycle_of_three_dvd hℓ hdvd)).trans ?_
  let s : Fin 3 → ℕ := ![ℓ / 3, ℓ / 3, ℓ / 3]
  have hs : ∀ i : Fin 3, 0 < s i := fun i ↦ by fin_cases i <;> (dsimp [s]; omega)
  obtain ⟨C, hC, hbound⟩ :=
    exists_card_edges_le_of_not_embeds_completeMultipartite 3 (by decide) s hs
  let P : ℝ := ∏ i : Fin (3 - 1), (s ⟨i.1, by omega⟩ : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hs ⟨i.1, by omega⟩)
  let δ : ℝ := 1 / P
  have hδ_pos : 0 < δ := div_pos zero_lt_one hP_pos
  have hnot_empty : ∀ n : ℕ, ¬ (completeMultipartite s).Embeds (empty 3 (Fin n)) := by
    intro n hemb
    rw [embeds_completeMultipartite_iff] at hemb
    rcases hemb with ⟨_, _, hf⟩
    have hmem := hf fun i ↦ ⟨0, hs i⟩
    rw [edges_empty] at hmem
    exact notMem_empty _ hmem
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 6 * C * (n : ℝ) ^ (-δ)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_natCast_atTop hδ_pos).const_mul (6 * C)
  refine le_of_tendsto_of_tendsto
    (tendsto_factorial_mul_singleTuranNumber_div_pow (completeMultipartite s)) hlim ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases exists_not_embeds_card_edges_eq_singleTuranNumber (hnot_empty n) with ⟨H, hHfree, hHcard⟩
  have hHle :
      (singleTuranNumber (completeMultipartite s) n : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) - δ) := by
    rw [← hHcard]
    simpa [Fintype.card_fin, P, δ] using hbound H hHfree
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  calc (Nat.factorial 3 : ℝ) * (singleTuranNumber (completeMultipartite s) n : ℝ) / (n : ℝ) ^ 3
      ≤ 6 * (C * (n : ℝ) ^ ((3 : ℝ) - δ)) / (n : ℝ) ^ 3 := by
        rw [hfac]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHle (by positivity))
          (by positivity)
    _ = 6 * C * ((n : ℝ) ^ ((3 : ℝ) - δ) / (n : ℝ) ^ ((3 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; ring
    _ = 6 * C * (n : ℝ) ^ (-δ) := by
        rw [← Real.rpow_sub hn_pos, Nat.cast_ofNat, show (3 : ℝ) - δ - 3 = -δ by ring]

end ThreeDividesCycle

/-! ### 4. Modulo-`3` Residue-Sum Hypergraph Construction and Tight-Cycle Obstruction -/

section ModThreeConstruction

/-- The `3`-uniform hypergraph on a finite vertex type `V` whose hyperedges are all `3`-element
subsets `e ⊆ V` whose `ZMod 3`-colors under `c : V → ZMod 3` satisfy `∑ v ∈ e, c v = 1`. -/
def modThreeSumOne {V : Type*} [Fintype V] (c : V → ZMod 3) : UniformHypergraph 3 V where
  edges := (univ : Finset V).powersetCard 3 |>.filter fun e ↦ ∑ v ∈ e, c v = 1
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `modThreeSumOne c`. -/
lemma modThreeSumOne_def {V : Type*} [Fintype V] (c : V → ZMod 3) :
    modThreeSumOne c =
      ⟨(univ : Finset V).powersetCard 3 |>.filter fun e ↦ ∑ v ∈ e, c v = 1,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by
  rfl

/-- Edge-membership characterization of `(modThreeSumOne c).edges`. -/
@[simp, grind =]
lemma mem_modThreeSumOne_edges_iff {V : Type*} [Fintype V] {c : V → ZMod 3} {e : Finset V} :
    e ∈ (modThreeSumOne c).edges ↔ #e = 3 ∧ ∑ v ∈ e, c v = 1 := by
  rw [modThreeSumOne_def]
  simp [mem_powersetCard]

/-- The residue part `{x : Fin n | (x.1 : ZMod 3) = r}` of `Fin n` corresponding to `r : ZMod 3`. -/
def modThreePart (n : ℕ) (r : ZMod 3) : Finset (Fin n) :=
  univ.filter fun x : Fin n ↦ (x.1 : ZMod 3) = r

/-- Definitional unfolding of `modThreePart n r`. -/
lemma modThreePart_def (n : ℕ) (r : ZMod 3) :
    modThreePart n r = univ.filter fun x : Fin n ↦ (x.1 : ZMod 3) = r := by
  rfl

/-- Membership characterization of `modThreePart n r`. -/
@[simp, grind =]
lemma mem_modThreePart_iff {n : ℕ} {r : ZMod 3} {x : Fin n} :
    x ∈ modThreePart n r ↔ (x.1 : ZMod 3) = r := by
  simp [modThreePart_def]

/-- Distinct residue classes `r₁ ≠ r₂` in `ZMod 3` define disjoint vertex parts `modThreePart n r₁`
and `modThreePart n r₂`. -/
theorem disjoint_modThreePart {n : ℕ} {r₁ r₂ : ZMod 3} (hne : r₁ ≠ r₂) :
    Disjoint (modThreePart n r₁) (modThreePart n r₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((mem_modThreePart_iff.mp hx₁).symm.trans (mem_modThreePart_iff.mp hx₂))

/-- The three residue parts `modThreePart n r` (`r : ZMod 3`) cover `Fin n`. -/
theorem biUnion_modThreePart_eq_univ (n : ℕ) :
    (univ : Finset (ZMod 3)).biUnion (modThreePart n) = univ := by
  ext x
  simp only [mem_biUnion, mem_univ, mem_modThreePart_iff, true_and, iff_true]
  exact ⟨(x.1 : ZMod 3), rfl⟩

/-- Every residue part `modThreePart n r` of `Fin n` has cardinality at least `n / 3`. -/
theorem div_three_le_card_modThreePart (n : ℕ) (r : ZMod 3) :
    n / 3 ≤ #(modThreePart n r) := by
  have hrlt : r.val < 3 := ZMod.val_lt r
  let g (q : Fin (n / 3)) : Fin n := ⟨3 * q.1 + r.val, by have := q.2; omega⟩
  have hmem : ∀ q ∈ (univ : Finset (Fin (n / 3))), g q ∈ modThreePart n r := by
    intro q _
    rw [mem_modThreePart_iff]
    dsimp [g]
    rw [Nat.cast_add, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul, zero_add,
      ZMod.natCast_zmod_val]
  have hinj : Set.InjOn g (univ : Finset (Fin (n / 3))) := by
    intro q₁ _ q₂ _ hEq
    have hv : 3 * q₁.1 + r.val = 3 * q₂.1 + r.val := congrArg Fin.val hEq
    exact Fin.ext (by omega)
  simpa using card_le_card_of_injOn g (fun q hq ↦ mem_coe.mpr (hmem q (mem_coe.mp hq))) hinj

/-- When `3 ∣ n`, every residue part `modThreePart n r` of `Fin n` has cardinality exactly
`n / 3`. -/
theorem card_modThreePart_eq_div_three {n : ℕ} (hn : 3 ∣ n) (r : ZMod 3) :
    #(modThreePart n r) = n / 3 := by
  have hdisj : Set.PairwiseDisjoint ((univ : Finset (ZMod 3)) : Set (ZMod 3)) (modThreePart n) :=
    fun r₁ _ r₂ _ hne ↦ disjoint_modThreePart hne
  have hsum : ∑ s : ZMod 3, #(modThreePart n s) = ∑ _s : ZMod 3, (n / 3) := by
    calc ∑ s : ZMod 3, #(modThreePart n s)
        = #((univ : Finset (ZMod 3)).biUnion (modThreePart n)) := (card_biUnion hdisj).symm
      _ = n := by rw [biUnion_modThreePart_eq_univ, card_univ, Fintype.card_fin]
      _ = 3 * (n / 3) := (Nat.mul_div_cancel' hn).symm
      _ = ∑ _s : ZMod 3, (n / 3) := by
          rw [sum_const, card_univ, ZMod.card 3, smul_eq_mul]
  exact ((sum_eq_sum_iff_of_le fun s _ ↦ div_three_le_card_modThreePart n s).mp hsum.symm r
    (mem_univ r)).symm

/-- The concrete `3`-uniform hypergraph on `Fin n` whose hyperedges are all `3`-element subsets
`{u, v, w}` with `u + v + w ≡ 1 (mod 3)`. -/
def modThreeExample (n : ℕ) : UniformHypergraph 3 (Fin n) :=
  modThreeSumOne (fun x : Fin n ↦ (x.1 : ZMod 3))

/-- Definitional unfolding of `modThreeExample n`. -/
lemma modThreeExample_def (n : ℕ) :
    modThreeExample n = modThreeSumOne (fun x : Fin n ↦ (x.1 : ZMod 3)) := by
  rfl

/-- Edge-membership characterization of `(modThreeExample n).edges`. -/
@[simp, grind =]
lemma mem_modThreeExample_edges_iff {n : ℕ} {e : Finset (Fin n)} :
    e ∈ (modThreeExample n).edges ↔ #e = 3 ∧ ∑ x ∈ e, (x.1 : ZMod 3) = 1 := by
  rw [modThreeExample_def, mem_modThreeSumOne_edges_iff]

/-- Every pair of distinct vertices `u ≠ v` in `modThreeExample n` has codegree at least
`n / 3 - 1`. -/
theorem codegree_pair_modThreeExample_ge {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    n / 3 - 1 ≤ (modThreeExample n).codegree {u, v} := by
  let r : ZMod 3 := 1 - (u.1 : ZMod 3) - (v.1 : ZMod 3)
  have hnot_both : ¬ (u ∈ modThreePart n r ∧ v ∈ modThreePart n r) := by
    rintro ⟨hu, hv⟩
    have hu' := mem_modThreePart_iff.mp hu
    have hv' := mem_modThreePart_iff.mp hv
    have htriple : ∀ x : ZMod 3, x + x + x ≠ 1 := by decide
    refine htriple (u.1 : ZMod 3) ?_
    calc (u.1 : ZMod 3) + (u.1 : ZMod 3) + (u.1 : ZMod 3)
        = (u.1 : ZMod 3) + (v.1 : ZMod 3) + r := by rw [hu', hv']
      _ = 1 := by dsimp [r]; ring
  let W : Finset (Fin n) := modThreePart n r \ {u, v}
  have hWcard : n / 3 - 1 ≤ #W := by
    have hbase := div_three_le_card_modThreePart n r
    by_cases hu : u ∈ modThreePart n r
    · have hv : v ∉ modThreePart n r := fun hv ↦ hnot_both ⟨hu, hv⟩
      have hWeq : W = (modThreePart n r).erase u := by
        ext x
        simp only [W, mem_sdiff, mem_insert, mem_singleton, mem_erase]
        refine ⟨fun ⟨hx, hne⟩ ↦ ⟨fun hxu ↦ hne (Or.inl hxu), hx⟩, fun ⟨hxu, hx⟩ ↦ ⟨hx, ?_⟩⟩
        rintro (rfl | rfl)
        · exact hxu rfl
        · exact hv hx
      rw [hWeq, card_erase_of_mem hu]
      omega
    · have hWeq : W = (modThreePart n r).erase v := by
        ext x
        simp only [W, mem_sdiff, mem_insert, mem_singleton, mem_erase]
        refine ⟨fun ⟨hx, hne⟩ ↦ ⟨fun hxv ↦ hne (Or.inr hxv), hx⟩, fun ⟨hxv, hx⟩ ↦ ⟨hx, ?_⟩⟩
        rintro (rfl | rfl)
        · exact hu hx
        · exact hxv rfl
      have herase : #(modThreePart n r) - 1 ≤ #((modThreePart n r).erase v) :=
        pred_card_le_card_erase
      rw [hWeq]
      omega
  rw [codegree_def]
  refine hWcard.trans (card_le_card_of_injOn (fun w : Fin n ↦ insert w {u, v}) ?_ ?_)
  · intro w hw
    rcases mem_sdiff.mp (mem_coe.mp hw) with ⟨hwr, hwuv⟩
    have hwr' : (w.1 : ZMod 3) = r := mem_modThreePart_iff.mp hwr
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_modThreeExample_edges_iff.mpr ⟨?_, ?_⟩,
      subset_insert w {u, v}⟩)
    · rw [card_insert_of_notMem hwuv, card_pair huv]
    · rw [sum_insert hwuv, sum_pair huv, hwr']
      dsimp [r]
      ring
  · intro w₁ hw₁ w₂ _ hEq
    dsimp only at hEq
    have hw₁_uv : w₁ ∉ ({u, v} : Finset (Fin n)) := (mem_sdiff.mp (mem_coe.mp hw₁)).2
    have hmem : w₁ ∈ insert w₂ ({u, v} : Finset (Fin n)) := hEq ▸ mem_insert_self w₁ {u, v}
    rcases mem_insert.mp hmem with rfl | hbad
    · rfl
    · exact absurd hbad hw₁_uv

/-- Every `2`-element vertex subset `S ⊆ Fin n` in `modThreeExample n` has codegree at least
`n / 3 - 1`. -/
theorem codegree_modThreeExample_ge {n : ℕ} {S : Finset (Fin n)} (hS : #S = 2) :
    n / 3 - 1 ≤ (modThreeExample n).codegree S := by
  rcases card_eq_two.mp hS with ⟨u, v, huv, rfl⟩
  exact codegree_pair_modThreeExample_ge huv

/-- **Double-counting cycle divisibility theorem**: if the `3`-uniform tight cycle
`tightCycle 3 ℓ hℓ` (`3 ≤ ℓ`) admits a hypergraph homomorphism into `modThreeSumOne c` for some
coloring `c : V → ZMod 3`, then `3 ∣ ℓ`. -/
theorem three_dvd_of_isHom_modThreeSumOne {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → ZMod 3} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {φ : Fin ℓ → V}
    (hφ : (tightCycle 3 ℓ hℓ).IsHom (modThreeSumOne c) φ) : 3 ∣ ℓ := by
  have : NeZero ℓ := ⟨by omega⟩
  let s1 : Fin ℓ := ⟨1, by omega⟩
  let s2 : Fin ℓ := ⟨2, by omega⟩
  have hs1 : ∀ i : Fin ℓ, i + s1 = ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩ :=
    fun i ↦ Fin.ext (Fin.val_add i s1)
  have hs2 : ∀ i : Fin ℓ, i + s2 = ⟨(i.1 + 2) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩ :=
    fun i ↦ Fin.ext (Fin.val_add i s2)
  have hedge : ∀ i : Fin ℓ, c (φ i) + c (φ (i + s1)) + c (φ (i + s2)) = 1 := by
    intro i
    have hmem := isHom_tightCycle_three_iff.mp hφ i
    rw [← hs1 i, ← hs2 i, mem_modThreeSumOne_edges_iff] at hmem
    rcases hmem with ⟨hcard, hsum⟩
    have h01 : φ i ≠ φ (i + s1) := fun hEq ↦ by
      rw [hEq, insert_eq_of_mem (mem_insert_self _ _)] at hcard
      have hle : #{φ (i + s1), φ (i + s2)} ≤ 2 := card_le_two
      omega
    have h02 : φ i ≠ φ (i + s2) := fun hEq ↦ by
      have hmem0 : φ i ∈ ({φ (i + s1), φ (i + s2)} : Finset V) :=
        mem_insert_of_mem (mem_singleton.mpr hEq)
      rw [insert_eq_of_mem hmem0] at hcard
      have hle : #{φ (i + s1), φ (i + s2)} ≤ 2 := card_le_two
      omega
    have h12 : φ (i + s1) ≠ φ (i + s2) := fun hEq ↦ by
      rw [hEq, insert_eq_of_mem (mem_singleton_self _)] at hcard
      have hle : #{φ i, φ (i + s2)} ≤ 2 := card_le_two
      omega
    rw [sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton,
      ← add_assoc] at hsum
    exact hsum
  let Ω : ZMod 3 := ∑ i : Fin ℓ, (c (φ i) + c (φ (i + s1)) + c (φ (i + s2)))
  have hΩ_eq_len : Ω = (ℓ : ZMod 3) := by
    dsimp [Ω]
    rw [sum_congr rfl fun i _ ↦ hedge i, sum_const, card_univ, Fintype.card_fin, nsmul_one]
  have hshift1 : ∑ i : Fin ℓ, c (φ (i + s1)) = ∑ i : Fin ℓ, c (φ i) :=
    Equiv.sum_comp (Equiv.addRight s1) (fun x ↦ c (φ x))
  have hshift2 : ∑ i : Fin ℓ, c (φ (i + s2)) = ∑ i : Fin ℓ, c (φ i) :=
    Equiv.sum_comp (Equiv.addRight s2) (fun x ↦ c (φ x))
  have hΩ_eq_zero : Ω = 0 := by
    dsimp [Ω]
    rw [sum_add_distrib, sum_add_distrib, hshift1, hshift2]
    have htriple : ∀ x : ZMod 3, x + x + x = 0 := by decide
    exact htriple (∑ i : Fin ℓ, c (φ i))
  have hcast_zero : (ℓ : ZMod 3) = 0 := hΩ_eq_len.symm.trans hΩ_eq_zero
  exact (ZMod.natCast_eq_zero_iff ℓ 3).mp hcast_zero

/-- If `tightCycle 3 ℓ hℓ` (`3 ≤ ℓ`) embeds into `modThreeSumOne c`, then `3 ∣ ℓ`. -/
theorem three_dvd_of_embeds_modThreeSumOne {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → ZMod 3} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hemb : (tightCycle 3 ℓ hℓ).Embeds (modThreeSumOne c)) : 3 ∣ ℓ := by
  rcases embeds_iff.mp hemb with ⟨_, hφ⟩
  exact three_dvd_of_isHom_modThreeSumOne hℓ (isEmbed_iff.mp hφ).2

/-- Whenever `3 ≤ ℓ` and `¬ 3 ∣ ℓ`, the `3`-uniform tight cycle `tightCycle 3 ℓ hℓ` does not embed
into `modThreeExample n` for any `n : ℕ`. -/
theorem not_embeds_modThreeExample_of_not_three_dvd {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hndvd : ¬ 3 ∣ ℓ)
    (n : ℕ) : ¬ (tightCycle 3 ℓ hℓ).Embeds (modThreeExample n) := by
  intro hemb
  rw [modThreeExample_def] at hemb
  exact hndvd (three_dvd_of_embeds_modThreeSumOne hℓ hemb)

end ModThreeConstruction

end Papers.arxiv_2408_02588
