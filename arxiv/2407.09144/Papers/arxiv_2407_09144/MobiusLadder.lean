module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Vernitski, "Gauss diagrams as cubic
   graphs: The choice of the Hamiltonian cycle matters", arXiv:2407.09144,
   https://arxiv.org/abs/2407.09144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09144.Interlacement

/-!
# The 5-Möbius Ladder, Its Three Hamiltonian Cycles, and Curves 5_1 and 5_2

This module formalizes Sections 2 and 3 (and Figures 1–8) of *Gauss diagrams as cubic graphs:
The choice of the Hamiltonian cycle matters* (`arXiv:2407.09144`).

We construct the 5-Möbius ladder `mobiusLadder5 : SimpleGraph (Fin 10)` and verify that it is
cubic (`3`-regular) and bipartite. We exhibit the three Hamiltonian cycles `hamiltonianCycle1`,
`hamiltonianCycle2`, and `hamiltonianCycle3` from Figures 5, 6, and 8 and prove that their
induced chord matchings match (up to dihedral rotation) the three Gauss diagrams `gaussMatching1`,
`gaussMatching2`, and `gaussMatching3` of Figures 1–3.

To evaluate face counts of `TauCeti.PDCode`s computably under standard Lean axioms, we prove the
general orbit-counting identity `orbitCount_eq_card_orbitMin` equating `TauCeti.orbitCount σ` on
`Fin m` to the number of orbit-minimal elements. Using this bridge, we prove:
* `gaussMatching1` (and hence `(mobiusLadder5, hamiltonianCycle1)`) is not planar realizable;
* `gaussMatching2` is realized by the planar curve `curve5_1` (the standard diagram of the torus
  knot 5_1);
* `gaussMatching3` is realized by the planar curve `curve5_2` (the standard diagram of the knot
  5_2);
* the interlacement graphs of `gaussMatching2` and `gaussMatching3` are non-isomorphic (`K_5` vs.
  a non-complete graph), so `curve5_1` and `curve5_2` (and indeed any planar curves realizing
  `hamiltonianCycle2` and `hamiltonianCycle3`) are not map-isomorphic (`PDCodeMapIso`).

## Main declarations

* `mobiusLadder5`, `mobiusLadder5_isRegularOfDegree_three`, `mobiusLadder5_isBipartite`: the
  5-Möbius ladder and its cubic/bipartite structure.
* `hamiltonianCycle1`, `hamiltonianCycle2`, `hamiltonianCycle3`: the three Hamiltonian cycles and
  their `IsHamiltonianCycle` proofs.
* `gaussMatching1`, `gaussMatching2`, `gaussMatching3`: the three chord matchings on `Fin 10`
  and their correspondence with the three cycles.
* `orbitCount_eq_card_orbitMin`: computable characterization of `TauCeti.orbitCount` on `Fin m`.
* `not_isRealizableMatching_gaussMatching1`, `not_isRealizable_hamiltonianCycle1`: unrealizability
  of the first Gauss diagram.
* `curve5_1`, `isPlanar_curve5_1`, `isRealizable_hamiltonianCycle2`: planar realization of the
  second Gauss diagram by curve 5_1.
* `curve5_2`, `isPlanar_curve5_2`, `isRealizable_hamiltonianCycle3`: planar realization of the
  third Gauss diagram by curve 5_2.
* `interlaceGraph_gaussMatching2_eq_top`, `not_adj_interlaceGraph_gaussMatching3_zero_one`,
  `isEmpty_interlaceGraph_iso_gaussMatching2_gaussMatching3`, `not_pdCodeMapIso_curve5_1_curve5_2`:
  distinguishing the curves via their interlacement graphs.
* `hamiltonianCycle_affects_realizability` and `hamiltonianCycle_affects_curve`: headline theorems
  of Sections 2 and 3.

## Source correspondence

* Section 2 (`sec:realizable`), Figures 1, 2, 4, 5, 6, 7 (left): the 5-Möbius ladder,
  unrealizability of Figure 1, and realization of Figure 2 by curve 5_1.
* Section 3 (`sec:curve`), Figures 3, 7 (right), 8: realization of Figure 3 by curve 5_2 and
  distinction between curves 5_1 and 5_2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_09144

open Equiv Equiv.Perm TauCeti

section MobiusLadder5

/-- The **5-Möbius ladder** on `Fin 10`: vertices `i` and `j` are adjacent iff they are
consecutive modulo `10` along the 10-cycle or diametrically opposite (`(i + 5) % 10 = j`). -/
def mobiusLadder5 : SimpleGraph (Fin 10) where
  Adj i j :=
    (i.val + 1) % 10 = j.val ∨ (j.val + 1) % 10 = i.val ∨ (i.val + 5) % 10 = j.val
  symm := ⟨fun i j h ↦ by
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (by omega))⟩
  loopless := ⟨fun i h ↦ by omega⟩

/-- Adjacency characterization of `mobiusLadder5`. -/
@[simp]
theorem mobiusLadder5_adj (i j : Fin 10) :
    mobiusLadder5.Adj i j ↔
      (i.val + 1) % 10 = j.val ∨ (j.val + 1) % 10 = i.val ∨ (i.val + 5) % 10 = j.val :=
  Iff.rfl

/-- Decidability of adjacency in `mobiusLadder5`. -/
instance instDecidableRelMobiusLadder5Adj : DecidableRel mobiusLadder5.Adj := fun i j ↦
  decidable_of_iff _ (mobiusLadder5_adj i j).symm

/-- The 5-Möbius ladder is `3`-regular (cubic). -/
theorem mobiusLadder5_isRegularOfDegree_three : mobiusLadder5.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

/-- The 5-Möbius ladder is bipartite, witnessed by the parity 2-coloring `i ↦ i.val % 2`. -/
theorem mobiusLadder5_isBipartite : mobiusLadder5.IsBipartite := by
  refine ⟨⟨fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩⟩
  intro i j hadj hEq
  have hval : i.val % 2 = j.val % 2 := congrArg Fin.val hEq
  rw [mobiusLadder5_adj] at hadj
  omega

end MobiusLadder5

section HamiltonianCycles

private theorem mobiusLadder5_adj_mk (i j : Fin 10)
    (h : decide ((i.val + 1) % 10 = j.val ∨ (j.val + 1) % 10 = i.val ∨
      (i.val + 5) % 10 = j.val) = true) : mobiusLadder5.Adj i j :=
  (mobiusLadder5_adj i j).mpr (of_decide_eq_true h)

/-- First Hamiltonian cycle in `mobiusLadder5`, tracing `5 → 0 → 1 → 6 → 7 → 2 → 3 → 8 → 9 → 4 → 5`
and producing the unrealizable Gauss diagram `gaussMatching1`. -/
def hamiltonianCycle1 : mobiusLadder5.Walk 5 5 :=
  .cons (mobiusLadder5_adj_mk 5 0 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 0 1 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 1 6 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 6 7 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 7 2 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 2 3 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 3 8 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 8 9 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 9 4 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 4 5 (by decide)) .nil

/-- Second Hamiltonian cycle in `mobiusLadder5`, tracing `0 → 1 → 2 → 3 → 4 → 5 → 6 → 7 → 8 → 9 → 0`
and producing the Gauss diagram `gaussMatching2` of curve `5_1`. -/
def hamiltonianCycle2 : mobiusLadder5.Walk 0 0 :=
  .cons (mobiusLadder5_adj_mk 0 1 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 1 2 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 2 3 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 3 4 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 4 5 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 5 6 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 6 7 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 7 8 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 8 9 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 9 0 (by decide)) .nil

/-- Third Hamiltonian cycle in `mobiusLadder5`, tracing `0 → 1 → 2 → 3 → 4 → 9 → 8 → 7 → 6 → 5 → 0`
and producing (up to cyclic rotation) the Gauss diagram `gaussMatching3` of curve `5_2`. -/
def hamiltonianCycle3 : mobiusLadder5.Walk 0 0 :=
  .cons (mobiusLadder5_adj_mk 0 1 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 1 2 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 2 3 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 3 4 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 4 9 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 9 8 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 8 7 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 7 6 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 6 5 (by decide)) <|
  .cons (mobiusLadder5_adj_mk 5 0 (by decide)) .nil

/-- `hamiltonianCycle1` is a Hamiltonian cycle of `mobiusLadder5`. -/
theorem isHamiltonianCycle_hamiltonianCycle1 : hamiltonianCycle1.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq,
    SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨⟨by decide⟩, by decide, by decide⟩, by decide⟩

/-- `hamiltonianCycle2` is a Hamiltonian cycle of `mobiusLadder5`. -/
theorem isHamiltonianCycle_hamiltonianCycle2 : hamiltonianCycle2.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq,
    SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨⟨by decide⟩, by decide, by decide⟩, by decide⟩

/-- `hamiltonianCycle3` is a Hamiltonian cycle of `mobiusLadder5`. -/
theorem isHamiltonianCycle_hamiltonianCycle3 : hamiltonianCycle3.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq,
    SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨⟨by decide⟩, by decide, by decide⟩, by decide⟩

/-- The `i`-th vertex along `hamiltonianCycle2`. -/
theorem hamiltonianCycle2_getVert (i : Fin 10) :
    hamiltonianCycle2.getVert i.val = i := by
  fin_cases i <;> decide

/-- The `i`-th vertex along `hamiltonianCycle3`. -/
theorem hamiltonianCycle3_getVert (i : Fin 10) :
    hamiltonianCycle3.getVert i.val = ![0, 1, 2, 3, 4, 9, 8, 7, 6, 5] i := by
  fin_cases i <;> decide

end HamiltonianCycles

section GaussMatchings

private def gaussPartner1Fn (i : Fin (2 * 5)) : Fin (2 * 5) :=
  match i.val with
  | 0 => 3 | 3 => 0
  | 2 => 5 | 5 => 2
  | 4 => 7 | 7 => 4
  | 6 => 9 | 9 => 6
  | 8 => 1 | _ => 8

private def gaussPartner2Fn (i : Fin (2 * 5)) : Fin (2 * 5) :=
  ⟨(i.val + 5) % 10, Nat.mod_lt _ (by decide)⟩

private def gaussPartner3Fn (i : Fin (2 * 5)) : Fin (2 * 5) :=
  match i.val with
  | 0 => 5 | 5 => 0
  | 1 => 4 | 4 => 1
  | 2 => 7 | 7 => 2
  | 3 => 8 | 8 => 3
  | 6 => 9 | _ => 6

/-- First Gauss diagram chord matching (`0↔3, 2↔5, 4↔7, 6↔9, 8↔1`). -/
def gaussMatching1 : PerfectMatching (Fin (2 * 5)) :=
  PerfectMatching.ofInvolutive (f := gaussPartner1Fn) (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> decide)

/-- Second Gauss diagram chord matching (`0↔5, 1↔6, 2↔7, 3↔8, 4↔9`). -/
def gaussMatching2 : PerfectMatching (Fin (2 * 5)) :=
  PerfectMatching.ofInvolutive (f := gaussPartner2Fn) (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> decide)

/-- Third Gauss diagram chord matching (`0↔5, 1↔4, 2↔7, 3↔8, 6↔9`). -/
def gaussMatching3 : PerfectMatching (Fin (2 * 5)) :=
  PerfectMatching.ofInvolutive (f := gaussPartner3Fn) (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> decide)

private theorem gaussMatching1_val_apply (i : Fin (2 * 5)) :
    gaussMatching1.val i = gaussPartner1Fn i :=
  PerfectMatching.ofInvolutive_apply _ _ i

private theorem gaussMatching2_val_apply (i : Fin (2 * 5)) :
    gaussMatching2.val i = gaussPartner2Fn i :=
  PerfectMatching.ofInvolutive_apply _ _ i

private theorem gaussMatching3_val_apply (i : Fin (2 * 5)) :
    gaussMatching3.val i = gaussPartner3Fn i :=
  PerfectMatching.ofInvolutive_apply _ _ i

/-- The chord matching induced by `hamiltonianCycle1` equals `gaussMatching1`. -/
theorem chordMatching_hamiltonianCycle1 :
    chordMatching mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
      hamiltonianCycle1 isHamiltonianCycle_hamiltonianCycle1 5 (by decide) = gaussMatching1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rw [chordMatching_val_eq_iff, cyclicVertexEquiv_apply, cyclicVertexEquiv_apply,
    gaussMatching1_val_apply]
  fin_cases i <;> decide

/-- The chord matching induced by `hamiltonianCycle2` equals `gaussMatching2`. -/
theorem chordMatching_hamiltonianCycle2 :
    chordMatching mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
      hamiltonianCycle2 isHamiltonianCycle_hamiltonianCycle2 5 (by decide) = gaussMatching2 := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rw [chordMatching_val_eq_iff, cyclicVertexEquiv_apply, cyclicVertexEquiv_apply,
    gaussMatching2_val_apply]
  fin_cases i <;> decide

/-- Rotating the chord matching of `hamiltonianCycle3` by `3` yields `gaussMatching3`. -/
theorem chordMatching_hamiltonianCycle3_rot3 :
    PerfectMatching.congr (finRotate 10 ^ 3)
      (chordMatching mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
        hamiltonianCycle3 isHamiltonianCycle_hamiltonianCycle3 5 (by decide)) =
      gaussMatching3 := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rw [PerfectMatching.congr_val_apply, ← Equiv.eq_symm_apply,
    chordMatching_val_eq_iff, cyclicVertexEquiv_apply, cyclicVertexEquiv_apply,
    gaussMatching3_val_apply]
  fin_cases i <;> decide

/-- The chord matching of `hamiltonianCycle3` is dihedral-equivalent to `gaussMatching3`. -/
theorem isDihedralEquiv_chordMatching_hamiltonianCycle3 :
    IsDihedralEquiv
      (chordMatching mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
        hamiltonianCycle3 isHamiltonianCycle_hamiltonianCycle3 5 (by decide))
      gaussMatching3 := by
  refine ⟨false, 3, ?_⟩
  simpa using chordMatching_hamiltonianCycle3_rot3.symm

end GaussMatchings

section ComputableOrbitCount

private theorem exists_pow_lt_card_eq_of_sameCycle {m : ℕ} (σ : Equiv.Perm (Fin m))
    {x y : Fin m} (h : σ.SameCycle x y) :
    ∃ k : Fin m, (σ ^ k.val) x = y := by
  classical
  obtain ⟨r, hr⟩ := h.exists_nat_pow_eq
  have hmin_exists : ∃ n : ℕ, (σ ^ n) x = y := ⟨r, hr⟩
  let k := Nat.find hmin_exists
  have hk_eq : (σ ^ k) x = y := Nat.find_spec hmin_exists
  have hk_lt : k < m := by
    by_contra hge
    push Not at hge
    let f : Fin (m + 1) → Fin m := fun i ↦ (σ ^ i.val) x
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have hcard := Fintype.card_le_of_injective f hinj
      simp at hcard
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    have hlt_or : a.val < b.val ∨ b.val < a.val := by omega
    have hloop : ∃ p q : ℕ, p < q ∧ q ≤ m ∧ (σ ^ p) x = (σ ^ q) x := by
      rcases hlt_or with hlt | hlt
      · exact ⟨a.val, b.val, hlt, Nat.le_of_lt_succ b.isLt, hab⟩
      · exact ⟨b.val, a.val, hlt, Nat.le_of_lt_succ a.isLt, hab.symm⟩
    obtain ⟨p, q, hpq, hqm, hpq_eq⟩ := hloop
    have hper : (σ ^ (q - p)) x = x := by
      have h1 : (σ ^ p) ((σ ^ (q - p)) x) = (σ ^ p) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hpq.le, hpq_eq]
      exact (σ ^ p).injective h1
    have hsmaller : (σ ^ (k - (q - p))) x = y := by
      have hsplit : k = (k - (q - p)) + (q - p) := by omega
      calc
        (σ ^ (k - (q - p))) x = (σ ^ (k - (q - p))) ((σ ^ (q - p)) x) := by rw [hper]
        _ = (σ ^ ((k - (q - p)) + (q - p))) x := by rw [pow_add, Equiv.Perm.mul_apply]
        _ = (σ ^ k) x := by rw [← hsplit]
        _ = y := hk_eq
    have hlt_k : k - (q - p) < k := by omega
    exact Nat.find_min hmin_exists hlt_k hsmaller
  exact ⟨⟨k, hk_lt⟩, hk_eq⟩

/-- On `Fin m`, the number of orbits of a permutation `σ` equals the number of elements that are
minimal in their `σ`-orbit under the standard linear order on `Fin m`. -/
theorem orbitCount_eq_card_orbitMin {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    orbitCount σ =
      (Finset.univ.filter fun x : Fin m ↦ ∀ k : Fin m, x ≤ (σ ^ k.val) x).card := by
  let mins : Finset (Fin m) :=
    Finset.univ.filter fun x : Fin m ↦ ∀ k : Fin m, x ≤ (σ ^ k.val) x
  let q : {x : Fin m // x ∈ mins} → Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    fun x ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x.val
  have hq_inj : Function.Injective q := by
    intro a b hab
    have hsc : σ.SameCycle a.val b.val := Quotient.exact hab
    have ha : ∀ k : Fin m, a.val ≤ (σ ^ k.val) a.val := (Finset.mem_filter.mp a.prop).2
    have hb : ∀ k : Fin m, b.val ≤ (σ ^ k.val) b.val := (Finset.mem_filter.mp b.prop).2
    obtain ⟨ka, hka⟩ := exists_pow_lt_card_eq_of_sameCycle σ hsc
    obtain ⟨kb, hkb⟩ := exists_pow_lt_card_eq_of_sameCycle σ hsc.symm
    have hle1 : a.val ≤ b.val := hka ▸ ha ka
    have hle2 : b.val ≤ a.val := hkb ▸ hb kb
    exact Subtype.ext (le_antisymm hle1 hle2)
  have hq_surj : Function.Surjective q := by
    intro c
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c
    let orb : Finset (Fin m) := Finset.univ.image fun k : Fin m ↦ (σ ^ k.val) y
    have hne : orb.Nonempty :=
      ⟨y, Finset.mem_image.mpr ⟨⟨0, Fin.pos y⟩, Finset.mem_univ _, by simp⟩⟩
    let x := orb.min' hne
    have hx_mem : x ∈ orb := Finset.min'_mem orb hne
    obtain ⟨kx, _, hkx⟩ := Finset.mem_image.mp hx_mem
    have hsc_yx : σ.SameCycle y x := by
      rw [← hkx]
      exact Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl σ y)
    have hx_min : x ∈ mins := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, fun k ↦ ?_⟩
      have hsc_yk : σ.SameCycle y ((σ ^ k.val) x) :=
        hsc_yx.trans (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl σ x))
      obtain ⟨k', hk'⟩ := exists_pow_lt_card_eq_of_sameCycle σ hsc_yk
      have hmem_orb : (σ ^ k.val) x ∈ orb :=
        Finset.mem_image.mpr ⟨k', Finset.mem_univ k', hk'⟩
      exact Finset.min'_le orb _ hmem_orb
    exact ⟨⟨x, hx_min⟩, Quotient.sound hsc_yx.symm⟩
  have hcard_eq : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) =
      Nat.card {x : Fin m // x ∈ mins} :=
    (Nat.card_congr (Equiv.ofBijective q ⟨hq_inj, hq_surj⟩)).symm
  rw [orbitCount_def, hcard_eq, Nat.card_eq_fintype_card, Fintype.card_coe]

end ComputableOrbitCount

section ConcreteFacePerm

private def faceStepFn (partner : Fin (2 * 5) → Fin (2 * 5)) (rank : Fin (2 * 5) → Fin 5)
    (signs : Fin 5 → Bool) (h : Fin 20) : Fin 20 :=
  let i : Fin (2 * 5) := ⟨h.val / 2, by omega⟩
  let out : Bool := decide (h.val % 2 = 1)
  let s : Bool := signs (rank i)
  let o : Bool := decide (i < partner i)
  let j : Fin (2 * 5) := partner i
  let out' : Bool :=
    if o then (if out then s else !s)
    else (if out == s then false else true)
  let jv : ℕ := if out' then (j.val + 1) % 10 else (j.val + 9) % 10
  let out'' : Bool := !out'
  ⟨2 * jv + out''.toNat, by
    have hjv : jv < 10 := by dsimp only [jv]; split_ifs <;> omega
    cases out'' <;> simp <;> omega⟩

private theorem facePerm_toBasedOrientedGaussCode_apply {M : PerfectMatching (Fin (2 * 5))}
    {partner : Fin (2 * 5) → Fin (2 * 5)} {rank : Fin (2 * 5) → Fin 5}
    (hpart : ∀ i : Fin (2 * 5), M.val i = partner i)
    (hrank : ∀ i : Fin (2 * 5), chordRank M i = rank i)
    (sign : Fin 5 → ℤˣ) (h : Fin 20) :
    (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.facePerm h =
      faceStepFn partner rank (fun c ↦ decide (sign c = 1)) h := by
  let D := toBasedOrientedGaussCode M sign
  obtain ⟨⟨i, out⟩, rfl⟩ := (visitHalfEdgeEquiv 5).surjective h
  have hval : (visitHalfEdgeEquiv 5 (i, out)).val = 2 * i.val + out.toNat :=
    visitHalfEdgeEquiv_apply 5 i out
  have hdiv : (visitHalfEdgeEquiv 5 (i, out)).val / 2 = i.val := by
    rw [hval]; cases out <;> simp; omega
  have hmod : decide ((visitHalfEdgeEquiv 5 (i, out)).val % 2 = 1) = out := by
    rw [hval]; cases out <;> simp
  set c := chordRank M i
  have hvisit_i : D.visit i = c := toBasedOrientedGaussCode_visit M sign i
  have hsign_c : D.sign c = sign c := congrFun (toBasedOrientedGaussCode_sign M sign) c
  have hover_i : D.over i = decide (i < M.val i) := by
    rw [toBasedOrientedGaussCode_over]
    rfl
  have hpartner_visit : D.visit (M.val i) = c := by
    rw [← toBasedOrientedGaussCode_partner M sign, D.visit_partner, hvisit_i]
  have hpartner_over : D.over (M.val i) = !D.over i := by
    rw [← toBasedOrientedGaussCode_partner M sign, D.over_partner]
  have hcv : ∀ slot : Fin 4,
      D.crossingVisit c slot = if decide (slot = 0 ∨ slot = 2) = D.over i then i else M.val i := by
    intro slot
    apply D.visitDataEquiv.injective
    apply Prod.ext
    · simp only [BasedOrientedGaussCode.visitDataEquiv_apply,
        BasedOrientedGaussCode.visit_crossingVisit]
      split_ifs <;> simp [hvisit_i, hpartner_visit]
    · simp only [BasedOrientedGaussCode.visitDataEquiv_apply,
        BasedOrientedGaussCode.over_crossingVisit]
      split_ifs with hcond
      · exact hcond
      · rw [hpartner_over]
        generalize decide (slot = 0 ∨ slot = 2) = b₁ at hcond ⊢
        generalize D.over i = b₂ at hcond ⊢
        cases b₁ <;> cases b₂ <;> simp_all
  have hrot_step : ∀ (slot : Fin 4),
      D.crossingVisit c slot = i → D.crossingOutgoing c slot = out →
      D.toOrientedPDCode.toPDCode.crossingRotation (visitHalfEdgeEquiv 5 (i, out)) =
        visitHalfEdgeEquiv 5 (D.crossingVisit c (slot + 1), D.crossingOutgoing c (slot + 1)) := by
    intro slot hsv hso
    have hcross : D.toOrientedPDCode.halfEdge (PDCode.crossingSlotEquiv 5 (c, slot)) =
        visitHalfEdgeEquiv 5 (i, out) := by
      rw [D.toOrientedPDCode_crossing, hsv, hso]
    rw [← hcross, PDCode.crossingRotation_crossing, PDCode.crossing_apply,
      D.toOrientedPDCode_crossing]
  have hedge_step : ∀ (j : Fin (2 * 5)) (b : Bool),
      D.toOrientedPDCode.toPDCode.edgePair.val (visitHalfEdgeEquiv 5 (j, b)) =
        ⟨2 * (if b then (j.val + 1) % 10 else (j.val + 9) % 10) + (!b).toNat, by
          have hj : j.val < 10 := j.isLt
          cases b <;> simp <;> omega⟩ := by
    intro j b
    rw [show D.toOrientedPDCode.toPDCode.edgePair = D.toOrientedPDCode.edgePair from rfl,
      D.toOrientedPDCode_edgePair_visitHalfEdge]
    apply Fin.ext
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, visitHalfEdgeEquiv_apply, Bool.not_false]
      have hsym : ((finRotate 10).symm j).val = (j.val + 9) % 10 := by
        fin_cases j <;> decide
      rw [hsym]
    · simp only [↓reduceIte, visitHalfEdgeEquiv_apply, Bool.not_true]
      have hrot : (finRotate 10 j).val = (j.val + 1) % 10 := by
        fin_cases j <;> decide
      rw [hrot]
  rw [PDCode.facePerm_apply]
  have hfin_i : (⟨(visitHalfEdgeEquiv 5 (i, out)).val / 2, by omega⟩ : Fin (2 * 5)) = i :=
    Fin.ext hdiv
  have hrhs_simp : faceStepFn partner rank (fun k ↦ decide (sign k = 1))
      (visitHalfEdgeEquiv 5 (i, out)) =
      let s := decide (sign c = 1)
      let o := decide (i < M.val i)
      let j := M.val i
      let out' := if o then (if out then s else !s) else (if out == s then false else true)
      ⟨2 * (if out' then (j.val + 1) % 10 else (j.val + 9) % 10) + (!out').toNat, by
        cases out' <;> simp <;> omega⟩ := by
    apply Fin.ext
    dsimp only [faceStepFn]
    rw [hfin_i, hmod, ← hpart i, ← hrank i]
  rw [hrhs_simp]
  cases ho : decide (i < M.val i) <;> cases hs : decide (sign c = 1) <;> cases out
  · have hsign_ne : D.sign c ≠ 1 := by rw [hsign_c]; exact of_decide_eq_false hs
    have hrot := hrot_step 3
      (by rw [hcv 3, hover_i, ho]; rfl)
      (by simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_ne])
    rw [hrot, hedge_step]
    have hv' : D.crossingVisit c (3 + 1) = M.val i := by
      rw [hcv (3 + 1), hover_i, ho]; rfl
    have ho' : D.crossingOutgoing c (3 + 1) = false := by
      simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_ne]
    rw [hv', ho']; rfl
  · have hsign_ne : D.sign c ≠ 1 := by rw [hsign_c]; exact of_decide_eq_false hs
    have hrot := hrot_step 1
      (by rw [hcv 1, hover_i, ho]; rfl)
      (by simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_ne])
    rw [hrot, hedge_step]
    have hv' : D.crossingVisit c (1 + 1) = M.val i := by
      rw [hcv (1 + 1), hover_i, ho]; rfl
    have ho' : D.crossingOutgoing c (1 + 1) = true := by
      simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_ne]
    rw [hv', ho']; rfl
  · have hsign_eq : D.sign c = 1 := by rw [hsign_c]; exact of_decide_eq_true hs
    have hrot := hrot_step 1
      (by rw [hcv 1, hover_i, ho]; rfl)
      (by simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_eq])
    rw [hrot, hedge_step]
    have hv' : D.crossingVisit c (1 + 1) = M.val i := by
      rw [hcv (1 + 1), hover_i, ho]; rfl
    have ho' : D.crossingOutgoing c (1 + 1) = true := by
      simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_eq]
    rw [hv', ho']; rfl
  · have hsign_eq : D.sign c = 1 := by rw [hsign_c]; exact of_decide_eq_true hs
    have hrot := hrot_step 3
      (by rw [hcv 3, hover_i, ho]; rfl)
      (by simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_eq])
    rw [hrot, hedge_step]
    have hv' : D.crossingVisit c (3 + 1) = M.val i := by
      rw [hcv (3 + 1), hover_i, ho]; rfl
    have ho' : D.crossingOutgoing c (3 + 1) = false := by
      simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_eq]
    rw [hv', ho']; rfl
  · have hsign_ne : D.sign c ≠ 1 := by rw [hsign_c]; exact of_decide_eq_false hs
    have hrot := hrot_step 0
      (by rw [hcv 0, hover_i, ho]; rfl)
      (by simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_ne])
    rw [hrot, hedge_step]
    have hv' : D.crossingVisit c (0 + 1) = M.val i := by
      rw [hcv (0 + 1), hover_i, ho]; rfl
    have ho' : D.crossingOutgoing c (0 + 1) = true := by
      simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_ne]
    rw [hv', ho']; rfl
  · have hsign_ne : D.sign c ≠ 1 := by rw [hsign_c]; exact of_decide_eq_false hs
    have hrot := hrot_step 2
      (by rw [hcv 2, hover_i, ho]; rfl)
      (by simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_ne])
    rw [hrot, hedge_step]
    have hv' : D.crossingVisit c (2 + 1) = M.val i := by
      rw [hcv (2 + 1), hover_i, ho]; rfl
    have ho' : D.crossingOutgoing c (2 + 1) = false := by
      simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_ne]
    rw [hv', ho']; rfl
  · have hsign_eq : D.sign c = 1 := by rw [hsign_c]; exact of_decide_eq_true hs
    have hrot := hrot_step 0
      (by rw [hcv 0, hover_i, ho]; rfl)
      (by simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_eq])
    rw [hrot, hedge_step]
    have hv' : D.crossingVisit c (0 + 1) = M.val i := by
      rw [hcv (0 + 1), hover_i, ho]; rfl
    have ho' : D.crossingOutgoing c (0 + 1) = false := by
      simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_eq]
    rw [hv', ho']; rfl
  · have hsign_eq : D.sign c = 1 := by rw [hsign_c]; exact of_decide_eq_true hs
    have hrot := hrot_step 2
      (by rw [hcv 2, hover_i, ho]; rfl)
      (by simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_eq])
    rw [hrot, hedge_step]
    have hv' : D.crossingVisit c (2 + 1) = M.val i := by
      rw [hcv (2 + 1), hover_i, ho]; rfl
    have ho' : D.crossingOutgoing c (2 + 1) = true := by
      simp [BasedOrientedGaussCode.crossingOutgoing_def, hsign_eq]
    rw [hv', ho']; rfl

private theorem perm_pow_apply_eq_iterate {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : Fin m → Fin m)
    (hf : ∀ x, σ x = f x) (k : ℕ) (x : Fin m) :
    (σ ^ k) x = f^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih, hf]

private theorem faceCount_toBasedOrientedGaussCode_eq {M : PerfectMatching (Fin (2 * 5))}
    {partner : Fin (2 * 5) → Fin (2 * 5)} {rank : Fin (2 * 5) → Fin 5}
    (hpart : ∀ i : Fin (2 * 5), M.val i = partner i)
    (hrank : ∀ i : Fin (2 * 5), chordRank M i = rank i)
    (sign : Fin 5 → ℤˣ) :
    (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.faceCount =
      (Finset.univ.filter fun x : Fin 20 ↦
        ∀ k : Fin 20, x ≤ (faceStepFn partner rank (fun c ↦ decide (sign c = 1)))^[k.val] x).card
    := by
  rw [PDCode.faceCount_def, orbitCount_eq_card_orbitMin]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hstep := facePerm_toBasedOrientedGaussCode_apply hpart hrank sign
  constructor <;> intro h k
  · rw [← perm_pow_apply_eq_iterate _ _ hstep]
    exact h k
  · rw [perm_pow_apply_eq_iterate _ _ hstep]
    exact h k

private theorem firstVisit_eq_of_strictMono_mem {M : PerfectMatching (Fin (2 * 5))}
    (f : Fin 5 → Fin (2 * 5)) (hf_mono : StrictMono f)
    (hf_lt : ∀ c : Fin 5, f c < M.val (f c)) :
    ∀ c : Fin 5, firstVisit M c = f c := by
  have hsub : Finset.univ.image f ⊆ leadingVisitsFinset M := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_lt c⟩
  have hcard : (Finset.univ.image f).card = (leadingVisitsFinset M).card := by
    rw [Finset.card_image_of_injective _ hf_mono.injective, Finset.card_fin,
      card_leadingVisitsFinset]
  have heq_set : Finset.univ.image f = leadingVisitsFinset M :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hrange_eq : Set.range (firstVisit M) = Set.range f := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      have hmem : firstVisit M c ∈ leadingVisitsFinset M :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, firstVisit_lt_secondVisit M c⟩
      rw [← heq_set, Finset.mem_image] at hmem
      obtain ⟨d, _, hd⟩ := hmem
      exact ⟨d, hd⟩
    · rintro ⟨c, rfl⟩
      refine ⟨chordRank M (f c), ?_⟩
      rw [firstVisit_chordRank, min_eq_left (hf_lt c).le]
  have hfun_eq : firstVisit M = f :=
    ((strictMono_firstVisit M).range_inj_of_wellFoundedLT hf_mono).1 hrange_eq
  exact congrFun hfun_eq

private def firstVisit1Fn : Fin 5 → Fin (2 * 5) := ![0, 1, 2, 4, 6]
private def firstVisit2Fn : Fin 5 → Fin (2 * 5) := ![0, 1, 2, 3, 4]
private def firstVisit3Fn : Fin 5 → Fin (2 * 5) := ![0, 1, 2, 3, 6]

private def rank1Fn (i : Fin (2 * 5)) : Fin 5 :=
  match i.val with
  | 0 | 3 => 0
  | 1 | 8 => 1
  | 2 | 5 => 2
  | 4 | 7 => 3
  | _ => 4

private def rank2Fn (i : Fin (2 * 5)) : Fin 5 :=
  ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩

private def rank3Fn (i : Fin (2 * 5)) : Fin 5 :=
  match i.val with
  | 0 | 5 => 0
  | 1 | 4 => 1
  | 2 | 7 => 2
  | 3 | 8 => 3
  | _ => 4

private theorem firstVisit_gaussMatching1 (c : Fin 5) :
    firstVisit gaussMatching1 c = firstVisit1Fn c :=
  firstVisit_eq_of_strictMono_mem firstVisit1Fn (by decide)
    (fun k ↦ by rw [gaussMatching1_val_apply]; fin_cases k <;> decide) c

private theorem firstVisit_gaussMatching2 (c : Fin 5) :
    firstVisit gaussMatching2 c = firstVisit2Fn c :=
  firstVisit_eq_of_strictMono_mem firstVisit2Fn (by decide)
    (fun k ↦ by rw [gaussMatching2_val_apply]; fin_cases k <;> decide) c

private theorem firstVisit_gaussMatching3 (c : Fin 5) :
    firstVisit gaussMatching3 c = firstVisit3Fn c :=
  firstVisit_eq_of_strictMono_mem firstVisit3Fn (by decide)
    (fun k ↦ by rw [gaussMatching3_val_apply]; fin_cases k <;> decide) c

private theorem chordRank_gaussMatching1 (i : Fin (2 * 5)) :
    chordRank gaussMatching1 i = rank1Fn i := by
  apply (strictMono_firstVisit gaussMatching1).injective
  rw [firstVisit_chordRank, firstVisit_gaussMatching1, gaussMatching1_val_apply]
  fin_cases i <;> decide

private theorem chordRank_gaussMatching2 (i : Fin (2 * 5)) :
    chordRank gaussMatching2 i = rank2Fn i := by
  apply (strictMono_firstVisit gaussMatching2).injective
  rw [firstVisit_chordRank, firstVisit_gaussMatching2, gaussMatching2_val_apply]
  fin_cases i <;> decide

private theorem chordRank_gaussMatching3 (i : Fin (2 * 5)) :
    chordRank gaussMatching3 i = rank3Fn i := by
  apply (strictMono_firstVisit gaussMatching3).injective
  rw [firstVisit_chordRank, firstVisit_gaussMatching3, gaussMatching3_val_apply]
  fin_cases i <;> decide

end ConcreteFacePerm

section RealizabilityResults

private def boolsToSignFn (s₀ s₁ s₂ s₃ s₄ : Bool) (c : Fin 5) : Bool :=
  match c.val with
  | 0 => s₀
  | 1 => s₁
  | 2 => s₂
  | 3 => s₃
  | _ => s₄

private theorem faceCount_gaussMatching1_ne_seven (s₀ s₁ s₂ s₃ s₄ : Bool) :
    (Finset.univ.filter fun x : Fin 20 ↦
      ∀ k : Fin 20, x ≤ (faceStepFn gaussPartner1Fn rank1Fn
        (boolsToSignFn s₀ s₁ s₂ s₃ s₄))^[k.val] x).card ≠ 7 := by
  cases s₀ <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;> decide

/-- The first Gauss diagram `gaussMatching1` is not planar realizable. -/
theorem not_isRealizableMatching_gaussMatching1 : ¬ IsRealizableMatching gaussMatching1 := by
  rw [isRealizableMatching_iff_exists_sign_isPlanar (by decide)]
  rintro ⟨sign, hplan⟩
  rw [isPlanar_toOrientedPDCode_iff_faceCount (by decide),
    faceCount_toBasedOrientedGaussCode_eq gaussMatching1_val_apply chordRank_gaussMatching1]
    at hplan
  have hfn : (fun c : Fin 5 ↦ decide (sign c = 1)) =
      boolsToSignFn (decide (sign 0 = 1)) (decide (sign 1 = 1))
        (decide (sign 2 = 1)) (decide (sign 3 = 1)) (decide (sign 4 = 1)) := by
    funext c
    fin_cases c <;> rfl
  rw [hfn] at hplan
  exact faceCount_gaussMatching1_ne_seven _ _ _ _ _ hplan

/-- The 5-Möbius ladder equipped with `hamiltonianCycle1` is not planar realizable. -/
theorem not_isRealizable_hamiltonianCycle1 :
    ¬ IsRealizable mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
        hamiltonianCycle1 isHamiltonianCycle_hamiltonianCycle1 5 (by decide) := by
  change ¬ IsRealizableMatching _
  rw [chordMatching_hamiltonianCycle1]
  exact not_isRealizableMatching_gaussMatching1

/-- Alternating crossing signs realizing `gaussMatching2` as the torus knot `5_1`. -/
def sign5_1 (c : Fin 5) : ℤˣ :=
  if c.val % 2 = 0 then 1 else -1

/-- The standard planar diagram of curve `5_1` realizing `gaussMatching2`. -/
noncomputable def curve5_1 : OrientedPDCode 5 :=
  (toBasedOrientedGaussCode gaussMatching2 sign5_1).toOrientedPDCode

/-- Definitional unfolding of `curve5_1`. -/
theorem curve5_1_def :
    curve5_1 = (toBasedOrientedGaussCode gaussMatching2 sign5_1).toOrientedPDCode := by
  rfl

/-- The curve `5_1` diagram is planar. -/
theorem isPlanar_curve5_1 : curve5_1.toPDCode.IsPlanar := by
  rw [curve5_1_def, isPlanar_toOrientedPDCode_iff_faceCount (by decide),
    faceCount_toBasedOrientedGaussCode_eq gaussMatching2_val_apply chordRank_gaussMatching2]
  decide

/-- The second Gauss diagram `gaussMatching2` is planar realizable. -/
theorem isRealizableMatching_gaussMatching2 : IsRealizableMatching gaussMatching2 :=
  (isRealizableMatching_iff_exists_sign_isPlanar (by decide) gaussMatching2).mpr
    ⟨sign5_1, isPlanar_curve5_1⟩

/-- The 5-Möbius ladder equipped with `hamiltonianCycle2` is planar realizable. -/
theorem isRealizable_hamiltonianCycle2 :
    IsRealizable mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
      hamiltonianCycle2 isHamiltonianCycle_hamiltonianCycle2 5 (by decide) := by
  change IsRealizableMatching _
  rw [chordMatching_hamiltonianCycle2]
  exact isRealizableMatching_gaussMatching2

/-- Alternating crossing signs realizing `gaussMatching3` as the knot `5_2`. -/
def sign5_2 (c : Fin 5) : ℤˣ :=
  if c.val % 2 = 0 then 1 else -1

/-- The standard planar diagram of curve `5_2` realizing `gaussMatching3`. -/
noncomputable def curve5_2 : OrientedPDCode 5 :=
  (toBasedOrientedGaussCode gaussMatching3 sign5_2).toOrientedPDCode

/-- Definitional unfolding of `curve5_2`. -/
theorem curve5_2_def :
    curve5_2 = (toBasedOrientedGaussCode gaussMatching3 sign5_2).toOrientedPDCode := by
  rfl

/-- The curve `5_2` diagram is planar. -/
theorem isPlanar_curve5_2 : curve5_2.toPDCode.IsPlanar := by
  rw [curve5_2_def, isPlanar_toOrientedPDCode_iff_faceCount (by decide),
    faceCount_toBasedOrientedGaussCode_eq gaussMatching3_val_apply chordRank_gaussMatching3]
  decide

/-- The third Gauss diagram `gaussMatching3` is planar realizable. -/
theorem isRealizableMatching_gaussMatching3 : IsRealizableMatching gaussMatching3 :=
  (isRealizableMatching_iff_exists_sign_isPlanar (by decide) gaussMatching3).mpr
    ⟨sign5_2, isPlanar_curve5_2⟩

/-- The 5-Möbius ladder equipped with `hamiltonianCycle3` is planar realizable. -/
theorem isRealizable_hamiltonianCycle3 :
    IsRealizable mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
      hamiltonianCycle3 isHamiltonianCycle_hamiltonianCycle3 5 (by decide) :=
  (isRealizableMatching_iff_of_dihedralEquiv
    isDihedralEquiv_chordMatching_hamiltonianCycle3).mpr isRealizableMatching_gaussMatching3

end RealizabilityResults

section InterlacementAndHeadlineTheorems

/-- The interlacement graph of `gaussMatching2` is the complete graph `K_5`. -/
theorem interlaceGraph_gaussMatching2_eq_top : interlaceGraph gaussMatching2 = ⊤ := by
  ext c₁ c₂
  rw [interlaceGraph_adj_iff, SimpleGraph.top_adj]
  change ((firstVisit gaussMatching2 c₁ < firstVisit gaussMatching2 c₂ ∧
      firstVisit gaussMatching2 c₂ < gaussMatching2.val (firstVisit gaussMatching2 c₁) ∧
      gaussMatching2.val (firstVisit gaussMatching2 c₁) <
        gaussMatching2.val (firstVisit gaussMatching2 c₂)) ∨
    (firstVisit gaussMatching2 c₂ < firstVisit gaussMatching2 c₁ ∧
      firstVisit gaussMatching2 c₁ < gaussMatching2.val (firstVisit gaussMatching2 c₂) ∧
      gaussMatching2.val (firstVisit gaussMatching2 c₂) <
        gaussMatching2.val (firstVisit gaussMatching2 c₁))) ↔ c₁ ≠ c₂
  rw [firstVisit_gaussMatching2, firstVisit_gaussMatching2,
    gaussMatching2_val_apply, gaussMatching2_val_apply]
  fin_cases c₁ <;> fin_cases c₂ <;> decide

/-- Chords `0` and `1` (endpoints `0↔5` and `1↔4`) are not adjacent in the interlacement graph of
`gaussMatching3`. -/
theorem not_adj_interlaceGraph_gaussMatching3_zero_one :
    ¬ (interlaceGraph gaussMatching3).Adj 0 1 := by
  rw [interlaceGraph_adj_iff]
  change ¬ ((firstVisit gaussMatching3 0 < firstVisit gaussMatching3 1 ∧
      firstVisit gaussMatching3 1 < gaussMatching3.val (firstVisit gaussMatching3 0) ∧
      gaussMatching3.val (firstVisit gaussMatching3 0) <
        gaussMatching3.val (firstVisit gaussMatching3 1)) ∨
    (firstVisit gaussMatching3 1 < firstVisit gaussMatching3 0 ∧
      firstVisit gaussMatching3 0 < gaussMatching3.val (firstVisit gaussMatching3 1) ∧
      gaussMatching3.val (firstVisit gaussMatching3 1) <
        gaussMatching3.val (firstVisit gaussMatching3 0)))
  rw [firstVisit_gaussMatching3, firstVisit_gaussMatching3,
    gaussMatching3_val_apply, gaussMatching3_val_apply]
  decide

/-- The interlacement graphs of `gaussMatching2` (`K_5`) and `gaussMatching3` (non-complete) are
not isomorphic. -/
theorem isEmpty_interlaceGraph_iso_gaussMatching2_gaussMatching3 :
    IsEmpty (interlaceGraph gaussMatching2 ≃g interlaceGraph gaussMatching3) := by
  refine ⟨fun φ ↦ ?_⟩
  have htop : ∀ a b : Fin 5, a ≠ b → (interlaceGraph gaussMatching2).Adj a b := by
    intro a b hab
    rw [interlaceGraph_gaussMatching2_eq_top, SimpleGraph.top_adj]
    exact hab
  have hne : φ.symm 0 ≠ φ.symm 1 := fun h ↦ by
    have := φ.symm.injective h
    exact (by decide : (0 : Fin 5) ≠ 1) this
  have hadj2 : (interlaceGraph gaussMatching2).Adj (φ.symm 0) (φ.symm 1) :=
    htop (φ.symm 0) (φ.symm 1) hne
  have hadj3 : (interlaceGraph gaussMatching3).Adj 0 1 := by
    have h := φ.map_rel_iff.mpr hadj2
    simpa using h
  exact not_adj_interlaceGraph_gaussMatching3_zero_one hadj3

/-- The planar curve diagrams `curve5_1` and `curve5_2` are not map-isomorphic. -/
theorem not_pdCodeMapIso_curve5_1_curve5_2 :
    ¬ PDCodeMapIso curve5_1.toPDCode curve5_2.toPDCode := by
  let D₂ := toBasedOrientedGaussCode gaussMatching2 sign5_1
  let D₃ := toBasedOrientedGaussCode gaussMatching3 sign5_2
  have hne : IsEmpty (interlaceGraph (D₂.toOrientedPDCode.gaussCodeOfEquiv
      D₂.outgoingHalfEdgeEquiv).partner ≃g
      interlaceGraph (D₃.toOrientedPDCode.gaussCodeOfEquiv
      D₃.outgoingHalfEdgeEquiv).partner) := by
    simpa [D₂, D₃] using isEmpty_interlaceGraph_iso_gaussMatching2_gaussMatching3
  exact not_pdCodeMapIso_of_not_interlaceGraphEquiv
    D₂.toOrientedPDCode D₃.toOrientedPDCode
    D₂.outgoingHalfEdgeEquiv D₃.outgoingHalfEdgeEquiv
    (fun i ↦ by simp [D₂]) (fun i ↦ by simp [D₃]) hne

/-- The choice of Hamiltonian cycle in a cubic bipartite graph affects planar realizability:
`mobiusLadder5` is cubic and bipartite, `hamiltonianCycle1` yields an unrealizable Gauss diagram,
and `hamiltonianCycle2` yields a realizable Gauss diagram. -/
theorem hamiltonianCycle_affects_realizability :
    mobiusLadder5.IsRegularOfDegree 3 ∧
    mobiusLadder5.IsBipartite ∧
    ¬ IsRealizable mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
        hamiltonianCycle1 isHamiltonianCycle_hamiltonianCycle1 5 (by decide) ∧
    IsRealizable mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
      hamiltonianCycle2 isHamiltonianCycle_hamiltonianCycle2 5 (by decide) :=
  ⟨mobiusLadder5_isRegularOfDegree_three, mobiusLadder5_isBipartite,
    not_isRealizable_hamiltonianCycle1, isRealizable_hamiltonianCycle2⟩

/-- The choice of Hamiltonian cycle in a cubic bipartite graph affects the realized planar curve
up to embedded-graph isomorphism (`PDCodeMapIso`): both `hamiltonianCycle2` and `hamiltonianCycle3`
in `mobiusLadder5` are realizable, yet no single-component `OrientedPDCode` realizing
`hamiltonianCycle2` (up to dihedral symmetry) is map-isomorphic to any single-component
`OrientedPDCode` realizing `hamiltonianCycle3` (up to dihedral symmetry). -/
theorem hamiltonianCycle_affects_curve :
    IsRealizable mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
      hamiltonianCycle2 isHamiltonianCycle_hamiltonianCycle2 5 (by decide) ∧
    IsRealizable mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
      hamiltonianCycle3 isHamiltonianCycle_hamiltonianCycle3 5 (by decide) ∧
    ∀ (O₂ O₃ : OrientedPDCode 5)
      (e₂ : Fin 10 ≃ {h : Fin 20 // O₂.orientation h = true})
      (e₃ : Fin 10 ≃ {h : Fin 20 // O₃.orientation h = true}),
      (∀ i, e₂ (finRotate 10 i) = O₂.componentPermOutgoing (e₂ i)) →
      (∀ i, e₃ (finRotate 10 i) = O₃.componentPermOutgoing (e₃ i)) →
      IsDihedralEquiv (O₂.gaussCodeOfEquiv e₂).partner
        (chordMatching mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
          hamiltonianCycle2 isHamiltonianCycle_hamiltonianCycle2 5 (by decide)) →
      IsDihedralEquiv (O₃.gaussCodeOfEquiv e₃).partner
        (chordMatching mobiusLadder5 mobiusLadder5_isRegularOfDegree_three
          hamiltonianCycle3 isHamiltonianCycle_hamiltonianCycle3 5 (by decide)) →
      ¬ PDCodeMapIso O₂.toPDCode O₃.toPDCode := by
  refine ⟨isRealizable_hamiltonianCycle2, isRealizable_hamiltonianCycle3, ?_⟩
  intro O₂ O₃ e₂ e₃ he₂ he₃ hd₂ hd₃
  rw [chordMatching_hamiltonianCycle2] at hd₂
  have hd₃' : IsDihedralEquiv (O₃.gaussCodeOfEquiv e₃).partner gaussMatching3 :=
    hd₃.trans isDihedralEquiv_chordMatching_hamiltonianCycle3
  obtain ⟨φ₂⟩ := interlaceGraphEquiv_of_dihedralEquiv hd₂
  obtain ⟨φ₃⟩ := interlaceGraphEquiv_of_dihedralEquiv hd₃'
  have hne : IsEmpty (interlaceGraph (O₂.gaussCodeOfEquiv e₂).partner ≃g
      interlaceGraph (O₃.gaussCodeOfEquiv e₃).partner) :=
    ⟨fun ψ ↦ isEmpty_interlaceGraph_iso_gaussMatching2_gaussMatching3.false
      ((φ₂.symm.trans ψ).trans φ₃)⟩
  exact not_pdCodeMapIso_of_not_interlaceGraphEquiv O₂ O₃ e₂ e₃ he₂ he₃ hne

end InterlacementAndHeadlineTheorems

end Papers.arxiv_2407_09144
