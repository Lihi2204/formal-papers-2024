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

public import Papers.arxiv_2407_09144.FlipSurgery
public import Papers.arxiv_2407_09144.MobiusLadder

/-!
# Single-Flip Equivalence on Hamiltonian Cycles and Main Preservation Theorem

This module formalizes the graph-theoretic single-flip relation on Hamiltonian cycles from
Section 4 of *Gauss diagrams as cubic graphs: The choice of the Hamiltonian cycle matters*
(`arXiv:2407.09144`) and bridges it to the combinatorial chord-matching surgery theorem proved
in `FlipSurgery.lean`.

Two Hamiltonian cycles `H₁ : G.Walk v₁ v₁` and `H₂ : G.Walk v₂ v₂` in a graph `G` are related by
a single flip (`IsSingleFlip`) when there exist cyclic dihedral reparameterizations `(rev₁, s₁)` of
`H₁` and `(rev₂, s₂)` of `H₂` and a cut `k` (`2 ≤ k`, `k + 2 ≤ Fintype.card V`) such that the
vertex order of `H₂` is obtained from that of `H₁` by reversing the suffix `v_k, ..., v_{m-1}`
while fixing `v_0, ..., v_{k-1}`. Because `H₂` is also a Hamiltonian cycle of `G`, the chords
`v_0 ↔ v_k` and `v_{k-1} ↔ v_{m-1}` belong to `G` outside `H₁`, forming adjacent interlacing chords
(`HasAdjacentInterlacingChords`), and the remaining chords are conjugated by `singleFlipMatching`.

We prove:
* `IsSingleFlip.symm`: symmetry of `IsSingleFlip`.
* `isRealizable_of_isSingleFlip` and `isRealizable_iff_of_isSingleFlip`: main theorem of Section 4
  stating that changing the Hamiltonian cycle by a single flip preserves planar realizability.
* `isSingleFlip_hamiltonianCycle2_hamiltonianCycle3`: Section 4 verification that
  `hamiltonianCycle2` and `hamiltonianCycle3` in `mobiusLadder5` are related by a single flip.

## Main declarations

* `cycleVertAt`: dihedral reparameterization `Fin (Fintype.card V) ≃ V` of a Hamiltonian cycle.
* `IsSingleFlip`: graph-theoretic single-flip relation between two Hamiltonian cycles.
* `IsSingleFlip.symm`: symmetry of `IsSingleFlip`.
* `isRealizable_of_isSingleFlip` and `isRealizable_iff_of_isSingleFlip`: main theorem of Section 4.
* `isSingleFlip_hamiltonianCycle2_hamiltonianCycle3`: Section 4 verification on `mobiusLadder5`.

## Source correspondence

* Section 4 (`sec:preserved`), Figures 7–10 and Theorem: definition of a single flip on
  Hamiltonian cycles, preservation of planar realizability, and the example of `hamiltonianCycle2`
  and `hamiltonianCycle3` in the 5-Möbius ladder.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_09144

open Equiv Equiv.Perm TauCeti

section SingleFlipRelation

/-- Auxiliary cyclic ordering of a Hamiltonian cycle `H` shifted by `shift` and optionally reversed:
reindexes `cyclicVertexEquiv H hH` along `((finRotate _ ^ shift).trans (if rev then Fin.revPerm
else Equiv.refl _)).symm`. -/
@[expose]
def cycleVertAt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) (rev : Bool) (shift : ℕ) :
    Fin (Fintype.card V) ≃ V :=
  ((finRotate (Fintype.card V) ^ shift).trans
    (if rev then Fin.revPerm else Equiv.refl _)).symm.trans (cyclicVertexEquiv H hH)

/-- Definitional evaluation of `cycleVertAt`. -/
theorem cycleVertAt_apply {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) (rev : Bool) (shift : ℕ)
    (i : Fin (Fintype.card V)) :
    cycleVertAt H hH rev shift i =
      cyclicVertexEquiv H hH
        (((finRotate (Fintype.card V) ^ shift).trans
          (if rev then Fin.revPerm else Equiv.refl _)).symm i) :=
  rfl

private theorem rev_finRotate_symm_eq_finRotate_rev (m : ℕ) (x : Fin m) :
    Fin.rev ((finRotate m).symm x) = finRotate m (Fin.rev x) := by
  rcases m with _ | m
  · exact Fin.elim0 x
  · rw [finRotate_symm_apply, Fin.rev_finRotate_symm]

private theorem rev_finRotate_eq_symm_rev (m : ℕ) (x : Fin m) :
    Fin.rev (finRotate m x) = (finRotate m).symm (Fin.rev x) := by
  have h := rev_finRotate_symm_eq_finRotate_rev m (finRotate m x)
  rw [Equiv.symm_apply_apply] at h
  exact ((Equiv.symm_apply_eq (finRotate m)).mpr h).symm

private theorem finRotate_pow_mul_symm (m shift : ℕ) :
    (finRotate m ^ shift) * (finRotate m).symm = (finRotate m).symm * (finRotate m ^ shift) := by
  have hcomm : Commute (finRotate m) (finRotate m ^ shift) := Commute.pow_right rfl shift
  exact (hcomm.inv_left).symm

private theorem dihedral_conj_finRotate (m : ℕ) (rev : Bool) (shift : ℕ) (i : Fin m) :
    ((finRotate m ^ shift).trans (if rev then Fin.revPerm else Equiv.refl _)).symm
        (finRotate m i) =
      (if rev then (finRotate m).symm else finRotate m)
        (((finRotate m ^ shift).trans
          (if rev then Fin.revPerm else Equiv.refl _)).symm i) := by
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.trans_refl]
    rw [Equiv.symm_apply_eq]
    change (finRotate m) i = (finRotate m ^ shift) ((finRotate m) ((finRotate m ^ shift).symm i))
    rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply,
      Equiv.apply_symm_apply]
  · simp only [↓reduceIte, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    rw [rev_finRotate_eq_symm_rev m i, Equiv.symm_apply_eq]
    change (finRotate m).symm (Fin.rev i) =
      (finRotate m ^ shift) ((finRotate m).symm ((finRotate m ^ shift).symm (Fin.rev i)))
    rw [← Equiv.Perm.mul_apply, finRotate_pow_mul_symm, Equiv.Perm.mul_apply,
      Equiv.apply_symm_apply]

private theorem dihedral_conj_finRotate_symm (m : ℕ) (rev : Bool) (shift : ℕ) (i : Fin m) :
    ((finRotate m ^ shift).trans (if rev then Fin.revPerm else Equiv.refl _)).symm
        ((finRotate m).symm i) =
      (if rev then finRotate m else (finRotate m).symm)
        (((finRotate m ^ shift).trans
          (if rev then Fin.revPerm else Equiv.refl _)).symm i) := by
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.trans_refl]
    rw [Equiv.symm_apply_eq]
    change (finRotate m).symm i =
      (finRotate m ^ shift) ((finRotate m).symm ((finRotate m ^ shift).symm i))
    rw [← Equiv.Perm.mul_apply, finRotate_pow_mul_symm, Equiv.Perm.mul_apply,
      Equiv.apply_symm_apply]
  · simp only [↓reduceIte, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    rw [rev_finRotate_symm_eq_finRotate_rev m i, Equiv.symm_apply_eq]
    change (finRotate m) (Fin.rev i) =
      (finRotate m ^ shift) ((finRotate m) ((finRotate m ^ shift).symm (Fin.rev i)))
    rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply,
      Equiv.apply_symm_apply]

/-- Adjacent positions along `cycleVertAt` are adjacent in `G`. -/
theorem adj_cycleVertAt_finRotate {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (rev : Bool) (shift : ℕ) (i : Fin (Fintype.card V)) :
    G.Adj (cycleVertAt H hH rev shift i)
      (cycleVertAt H hH rev shift (finRotate (Fintype.card V) i)) := by
  simp only [cycleVertAt_apply, dihedral_conj_finRotate]
  cases rev
  · exact adj_cyclicVertexEquiv_finRotate H hH _
  · exact adj_cyclicVertexEquiv_symm_finRotate H hH _

/-- Two Hamiltonian cycles `H₁ : G.Walk v₁ v₁` and `H₂ : G.Walk v₂ v₂` in `G` are related by a
**single flip** if there exist a cut index `k` (`2 ≤ k`, `k + 2 ≤ Fintype.card V`) and dihedral
reparameterizations `(rev₁, s₁)` of `H₁` and `(rev₂, s₂)` of `H₂` such that the vertex sequence of
`H₂` is obtained from that of `H₁` by applying `flipPerm (Fintype.card V) k` (reversing the suffix
`v_k, ..., v_{m-1}` while fixing `v_0, ..., v_{k-1}`). -/
def IsSingleFlip {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₁ v₂ : V} (H₁ : G.Walk v₁ v₁) (hH₁ : H₁.IsHamiltonianCycle)
    (H₂ : G.Walk v₂ v₂) (hH₂ : H₂.IsHamiltonianCycle) : Prop :=
  ∃ (k : ℕ) (rev₁ rev₂ : Bool) (s₁ s₂ : ℕ),
    2 ≤ k ∧ k + 2 ≤ Fintype.card V ∧
      ∀ i : Fin (Fintype.card V),
        cycleVertAt H₂ hH₂ rev₂ s₂ i = cycleVertAt H₁ hH₁ rev₁ s₁ (flipPerm (Fintype.card V) k i)

/-- Definitional characterization of `IsSingleFlip`. -/
theorem isSingleFlip_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₁ v₂ : V} (H₁ : G.Walk v₁ v₁) (hH₁ : H₁.IsHamiltonianCycle)
    (H₂ : G.Walk v₂ v₂) (hH₂ : H₂.IsHamiltonianCycle) :
    IsSingleFlip H₁ hH₁ H₂ hH₂ ↔
      ∃ (k : ℕ) (rev₁ rev₂ : Bool) (s₁ s₂ : ℕ),
        2 ≤ k ∧ k + 2 ≤ Fintype.card V ∧
          ∀ i : Fin (Fintype.card V),
            cycleVertAt H₂ hH₂ rev₂ s₂ i =
              cycleVertAt H₁ hH₁ rev₁ s₁ (flipPerm (Fintype.card V) k i) :=
  Iff.rfl

/-- Symmetry of the single-flip relation on Hamiltonian cycles. -/
theorem IsSingleFlip.symm {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₁ v₂ : V} {H₁ : G.Walk v₁ v₁} {hH₁ : H₁.IsHamiltonianCycle}
    {H₂ : G.Walk v₂ v₂} {hH₂ : H₂.IsHamiltonianCycle}
    (h : IsSingleFlip H₁ hH₁ H₂ hH₂) :
    IsSingleFlip H₂ hH₂ H₁ hH₁ := by
  rcases h with ⟨k, rev₁, rev₂, s₁, s₂, hk_lo, hk_hi, hfun⟩
  refine ⟨k, rev₂, rev₁, s₂, s₁, hk_lo, hk_hi, fun i ↦ ?_⟩
  rw [hfun (flipPerm (Fintype.card V) k i), flipPerm_apply_apply]

end SingleFlipRelation

section GraphBridge

private theorem chordPartner_cycleVertAt_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (rev : Bool) (shift : ℕ) (i : Fin (Fintype.card V)) (w : V) :
    (chordPartner G hreg H hH).val (cycleVertAt H hH rev shift i) = w ↔
      G.Adj (cycleVertAt H hH rev shift i) w ∧
      w ≠ cycleVertAt H hH rev shift (finRotate _ i) ∧
      w ≠ cycleVertAt H hH rev shift ((finRotate _).symm i) := by
  simp only [cycleVertAt_apply, chordPartner_val_eq_iff, dihedral_conj_finRotate,
    dihedral_conj_finRotate_symm, Equiv.symm_apply_apply]
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun ⟨hadj, h1, h2⟩ ↦ ⟨hadj, h2, h1⟩, fun ⟨hadj, h1, h2⟩ ↦ ⟨hadj, h2, h1⟩⟩

private theorem finCongr_finRotate_val {a b : ℕ} (h : a = b) (i : Fin a) :
    finCongr h (finRotate a i) = finRotate b (finCongr h i) := by
  subst h; rfl

private theorem finCongr_finRotate_symm_val {a b : ℕ} (h : a = b) (i : Fin a) :
    finCongr h ((finRotate a).symm i) = (finRotate b).symm (finCongr h i) := by
  subst h; rfl

private theorem isDihedralEquiv_congr_cycleVertAt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) (rev : Bool) (shift : ℕ) :
    IsDihedralEquiv (chordMatching G hreg H hH n hn)
      (PerfectMatching.congr ((cycleVertAt H hH rev shift).symm.trans (finCongr hn))
        (chordPartner G hreg H hH)) := by
  let e : Fin (2 * n) ≃ Fin (2 * n) :=
    (finRotate (2 * n) ^ shift).trans (if rev then Fin.revPerm else Equiv.refl _)
  have he_eq : ((cycleVertAt H hH rev shift).symm.trans (finCongr hn)) =
      ((cyclicVertexEquiv H hH).symm.trans (finCongr hn)).trans e := by
    ext v
    simp only [Equiv.trans_apply, finCongr_apply, cycleVertAt, Equiv.symm_trans_apply,
      Equiv.symm_symm, Fin.val_cast]
    by_cases hm : 0 < 2 * n
    · have hne1 : NeZero (2 * n) := ⟨hm.ne'⟩
      have hne2 : NeZero (Fintype.card V) := ⟨by omega⟩
      cases rev <;> simp [e, Fin.revPerm_apply, Fin.rev, finRotate_pow_apply, hn]
    · have h0 : Fintype.card V = 0 := by omega
      exact Fin.elim0 (Fin.cast h0 ((cyclicVertexEquiv H hH).symm v))
  refine ⟨rev, shift, ?_⟩
  rw [he_eq, ← PerfectMatching.congr_trans]
  congr 1
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rw [PerfectMatching.congr_val_apply]
  set f : V ≃ Fin (2 * n) := (cyclicVertexEquiv H hH).symm.trans (finCongr hn)
  have hf_symm (x : Fin (2 * n)) : f.symm x = cyclicVertexEquiv H hH (finCongr hn.symm x) := rfl
  have hcp := (chordPartner_val_eq_iff G hreg H hH (f.symm i)
    ((chordPartner G hreg H hH).val (f.symm i))).mp rfl
  rcases hcp with ⟨hadj, h1, h2⟩
  symm
  rw [chordMatching_val_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rwa [← hf_symm, ← hf_symm, Equiv.symm_apply_apply]
  · intro h
    apply h1
    have h' := congrArg f.symm h
    rw [Equiv.symm_apply_apply] at h'
    rw [h', hf_symm (finRotate (2 * n) i), finCongr_finRotate_val hn.symm i]
    congr 2
    rw [hf_symm i, Equiv.symm_apply_apply]
  · intro h
    apply h2
    have h' := congrArg f.symm h
    rw [Equiv.symm_apply_apply] at h'
    rw [h', hf_symm ((finRotate (2 * n)).symm i), finCongr_finRotate_symm_val hn.symm i]
    congr 2
    rw [hf_symm i, Equiv.symm_apply_apply]

private theorem chordMatching_isSingleFlip_bridge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v₁ v₂ : V} (H₁ : G.Walk v₁ v₁) (hH₁ : H₁.IsHamiltonianCycle)
    (H₂ : G.Walk v₂ v₂) (hH₂ : H₂.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n)
    (k : ℕ) (rev₁ rev₂ : Bool) (s₁ s₂ : ℕ) (hk_lo : 2 ≤ k) (hk_hi : k + 2 ≤ Fintype.card V)
    (hfun : ∀ i : Fin (Fintype.card V),
      cycleVertAt H₂ hH₂ rev₂ s₂ i = cycleVertAt H₁ hH₁ rev₁ s₁ (flipPerm (Fintype.card V) k i)) :
    let M₁' := PerfectMatching.congr
      ((cycleVertAt H₁ hH₁ rev₁ s₁).symm.trans (finCongr hn)) (chordPartner G hreg H₁ hH₁)
    let M₂' := PerfectMatching.congr
      ((cycleVertAt H₂ hH₂ rev₂ s₂).symm.trans (finCongr hn)) (chordPartner G hreg H₂ hH₂)
    ∃ (hadj : HasAdjacentInterlacingChords M₁' k), M₂' = singleFlipMatching M₁' k hadj := by
  intro M₁' M₂'
  have hm : 0 < Fintype.card V := by omega
  have h2n : 0 < 2 * n := by omega
  have h2n_ne : NeZero (2 * n) := ⟨h2n.ne'⟩
  have hm_ne : NeZero (Fintype.card V) := ⟨hm.ne'⟩
  have hk_2n : k + 2 ≤ 2 * n := by omega
  let e₁ : Fin (2 * n) ≃ V := (finCongr hn.symm).trans (cycleVertAt H₁ hH₁ rev₁ s₁)
  let e₂ : Fin (2 * n) ≃ V := (finCongr hn.symm).trans (cycleVertAt H₂ hH₂ rev₂ s₂)
  have he2_eq : ∀ i : Fin (2 * n), e₂ i = e₁ (flipPerm (2 * n) k i) := by
    intro i
    simp only [e₁, e₂, Equiv.trans_apply]
    rw [hfun]
    congr 1
    by_cases hilt : i.val < k
    · have h1 : (finCongr hn.symm i).val < k := by simpa using hilt
      rw [flipPerm_apply_of_lt hilt, flipPerm_apply_of_lt h1]
    · have h1 : k ≤ (finCongr hn.symm i).val := by simpa using not_lt.mp hilt
      rw [flipPerm_apply_of_le (not_lt.mp hilt), flipPerm_apply_of_le h1]
      apply Fin.ext; dsimp; omega
  have hadj_H₂ : ∀ i : Fin (2 * n), G.Adj (e₂ i) (e₂ (finRotate (2 * n) i)) := by
    intro i
    have h := adj_cycleVertAt_finRotate H₂ hH₂ rev₂ s₂ (finCongr hn.symm i)
    rwa [← finCongr_finRotate_val hn.symm i] at h
  have hadj_H₁ : ∀ i : Fin (2 * n), G.Adj (e₁ i) (e₁ (finRotate (2 * n) i)) := by
    intro i
    have h := adj_cycleVertAt_finRotate H₁ hH₁ rev₁ s₁ (finCongr hn.symm i)
    rwa [← finCongr_finRotate_val hn.symm i] at h
  have hM₁_iff : ∀ i j : Fin (2 * n),
      M₁'.val i = j ↔
        G.Adj (e₁ i) (e₁ j) ∧ j ≠ finRotate (2 * n) i ∧ j ≠ (finRotate (2 * n)).symm i := by
    intro i j
    have h1 : M₁'.val i = (e₁.symm) ((chordPartner G hreg H₁ hH₁).val (e₁ i)) := by
      simp only [M₁', PerfectMatching.congr_val_apply]
      rfl
    rw [h1, e₁.symm_apply_eq]
    have he₁i : e₁ i = cycleVertAt H₁ hH₁ rev₁ s₁ (finCongr hn.symm i) := rfl
    have hcyc := chordPartner_cycleVertAt_eq_iff hreg H₁ hH₁ rev₁ s₁ (finCongr hn.symm i) (e₁ j)
    rw [← he₁i] at hcyc
    rw [hcyc]
    have hf1 : cycleVertAt H₁ hH₁ rev₁ s₁ (finRotate (Fintype.card V) (finCongr hn.symm i)) =
        e₁ (finRotate (2 * n) i) := by
      simp only [e₁, Equiv.trans_apply]
      congr 1
      exact (finCongr_finRotate_val hn.symm i).symm
    have hf2 : cycleVertAt H₁ hH₁ rev₁ s₁
        ((finRotate (Fintype.card V)).symm (finCongr hn.symm i)) =
        e₁ ((finRotate (2 * n)).symm i) := by
      simp only [e₁, Equiv.trans_apply]
      congr 1
      exact (finCongr_finRotate_symm_val hn.symm i).symm
    rw [hf1, hf2, e₁.injective.ne_iff, e₁.injective.ne_iff]
  have hM₂_iff : ∀ i j : Fin (2 * n),
      M₂'.val i = j ↔
        G.Adj (e₂ i) (e₂ j) ∧ j ≠ finRotate (2 * n) i ∧ j ≠ (finRotate (2 * n)).symm i := by
    intro i j
    have h1 : M₂'.val i = (e₂.symm) ((chordPartner G hreg H₂ hH₂).val (e₂ i)) := by
      simp only [M₂', PerfectMatching.congr_val_apply]
      rfl
    rw [h1, e₂.symm_apply_eq]
    have he₂i : e₂ i = cycleVertAt H₂ hH₂ rev₂ s₂ (finCongr hn.symm i) := rfl
    have hcyc := chordPartner_cycleVertAt_eq_iff hreg H₂ hH₂ rev₂ s₂ (finCongr hn.symm i) (e₂ j)
    rw [← he₂i] at hcyc
    rw [hcyc]
    have hf1 : cycleVertAt H₂ hH₂ rev₂ s₂ (finRotate (Fintype.card V) (finCongr hn.symm i)) =
        e₂ (finRotate (2 * n) i) := by
      simp only [e₂, Equiv.trans_apply]
      congr 1
      exact (finCongr_finRotate_val hn.symm i).symm
    have hf2 : cycleVertAt H₂ hH₂ rev₂ s₂
        ((finRotate (Fintype.card V)).symm (finCongr hn.symm i)) =
        e₂ ((finRotate (2 * n)).symm i) := by
      simp only [e₂, Equiv.trans_apply]
      congr 1
      exact (finCongr_finRotate_symm_val hn.symm i).symm
    rw [hf1, hf2, e₂.injective.ne_iff, e₂.injective.ne_iff]
  have h1_val : (1 : Fin (2 * n)).val = 1 := by
    have h1lt : 1 < 2 * n := by omega
    exact Fin.val_one' (2 * n) ▸ Nat.mod_eq_of_lt h1lt
  have hfinRotate_val : ∀ x : Fin (2 * n),
      (finRotate (2 * n) x).val = (x.val + 1) % (2 * n) := by
    intro x
    simp only [finRotate_apply, Fin.add_def]
    rw [h1_val]
  have h0k : M₁'.val ⟨0, h2n⟩ = ⟨k, by omega⟩ := by
    rw [hM₁_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h := hadj_H₂ ⟨2 * n - 1, by omega⟩
      have hrot : finRotate (2 * n) ⟨2 * n - 1, by omega⟩ = ⟨0, h2n⟩ := by
        apply Fin.ext; rw [hfinRotate_val]; dsimp
        rw [show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
      rw [hrot, he2_eq, he2_eq, flipPerm_apply_of_le (by dsimp; omega),
        flipPerm_apply_of_lt (by dsimp; omega)] at h
      have hk_eq : (⟨2 * n - 1 + k - (2 * n - 1), by omega⟩ : Fin (2 * n)) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hk_eq] at h
      exact h.symm
    · intro h
      have hv := congrArg Fin.val h
      rw [hfinRotate_val] at hv
      dsimp at hv
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * n)] at hv
      omega
    · intro h
      have h' := congrArg (finRotate (2 * n)) h
      rw [Equiv.apply_symm_apply] at h'
      have hv := congrArg Fin.val h'
      rw [hfinRotate_val] at hv
      dsimp at hv
      rw [Nat.mod_eq_of_lt (by omega : k + 1 < 2 * n)] at hv
      omega
  have hk1_last : M₁'.val ⟨k - 1, by omega⟩ = ⟨2 * n - 1, by omega⟩ := by
    rw [hM₁_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h := hadj_H₂ ⟨k - 1, by omega⟩
      have hrot : finRotate (2 * n) ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ := by
        apply Fin.ext; rw [hfinRotate_val]; dsimp
        rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega : k < 2 * n)]
      rw [hrot, he2_eq, he2_eq, flipPerm_apply_of_lt (by dsimp; omega),
        flipPerm_apply_of_le (le_refl k)] at h
      have hlast_eq : (⟨2 * n - 1 + k - k, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hlast_eq] at h
      exact h
    · intro h
      have hv := congrArg Fin.val h
      rw [hfinRotate_val] at hv
      dsimp at hv
      rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega : k < 2 * n)] at hv
      omega
    · intro h
      have h' := congrArg (finRotate (2 * n)) h
      rw [Equiv.apply_symm_apply] at h'
      have hv := congrArg Fin.val h'
      rw [hfinRotate_val] at hv
      dsimp at hv
      rw [show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self] at hv
      omega
  have hadj_chords : HasAdjacentInterlacingChords M₁' k :=
    HasAdjacentInterlacingChords.mk hk_lo hk_2n h0k hk1_last
  refine ⟨hadj_chords, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro i
  set j := (singleFlipMatching M₁' k hadj_chords).val i
  change M₂'.val i = j
  rw [hM₂_iff]
  have hi_ne : j ≠ i := (singleFlipMatching M₁' k hadj_chords).apply_ne i
  have hfinRotate_symm_val : ∀ x : Fin (2 * n), 0 < x.val →
      ((finRotate (2 * n)).symm x).val = x.val - 1 := by
    intro x hx
    have hrot : (finRotate (2 * n)).symm x = ⟨x.val - 1, by omega⟩ := by
      rw [Equiv.symm_apply_eq]; apply Fin.ext
      rw [hfinRotate_val, show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt x.isLt]
    exact congrArg Fin.val hrot
  have hadj_ij : G.Adj (e₂ i) (e₂ j) := by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, h2n⟩ := Fin.ext hi0
      have hj_eq : j = ⟨k, by omega⟩ := by
        dsimp only [j]; rw [hi_eq]; exact singleFlipMatching_val_zero M₁' k hadj_chords
      rw [hi_eq, hj_eq, he2_eq, he2_eq, flipPerm_apply_of_lt (by dsimp; omega),
        flipPerm_apply_of_le (le_refl k)]
      have hrot_last : (⟨2 * n - 1 + k - k, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 := hadj_H₁ ⟨2 * n - 1, by omega⟩
      have hrot : finRotate (2 * n) ⟨2 * n - 1, by omega⟩ = ⟨0, h2n⟩ := by
        apply Fin.ext; rw [hfinRotate_val]; dsimp
        rw [show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
      rw [hrot] at h2
      rw [hrot_last]
      exact h2.symm
    · by_cases hik : i.val = k
      · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hik
        have hj_eq : j = ⟨0, h2n⟩ := by
          dsimp only [j]; rw [hi_eq]; exact singleFlipMatching_val_k M₁' k hadj_chords
        rw [hi_eq, hj_eq, he2_eq, he2_eq, flipPerm_apply_of_le (le_refl k),
          flipPerm_apply_of_lt (by dsimp; omega)]
        have hrot_last : (⟨2 * n - 1 + k - k, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 := hadj_H₁ ⟨2 * n - 1, by omega⟩
        have hrot : finRotate (2 * n) ⟨2 * n - 1, by omega⟩ = ⟨0, h2n⟩ := by
          apply Fin.ext; rw [hfinRotate_val]; dsimp
          rw [show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
        rw [hrot] at h2
        rw [hrot_last]
        exact h2
      · by_cases hik1 : i.val = k - 1
        · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext hik1
          have hj_eq : j = ⟨2 * n - 1, by omega⟩ :=
            (congrArg (singleFlipMatching M₁' k hadj_chords).val hi_eq).trans
              (singleFlipMatching_val_k_sub_one M₁' k hadj_chords)
          rw [hi_eq, hj_eq, he2_eq, he2_eq, flipPerm_apply_of_lt (by dsimp; omega),
            flipPerm_apply_of_le (by dsimp; omega)]
          have hrot_k : (⟨2 * n - 1 + k - (2 * n - 1), by omega⟩ : Fin (2 * n)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 := hadj_H₁ ⟨k - 1, by omega⟩
          have hrot : finRotate (2 * n) ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ := by
            apply Fin.ext; rw [hfinRotate_val]; dsimp
            rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega : k < 2 * n)]
          rw [hrot] at h2
          rw [hrot_k]
          exact h2
        · by_cases hilast : i.val = 2 * n - 1
          · have hi_eq : i = ⟨2 * n - 1, by omega⟩ := Fin.ext hilast
            have hj_eq : j = ⟨k - 1, by omega⟩ :=
              (congrArg (singleFlipMatching M₁' k hadj_chords).val hi_eq).trans
                (singleFlipMatching_val_last M₁' k hadj_chords)
            rw [hi_eq, hj_eq, he2_eq, he2_eq, flipPerm_apply_of_le (by dsimp; omega),
              flipPerm_apply_of_lt (by dsimp; omega)]
            have hrot_k : (⟨2 * n - 1 + k - (2 * n - 1), by omega⟩ : Fin (2 * n)) =
                ⟨k, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have h2 := hadj_H₁ ⟨k - 1, by omega⟩
            have hrot : finRotate (2 * n) ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ := by
              apply Fin.ext; rw [hfinRotate_val]; dsimp
              rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega : k < 2 * n)]
            rw [hrot] at h2
            rw [hrot_k]
            exact h2.symm
          · have hj_eq : j = flipPerm (2 * n) k (M₁'.val (flipPerm (2 * n) k i)) :=
              singleFlipMatching_val_of_mem_interior M₁' k hadj_chords hi0 hik1 hik hilast
            rw [he2_eq, he2_eq, hj_eq, flipPerm_apply_apply]
            exact ((hM₁_iff (flipPerm (2 * n) k i) (M₁'.val (flipPerm (2 * n) k i))).mp rfl).1
  refine ⟨hadj_ij, ?_, ?_⟩
  · by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, h2n⟩ := Fin.ext hi0
      intro hj_rot
      have hj_val : j = ⟨k, by omega⟩ :=
        (congrArg (singleFlipMatching M₁' k hadj_chords).val hi_eq).trans
          (singleFlipMatching_val_zero M₁' k hadj_chords)
      have hv := congrArg Fin.val (hj_val.symm.trans hj_rot)
      rw [hfinRotate_val, hi0, Nat.zero_add] at hv
      dsimp at hv
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * n)] at hv
      omega
    · by_cases hik : i.val = k
      · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hik
        intro hj_rot
        have hj_val : j = ⟨0, h2n⟩ :=
          (congrArg (singleFlipMatching M₁' k hadj_chords).val hi_eq).trans
            (singleFlipMatching_val_k M₁' k hadj_chords)
        have hv := congrArg Fin.val (hj_val.symm.trans hj_rot)
        rw [hfinRotate_val, hik] at hv
        dsimp at hv
        rw [Nat.mod_eq_of_lt (by omega : k + 1 < 2 * n)] at hv
        omega
      · by_cases hik1 : i.val = k - 1
        · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext hik1
          intro hj_rot
          have hj_val : j = ⟨2 * n - 1, by omega⟩ :=
            (congrArg (singleFlipMatching M₁' k hadj_chords).val hi_eq).trans
              (singleFlipMatching_val_k_sub_one M₁' k hadj_chords)
          have hv := congrArg Fin.val (hj_val.symm.trans hj_rot)
          rw [hfinRotate_val, hik1] at hv
          dsimp at hv
          rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega : k < 2 * n)] at hv
          omega
        · by_cases hilast : i.val = 2 * n - 1
          · have hi_eq : i = ⟨2 * n - 1, by omega⟩ := Fin.ext hilast
            intro hj_rot
            have hj_val : j = ⟨k - 1, by omega⟩ :=
              (congrArg (singleFlipMatching M₁' k hadj_chords).val hi_eq).trans
                (singleFlipMatching_val_last M₁' k hadj_chords)
            have hv := congrArg Fin.val (hj_val.symm.trans hj_rot)
            rw [hfinRotate_val, hilast] at hv
            dsimp at hv
            rw [show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self] at hv
            omega
          · intro hj_rot
            have hj_eq : j = flipPerm (2 * n) k (M₁'.val (flipPerm (2 * n) k i)) :=
              singleFlipMatching_val_of_mem_interior M₁' k hadj_chords hi0 hik1 hik hilast
            have hm1 := ((hM₁_iff (flipPerm (2 * n) k i)
              (M₁'.val (flipPerm (2 * n) k i))).mp rfl).2
            rw [hj_rot] at hj_eq
            have hinv : M₁'.val (flipPerm (2 * n) k i) =
                flipPerm (2 * n) k (finRotate (2 * n) i) := by
              have h := congrArg (flipPerm (2 * n) k) hj_eq.symm
              simpa only [flipPerm_apply_apply] using h
            have hival : (finRotate (2 * n) i).val = i.val + 1 := by
              rw [hfinRotate_val, Nat.mod_eq_of_lt (by omega : i.val + 1 < 2 * n)]
            by_cases hilt : i.val < k
            · have hilt1 : (finRotate (2 * n) i).val < k := by rw [hival]; omega
              have hτi : flipPerm (2 * n) k i = i := flipPerm_apply_of_lt hilt
              have hτr : flipPerm (2 * n) k (finRotate (2 * n) i) = finRotate (2 * n) i :=
                flipPerm_apply_of_lt hilt1
              rw [hτi, hτr] at hinv
              exact hm1.1 (by simpa [hτi] using hinv)
            · have hile : k ≤ i.val := not_lt.mp hilt
              have hτi : flipPerm (2 * n) k i = ⟨2 * n - 1 + k - i.val, by omega⟩ :=
                flipPerm_apply_of_le hile
              have hle1 : k ≤ (finRotate (2 * n) i).val := by rw [hival]; omega
              have hτr : flipPerm (2 * n) k (finRotate (2 * n) i) =
                  (finRotate (2 * n)).symm (flipPerm (2 * n) k i) := by
                rw [flipPerm_apply_of_le hle1, hτi, Equiv.eq_symm_apply]
                apply Fin.ext
                rw [hfinRotate_val]
                dsimp
                rw [hival, show 2 * n - 1 + k - (i.val + 1) + 1 = 2 * n - 1 + k - i.val by omega,
                  Nat.mod_eq_of_lt (by omega : 2 * n - 1 + k - i.val < 2 * n)]
              rw [hτr] at hinv
              exact hm1.2 hinv
  · by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, h2n⟩ := Fin.ext hi0
      intro hj_rot
      have hj_val : j = ⟨k, by omega⟩ :=
        (congrArg (singleFlipMatching M₁' k hadj_chords).val hi_eq).trans
          (singleFlipMatching_val_zero M₁' k hadj_chords)
      have h' := congrArg (finRotate (2 * n)) (hj_val.symm.trans hj_rot)
      rw [Equiv.apply_symm_apply] at h'
      have hv := (congrArg Fin.val h').trans hi0
      rw [hfinRotate_val] at hv
      dsimp at hv
      rw [Nat.mod_eq_of_lt (by omega : k + 1 < 2 * n)] at hv
      omega
    · by_cases hik : i.val = k
      · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hik
        intro hj_rot
        have hj_val : j = ⟨0, h2n⟩ :=
          (congrArg (singleFlipMatching M₁' k hadj_chords).val hi_eq).trans
            (singleFlipMatching_val_k M₁' k hadj_chords)
        have h' := congrArg (finRotate (2 * n)) (hj_val.symm.trans hj_rot)
        rw [Equiv.apply_symm_apply] at h'
        have hv := (congrArg Fin.val h').trans hik
        rw [hfinRotate_val] at hv
        dsimp at hv
        rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * n)] at hv
        omega
      · by_cases hik1 : i.val = k - 1
        · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext hik1
          intro hj_rot
          have hj_val : j = ⟨2 * n - 1, by omega⟩ :=
            (congrArg (singleFlipMatching M₁' k hadj_chords).val hi_eq).trans
              (singleFlipMatching_val_k_sub_one M₁' k hadj_chords)
          have h' := congrArg (finRotate (2 * n)) (hj_val.symm.trans hj_rot)
          rw [Equiv.apply_symm_apply] at h'
          have hv := (congrArg Fin.val h').trans hik1
          rw [hfinRotate_val] at hv
          dsimp at hv
          rw [show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self] at hv
          omega
        · by_cases hilast : i.val = 2 * n - 1
          · have hi_eq : i = ⟨2 * n - 1, by omega⟩ := Fin.ext hilast
            intro hj_rot
            have hj_val : j = ⟨k - 1, by omega⟩ :=
              (congrArg (singleFlipMatching M₁' k hadj_chords).val hi_eq).trans
                (singleFlipMatching_val_last M₁' k hadj_chords)
            have h' := congrArg (finRotate (2 * n)) (hj_val.symm.trans hj_rot)
            rw [Equiv.apply_symm_apply] at h'
            have hv := (congrArg Fin.val h').trans hilast
            rw [hfinRotate_val] at hv
            dsimp at hv
            rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega : k < 2 * n)] at hv
            omega
          · intro hj_rot
            have hj_eq : j = flipPerm (2 * n) k (M₁'.val (flipPerm (2 * n) k i)) :=
              singleFlipMatching_val_of_mem_interior M₁' k hadj_chords hi0 hik1 hik hilast
            have hm1 := ((hM₁_iff (flipPerm (2 * n) k i)
              (M₁'.val (flipPerm (2 * n) k i))).mp rfl).2
            rw [hj_rot] at hj_eq
            have hinv : M₁'.val (flipPerm (2 * n) k i) =
                flipPerm (2 * n) k ((finRotate (2 * n)).symm i) := by
              have h := congrArg (flipPerm (2 * n) k) hj_eq.symm
              simpa only [flipPerm_apply_apply] using h
            have hsymm_val : ((finRotate (2 * n)).symm i).val = i.val - 1 :=
              hfinRotate_symm_val i (Nat.pos_of_ne_zero hi0)
            by_cases hilt : i.val < k
            · have hilt1 : ((finRotate (2 * n)).symm i).val < k := by rw [hsymm_val]; omega
              have hτi : flipPerm (2 * n) k i = i := flipPerm_apply_of_lt hilt
              have hτr : flipPerm (2 * n) k ((finRotate (2 * n)).symm i) =
                  (finRotate (2 * n)).symm i := flipPerm_apply_of_lt hilt1
              rw [hτi, hτr] at hinv
              exact hm1.2 (by simpa [hτi] using hinv)
            · have hile : k ≤ i.val := not_lt.mp hilt
              have hτi : flipPerm (2 * n) k i = ⟨2 * n - 1 + k - i.val, by omega⟩ :=
                flipPerm_apply_of_le hile
              have hle1 : k ≤ ((finRotate (2 * n)).symm i).val := by rw [hsymm_val]; omega
              have hτr : flipPerm (2 * n) k ((finRotate (2 * n)).symm i) =
                  finRotate (2 * n) (flipPerm (2 * n) k i) := by
                rw [flipPerm_apply_of_le hle1, hτi]
                apply Fin.ext
                rw [hfinRotate_val]
                dsimp
                rw [hsymm_val,
                  show 2 * n - 1 + k - i.val + 1 = 2 * n - 1 + k - (i.val - 1) by omega,
                  Nat.mod_eq_of_lt (by omega : 2 * n - 1 + k - (i.val - 1) < 2 * n)]
              rw [hτr] at hinv
              exact hm1.1 hinv

end GraphBridge

section MainTheorem

/-- **Main Theorem of Section 4**: Changing the Hamiltonian cycle of a Gauss diagram `(G, H₁)` to
`H₂` by applying a single flip preserves planar realizability. -/
theorem isRealizable_of_isSingleFlip {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v₁ v₂ : V} (H₁ : G.Walk v₁ v₁) (hH₁ : H₁.IsHamiltonianCycle)
    (H₂ : G.Walk v₂ v₂) (hH₂ : H₂.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n)
    (hflip : IsSingleFlip H₁ hH₁ H₂ hH₂)
    (hreal : IsRealizable G hreg H₁ hH₁ n hn) :
    IsRealizable G hreg H₂ hH₂ n hn := by
  rcases hflip with ⟨k, rev₁, rev₂, s₁, s₂, hk_lo, hk_hi, hfun⟩
  let M₁' := PerfectMatching.congr
    ((cycleVertAt H₁ hH₁ rev₁ s₁).symm.trans (finCongr hn)) (chordPartner G hreg H₁ hH₁)
  let M₂' := PerfectMatching.congr
    ((cycleVertAt H₂ hH₂ rev₂ s₂).symm.trans (finCongr hn)) (chordPartner G hreg H₂ hH₂)
  obtain ⟨hadj, hM₂_eq⟩ :=
    chordMatching_isSingleFlip_bridge hreg H₁ hH₁ H₂ hH₂ n hn k rev₁ rev₂ s₁ s₂ hk_lo hk_hi hfun
  have hreal_M₁' : IsRealizableMatching M₁' :=
    (isRealizableMatching_iff_of_dihedralEquiv
      (isDihedralEquiv_congr_cycleVertAt hreg H₁ hH₁ n hn rev₁ s₁)).mp hreal
  have hreal_M₂' : IsRealizableMatching M₂' := by
    change IsRealizableMatching
      (PerfectMatching.congr ((cycleVertAt H₂ hH₂ rev₂ s₂).symm.trans (finCongr hn))
        (chordPartner G hreg H₂ hH₂))
    rw [hM₂_eq]
    exact isRealizableMatching_singleFlipMatching M₁' k hadj hreal_M₁'
  exact (isRealizableMatching_iff_of_dihedralEquiv
    (isDihedralEquiv_congr_cycleVertAt hreg H₂ hH₂ n hn rev₂ s₂)).mpr hreal_M₂'

/-- Bidirectional preservation: if two Hamiltonian cycles in a cubic graph differ by a single flip,
one yields a planar realizable Gauss diagram iff the other does. -/
theorem isRealizable_iff_of_isSingleFlip {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v₁ v₂ : V} (H₁ : G.Walk v₁ v₁) (hH₁ : H₁.IsHamiltonianCycle)
    (H₂ : G.Walk v₂ v₂) (hH₂ : H₂.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n)
    (hflip : IsSingleFlip H₁ hH₁ H₂ hH₂) :
    IsRealizable G hreg H₁ hH₁ n hn ↔ IsRealizable G hreg H₂ hH₂ n hn :=
  ⟨isRealizable_of_isSingleFlip hreg H₁ hH₁ H₂ hH₂ n hn hflip,
   isRealizable_of_isSingleFlip hreg H₂ hH₂ H₁ hH₁ n hn hflip.symm⟩

/-- Section 4 concrete example: the Hamiltonian cycles `hamiltonianCycle2` (producing `5_1`) and
`hamiltonianCycle3` (producing `5_2`) in the 5-Möbius ladder are produced from one another by a
single flip (at cut `k = 5`, reversing vertices `5, 6, 7, 8, 9`). -/
theorem isSingleFlip_hamiltonianCycle2_hamiltonianCycle3 :
    IsSingleFlip hamiltonianCycle2 isHamiltonianCycle_hamiltonianCycle2
      hamiltonianCycle3 isHamiltonianCycle_hamiltonianCycle3 := by
  refine ⟨5, false, false, 0, 0, by decide, by decide, fun i ↦ ?_⟩
  simp only [cycleVertAt_apply, Bool.false_eq_true, ↓reduceIte, pow_zero, Equiv.Perm.one_def,
    Equiv.trans_refl, Equiv.refl_symm, Equiv.refl_apply, cyclicVertexEquiv_apply]
  have hcard : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
  have h3 := hamiltonianCycle3_getVert ⟨i.val, i.isLt.trans_eq hcard⟩
  have hfl := hamiltonianCycle2_getVert (flipPerm 10 5 ⟨i.val, i.isLt.trans_eq hcard⟩)
  change hamiltonianCycle3.getVert (⟨i.val, i.isLt.trans_eq hcard⟩ : Fin 10).val =
    hamiltonianCycle2.getVert (flipPerm 10 5 ⟨i.val, i.isLt.trans_eq hcard⟩).val
  rw [h3, hfl]
  have hk_val : ∀ k : Fin 10,
      ![(0 : Fin 10), 1, 2, 3, 4, 9, 8, 7, 6, 5] k = flipPerm 10 5 k := by
    intro k
    by_cases hk : k.val < 5
    · rw [flipPerm_apply_of_lt hk]
      fin_cases k <;> first | exact rfl | exact absurd hk (by decide)
    · rw [flipPerm_apply_of_le (not_lt.mp hk)]
      fin_cases k <;> first | exact rfl | exact absurd hk (by decide)
  exact hk_val ⟨i.val, i.isLt.trans_eq hcard⟩

end MainTheorem

end Papers.arxiv_2407_09144

