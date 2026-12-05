module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqi Zhao, Andrew C. Doherty, Isaac H.
   Kim, "On the energy barrier of hypergraph product codes", arXiv:2407.20526v1,
   https://arxiv.org/abs/2407.20526v1, DOI: https://doi.org/10.1103/PhysRevLett.134.180601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20526.Defs

/-!
# Energy Barrier Bounds for Quantum LDPC Stabilizers and Equivalent Logicals

This module formalizes Lemma 1 (`\label{lemma:energy_barrier_stabilizer_only}`), Theorem 1
(`\label{thm:energy_barrier_bound_stabilizer}`), and the stabilizer-equivalence remark
from `arXiv:2407.20526`:

* Every stabilizer `s ∈ S` of a `(w_c, w_q)` sparse stabilizer code satisfies
  `Δ(s) ≤ (w_c / 2) * w_q ≤ w_c * w_q`.
* For any logical operator `L ∈ C.centralizer` and stabilizer `s ∈ S`,
  `Δ(L * s) ≤ max (Δ(L)) (w_c * w_q)`.
* Consequently, if `w_c * w_q ≤ Δ(L)` or `w_c * w_q ≤ Δ(L * s)`, then `Δ(L) = Δ(L * s)`.

We prove both the general stabilizer-code version (with total qubit check degree `w_q`) and the
sharper CSS-code version (with separate `X`- and `Z`-column weight bound `w_q`, matching the
block-diagonal parity-check matrix `diag(H_X, H_Z)`).

## Main definitions

* `Papers.«arxiv-2407.20526».IsSparseGenerators`: `(w_c, w_q)` sparsity of a stabilizer
  generator presentation.
* `Papers.«arxiv-2407.20526».IsSparseCSS`: `(w_c, w_q)` sparsity of the CSS parity-check
  matrices `hX` and `hZ`.

## Main results

* `Papers.«arxiv-2407.20526».lemma_energy_barrier_stabilizer_only` (Lemma 1).
* `Papers.«arxiv-2407.20526».thm_energy_barrier_bound_stabilizer` (Theorem 1).
* `Papers.«arxiv-2407.20526».pauliEnergyBarrier_mul_eq_of_le` (stabilizer-equivalence remark).
* `Papers.«arxiv-2407.20526».lemma_energy_barrier_stabilizer_only_css`,
  `Papers.«arxiv-2407.20526».thm_energy_barrier_bound_stabilizer_css`,
  `Papers.«arxiv-2407.20526».pauliEnergyBarrier_mul_eq_of_le_css` (CSS matrix-sparsity versions).
-/

public section

namespace Papers.arxiv_2407_20526

open Finset Matrix
open InformationTheory.Coding
open scoped BigOperators

/-! ### 1. General stabilizer codes with `(w_c, w_q)` sparsity -/

section GeneralStabilizer

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

/-- A stabilizer generator presentation `S` has sparsity parameters `(w_c, w_q)` when every
generator acts on at most `w_c` qubits and every qubit participates in at most `w_q`
generators. -/
def IsSparseGenerators (S : StabilizerGenerators ρ ι) (w_c w_q : ℕ) : Prop :=
  (∀ i : ρ, (S.gen i).weight ≤ w_c) ∧
    (∀ q : ι, #(Finset.univ.filter fun i : ρ ↦ q ∈ (S.gen i).support) ≤ w_q)

/-- Characterization of `IsSparseGenerators`. -/
theorem isSparseGenerators_iff (S : StabilizerGenerators ρ ι) (w_c w_q : ℕ) :
    IsSparseGenerators S w_c w_q ↔
      (∀ i : ρ, (S.gen i).weight ≤ w_c) ∧
        (∀ q : ι, #(Finset.univ.filter fun i : ρ ↦ q ∈ (S.gen i).support) ≤ w_q) :=
  Iff.rfl

/-- Any Pauli operator `P` violates at most `P.weight * w_q` generators when every qubit
belongs to at most `w_q` generator supports. -/
theorem pauliEnergy_le_weight_mul {S : StabilizerGenerators ρ ι} {w_q : ℕ}
    (hwq : ∀ q : ι, #(Finset.univ.filter fun i : ρ ↦ q ∈ (S.gen i).support) ≤ w_q)
    (P : PauliOp ι) :
    pauliEnergy S P ≤ P.weight * w_q := by
  classical
  rw [pauliEnergy_eq_card_not_commute, PauliOp.weight_def]
  have hsub :
      (Finset.univ.filter fun i : ρ ↦ ¬ Commute (S.gen i) P) ⊆
        P.support.biUnion (fun q ↦ Finset.univ.filter fun i : ρ ↦ q ∈ (S.gen i).support) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_biUnion]
    by_contra hnone
    push Not at hnone
    have hdisj : Disjoint (S.gen i).support P.support := by
      rw [Finset.disjoint_right]
      intro q hqP hqG
      exact hnone q hqP (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hqG⟩)
    exact hi.2 (PauliOp.commute_of_disjoint_support hdisj)
  calc #(Finset.univ.filter fun i : ρ ↦ ¬ Commute (S.gen i) P)
      ≤ #(P.support.biUnion fun q ↦ Finset.univ.filter fun i : ρ ↦ q ∈ (S.gen i).support) :=
        Finset.card_le_card hsub
    _ ≤ ∑ q ∈ P.support, #(Finset.univ.filter fun i : ρ ↦ q ∈ (S.gen i).support) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ P.support, w_q := Finset.sum_le_sum fun q _ ↦ hwq q
    _ = P.support.card * w_q := by simp

private lemma list_take_succ_mem_iff {α : Type*} (L : List α) {t : ℕ} (ht : t < L.length) (x : α) :
    x ∈ L.take (t + 1) ↔ x ∈ L.take t ∨ x = L[t] := by
  rw [List.take_succ_eq_append_getElem ht, List.mem_append, List.mem_singleton]

private lemma pauliEnergyBarrier_gen_le_half_mul {S : StabilizerGenerators ρ ι} {w_c w_q : ℕ}
    (hsp : IsSparseGenerators S w_c w_q) (i : ρ) :
    pauliEnergyBarrier S (S.gen i) ≤ (w_c / 2) * w_q := by
  classical
  let g : PauliOp ι := S.gen i
  let L : List ι := g.support.toList
  have hLlen : L.length = g.weight := by
    rw [PauliOp.weight_def]
    exact Finset.length_toList g.support
  have hLmem : ∀ q : ι, q ∈ L ↔ q ∈ g.support := fun q ↦ Finset.mem_toList
  let prefixOp : Fin (L.length + 1) → PauliOp ι := fun t ↦
    ⟨if t.1 = L.length then g.phase else 0,
      fun q ↦ if q ∈ L.take t.1 then g.xVec q else 0,
      fun q ↦ if q ∈ L.take t.1 then g.zVec q else 0⟩
  have hstart : prefixOp 0 = 1 := by
    ext q
    · dsimp only [prefixOp, Fin.val_zero]
      by_cases h0 : 0 = L.length
      · have hsup : g.support = ∅ := by
          rw [← Finset.card_eq_zero, ← PauliOp.weight_def, ← hLlen, ← h0]
        have hsymp : g.symplecticVec = 0 :=
          (PauliOp.weight_eq_zero_iff_symplecticVec_eq_zero g).mp
            (by rw [PauliOp.weight_def, hsup]; rfl)
        have hg1 : g = 1 := S.code.eq_one_of_symplecticVec_eq_zero (S.gen_mem i) hsymp
        simp [h0, hg1]
      · simp [h0]
    · simp [prefixOp]
    · simp [prefixOp]
  have hfinish : prefixOp ⟨L.length, Nat.lt_succ_self L.length⟩ = g := by
    ext q
    · simp [prefixOp]
    · simp only [prefixOp, List.take_length, hLmem]
      by_cases hq : q ∈ g.support
      · simp [hq]
      · rw [PauliOp.mem_support_iff] at hq
        push Not at hq
        simp [hq.1]
    · simp only [prefixOp, List.take_length, hLmem]
      by_cases hq : q ∈ g.support
      · simp [hq]
      · rw [PauliOp.mem_support_iff] at hq
        push Not at hq
        simp [hq.2]
  let r : PauliPath 1 g :=
    { length := L.length
      step := prefixOp
      start_eq := hstart
      finish_eq := hfinish
      step_weight := fun t ↦ by
        rw [pauliOp_weight_inv_mul_eq_hammingDist, hammingDist]
        refine (Finset.card_le_card (t := {L[t.1]}) fun q hq ↦ ?_).trans (by simp)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          PauliOp.symplecticVec_apply, Finset.mem_singleton] at hq ⊢
        by_contra hne
        apply hq
        have hiff : q ∈ L.take (t.1 + 1) ↔ q ∈ L.take t.1 := by
          rw [list_take_succ_mem_iff L t.2]
          simp [hne]
        simp [prefixOp, Fin.val_castSucc, Fin.val_succ, hiff] }
  refine (pauliEnergyBarrier_le_maxEnergy S r).trans ?_
  rw [PauliPath.maxEnergy_le_iff]
  intro t
  have hwt1 : (prefixOp t).weight ≤ t.1 := by
    rw [PauliOp.weight_def]
    have hsub : (prefixOp t).support ⊆ (L.take t.1).toFinset := by
      intro q hq
      rw [List.mem_toFinset]
      rw [PauliOp.mem_support_iff] at hq
      by_contra hnot
      simp [prefixOp, hnot] at hq
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
  have hwt2 : (prefixOp t * g).weight ≤ L.length - t.1 := by
    rw [PauliOp.weight_def]
    have hsub : (prefixOp t * g).support ⊆ (L.drop t.1).toFinset := by
      intro q hq
      rw [List.mem_toFinset]
      rw [PauliOp.mem_support_iff, PauliOp.xVec_mul, PauliOp.zVec_mul, Pi.add_apply,
        Pi.add_apply] at hq
      have hqg : q ∈ g.support := by
        rw [PauliOp.mem_support_iff]
        by_contra hnot
        push Not at hnot
        simp [prefixOp, hnot.1, hnot.2] at hq
      have hqL : q ∈ L := (hLmem q).mpr hqg
      have hnotTake : q ∉ L.take t.1 := by
        intro hmem
        simp only [prefixOp, hmem, ↓reduceIte, zmod2_add_self, ne_eq, not_true_eq_false,
          or_self] at hq
      have hsplit := List.take_append_drop t.1 L
      rw [← hsplit, List.mem_append] at hqL
      exact hqL.resolve_left hnotTake
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
  have he1 : pauliEnergy S (prefixOp t) ≤ t.1 * w_q :=
    (pauliEnergy_le_weight_mul hsp.2 (prefixOp t)).trans (Nat.mul_le_mul_right w_q hwt1)
  have he2 : pauliEnergy S (prefixOp t) ≤ (L.length - t.1) * w_q := by
    have hcent : g ∈ S.code.centralizer := S.code.stabilizer_le_centralizer (S.gen_mem i)
    rw [← pauliEnergy_mul_right_of_mem_centralizer hcent (prefixOp t)]
    exact (pauliEnergy_le_weight_mul hsp.2 (prefixOp t * g)).trans (Nat.mul_le_mul_right w_q hwt2)
  have hlen_le : L.length ≤ w_c := by rw [hLlen]; exact hsp.1 i
  have hmin : min t.1 (L.length - t.1) ≤ w_c / 2 := by omega
  calc pauliEnergy S (r.step t)
      ≤ min (t.1 * w_q) ((L.length - t.1) * w_q) := le_min he1 he2
    _ = min t.1 (L.length - t.1) * w_q := by
        rcases le_total t.1 (L.length - t.1) with h | h
        · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right w_q h)]
        · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right w_q h)]
    _ ≤ (w_c / 2) * w_q := Nat.mul_le_mul_right w_q hmin

/-- Energy barrier of a product `L * P` when `L ∈ S.code.centralizer`:
`Δ(L * P) ≤ max (Δ(L)) (Δ(P))`. -/
theorem pauliEnergyBarrier_mul_le_max_of_mem_centralizer {S : StabilizerGenerators ρ ι}
    {L : PauliOp ι} (hL : L ∈ S.code.centralizer) (P : PauliOp ι) :
    pauliEnergyBarrier S (L * P) ≤ max (pauliEnergyBarrier S L) (pauliEnergyBarrier S P) := by
  obtain ⟨rL, hrL⟩ := exists_pauliPath_maxEnergy_eq S L
  obtain ⟨rP, hrP⟩ := exists_pauliPath_maxEnergy_eq S P
  let hrP' : PauliPath L (L * P) :=
    { length := rP.length
      step := fun i ↦ L * rP.step i
      start_eq := by rw [rP.start_eq, mul_one]
      finish_eq := by rw [rP.finish_eq]
      step_weight := fun i ↦ by
        have hstep : (L * rP.step i.castSucc)⁻¹ * (L * rP.step i.succ) =
            (rP.step i.castSucc)⁻¹ * rP.step i.succ := by group
        rw [hstep]
        exact rP.step_weight i }
  let r := rL.append hrP'
  have hmax : r.maxEnergy S ≤ max (rL.maxEnergy S) (rP.maxEnergy S) := by
    refine (rL.maxEnergy_append_le S hrP').trans ?_
    have hmul : hrP'.maxEnergy S ≤ rP.maxEnergy S := by
      rw [PauliPath.maxEnergy_le_iff]
      intro i
      change pauliEnergy S (L * rP.step i) ≤ rP.maxEnergy S
      rw [pauliEnergy_mul_left_of_mem_centralizer hL]
      exact rP.pauliEnergy_le_maxEnergy S i
    exact max_le_max_left _ hmul
  exact (pauliEnergyBarrier_le_maxEnergy S r).trans (by rw [← hrL, ← hrP]; exact hmax)

/-- Sharp form of Lemma 1: for any stabilizer `s ∈ S.code.stabilizer` of a `(w_c, w_q)` sparse
stabilizer code, `Δ(s) ≤ (w_c / 2) * w_q`. -/
theorem pauliEnergyBarrier_le_half_mul_of_mem_stabilizer {S : StabilizerGenerators ρ ι}
    {w_c w_q : ℕ} (hsp : IsSparseGenerators S w_c w_q)
    {s : PauliOp ι} (hs : s ∈ S.code.stabilizer) :
    pauliEnergyBarrier S s ≤ (w_c / 2) * w_q := by
  rw [← S.closure_eq] at hs
  refine Subgroup.closure_induction
    (p := fun x hx ↦ pauliEnergyBarrier S x ≤ (w_c / 2) * w_q) ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨i, rfl⟩
    exact pauliEnergyBarrier_gen_le_half_mul hsp i
  · simp
  · intro x y hx hy hbx hby
    have hxS : x ∈ S.code.stabilizer := S.closure_eq ▸ hx
    have hxc : x ∈ S.code.centralizer := S.code.stabilizer_le_centralizer hxS
    exact (pauliEnergyBarrier_mul_le_max_of_mem_centralizer hxc y).trans (max_le hbx hby)
  · intro x hx hbx
    have hxS : x ∈ S.code.stabilizer := S.closure_eq ▸ hx
    rwa [S.code.inv_eq_self hxS]

/-- **Lemma 1** (`\label{lemma:energy_barrier_stabilizer_only}`): for any stabilizer `s ∈ S`
of a quantum code with sparsity parameters `(w_c, w_q)`, `Δ(s) ≤ w_c * w_q`. -/
theorem lemma_energy_barrier_stabilizer_only {S : StabilizerGenerators ρ ι} {w_c w_q : ℕ}
    (hsp : IsSparseGenerators S w_c w_q) {s : PauliOp ι} (hs : s ∈ S.code.stabilizer) :
    pauliEnergyBarrier S s ≤ w_c * w_q :=
  (pauliEnergyBarrier_le_half_mul_of_mem_stabilizer hsp hs).trans
    (Nat.mul_le_mul_right w_q (Nat.div_le_self w_c 2))

/-- **Theorem 1** (`\label{thm:energy_barrier_bound_stabilizer}`): for any logical operator
`L ∈ S.code.centralizer` and stabilizer `s ∈ S.code.stabilizer` of a `(w_c, w_q)` quantum
LDPC code, `Δ(L * s) ≤ max (Δ(L)) (w_c * w_q)`. -/
theorem thm_energy_barrier_bound_stabilizer {S : StabilizerGenerators ρ ι} {w_c w_q : ℕ}
    (hsp : IsSparseGenerators S w_c w_q) {L s : PauliOp ι}
    (hL : L ∈ S.code.centralizer) (hs : s ∈ S.code.stabilizer) :
    pauliEnergyBarrier S (L * s) ≤ max (pauliEnergyBarrier S L) (w_c * w_q) :=
  (pauliEnergyBarrier_mul_le_max_of_mem_centralizer hL s).trans
    (max_le_max_left _ (lemma_energy_barrier_stabilizer_only hsp hs))

/-- Stabilizer-equivalence remark (`main.tex` L133): if `w_c * w_q ≤ Δ(L)` or
`w_c * w_q ≤ Δ(L * s)` for a logical operator `L` and stabilizer `s`, then `Δ(L) = Δ(L * s)`. -/
theorem pauliEnergyBarrier_mul_eq_of_le {S : StabilizerGenerators ρ ι} {w_c w_q : ℕ}
    (hsp : IsSparseGenerators S w_c w_q) {L s : PauliOp ι}
    (hL : L ∈ S.code.centralizer) (hs : s ∈ S.code.stabilizer)
    (hge : w_c * w_q ≤ pauliEnergyBarrier S L ∨ w_c * w_q ≤ pauliEnergyBarrier S (L * s)) :
    pauliEnergyBarrier S L = pauliEnergyBarrier S (L * s) := by
  by_cases hzero : w_c = 0 ∨ w_q = 0
  · have heq0 : ∀ P : PauliOp ι, pauliEnergy S P = 0 := by
      intro P
      rcases hzero with rfl | rfl
      · classical
        rw [pauliEnergy_eq_card_not_commute, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have hwi : (S.gen i).weight = 0 := Nat.eq_zero_of_le_zero (hsp.1 i)
        rw [PauliOp.weight_def] at hwi
        have hsupp : (S.gen i).support = ∅ := Finset.card_eq_zero.mp hwi
        exact not_not.mpr (PauliOp.commute_of_disjoint_support (by simp [hsupp]))
      · exact Nat.eq_zero_of_le_zero (by simpa using pauliEnergy_le_weight_mul hsp.2 P)
    have hbar0 : ∀ P : PauliOp ι, pauliEnergyBarrier S P = 0 := by
      intro P
      obtain ⟨r⟩ := PauliPath.exists_path (1 : PauliOp ι) P
      refine Nat.eq_zero_of_le_zero ((pauliEnergyBarrier_le_maxEnergy S r).trans ?_)
      rw [PauliPath.maxEnergy_le_iff]
      intro i
      simp [heq0]
    rw [hbar0 L, hbar0 (L * s)]
  · push Not at hzero
    have hlt : (w_c / 2) * w_q < w_c * w_q :=
      Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self (Nat.pos_of_ne_zero hzero.1) (by omega))
        (Nat.pos_of_ne_zero hzero.2)
    have hbs : pauliEnergyBarrier S s ≤ (w_c / 2) * w_q :=
      pauliEnergyBarrier_le_half_mul_of_mem_stabilizer hsp hs
    have hLs_c : L * s ∈ S.code.centralizer :=
      S.code.centralizer.mul_mem hL (S.code.stabilizer_le_centralizer hs)
    have h1 : pauliEnergyBarrier S (L * s) ≤
        max (pauliEnergyBarrier S L) ((w_c / 2) * w_q) :=
      (pauliEnergyBarrier_mul_le_max_of_mem_centralizer hL s).trans (max_le_max_left _ hbs)
    have h2 : pauliEnergyBarrier S L ≤
        max (pauliEnergyBarrier S (L * s)) ((w_c / 2) * w_q) := by
      have hmul : (L * s) * s = L := by rw [mul_assoc, S.code.mul_self_eq_one hs, mul_one]
      simpa only [hmul] using
        (pauliEnergyBarrier_mul_le_max_of_mem_centralizer hLs_c s).trans (max_le_max_left _ hbs)
    omega

end GeneralStabilizer

/-! ### 2. Sharper matrix-sparsity bounds for CSS codes -/

section CSSSparsity

variable {rowX rowZ ι : Type*} [Fintype rowX] [Fintype rowZ] [Fintype ι] [DecidableEq ι]

/-- A binary CSS code has matrix sparsity `(w_c, w_q)` when every row of `hX` and `hZ` has
Hamming weight at most `w_c` and every column of `hX` and `hZ` has Hamming weight at most
`w_q` (the exact row and column sparsity of `diag(H_X, H_Z)`). -/
def IsSparseCSS (C : CSSCode rowX rowZ ι) (w_c w_q : ℕ) : Prop :=
  (∀ i : rowX, hammingNorm (C.hX.row i) ≤ w_c) ∧
    (∀ j : rowZ, hammingNorm (C.hZ.row j) ≤ w_c) ∧
    (∀ q : ι, hammingNorm (C.hX.col q) ≤ w_q) ∧
    (∀ q : ι, hammingNorm (C.hZ.col q) ≤ w_q)

/-- Characterization of `IsSparseCSS`. -/
theorem isSparseCSS_iff (C : CSSCode rowX rowZ ι) (w_c w_q : ℕ) :
    IsSparseCSS C w_c w_q ↔
      (∀ i : rowX, hammingNorm (C.hX.row i) ≤ w_c) ∧
        (∀ j : rowZ, hammingNorm (C.hZ.row j) ≤ w_c) ∧
        (∀ q : ι, hammingNorm (C.hX.col q) ≤ w_q) ∧
        (∀ q : ι, hammingNorm (C.hZ.col q) ≤ w_q) :=
  Iff.rfl

/-- Total-degree sparsity implies CSS matrix sparsity with the same `(w_c, w_q)`. -/
theorem IsSparseGenerators.toIsSparseCSS {C : CSSCode rowX rowZ ι} {w_c w_q : ℕ}
    (h : IsSparseGenerators (cssStabilizerGenerators C) w_c w_q) :
    IsSparseCSS C w_c w_q := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simpa [cssStabilizerGenerators_gen_inl, Matrix.row] using h.1 (.inl i)
  · intro j
    simpa [cssStabilizerGenerators_gen_inr, Matrix.row] using h.1 (.inr j)
  · intro q
    have hle := h.2 q
    refine le_trans ?_ hle
    rw [hammingNorm]
    have hcard : #(Finset.univ.filter fun i : rowX ↦ C.hX.col q i ≠ 0) =
        #((Finset.univ.filter fun i : rowX ↦ C.hX.col q i ≠ 0).map
          (Function.Embedding.inl : rowX ↪ rowX ⊕ rowZ)) :=
      (Finset.card_map _).symm
    rw [hcard]
    refine Finset.card_le_card fun r hr ↦ ?_
    rcases Finset.mem_map.mp hr with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Function.Embedding.inl_apply, cssStabilizerGenerators_gen_inl,
      PauliOp.mem_support_iff, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, Pi.zero_apply, ne_eq,
      not_true_eq_false, or_false]
    exact hi.2
  · intro q
    have hle := h.2 q
    refine le_trans ?_ hle
    rw [hammingNorm]
    have hcard : #(Finset.univ.filter fun j : rowZ ↦ C.hZ.col q j ≠ 0) =
        #((Finset.univ.filter fun j : rowZ ↦ C.hZ.col q j ≠ 0).map
          (Function.Embedding.inr : rowZ ↪ rowX ⊕ rowZ)) :=
      (Finset.card_map _).symm
    rw [hcard]
    refine Finset.card_le_card fun r hr ↦ ?_
    rcases Finset.mem_map.mp hr with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Function.Embedding.inr_apply, cssStabilizerGenerators_gen_inr,
      PauliOp.mem_support_iff, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, ne_eq,
      not_true_eq_false, false_or]
    exact hj.2

omit [DecidableEq ι] in
private lemma hammingNorm_mulVec_le_hammingNorm_mul {m : Type*} [Fintype m]
    (H : Matrix m ι (ZMod 2)) {w_q : ℕ} (hwq : ∀ q : ι, hammingNorm (H.col q) ≤ w_q)
    (v : ι → ZMod 2) :
    hammingNorm (H *ᵥ v) ≤ hammingNorm v * w_q := by
  classical
  rw [hammingNorm, hammingNorm]
  have hsub :
      (Finset.univ.filter fun i : m ↦ (H *ᵥ v) i ≠ 0) ⊆
        (Finset.univ.filter fun q : ι ↦ v q ≠ 0).biUnion
          (fun q ↦ Finset.univ.filter fun i : m ↦ H i q ≠ 0) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_biUnion]
    by_contra hnone
    push Not at hnone
    apply hi.2
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hv : v q = 0
    · simp [hv]
    · have hHiq : H i q = 0 := by
        have := hnone q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hv⟩)
        simpa using this
      simp [hHiq]
  calc #(Finset.univ.filter fun i : m ↦ (H *ᵥ v) i ≠ 0)
      ≤ #((Finset.univ.filter fun q : ι ↦ v q ≠ 0).biUnion
          fun q ↦ Finset.univ.filter fun i : m ↦ H i q ≠ 0) := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Finset.univ.filter fun q : ι ↦ v q ≠ 0,
          #(Finset.univ.filter fun i : m ↦ H i q ≠ 0) := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.univ.filter fun q : ι ↦ v q ≠ 0, w_q :=
        Finset.sum_le_sum fun q _ ↦ hwq q
    _ = #(Finset.univ.filter fun q : ι ↦ v q ≠ 0) * w_q := by simp

omit [DecidableEq ι] in
private lemma classicalVecEnergyBarrier_le_half_mul_of_mem_ker {m : Type*} [Fintype m]
    (H : Matrix m ι (ZMod 2)) {w_c w_q : ℕ}
    (hwq : ∀ q : ι, hammingNorm (H.col q) ≤ w_q)
    {v : ι → ZMod 2} (hv0 : H *ᵥ v = 0) (hvw : hammingNorm v ≤ w_c) :
    classicalVecEnergyBarrier H v ≤ (w_c / 2) * w_q := by
  classical
  let supp : Finset ι := Finset.univ.filter fun q : ι ↦ v q ≠ 0
  let L : List ι := supp.toList
  have hLlen : L.length = hammingNorm v := by
    rw [hammingNorm]
    exact Finset.length_toList supp
  have hLmem : ∀ q : ι, q ∈ L ↔ v q ≠ 0 := by
    intro q
    simp [L, supp]
  let pref : Fin (L.length + 1) → (ι → ZMod 2) := fun t q ↦
    if q ∈ L.take t.1 then v q else 0
  let r : ClassicalPath 0 v :=
    { length := L.length
      step := pref
      start_eq := by ext q; simp [pref]
      finish_eq := by
        ext q
        simp only [pref, List.take_length, hLmem]
        by_cases hq : v q = 0 <;> simp [hq]
      step_dist := fun t ↦ by
        rw [hammingDist]
        refine (Finset.card_le_card (t := {L[t.1]}) fun q hq ↦ ?_).trans (by simp)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Finset.mem_singleton] at hq ⊢
        by_contra hne
        apply hq
        have hiff : q ∈ L.take (t.1 + 1) ↔ q ∈ L.take t.1 := by
          rw [list_take_succ_mem_iff L t.2]
          simp [hne]
        simp [pref, Fin.val_castSucc, Fin.val_succ, hiff] }
  refine (classicalVecEnergyBarrier_le_maxEnergy H r).trans ?_
  rw [ClassicalPath.maxEnergy_le_iff]
  intro t
  have hwt1 : hammingNorm (pref t) ≤ t.1 := by
    rw [hammingNorm]
    have hsub : (Finset.univ.filter fun q : ι ↦ pref t q ≠ 0) ⊆ (L.take t.1).toFinset := by
      intro q hq
      rw [List.mem_toFinset]
      rw [Finset.mem_filter] at hq
      by_contra hnot
      simp [pref, hnot] at hq
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
  have hwt2 : hammingNorm (pref t + v) ≤ L.length - t.1 := by
    rw [hammingNorm]
    have hsub : (Finset.univ.filter fun q : ι ↦ (pref t + v) q ≠ 0) ⊆ (L.drop t.1).toFinset := by
      intro q hq
      rw [List.mem_toFinset]
      rw [Finset.mem_filter] at hq
      have hqv : v q ≠ 0 := by
        intro h0
        simp [pref, h0] at hq
      have hqL : q ∈ L := (hLmem q).mpr hqv
      have hnotTake : q ∉ L.take t.1 := by
        intro hmem
        simp [pref, hmem, zmod2_add_self] at hq
      have hsplit := List.take_append_drop t.1 L
      rw [← hsplit, List.mem_append] at hqL
      exact hqL.resolve_left hnotTake
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
  have he1 : classicalEnergy H (pref t) ≤ t.1 * w_q := by
    rw [classicalEnergy_eq]
    exact (hammingNorm_mulVec_le_hammingNorm_mul H hwq (pref t)).trans
      (Nat.mul_le_mul_right w_q hwt1)
  have he2 : classicalEnergy H (pref t) ≤ (L.length - t.1) * w_q := by
    have heq : H *ᵥ (pref t + v) = H *ᵥ pref t := by rw [Matrix.mulVec_add, hv0, add_zero]
    rw [classicalEnergy_eq, ← heq]
    exact (hammingNorm_mulVec_le_hammingNorm_mul H hwq (pref t + v)).trans
      (Nat.mul_le_mul_right w_q hwt2)
  have hlen_le : L.length ≤ w_c := by rw [hLlen]; exact hvw
  have hmin : min t.1 (L.length - t.1) ≤ w_c / 2 := by omega
  calc classicalEnergy H (r.step t)
      ≤ min (t.1 * w_q) ((L.length - t.1) * w_q) := le_min he1 he2
    _ = min t.1 (L.length - t.1) * w_q := by
        rcases le_total t.1 (L.length - t.1) with h | h
        · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right w_q h)]
        · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right w_q h)]
    _ ≤ (w_c / 2) * w_q := Nat.mul_le_mul_right w_q hmin

/-- Sharp CSS version of Lemma 1: under matrix sparsity `IsSparseCSS C w_c w_q`, every
stabilizer `s ∈ C.toStabilizerCode.stabilizer` satisfies `Δ(s) ≤ (w_c / 2) * w_q`. -/
theorem pauliEnergyBarrier_le_half_mul_of_mem_stabilizer_css {C : CSSCode rowX rowZ ι}
    {w_c w_q : ℕ} (hsp : IsSparseCSS C w_c w_q)
    {s : PauliOp ι} (hs : s ∈ C.toStabilizerCode.stabilizer) :
    pauliEnergyBarrier (cssStabilizerGenerators C) s ≤ (w_c / 2) * w_q := by
  have hcl : Subgroup.closure (Set.range (cssStabilizerGenerators C).gen) =
      C.toStabilizerCode.stabilizer := by
    rw [(cssStabilizerGenerators C).closure_eq, cssStabilizerGenerators_code]
  rw [← hcl] at hs
  refine Subgroup.closure_induction
    (p := fun x hx ↦ pauliEnergyBarrier (cssStabilizerGenerators C) x ≤ (w_c / 2) * w_q)
    ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨i | j, rfl⟩
    · simp only [cssStabilizerGenerators_gen_inl]
      rw [pauliEnergyBarrier_css_pauliX_eq_classical]
      have horth_t : C.hZ * C.hXᵀ = 0 := by
        rw [← Matrix.transpose_transpose C.hZ, ← Matrix.transpose_mul, C.orth,
          Matrix.transpose_zero]
      have horth : C.hZ *ᵥ C.hX.row i = 0 := by
        have hmem : C.hX.row i ∈ C.hZ.checkedBy :=
          (Matrix.generatedBy_le_checkedBy_iff.mpr horth_t) (C.hX.row_mem_generatedBy i)
        exact Matrix.mem_checkedBy_iff.mp hmem
      exact classicalVecEnergyBarrier_le_half_mul_of_mem_ker C.hZ hsp.2.2.2 horth (hsp.1 i)
    · simp only [cssStabilizerGenerators_gen_inr]
      rw [pauliEnergyBarrier_css_pauliZ_eq_classical]
      have horth : C.hX *ᵥ C.hZ.row j = 0 := by
        have hmem : C.hZ.row j ∈ C.hX.checkedBy :=
          (Matrix.generatedBy_le_checkedBy_iff.mpr C.orth) (C.hZ.row_mem_generatedBy j)
        exact Matrix.mem_checkedBy_iff.mp hmem
      exact classicalVecEnergyBarrier_le_half_mul_of_mem_ker C.hX hsp.2.2.1 horth (hsp.2.1 j)
  · simp
  · intro x y hx hy hbx hby
    have hxS : x ∈ C.toStabilizerCode.stabilizer := hcl ▸ hx
    have hxc : x ∈ (cssStabilizerGenerators C).code.centralizer :=
      (cssStabilizerGenerators_code C).symm ▸ C.toStabilizerCode.stabilizer_le_centralizer hxS
    exact (pauliEnergyBarrier_mul_le_max_of_mem_centralizer hxc y).trans (max_le hbx hby)
  · intro x hx hbx
    have hxS : x ∈ C.toStabilizerCode.stabilizer := hcl ▸ hx
    rwa [C.toStabilizerCode.inv_eq_self hxS]

/-- CSS matrix-sparsity version of Lemma 1 (`\label{lemma:energy_barrier_stabilizer_only}`):
`Δ(s) ≤ w_c * w_q`. -/
theorem lemma_energy_barrier_stabilizer_only_css {C : CSSCode rowX rowZ ι} {w_c w_q : ℕ}
    (hsp : IsSparseCSS C w_c w_q) {s : PauliOp ι} (hs : s ∈ C.toStabilizerCode.stabilizer) :
    pauliEnergyBarrier (cssStabilizerGenerators C) s ≤ w_c * w_q :=
  (pauliEnergyBarrier_le_half_mul_of_mem_stabilizer_css hsp hs).trans
    (Nat.mul_le_mul_right w_q (Nat.div_le_self w_c 2))

/-- CSS matrix-sparsity version of Theorem 1 (`\label{thm:energy_barrier_bound_stabilizer}`):
`Δ(L * s) ≤ max (Δ(L)) (w_c * w_q)`. -/
theorem thm_energy_barrier_bound_stabilizer_css {C : CSSCode rowX rowZ ι} {w_c w_q : ℕ}
    (hsp : IsSparseCSS C w_c w_q) {L s : PauliOp ι}
    (hL : L ∈ C.toStabilizerCode.centralizer) (hs : s ∈ C.toStabilizerCode.stabilizer) :
    pauliEnergyBarrier (cssStabilizerGenerators C) (L * s) ≤
      max (pauliEnergyBarrier (cssStabilizerGenerators C) L) (w_c * w_q) := by
  have hL' : L ∈ (cssStabilizerGenerators C).code.centralizer :=
    (cssStabilizerGenerators_code C).symm ▸ hL
  exact (pauliEnergyBarrier_mul_le_max_of_mem_centralizer hL' s).trans
    (max_le_max_left _ (lemma_energy_barrier_stabilizer_only_css hsp hs))

/-- CSS matrix-sparsity stabilizer-equivalence remark (`main.tex` L133): if `w_c * w_q ≤ Δ(L)`
or `w_c * w_q ≤ Δ(L * s)`, then `Δ(L) = Δ(L * s)`. -/
theorem pauliEnergyBarrier_mul_eq_of_le_css {C : CSSCode rowX rowZ ι} {w_c w_q : ℕ}
    (hsp : IsSparseCSS C w_c w_q) {L s : PauliOp ι}
    (hL : L ∈ C.toStabilizerCode.centralizer) (hs : s ∈ C.toStabilizerCode.stabilizer)
    (hge : w_c * w_q ≤ pauliEnergyBarrier (cssStabilizerGenerators C) L ∨
      w_c * w_q ≤ pauliEnergyBarrier (cssStabilizerGenerators C) (L * s)) :
    pauliEnergyBarrier (cssStabilizerGenerators C) L =
      pauliEnergyBarrier (cssStabilizerGenerators C) (L * s) := by
  by_cases hzero : w_c = 0 ∨ w_q = 0
  · have heq0 : ∀ P : PauliOp ι, pauliEnergy (cssStabilizerGenerators C) P = 0 := by
      intro P
      rw [pauliEnergy_cssStabilizerGenerators]
      rcases hzero with rfl | rfl
      · have hX0 : C.hX = 0 := by
          ext i q
          have hi : hammingNorm (C.hX.row i) = 0 := Nat.eq_zero_of_le_zero (hsp.1 i)
          exact congrFun (hammingNorm_eq_zero.mp hi) q
        have hZ0 : C.hZ = 0 := by
          ext j q
          have hj : hammingNorm (C.hZ.row j) = 0 := Nat.eq_zero_of_le_zero (hsp.2.1 j)
          exact congrFun (hammingNorm_eq_zero.mp hj) q
        simp [hX0, hZ0]
      · have hX : hammingNorm (C.hX *ᵥ P.zVec) = 0 :=
          Nat.eq_zero_of_le_zero
            (by simpa using hammingNorm_mulVec_le_hammingNorm_mul C.hX hsp.2.2.1 P.zVec)
        have hZ : hammingNorm (C.hZ *ᵥ P.xVec) = 0 :=
          Nat.eq_zero_of_le_zero
            (by simpa using hammingNorm_mulVec_le_hammingNorm_mul C.hZ hsp.2.2.2 P.xVec)
        simp [hX, hZ]
    have hbar0 : ∀ P : PauliOp ι, pauliEnergyBarrier (cssStabilizerGenerators C) P = 0 := by
      intro P
      obtain ⟨r⟩ := PauliPath.exists_path (1 : PauliOp ι) P
      refine Nat.eq_zero_of_le_zero ((pauliEnergyBarrier_le_maxEnergy _ r).trans ?_)
      rw [PauliPath.maxEnergy_le_iff]
      intro i
      simp [heq0]
    rw [hbar0 L, hbar0 (L * s)]
  · push Not at hzero
    have hlt : (w_c / 2) * w_q < w_c * w_q :=
      Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self (Nat.pos_of_ne_zero hzero.1) (by omega))
        (Nat.pos_of_ne_zero hzero.2)
    have hbs : pauliEnergyBarrier (cssStabilizerGenerators C) s ≤ (w_c / 2) * w_q :=
      pauliEnergyBarrier_le_half_mul_of_mem_stabilizer_css hsp hs
    have hL' : L ∈ (cssStabilizerGenerators C).code.centralizer :=
      (cssStabilizerGenerators_code C).symm ▸ hL
    have hLs_c : L * s ∈ (cssStabilizerGenerators C).code.centralizer :=
      (cssStabilizerGenerators_code C).symm ▸
        C.toStabilizerCode.centralizer.mul_mem hL (C.toStabilizerCode.stabilizer_le_centralizer hs)
    have h1 : pauliEnergyBarrier (cssStabilizerGenerators C) (L * s) ≤
        max (pauliEnergyBarrier (cssStabilizerGenerators C) L) ((w_c / 2) * w_q) :=
      (pauliEnergyBarrier_mul_le_max_of_mem_centralizer hL' s).trans (max_le_max_left _ hbs)
    have h2 : pauliEnergyBarrier (cssStabilizerGenerators C) L ≤
        max (pauliEnergyBarrier (cssStabilizerGenerators C) (L * s)) ((w_c / 2) * w_q) := by
      have hmul : (L * s) * s = L := by
        rw [mul_assoc, C.toStabilizerCode.mul_self_eq_one hs, mul_one]
      simpa only [hmul] using
        (pauliEnergyBarrier_mul_le_max_of_mem_centralizer hLs_c s).trans (max_le_max_left _ hbs)
    omega

end CSSSparsity

end Papers.arxiv_2407_20526
