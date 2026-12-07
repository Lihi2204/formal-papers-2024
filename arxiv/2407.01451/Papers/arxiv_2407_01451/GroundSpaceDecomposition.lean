module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v3), https://arxiv.org/abs/2407.01451v3, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.LogicalOperators

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Ring

/-!
# $\mathbb{Z}_2$ Cohomology Orbit Decomposition and Four-Fold Ground-Space Basis

This module formalizes the four-fold ground-state degeneracy theorem of Section 2 and Figure 20
of Penghua Chen, Bowen Yan, and Shawn X. Cui, *Representing arbitrary ground states of the toric
code by a restricted Boltzmann machine* (`arXiv:2407.01451v3`), under standard Lean axioms.

## Main declarations

- `isToricGroundState_flipVertices`: every toric code ground state has constant amplitude along
  each vertex-flip orbit.
- `torus_flux_free_orbit_decomposition`: constructive $\mathbb{Z}_2$ gauge-fixing showing that
  every flux-free spin configuration $S$ on an $L_x \times L_y$ torus ($L_x, L_y \ge 2$) lies in
  the vertex-flip orbit of one of $S_1, S_2, S_3, S_4$.
- `isToricGroundState_eq_basis_expansion`: every 2D toric code ground state $|\psi\rangle$ equals
  $\psi(S_1)|00\rangle + \psi(S_2)|01\rangle + \psi(S_3)|10\rangle + \psi(S_4)|11\rangle$.
- `groundBasis_linearIndependent`: the four logical ground-state basis vectors
  $|00\rangle, |01\rangle, |10\rangle, |11\rangle$ are linearly independent over $\mathbb{C}$.
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

private lemma one_ne_zero_of_two_le'' {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hv := congr_arg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv

private lemma add_one_ne_zero_of_lt {n : ℕ} [NeZero n] (k : ℕ) (hk : k + 1 < n) :
    (⟨(k + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) ≠ 0 := by
  intro h
  have hv := congr_arg Fin.val h
  simp only [Fin.val_zero, Nat.mod_eq_of_lt hk] at hv
  omega

private lemma flipVertices_self {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (U : Finset (Fin Lx × Fin Ly)) (S : SpinConfig Lx Ly) :
    flipVertices Lx Ly U (flipVertices Lx Ly U S) = S := by
  ext i
  rw [flipVertices_apply, flipVertices_apply]
  split_ifs <;> simp

/-- Any toric code ground state has constant amplitude along every vertex-flip orbit. -/
theorem isToricGroundState_flipVertices {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {ψ : QubitSpace (numQubits Lx Ly)} (hψ : IsToricGroundState Lx Ly ψ)
    (U : Finset (Fin Lx × Fin Ly)) (S : SpinConfig Lx Ly) :
    ψ.ofLp (flipVertices Lx Ly U S) = ψ.ofLp S := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert v U' hv ih =>
    rw [flipVertices_insert Lx Ly hv]
    have hval := congr_arg (fun ϕ : QubitSpace (numQubits Lx Ly) ↦ ϕ.ofLp (flipVertices Lx Ly U' S))
      (((isToricGroundState_iff Lx Ly).mp hψ).1 v)
    rw [vertexOp_apply] at hval
    exact hval.trans ih

private def diffBit {Lx Ly : ℕ} (S : SpinConfig Lx Ly) (e : TorusEdge Lx Ly) : Bool :=
  !S (edgeEquiv Lx Ly e)

private def gaugeSet {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (S : SpinConfig Lx Ly) :
    Finset (Fin Lx × Fin Ly) :=
  Finset.univ.filter fun u : Fin Lx × Fin Ly ↦
    let hOdd : Bool := decide (Odd (Finset.range (u.1 - 1).val |>.filter fun j ↦
      diffBit S (horizEdge ⟨(j + 1) % Lx, Nat.mod_lt _ (NeZero.pos Lx)⟩ 1) = true).card)
    let vOdd : Bool := decide (Odd (Finset.range (u.2 - 1).val |>.filter fun k ↦
      diffBit S (vertEdge u.1 ⟨(k + 1) % Ly, Nat.mod_lt _ (NeZero.pos Ly)⟩) = true).card)
    xor hOdd vOdd = true

private lemma fin_sub_one_add_one_fin {n : ℕ} [NeZero n] (a : Fin n) :
    (⟨((a - 1).val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = a := by
  ext
  have ha1 : a - 1 + 1 = a := sub_add_cancel a 1
  calc
    ((a - 1).val + 1) % n = ((a - 1).val + (1 : Fin n).val) % n := by
        cases n with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ m =>
          cases m with
          | zero => simp [Fin.eq_zero a]
          | succ k => simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
    _ = (a - 1 + 1).val := (Fin.val_add (a - 1) 1).symm
    _ = a.val := by rw [ha1]

private lemma fin_sub_one_add_one {n : ℕ} [NeZero n] (a : Fin n) (ha : a ≠ 0) :
    ((a + 1) - 1).val = (a - 1).val + 1 := by
  have hmod : ((a - 1).val + 1) % n = a.val :=
    congr_arg Fin.val (fin_sub_one_add_one_fin a)
  have hlt : (a - 1).val + 1 < n := by
    by_contra hge
    have heq : (a - 1).val + 1 = n := by omega
    apply ha
    ext
    rw [Fin.val_zero, ← hmod, heq, Nat.mod_self]
  rw [add_sub_cancel_right, ← hmod, Nat.mod_eq_of_lt hlt]

private lemma odd_filter_mem_vertexEdges_horiz {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx)
    (U : Finset (Fin Lx × Fin Ly)) (x : Fin Lx) (y : Fin Ly) :
    Odd (U.filter (fun v ↦ horizEdge x y ∈ vertexEdges v)).card ↔
      xor (decide ((x, y) ∈ U)) (decide ((x + 1, y) ∈ U)) = true := by
  have hpair : (x, y) ≠ (x + 1, y) := by
    intro h
    have h1 := congr_arg Prod.fst h
    exact one_ne_zero_of_two_le'' hLx (add_left_cancel (h1.symm.trans (add_zero x).symm))
  have hfilt : U.filter (fun v ↦ horizEdge x y ∈ vertexEdges v) =
      U.filter (fun v ↦ v = (x, y) ∨ v = (x + 1, y)) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_filter, mem_vertexEdges_iff]
    simp only [vertexEdge1_def, vertexEdge2_def, vertexEdge3_def, vertexEdge4_def,
      horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq, or_false,
      false_or]
    constructor
    · rintro ⟨hv, (⟨rfl, rfl⟩ | ⟨h1, rfl⟩)⟩
      · exact ⟨hv, Or.inl rfl⟩
      · exact ⟨hv, Or.inr (Prod.ext (sub_eq_iff_eq_add.mp h1.symm) rfl)⟩
    · rintro ⟨hv, (rfl | rfl)⟩
      · exact ⟨hv, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hv, Or.inr ⟨(add_sub_cancel_right x 1).symm, rfl⟩⟩
  rw [hfilt]
  by_cases h1 : (x, y) ∈ U <;> by_cases h2 : (x + 1, y) ∈ U
  · have hset : U.filter (fun v ↦ v = (x, y) ∨ v = (x + 1, y)) = {(x, y), (x + 1, y)} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨by rcases hv with rfl | rfl <;> assumption, hv⟩⟩
    rw [hset, Finset.card_pair hpair]
    simp [h1, h2]
  · have hset : U.filter (fun v ↦ v = (x, y) ∨ v = (x + 1, y)) = {(x, y)} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hv, hc⟩ ↦ hc.resolve_right (fun he ↦ h2 (he ▸ hv)),
        fun he ↦ ⟨he ▸ h1, Or.inl he⟩⟩
    rw [hset, Finset.card_singleton]
    simp [h1, h2]
  · have hset : U.filter (fun v ↦ v = (x, y) ∨ v = (x + 1, y)) = {(x + 1, y)} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hv, hc⟩ ↦ hc.resolve_left (fun he ↦ h1 (he ▸ hv)),
        fun he ↦ ⟨he ▸ h2, Or.inr he⟩⟩
    rw [hset, Finset.card_singleton]
    simp [h1, h2]
  · have hset : U.filter (fun v ↦ v = (x, y) ∨ v = (x + 1, y)) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hv hc; rcases hc with rfl | rfl <;> contradiction
    rw [hset, Finset.card_empty]
    simp [h1, h2]

private lemma odd_filter_mem_vertexEdges_vert {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLy : 2 ≤ Ly)
    (U : Finset (Fin Lx × Fin Ly)) (x : Fin Lx) (y : Fin Ly) :
    Odd (U.filter (fun v ↦ vertEdge x y ∈ vertexEdges v)).card ↔
      xor (decide ((x, y) ∈ U)) (decide ((x, y + 1) ∈ U)) = true := by
  have hpair : (x, y) ≠ (x, y + 1) := by
    intro h
    have h2 := congr_arg Prod.snd h
    exact one_ne_zero_of_two_le'' hLy (add_left_cancel (h2.symm.trans (add_zero y).symm))
  have hfilt : U.filter (fun v ↦ vertEdge x y ∈ vertexEdges v) =
      U.filter (fun v ↦ v = (x, y) ∨ v = (x, y + 1)) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_filter, mem_vertexEdges_iff]
    simp only [vertexEdge1_def, vertexEdge2_def, vertexEdge3_def, vertexEdge4_def,
      horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or]
    constructor
    · rintro ⟨hv, (⟨rfl, h2⟩ | ⟨rfl, rfl⟩)⟩
      · exact ⟨hv, Or.inr (Prod.ext rfl (sub_eq_iff_eq_add.mp h2.symm))⟩
      · exact ⟨hv, Or.inl rfl⟩
    · rintro ⟨hv, (rfl | rfl)⟩
      · exact ⟨hv, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨hv, Or.inl ⟨rfl, (add_sub_cancel_right y 1).symm⟩⟩
  rw [hfilt]
  by_cases h1 : (x, y) ∈ U <;> by_cases h2 : (x, y + 1) ∈ U
  · have hset : U.filter (fun v ↦ v = (x, y) ∨ v = (x, y + 1)) = {(x, y), (x, y + 1)} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨by rcases hv with rfl | rfl <;> assumption, hv⟩⟩
    rw [hset, Finset.card_pair hpair]
    simp [h1, h2]
  · have hset : U.filter (fun v ↦ v = (x, y) ∨ v = (x, y + 1)) = {(x, y)} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hv, hc⟩ ↦ hc.resolve_right (fun he ↦ h2 (he ▸ hv)),
        fun he ↦ ⟨he ▸ h1, Or.inl he⟩⟩
    rw [hset, Finset.card_singleton]
    simp [h1, h2]
  · have hset : U.filter (fun v ↦ v = (x, y) ∨ v = (x, y + 1)) = {(x, y + 1)} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hv, hc⟩ ↦ hc.resolve_left (fun he ↦ h1 (he ▸ hv)),
        fun he ↦ ⟨he ▸ h2, Or.inr he⟩⟩
    rw [hset, Finset.card_singleton]
    simp [h1, h2]
  · have hset : U.filter (fun v ↦ v = (x, y) ∨ v = (x, y + 1)) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hv hc; rcases hc with rfl | rfl <;> contradiction
    rw [hset, Finset.card_empty]
    simp [h1, h2]

private lemma odd_filter_range_succ {n : ℕ} (P : ℕ → Bool) :
    Odd ((Finset.range (n + 1)).filter fun k ↦ P k = true).card ↔
      xor (decide (Odd ((Finset.range n).filter fun k ↦ P k = true).card)) (P n) = true := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hp : P n = true
  · have hn : n ∉ (Finset.range n).filter (fun k ↦ P k = true) := by simp
    simp only [hp, ↓reduceIte, Finset.card_insert_of_notMem hn, Nat.odd_add_one]
    cases h : decide (Odd ((Finset.range n).filter fun k ↦ P k = true).card) <;> simp_all
  · simp [hp]

private lemma xor_pair_cancel (a b c : Bool) : xor (xor a b) (xor a c) = xor b c := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma flipVertices_gaugeSet_vert_ne_zero {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLy : 2 ≤ Ly) (S : SpinConfig Lx Ly) (x : Fin Lx) {y : Fin Ly} (hy : y ≠ 0) :
    flipVertices Lx Ly (gaugeSet S) S (edgeEquiv Lx Ly (vertEdge x y)) = true := by
  rw [flipVertices_apply, Equiv.symm_apply_apply]
  have hodd := odd_filter_mem_vertexEdges_vert hLy (gaugeSet S) x y
  have hin (y' : Fin Ly) : decide ((x, y') ∈ gaugeSet S) =
      xor (decide (Odd (Finset.range (x - 1).val |>.filter fun j ↦
        diffBit S (horizEdge ⟨(j + 1) % Lx, Nat.mod_lt _ (NeZero.pos Lx)⟩ 1) = true).card))
        (decide (Odd (Finset.range (y' - 1).val |>.filter fun k ↦
          diffBit S (vertEdge x ⟨(k + 1) % Ly, Nat.mod_lt _ (NeZero.pos Ly)⟩) = true).card)) := by
    simp only [gaugeSet, Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_coe]
  have hstep :
      xor (decide ((x, y) ∈ gaugeSet S)) (decide ((x, y + 1) ∈ gaugeSet S)) =
        diffBit S (vertEdge x y) := by
    rw [hin y, hin (y + 1), xor_pair_cancel, fin_sub_one_add_one y hy]
    have hsucc := odd_filter_range_succ (n := (y - 1).val)
      (fun k ↦ diffBit S (vertEdge x ⟨(k + 1) % Ly, Nat.mod_lt _ (NeZero.pos Ly)⟩))
    rw [fin_sub_one_add_one_fin y] at hsucc
    have hB :
        decide (Odd ((Finset.range ((y - 1).val + 1)).filter fun k ↦
          diffBit S (vertEdge x ⟨(k + 1) % Ly, Nat.mod_lt _ (NeZero.pos Ly)⟩) = true).card) =
        xor (decide (Odd ((Finset.range (y - 1).val).filter fun k ↦
          diffBit S (vertEdge x ⟨(k + 1) % Ly, Nat.mod_lt _ (NeZero.pos Ly)⟩) = true).card))
          (diffBit S (vertEdge x y)) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using hsucc
    rw [hB, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  by_cases hflip :
      Odd ((gaugeSet S).filter (fun v ↦ vertEdge x y ∈ vertexEdges v)).card
  · simp only [hflip, ↓reduceIte]
    have h1 := hodd.mp hflip
    rw [hstep, diffBit] at h1
    cases hS : S (edgeEquiv Lx Ly (vertEdge x y)) <;> simp_all
  · simp only [hflip, ↓reduceIte]
    have h1 : diffBit S (vertEdge x y) = false := by
      rw [← hstep]
      cases hval : xor (decide ((x, y) ∈ gaugeSet S)) (decide ((x, y + 1) ∈ gaugeSet S))
      · rfl
      · exact False.elim (hflip (hodd.mpr hval))
    rw [diffBit] at h1
    cases hS : S (edgeEquiv Lx Ly (vertEdge x y)) <;> simp_all

private lemma flipVertices_gaugeSet_horiz_one_ne_zero {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (S : SpinConfig Lx Ly) {x : Fin Lx} (hx : x ≠ 0) :
    flipVertices Lx Ly (gaugeSet S) S (edgeEquiv Lx Ly (horizEdge x 1)) = true := by
  rw [flipVertices_apply, Equiv.symm_apply_apply]
  have hodd := odd_filter_mem_vertexEdges_horiz hLx (gaugeSet S) x 1
  have hin (x' : Fin Lx) : decide ((x', (1 : Fin Ly)) ∈ gaugeSet S) =
      decide (Odd (Finset.range (x' - 1).val |>.filter fun j ↦
        diffBit S (horizEdge ⟨(j + 1) % Lx, Nat.mod_lt _ (NeZero.pos Lx)⟩ 1) = true).card) := by
    simp [gaugeSet]
  have hstep :
      xor (decide ((x, (1 : Fin Ly)) ∈ gaugeSet S))
          (decide ((x + 1, (1 : Fin Ly)) ∈ gaugeSet S)) =
        diffBit S (horizEdge x 1) := by
    rw [hin x, hin (x + 1), fin_sub_one_add_one x hx]
    have hsucc := odd_filter_range_succ (n := (x - 1).val)
      (fun j ↦ diffBit S (horizEdge ⟨(j + 1) % Lx, Nat.mod_lt _ (NeZero.pos Lx)⟩ 1))
    rw [fin_sub_one_add_one_fin x] at hsucc
    have hB :
        decide (Odd ((Finset.range ((x - 1).val + 1)).filter fun j ↦
          diffBit S (horizEdge ⟨(j + 1) % Lx, Nat.mod_lt _ (NeZero.pos Lx)⟩ 1) = true).card) =
        xor (decide (Odd ((Finset.range (x - 1).val).filter fun j ↦
          diffBit S (horizEdge ⟨(j + 1) % Lx, Nat.mod_lt _ (NeZero.pos Lx)⟩ 1) = true).card))
          (diffBit S (horizEdge x 1)) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using hsucc
    rw [hB, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  by_cases hflip :
      Odd ((gaugeSet S).filter (fun v ↦ horizEdge x 1 ∈ vertexEdges v)).card
  · simp only [hflip, ↓reduceIte]
    have h1 := hodd.mp hflip
    rw [hstep, diffBit] at h1
    cases hS : S (edgeEquiv Lx Ly (horizEdge x 1)) <;> simp_all
  · simp only [hflip, ↓reduceIte]
    have h1 : diffBit S (horizEdge x 1) = false := by
      rw [← hstep]
      cases hval : xor (decide ((x, (1 : Fin Ly)) ∈ gaugeSet S))
          (decide ((x + 1, (1 : Fin Ly)) ∈ gaugeSet S))
      · rfl
      · exact False.elim (hflip (hodd.mpr hval))
    rw [diffBit] at h1
    cases hS : S (edgeEquiv Lx Ly (horizEdge x 1)) <;> simp_all

private lemma faceFlux_flipVertices {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (U : Finset (Fin Lx × Fin Ly)) (S : SpinConfig Lx Ly)
    (f : Fin Lx × Fin Ly) :
    faceFlux f (flipVertices Lx Ly U S) = faceFlux f S := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert v U' hv ih => rw [flipVertices_insert Lx Ly hv, faceFlux_vertexFlip hLx hLy, ih]

private lemma spin_step_from_flux {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (S' : SpinConfig Lx Ly)
    (hflux : ∀ f, faceFlux f S' = 1) (f : Fin Lx × Fin Ly)
    (hwest : S' (edgeEquiv Lx Ly (vertEdge f.1 f.2)) = true)
    (heast : S' (edgeEquiv Lx Ly (vertEdge (f.1 + 1) f.2)) = true) :
    S' (edgeEquiv Lx Ly (horizEdge f.1 (f.2 + 1))) =
      S' (edgeEquiv Lx Ly (horizEdge f.1 f.2)) := by
  have hf := hflux f
  rw [faceFlux_def, spinAt_def, spinAt_def, spinAt_def, spinAt_def,
    faceEdge1_def, faceEdge2_def, faceEdge3_def, faceEdge4_def, heast, hwest] at hf
  cases hbot : S' (edgeEquiv Lx Ly (horizEdge f.1 f.2)) <;>
    cases htop : S' (edgeEquiv Lx Ly (horizEdge f.1 (f.2 + 1))) <;>
    simp_all [bitSpin_false, bitSpin_true] <;> norm_num at hf

private lemma spin_step_horiz_from_flux {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (S' : SpinConfig Lx Ly)
    (hflux : ∀ f, faceFlux f S' = 1) (f : Fin Lx × Fin Ly)
    (hbot : S' (edgeEquiv Lx Ly (horizEdge f.1 f.2)) = true)
    (htop : S' (edgeEquiv Lx Ly (horizEdge f.1 (f.2 + 1))) = true) :
    S' (edgeEquiv Lx Ly (vertEdge (f.1 + 1) f.2)) =
      S' (edgeEquiv Lx Ly (vertEdge f.1 f.2)) := by
  have hf := hflux f
  rw [faceFlux_def, spinAt_def, spinAt_def, spinAt_def, spinAt_def,
    faceEdge1_def, faceEdge2_def, faceEdge3_def, faceEdge4_def, hbot, htop] at hf
  cases hleft : S' (edgeEquiv Lx Ly (vertEdge f.1 f.2)) <;>
    cases hright : S' (edgeEquiv Lx Ly (vertEdge (f.1 + 1) f.2)) <;>
    simp_all [bitSpin_false, bitSpin_true] <;> norm_num at hf

/-- **Constructive $\mathbb{Z}_2$ Cohomology Orbit Decomposition on the Torus (Section 2)**:
every flux-free spin configuration $S$ on an $L_x \times L_y$ torus ($L_x, L_y \ge 2$) lies in the
vertex-flip orbit of one of the four sector representatives $S_1, S_2, S_3, S_4$. -/
theorem torus_flux_free_orbit_decomposition {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (S : SpinConfig Lx Ly)
    (hflux : ∀ f : Fin Lx × Fin Ly, faceFlux f S = 1) :
    ∃ U : Finset (Fin Lx × Fin Ly),
      flipVertices Lx Ly U S = configS1 Lx Ly ∨
      flipVertices Lx Ly U S = configS2 Lx Ly ∨
      flipVertices Lx Ly U S = configS3 Lx Ly ∨
      flipVertices Lx Ly U S = configS4 Lx Ly := by
  set S' : SpinConfig Lx Ly := flipVertices Lx Ly (gaugeSet S) S
  have hflux' : ∀ f : Fin Lx × Fin Ly, faceFlux f S' = 1 :=
    fun f ↦ by simpa [S', faceFlux_flipVertices hLx hLy] using hflux f
  have hvert : ∀ (x : Fin Lx) (y : Fin Ly), y ≠ 0 →
      S' (edgeEquiv Lx Ly (vertEdge x y)) = true :=
    fun x y hy ↦ flipVertices_gaugeSet_vert_ne_zero hLy S x hy
  have hhoriz1 : ∀ x : Fin Lx, x ≠ 0 → S' (edgeEquiv Lx Ly (horizEdge x 1)) = true :=
    fun x hx ↦ flipVertices_gaugeSet_horiz_one_ne_zero hLx S hx
  have hhoriz_const_y : ∀ (x : Fin Lx) (k : ℕ), k < Ly →
      S' (edgeEquiv Lx Ly (horizEdge x ⟨(k + 1) % Ly, Nat.mod_lt _ (NeZero.pos Ly)⟩)) =
        S' (edgeEquiv Lx Ly (horizEdge x 1)) := by
    intro x k hk
    induction k with
    | zero =>
      have h1 : (⟨(0 + 1) % Ly, Nat.mod_lt _ (NeZero.pos Ly)⟩ : Fin Ly) = 1 := by
        ext; simp [Nat.mod_eq_of_lt (by omega : 1 < Ly)]
      rw [h1]
    | succ m ih =>
      have hm : m < Ly := Nat.lt_of_succ_lt hk
      let ym : Fin Ly := ⟨(m + 1) % Ly, Nat.mod_lt _ (NeZero.pos Ly)⟩
      have hym_ne : ym ≠ 0 := add_one_ne_zero_of_lt m hk
      have hym1 : ym + 1 = ⟨(m + 2) % Ly, Nat.mod_lt _ (NeZero.pos Ly)⟩ := by
        ext
        simp only [ym, Fin.val_add]
        have h1val : (1 : Fin Ly).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < Ly)
        rw [h1val, Nat.mod_add_mod]
      have hstep := spin_step_from_flux S' hflux' (x, ym) (hvert x ym hym_ne)
        (hvert (x + 1) ym hym_ne)
      rw [hym1] at hstep
      exact hstep.trans (ih hm)
  have hhoriz_eq0 : ∀ (x : Fin Lx) (y : Fin Ly),
      S' (edgeEquiv Lx Ly (horizEdge x y)) = S' (edgeEquiv Lx Ly (horizEdge x 1)) := by
    intro x y
    have hfin := hhoriz_const_y x (y - 1).val (Fin.isLt (y - 1))
    have hidx : (⟨((y - 1).val + 1) % Ly, Nat.mod_lt _ (NeZero.pos Ly)⟩ : Fin Ly) = y :=
      fin_sub_one_add_one_fin y
    rw [← hidx]
    exact hfin
  have hhoriz_ne_zero : ∀ (x : Fin Lx) (y : Fin Ly), x ≠ 0 →
      S' (edgeEquiv Lx Ly (horizEdge x y)) = true := by
    intro x y hx
    rw [hhoriz_eq0 x y]
    exact hhoriz1 x hx
  have hvert_const_x : ∀ (k : ℕ), k < Lx →
      S' (edgeEquiv Lx Ly (vertEdge ⟨(k + 1) % Lx, Nat.mod_lt _ (NeZero.pos Lx)⟩ 0)) =
        S' (edgeEquiv Lx Ly (vertEdge 1 0)) := by
    intro k hk
    induction k with
    | zero =>
      have h1 : (⟨(0 + 1) % Lx, Nat.mod_lt _ (NeZero.pos Lx)⟩ : Fin Lx) = 1 := by
        ext; simp [Nat.mod_eq_of_lt (by omega : 1 < Lx)]
      rw [h1]
    | succ m ih =>
      have hm : m < Lx := Nat.lt_of_succ_lt hk
      let xm : Fin Lx := ⟨(m + 1) % Lx, Nat.mod_lt _ (NeZero.pos Lx)⟩
      have hxm_ne : xm ≠ 0 := add_one_ne_zero_of_lt m hk
      have hxm1 : xm + 1 = ⟨(m + 2) % Lx, Nat.mod_lt _ (NeZero.pos Lx)⟩ := by
        ext
        simp only [xm, Fin.val_add]
        have h1val : (1 : Fin Lx).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < Lx)
        rw [h1val, Nat.mod_add_mod]
      have hstep := spin_step_horiz_from_flux S' hflux' (xm, 0)
        (hhoriz_ne_zero xm 0 hxm_ne) (by simpa using hhoriz_ne_zero xm 1 hxm_ne)
      rw [hxm1] at hstep
      exact hstep.trans (ih hm)
  have hvert0_eq : ∀ x : Fin Lx,
      S' (edgeEquiv Lx Ly (vertEdge x 0)) = S' (edgeEquiv Lx Ly (vertEdge 1 0)) := by
    intro x
    have hfin := hvert_const_x (x - 1).val (Fin.isLt (x - 1))
    have hidx : (⟨((x - 1).val + 1) % Lx, Nat.mod_lt _ (NeZero.pos Lx)⟩ : Fin Lx) = x :=
      fin_sub_one_add_one_fin x
    rw [← hidx]
    exact hfin
  refine ⟨gaugeSet S, ?_⟩
  cases hX : S' (edgeEquiv Lx Ly (horizEdge 0 1)) <;>
    cases hY : S' (edgeEquiv Lx Ly (vertEdge 1 0))
  · right; right; right
    change S' = configS4 Lx Ly
    ext i
    obtain ⟨e, rfl⟩ := (edgeEquiv Lx Ly).surjective i
    rw [configS4_def, configS2_def, flipEdges_apply, flipEdges_apply, dualLoopXh_def,
      dualLoopXv_def]
    rcases e with ⟨x, y⟩ | ⟨x, y⟩
    · rw [← horizEdge_def x y]
      by_cases hx : x = 0
      · subst hx; rw [hhoriz_eq0 0 y, hX]; simp [horizEdge_def, vertEdge_def, configS1_apply]
      · rw [hhoriz_ne_zero x y hx]; simp [horizEdge_def, vertEdge_def, configS1_apply, Ne.symm hx]
    · rw [← vertEdge_def x y]
      by_cases hy : y = 0
      · subst hy; rw [hvert0_eq x, hY]; simp [horizEdge_def, vertEdge_def, configS1_apply]
      · rw [hvert x y hy]; simp [horizEdge_def, vertEdge_def, configS1_apply, Ne.symm hy]
  · right; left
    change S' = configS2 Lx Ly
    ext i
    obtain ⟨e, rfl⟩ := (edgeEquiv Lx Ly).surjective i
    rw [configS2_def, flipEdges_apply, dualLoopXv_def]
    rcases e with ⟨x, y⟩ | ⟨x, y⟩
    · rw [← horizEdge_def x y]
      by_cases hx : x = 0
      · subst hx; rw [hhoriz_eq0 0 y, hX]; simp [horizEdge_def, configS1_apply]
      · rw [hhoriz_ne_zero x y hx]; simp [horizEdge_def, configS1_apply, Ne.symm hx]
    · rw [← vertEdge_def x y]
      by_cases hy : y = 0
      · subst hy; rw [hvert0_eq x, hY]; simp [horizEdge_def, vertEdge_def, configS1_apply]
      · rw [hvert x y hy]; simp [horizEdge_def, vertEdge_def, configS1_apply]
  · right; right; left
    change S' = configS3 Lx Ly
    ext i
    obtain ⟨e, rfl⟩ := (edgeEquiv Lx Ly).surjective i
    rw [configS3_def, flipEdges_apply, dualLoopXh_def]
    rcases e with ⟨x, y⟩ | ⟨x, y⟩
    · rw [← horizEdge_def x y]
      by_cases hx : x = 0
      · subst hx; rw [hhoriz_eq0 0 y, hX]; simp [horizEdge_def, vertEdge_def, configS1_apply]
      · rw [hhoriz_ne_zero x y hx]; simp [horizEdge_def, vertEdge_def, configS1_apply]
    · rw [← vertEdge_def x y]
      by_cases hy : y = 0
      · subst hy; rw [hvert0_eq x, hY]; simp [vertEdge_def, configS1_apply]
      · rw [hvert x y hy]; simp [vertEdge_def, configS1_apply, Ne.symm hy]
  · left
    change S' = configS1 Lx Ly
    ext i
    obtain ⟨e, rfl⟩ := (edgeEquiv Lx Ly).surjective i
    rcases e with ⟨x, y⟩ | ⟨x, y⟩
    · rw [← horizEdge_def x y]
      by_cases hx : x = 0
      · subst hx; rw [hhoriz_eq0 0 y, hX]; simp [configS1_apply]
      · rw [hhoriz_ne_zero x y hx]; simp [configS1_apply]
    · rw [← vertEdge_def x y]
      by_cases hy : y = 0
      · subst hy; rw [hvert0_eq x, hY]; simp [configS1_apply]
      · rw [hvert x y hy]; simp [configS1_apply]

/-- **Four-Fold Ground-State Basis Expansion Theorem (Section 2)**: every toric code
ground state $\psi$ on an $L_x \times L_y$ torus ($L_x, L_y \ge 2$) equals the linear combination
$\psi(S_1)|00\rangle + \psi(S_2)|01\rangle + \psi(S_3)|10\rangle + \psi(S_4)|11\rangle$. -/
theorem isToricGroundState_eq_basis_expansion {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) {ψ : QubitSpace (numQubits Lx Ly)}
    (hψ : IsToricGroundState Lx Ly ψ) :
    ψ = ψ.ofLp (configS1 Lx Ly) • groundBasis00 Lx Ly +
        ψ.ofLp (configS2 Lx Ly) • groundBasis01 Lx Ly +
        ψ.ofLp (configS3 Lx Ly) • groundBasis10 Lx Ly +
        ψ.ofLp (configS4 Lx Ly) • groundBasis11 Lx Ly := by
  ext S
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, groundBasis00_def, groundBasis01_def,
    groundBasis10_def, groundBasis11_def, orbitGroundState_apply]
  have horb_val (S₀ : SpinConfig Lx Ly) (h : ∃ U, flipVertices Lx Ly U S₀ = S) :
      ψ.ofLp S = ψ.ofLp S₀ := by
    rcases h with ⟨U, rfl⟩
    exact isToricGroundState_flipVertices hψ U S₀
  have hdisj (S₀ S₁ : SpinConfig Lx Ly)
      (hne : (∏ e ∈ loopEh Lx Ly, spinAt S₀ e) ≠ (∏ e ∈ loopEh Lx Ly, spinAt S₁ e) ∨
        (∏ e ∈ loopEv Lx Ly, spinAt S₀ e) ≠ (∏ e ∈ loopEv Lx Ly, spinAt S₁ e))
      (h0 : ∃ U, flipVertices Lx Ly U S₀ = S) (h1 : ∃ U, flipVertices Lx Ly U S₁ = S) : False := by
    have hz := orbit_disjoint_of_loopZ hLx hLy S₀ S₁ hne S
    rw [orbitGroundState_apply, orbitGroundState_apply] at hz
    simp only [h0, h1, ↓reduceIte, mul_one, one_ne_zero] at hz
  have hpowX : (-1 : ℝ) ^ Lx ≠ -((-1 : ℝ) ^ Lx) := by
    rcases neg_one_pow_eq_or ℝ Lx with h | h <;> rw [h] <;> norm_num
  have hpowY : (-1 : ℝ) ^ Ly ≠ -((-1 : ℝ) ^ Ly) := by
    rcases neg_one_pow_eq_or ℝ Ly with h | h <;> rw [h] <;> norm_num
  have hd12 : (∏ e ∈ loopEh Lx Ly, spinAt (configS1 Lx Ly) e) ≠
      (∏ e ∈ loopEh Lx Ly, spinAt (configS2 Lx Ly) e) ∨
      (∏ e ∈ loopEv Lx Ly, spinAt (configS1 Lx Ly) e) ≠
      (∏ e ∈ loopEv Lx Ly, spinAt (configS2 Lx Ly) e) :=
    Or.inl (by rw [prod_loopEh_configS1, prod_loopEh_configS2]; exact hpowX)
  have hd13 : (∏ e ∈ loopEh Lx Ly, spinAt (configS1 Lx Ly) e) ≠
      (∏ e ∈ loopEh Lx Ly, spinAt (configS3 Lx Ly) e) ∨
      (∏ e ∈ loopEv Lx Ly, spinAt (configS1 Lx Ly) e) ≠
      (∏ e ∈ loopEv Lx Ly, spinAt (configS3 Lx Ly) e) :=
    Or.inr (by rw [prod_loopEv_configS1, prod_loopEv_configS3]; exact hpowY)
  have hd14 : (∏ e ∈ loopEh Lx Ly, spinAt (configS1 Lx Ly) e) ≠
      (∏ e ∈ loopEh Lx Ly, spinAt (configS4 Lx Ly) e) ∨
      (∏ e ∈ loopEv Lx Ly, spinAt (configS1 Lx Ly) e) ≠
      (∏ e ∈ loopEv Lx Ly, spinAt (configS4 Lx Ly) e) :=
    Or.inl (by rw [prod_loopEh_configS1, prod_loopEh_configS4]; exact hpowX)
  have hd23 : (∏ e ∈ loopEh Lx Ly, spinAt (configS2 Lx Ly) e) ≠
      (∏ e ∈ loopEh Lx Ly, spinAt (configS3 Lx Ly) e) ∨
      (∏ e ∈ loopEv Lx Ly, spinAt (configS2 Lx Ly) e) ≠
      (∏ e ∈ loopEv Lx Ly, spinAt (configS3 Lx Ly) e) :=
    Or.inl (by rw [prod_loopEh_configS2, prod_loopEh_configS3]; exact hpowX.symm)
  have hd24 : (∏ e ∈ loopEh Lx Ly, spinAt (configS2 Lx Ly) e) ≠
      (∏ e ∈ loopEh Lx Ly, spinAt (configS4 Lx Ly) e) ∨
      (∏ e ∈ loopEv Lx Ly, spinAt (configS2 Lx Ly) e) ≠
      (∏ e ∈ loopEv Lx Ly, spinAt (configS4 Lx Ly) e) :=
    Or.inr (by rw [prod_loopEv_configS2, prod_loopEv_configS4]; exact hpowY)
  have hd34 : (∏ e ∈ loopEh Lx Ly, spinAt (configS3 Lx Ly) e) ≠
      (∏ e ∈ loopEh Lx Ly, spinAt (configS4 Lx Ly) e) ∨
      (∏ e ∈ loopEv Lx Ly, spinAt (configS3 Lx Ly) e) ≠
      (∏ e ∈ loopEv Lx Ly, spinAt (configS4 Lx Ly) e) :=
    Or.inl (by rw [prod_loopEh_configS3, prod_loopEh_configS4]; exact hpowX)
  have ite_one (c : Prop) [Decidable c] (hc : c) : (if c then (1 : ℂ) else 0) = 1 := by simp [hc]
  have ite_zero (c : Prop) [Decidable c] (hc : ¬c) : (if c then (1 : ℂ) else 0) = 0 := by simp [hc]
  by_cases hflux : ∀ f : Fin Lx × Fin Ly, faceFlux f S = 1
  · obtain ⟨U, hU⟩ := torus_flux_free_orbit_decomposition hLx hLy S hflux
    have hmem (S₀ : SpinConfig Lx Ly) (heq : flipVertices Lx Ly U S = S₀) :
        ∃ U', flipVertices Lx Ly U' S₀ = S := ⟨U, by rw [← heq, flipVertices_self]⟩
    rcases hU with hU | hU | hU | hU
    · have h1 := hmem _ hU
      rw [ite_one _ h1, ite_zero _ (hdisj _ _ hd12 h1), ite_zero _ (hdisj _ _ hd13 h1),
        ite_zero _ (hdisj _ _ hd14 h1), horb_val _ h1]
      ring
    · have h2 := hmem _ hU
      rw [ite_zero _ (fun h ↦ hdisj _ _ hd12 h h2), ite_one _ h2,
        ite_zero _ (hdisj _ _ hd23 h2), ite_zero _ (hdisj _ _ hd24 h2), horb_val _ h2]
      ring
    · have h3 := hmem _ hU
      rw [ite_zero _ (fun h ↦ hdisj _ _ hd13 h h3), ite_zero _ (fun h ↦ hdisj _ _ hd23 h h3),
        ite_one _ h3, ite_zero _ (hdisj _ _ hd34 h3), horb_val _ h3]
      ring
    · have h4 := hmem _ hU
      rw [ite_zero _ (fun h ↦ hdisj _ _ hd14 h h4), ite_zero _ (fun h ↦ hdisj _ _ hd24 h h4),
        ite_zero _ (fun h ↦ hdisj _ _ hd34 h h4), ite_one _ h4, horb_val _ h4]
      ring
  · push Not at hflux
    obtain ⟨f, hf⟩ := hflux
    have hψ_zero : ψ.ofLp S = 0 := by
      have hface := congr_arg (fun ϕ : QubitSpace (numQubits Lx Ly) ↦ ϕ.ofLp S)
        (((isToricGroundState_iff Lx Ly).mp hψ).2 f)
      rw [faceOp_apply, faceFluxC_def] at hface
      by_contra hnz
      have h1 : (faceFlux f S : ℂ) = 1 :=
        mul_right_cancel₀ hnz (by simpa [one_mul] using hface)
      exact hf (Complex.ofReal_injective h1)
    have hflux_S1 : ∀ g, faceFlux g (configS1 Lx Ly) = 1 :=
      fun g ↦ by rw [faceFlux_def]; simp [spinAt_def, configS1_apply]
    have hflux_S2 : ∀ g, faceFlux g (configS2 Lx Ly) = 1 := fun g ↦ by
      have hg := ((isToricGroundState_iff Lx Ly).mp
        (groundBasis01_isToricGroundState Lx Ly hLx hLy)).2 g
      have hval := congr_arg (fun ϕ : QubitSpace (numQubits Lx Ly) ↦ ϕ.ofLp (configS2 Lx Ly)) hg
      rw [faceOp_apply, groundBasis01_def, orbitGroundState_apply_seed, mul_one,
        faceFluxC_def] at hval
      exact Complex.ofReal_injective hval
    have hflux_S3 : ∀ g, faceFlux g (configS3 Lx Ly) = 1 := fun g ↦ by
      have hg := ((isToricGroundState_iff Lx Ly).mp
        (groundBasis10_isToricGroundState Lx Ly hLx hLy)).2 g
      have hval := congr_arg (fun ϕ : QubitSpace (numQubits Lx Ly) ↦ ϕ.ofLp (configS3 Lx Ly)) hg
      rw [faceOp_apply, groundBasis10_def, orbitGroundState_apply_seed, mul_one,
        faceFluxC_def] at hval
      exact Complex.ofReal_injective hval
    have hflux_S4 : ∀ g, faceFlux g (configS4 Lx Ly) = 1 := fun g ↦ by
      have hg := ((isToricGroundState_iff Lx Ly).mp
        (groundBasis11_isToricGroundState Lx Ly hLx hLy)).2 g
      have hval := congr_arg (fun ϕ : QubitSpace (numQubits Lx Ly) ↦ ϕ.ofLp (configS4 Lx Ly)) hg
      rw [faceOp_apply, groundBasis11_def, orbitGroundState_apply_seed, mul_one,
        faceFluxC_def] at hval
      exact Complex.ofReal_injective hval
    have hno {S₀ : SpinConfig Lx Ly} (hS₀ : ∀ g, faceFlux g S₀ = 1)
        (h : ∃ U, flipVertices Lx Ly U S₀ = S) : False := by
      rcases h with ⟨U, rfl⟩
      have hfs := hS₀ f
      rw [← faceFlux_flipVertices hLx hLy U S₀ f] at hfs
      exact hf hfs
    rw [ite_zero _ (hno hflux_S1), ite_zero _ (hno hflux_S2), ite_zero _ (hno hflux_S3),
      ite_zero _ (hno hflux_S4), hψ_zero]
    ring

/-- The four logical ground-state basis vectors $|00\rangle, |01\rangle, |10\rangle, |11\rangle$
are linearly independent over $\mathbb{C}$ (four-fold topological degeneracy). -/
theorem groundBasis_linearIndependent (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    LinearIndependent ℂ
      ![groundBasis00 Lx Ly, groundBasis01 Lx Ly, groundBasis10 Lx Ly, groundBasis11 Lx Ly] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have heval : ∀ S : SpinConfig Lx Ly,
      c 0 * (groundBasis00 Lx Ly).ofLp S + c 1 * (groundBasis01 Lx Ly).ofLp S +
      c 2 * (groundBasis10 Lx Ly).ofLp S + c 3 * (groundBasis11 Lx Ly).ofLp S = 0 := by
    intro S
    have hS := congr_arg (fun ϕ : QubitSpace (numQubits Lx Ly) ↦ ϕ.ofLp S) hc
    simpa [Fin.sum_univ_four] using hS
  have hpowX : (-1 : ℝ) ^ Lx ≠ -((-1 : ℝ) ^ Lx) := by
    rcases neg_one_pow_eq_or ℝ Lx with h | h <;> rw [h] <;> norm_num
  have hpowY : (-1 : ℝ) ^ Ly ≠ -((-1 : ℝ) ^ Ly) := by
    rcases neg_one_pow_eq_or ℝ Ly with h | h <;> rw [h] <;> norm_num
  have h0_12 := orbit_disjoint_of_loopZ hLx hLy (configS1 Lx Ly) (configS2 Lx Ly)
    (Or.inl (by rw [prod_loopEh_configS1, prod_loopEh_configS2]; exact hpowX))
  have h0_13 := orbit_disjoint_of_loopZ hLx hLy (configS1 Lx Ly) (configS3 Lx Ly)
    (Or.inr (by rw [prod_loopEv_configS1, prod_loopEv_configS3]; exact hpowY))
  have h0_14 := orbit_disjoint_of_loopZ hLx hLy (configS1 Lx Ly) (configS4 Lx Ly)
    (Or.inl (by rw [prod_loopEh_configS1, prod_loopEh_configS4]; exact hpowX))
  have h0_23 := orbit_disjoint_of_loopZ hLx hLy (configS2 Lx Ly) (configS3 Lx Ly)
    (Or.inl (by rw [prod_loopEh_configS2, prod_loopEh_configS3]; exact hpowX.symm))
  have h0_24 := orbit_disjoint_of_loopZ hLx hLy (configS2 Lx Ly) (configS4 Lx Ly)
    (Or.inr (by rw [prod_loopEv_configS2, prod_loopEv_configS4]; exact hpowY))
  have h0_34 := orbit_disjoint_of_loopZ hLx hLy (configS3 Lx Ly) (configS4 Lx Ly)
    (Or.inl (by rw [prod_loopEh_configS3, prod_loopEh_configS4]; exact hpowX))
  fin_cases i
  · have hS := heval (configS1 Lx Ly)
    have h12 := h0_12 (configS1 Lx Ly)
    have h13 := h0_13 (configS1 Lx Ly)
    have h14 := h0_14 (configS1 Lx Ly)
    simp only [groundBasis00_def, groundBasis01_def, groundBasis10_def, groundBasis11_def,
      orbitGroundState_apply_seed, one_mul] at hS h12 h13 h14
    simp only [h12, h13, h14, mul_zero, add_zero] at hS
    simpa using hS
  · have hS := heval (configS2 Lx Ly)
    have h12 := h0_12 (configS2 Lx Ly)
    have h23 := h0_23 (configS2 Lx Ly)
    have h24 := h0_24 (configS2 Lx Ly)
    simp only [groundBasis00_def, groundBasis01_def, groundBasis10_def, groundBasis11_def,
      orbitGroundState_apply_seed, mul_one, one_mul] at hS h12 h23 h24
    simp only [h12, h23, h24, mul_zero, zero_add, add_zero] at hS
    simpa using hS
  · have hS := heval (configS3 Lx Ly)
    have h13 := h0_13 (configS3 Lx Ly)
    have h23 := h0_23 (configS3 Lx Ly)
    have h34 := h0_34 (configS3 Lx Ly)
    simp only [groundBasis00_def, groundBasis01_def, groundBasis10_def, groundBasis11_def,
      orbitGroundState_apply_seed, mul_one, one_mul] at hS h13 h23 h34
    simp only [h13, h23, h34, mul_zero, zero_add, add_zero] at hS
    simpa using hS
  · have hS := heval (configS4 Lx Ly)
    have h14 := h0_14 (configS4 Lx Ly)
    have h24 := h0_24 (configS4 Lx Ly)
    have h34 := h0_34 (configS4 Lx Ly)
    simp only [groundBasis00_def, groundBasis01_def, groundBasis10_def, groundBasis11_def,
      orbitGroundState_apply_seed, mul_one] at hS h14 h24 h34
    simp only [h14, h24, h34, mul_zero, zero_add] at hS
    simpa using hS

end

end Papers.arxiv_2407_01451
