module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14441.MeshModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# 3-D Ring Mesh Block Broadcast and Block Sum-Reduction

This module implements 3-axis wave broadcast (`RingMesh3D.broadcastBlock3D`) and additive reduction
(`RingMesh3D.reduceSumBlock3D`) across an `M × M × M` grid of `S × S × S` subcubes in
`3 * (M * S + 1)` steps, used by Algorithm B (Theorem 2) of Quentin F. Stout, "Fine-Grained
Computation in 3-Space: Matrix Multiplication and Graph Problems" (`arXiv:2412.14441`).

## Main definitions

* `Papers.arxiv_2412_14441.RingMesh3D.broadcastBlock3D`: broadcasts a register from block
  `(0, 0, 0)` to all `M^3` subcubes in `3 * (M * S + 1)` steps.
* `Papers.arxiv_2412_14441.RingMesh3D.reduceSumBlock3D`: sums a register across all `M^3`
  subcubes into block `(0, 0, 0)` in `3 * (M * S + 1)` steps.

## Main results

* `Papers.arxiv_2412_14441.RingMesh3D.run_broadcastBlock3D`
* `Papers.arxiv_2412_14441.RingMesh3D.run_reduceSumBlock3D`
-/

public section

namespace Papers.arxiv_2412_14441

private inductive BAxis3D : Type
  | axX | axY | axZ
  deriving DecidableEq

private def bAxisCoord {L : ℕ} (ax : BAxis3D) (p : Coord3D L) : Fin L :=
  match ax with | .axX => p.1 | .axY => p.2.1 | .axZ => p.2.2

private def bAxisSet {L : ℕ} (ax : BAxis3D) (p : Coord3D L) (k : Fin L) : Coord3D L :=
  match ax with
  | .axX => (k, p.2.1, p.2.2)
  | .axY => (p.1, k, p.2.2)
  | .axZ => (p.1, p.2.1, k)

private def bAxisNextDir : BAxis3D → Dir3D
  | .axX => .xp | .axY => .yp | .axZ => .zp

private def bAxisPrevDir : BAxis3D → Dir3D
  | .axX => .xm | .axY => .ym | .axZ => .zm

private theorem neighbor3D_bAxisNext {L : ℕ} (ax : BAxis3D) (p : Coord3D L)
    (h : (bAxisCoord ax p).val + 1 < L) :
    neighbor3D p (bAxisNextDir ax) = some (bAxisSet ax p ⟨(bAxisCoord ax p).val + 1, h⟩) := by
  cases ax <;> dsimp only [bAxisCoord, bAxisNextDir, bAxisSet] at h ⊢ <;> simp [h]

private theorem neighbor3D_bAxisPrev {L : ℕ} (ax : BAxis3D) (p : Coord3D L)
    (h : 0 < (bAxisCoord ax p).val) :
    neighbor3D p (bAxisPrevDir ax) =
      some (bAxisSet ax p ⟨(bAxisCoord ax p).val - 1, by omega⟩) := by
  cases ax <;> dsimp only [bAxisCoord, bAxisPrevDir, bAxisSet] at h ⊢ <;> simp [h]

private theorem bAxisSet_bAxisCoord {L : ℕ} (ax : BAxis3D) (p : Coord3D L) :
    bAxisSet ax p (bAxisCoord ax p) = p := by
  cases ax <;> rfl

/-- One-axis broadcast wave on `RingMesh3D (M * S) R` in `1 + M * S` steps. -/
private def broadcastAxisRing3D {M S R : ℕ} (ax : BAxis3D) (src dst tmp : Fin R) :
    RingMesh3D (M * S) R where
  steps := 1 + M * S
  prog := fun t p r =>
    if t = 0 then
      if r = tmp then .load (.self src) else .load (.self r)
    else
      let k := t - 1
      if r = tmp then .load (.nbr (bAxisPrevDir ax) tmp)
      else if r = dst then
        if (bAxisCoord ax p).val / S * S = k then .load (.self tmp) else .load (.self dst)
      else .load (.self r)

private theorem run_broadcastAxisRing3D {M S R : ℕ} (hS : 0 < S) (ax : BAxis3D)
    (src dst tmp : Fin R) (hdst : dst ≠ tmp) (α : Type*) [Ring α]
    (cfg : Coord3D (M * S) → Fin R → α) :
    (∀ p : Coord3D (M * S),
      ((broadcastAxisRing3D (M := M) (S := S) ax src dst tmp).toMesh3D α).run cfg p dst =
        cfg (bAxisSet ax p ⟨(bAxisCoord ax p).val % S, by
          have : (bAxisCoord ax p).val % S < S := Nat.mod_lt _ hS
          have hM : 0 < M := Nat.pos_of_ne_zero (by
            intro h0; subst h0; exact Fin.elim0 (p.1.cast (Nat.zero_mul S)))
          calc (bAxisCoord ax p).val % S < S := this
            _ = 1 * S := (Nat.one_mul S).symm
            _ ≤ M * S := Nat.mul_le_mul_right S hM⟩) src) ∧
    (∀ p r, r ≠ dst → r ≠ tmp →
      ((broadcastAxisRing3D (M := M) (S := S) ax src dst tmp).toMesh3D α).run cfg p r =
        cfg p r) := by
  let P := (broadcastAxisRing3D (M := M) (S := S) ax src dst tmp).toMesh3D α
  have hinv : ∀ k ≤ M * S,
      (∀ p : Coord3D (M * S), k ≤ (bAxisCoord ax p).val →
        Mesh3D.runSteps P.trans (1 + k) cfg p tmp =
          cfg (bAxisSet ax p ⟨(bAxisCoord ax p).val - k, by omega⟩) src) ∧
      (∀ p : Coord3D (M * S), (bAxisCoord ax p).val / S * S < k →
        Mesh3D.runSteps P.trans (1 + k) cfg p dst =
          cfg (bAxisSet ax p ⟨(bAxisCoord ax p).val % S, by
            have : (bAxisCoord ax p).val % S < S := Nat.mod_lt _ hS
            have hM : 0 < M := Nat.pos_of_ne_zero (by
              intro h0; subst h0; exact Fin.elim0 (p.1.cast (Nat.zero_mul S)))
            calc (bAxisCoord ax p).val % S < S := this
              _ = 1 * S := (Nat.one_mul S).symm
              _ ≤ M * S := Nat.mul_le_mul_right S hM⟩) src) ∧
      (∀ p r, r ≠ dst → r ≠ tmp → Mesh3D.runSteps P.trans (1 + k) cfg p r = cfg p r) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun p _ => ?_, fun p h => by omega, fun p r hrd hrt => ?_⟩
      · simp only [P, Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply,
          RingMesh3D.trans_toMesh3D, broadcastAxisRing3D, ite_true, evalRingOp_load,
          evalRingSrc_self]
        congr 1
        have hsub : (⟨(bAxisCoord ax p).val - 0, by omega⟩ : Fin (M * S)) = bAxisCoord ax p :=
          Fin.ext (Nat.sub_zero _)
        rw [hsub, bAxisSet_bAxisCoord]
      · simp only [P, Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply,
          RingMesh3D.trans_toMesh3D, broadcastAxisRing3D, ite_true, hrt, ite_false,
          evalRingOp_load, evalRingSrc_self]
    | succ k ih =>
      intro hk
      obtain ⟨ihTmp, ihDst, ihOther⟩ := ih (by omega)
      have hne0 : 1 + k ≠ 0 := by omega
      have hsub : 1 + k - 1 = k := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        have hpos : 0 < (bAxisCoord ax p).val := by omega
        rw [show 1 + (k + 1) = (1 + k) + 1 by omega, Mesh3D.runSteps_succ, Mesh3D.step_apply,
          RingMesh3D.trans_toMesh3D]
        simp only [broadcastAxisRing3D, hne0, ite_false, ite_true, evalRingOp_load,
          evalRingSrc_nbr, neighbor3D_bAxisPrev ax p hpos, Option.map_some]
        have hcoord : bAxisCoord ax (bAxisSet ax p ⟨(bAxisCoord ax p).val - 1, by omega⟩) =
            ⟨(bAxisCoord ax p).val - 1, by omega⟩ := by cases ax <;> rfl
        rw [ihTmp _ (by rw [hcoord]; dsimp only; omega)]
        congr 1
        cases ax
        · exact Prod.ext (Fin.ext (by dsimp only [bAxisSet, bAxisCoord]; omega)) rfl
        · exact Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only [bAxisSet, bAxisCoord]; omega)) rfl)
        · exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp only [bAxisSet, bAxisCoord]; omega)))
      · intro p hp
        rw [show 1 + (k + 1) = (1 + k) + 1 by omega, Mesh3D.runSteps_succ, Mesh3D.step_apply,
          RingMesh3D.trans_toMesh3D]
        simp only [broadcastAxisRing3D, hne0, ite_false, hdst, ite_true, hsub]
        by_cases hhit : (bAxisCoord ax p).val / S * S = k
        · simp only [hhit, ite_true, evalRingOp_load, evalRingSrc_self]
          have hge : k ≤ (bAxisCoord ax p).val := by
            have hdm := Nat.div_add_mod (bAxisCoord ax p).val S
            rw [Nat.mul_comm] at hdm
            omega
          rw [ihTmp p hge]
          congr 1
          have hrem : (bAxisCoord ax p).val - k = (bAxisCoord ax p).val % S := by
            have hdm := Nat.div_add_mod (bAxisCoord ax p).val S
            rw [Nat.mul_comm] at hdm
            omega
          cases ax
          · exact Prod.ext (Fin.ext (by dsimp only [bAxisSet, bAxisCoord] at hrem ⊢; exact hrem))
              rfl
          · exact Prod.ext rfl (Prod.ext
              (Fin.ext (by dsimp only [bAxisSet, bAxisCoord] at hrem ⊢; exact hrem)) rfl)
          · exact Prod.ext rfl (Prod.ext rfl
              (Fin.ext (by dsimp only [bAxisSet, bAxisCoord] at hrem ⊢; exact hrem)))
        · simp only [hhit, ite_false, evalRingOp_load, evalRingSrc_self]
          exact ihDst p (by omega)
      · intro p r hrd hrt
        rw [show 1 + (k + 1) = (1 + k) + 1 by omega, Mesh3D.runSteps_succ, Mesh3D.step_apply,
          RingMesh3D.trans_toMesh3D]
        simp only [broadcastAxisRing3D, hne0, hrt, hrd, ite_false, evalRingOp_load,
          evalRingSrc_self]
        exact ihOther p r hrd hrt
  obtain ⟨_, hdstEnd, hothEnd⟩ := hinv (M * S) le_rfl
  refine ⟨fun p => ?_, fun p r hrd hrt => ?_⟩
  · rw [Mesh3D.run_eq_runSteps, RingMesh3D.steps_toMesh3D]
    refine hdstEnd p ?_
    have hlt : (bAxisCoord ax p).val < M * S := (bAxisCoord ax p).isLt
    have hdm := Nat.div_add_mod (bAxisCoord ax p).val S
    rw [Nat.mul_comm] at hdm
    omega
  · rw [Mesh3D.run_eq_runSteps, RingMesh3D.steps_toMesh3D]
    exact hothEnd p r hrd hrt

/-- Broadcast block `(0, 0, 0)` of side `S` from register `src` into register `dst` of all
`M × M × M` blocks inside a `(M * S) × (M * S) × (M * S)` `RingMesh3D` in `3 * (M * S + 1)`
steps. -/
def RingMesh3D.broadcastBlock3D {M S R : ℕ} (src dst tmp : Fin R) :
    RingMesh3D (M * S) R :=
  ((broadcastAxisRing3D .axX src dst tmp).seq (broadcastAxisRing3D .axY dst dst tmp)).seq
    (broadcastAxisRing3D .axZ dst dst tmp)

@[simp] theorem RingMesh3D.steps_broadcastBlock3D {M S R : ℕ} (src dst tmp : Fin R) :
    (RingMesh3D.broadcastBlock3D (M := M) (S := S) src dst tmp).steps = 3 * (M * S + 1) := by
  dsimp only [RingMesh3D.broadcastBlock3D]
  simp only [RingMesh3D.steps_seq]
  dsimp only [broadcastAxisRing3D]
  ring

theorem RingMesh3D.run_broadcastBlock3D {M S R : ℕ} (hS : 0 < S) (src dst tmp : Fin R)
    (hdst : dst ≠ tmp) (α : Type*) [Ring α] (cfg : Coord3D (M * S) → Fin R → α) :
    (∀ (b : Coord3D M) (lp : Coord3D S),
      ((RingMesh3D.broadcastBlock3D (M := M) (S := S) src dst tmp).toMesh3D α).run cfg
          (gridCoord3D 0 0 0 ⟨by omega, by omega, by omega⟩ b lp) dst =
        cfg (gridCoord3D (M := M) (S := S) 0 0 0 ⟨by omega, by omega, by omega⟩
          (⟨0, by have := b.1.isLt; omega⟩, ⟨0, by have := b.2.1.isLt; omega⟩,
            ⟨0, by have := b.2.2.isLt; omega⟩) lp) src) ∧
    (∀ p r, r ≠ dst → r ≠ tmp →
      ((RingMesh3D.broadcastBlock3D (M := M) (S := S) src dst tmp).toMesh3D α).run cfg p r =
        cfg p r) := by
  dsimp only [RingMesh3D.broadcastBlock3D]
  simp only [RingMesh3D.toMesh3D_seq, Mesh3D.run_seq]
  have h1 := run_broadcastAxisRing3D (M := M) (S := S) hS .axX src dst tmp hdst α cfg
  set cfg1 := ((broadcastAxisRing3D (M := M) (S := S) .axX src dst tmp).toMesh3D α).run cfg
  have h2 := run_broadcastAxisRing3D (M := M) (S := S) hS .axY dst dst tmp hdst α cfg1
  set cfg2 := ((broadcastAxisRing3D (M := M) (S := S) .axY dst dst tmp).toMesh3D α).run cfg1
  have h3 := run_broadcastAxisRing3D (M := M) (S := S) hS .axZ dst dst tmp hdst α cfg2
  refine ⟨fun b lp => ?_, fun p r hrd hrt => by
    rw [h3.2 p r hrd hrt, h2.2 p r hrd hrt, h1.2 p r hrd hrt]⟩
  rw [h3.1, h2.1, h1.1]
  congr 1
  exact Prod.ext
    (Fin.ext (by simp [bAxisSet, bAxisCoord, Nat.mod_eq_of_lt lp.1.isLt]))
    (Prod.ext
      (Fin.ext (by simp [bAxisSet, bAxisCoord, Nat.mod_eq_of_lt lp.2.1.isLt]))
      (Fin.ext (by simp [bAxisSet, bAxisCoord, Nat.mod_eq_of_lt lp.2.2.isLt])))

/-- One-axis additive reduction wave on `RingMesh3D (M * S) R` in `1 + M * S` steps. -/
private def reduceSumAxisRing3D {M S R : ℕ} (ax : BAxis3D) (src acc tmp : Fin R) :
    RingMesh3D (M * S) R where
  steps := 1 + M * S
  prog := fun t p r =>
    if t = 0 then
      if r = tmp then .load (.self src)
      else if r = acc then .zero
      else .load (.self r)
    else
      let k := t - 1
      if r = tmp then .load (.nbr (bAxisNextDir ax) tmp)
      else if r = acc then
        if k % S = 0 ∧ (bAxisCoord ax p).val < S then .add (.self acc) (.self tmp)
        else .load (.self acc)
      else .load (.self r)

private theorem run_reduceSumAxisRing3D {M S R : ℕ} (hS : 0 < S) (ax : BAxis3D)
    (src acc tmp : Fin R) (hacc : acc ≠ tmp) (α : Type*) [Ring α]
    (cfg : Coord3D (M * S) → Fin R → α) :
    (∀ (p : Coord3D (M * S)) (hp : (bAxisCoord ax p).val < S),
      ((reduceSumAxisRing3D (M := M) (S := S) ax src acc tmp).toMesh3D α).run cfg p acc =
        ∑ b : Fin M, cfg (bAxisSet ax p ⟨b.val * S + (bAxisCoord ax p).val, by
          calc b.val * S + (bAxisCoord ax p).val < b.val * S + S := by omega
            _ = (b.val + 1) * S := by ring
            _ ≤ M * S := Nat.mul_le_mul_right S b.isLt⟩) src) ∧
    (∀ p r, r ≠ acc → r ≠ tmp →
      ((reduceSumAxisRing3D (M := M) (S := S) ax src acc tmp).toMesh3D α).run cfg p r =
        cfg p r) := by
  let P := (reduceSumAxisRing3D (M := M) (S := S) ax src acc tmp).toMesh3D α
  have hinv : ∀ k ≤ M * S,
      (∀ p : Coord3D (M * S),
        Mesh3D.runSteps P.trans (1 + k) cfg p tmp =
          if h : (bAxisCoord ax p).val + k < M * S then
            cfg (bAxisSet ax p ⟨(bAxisCoord ax p).val + k, h⟩) src
          else 0) ∧
      (∀ (p : Coord3D (M * S)) (hp : (bAxisCoord ax p).val < S),
        Mesh3D.runSteps P.trans (1 + k) cfg p acc =
          ∑ b ∈ Finset.univ.filter (fun b : Fin M => b.val * S < k),
            cfg (bAxisSet ax p ⟨b.val * S + (bAxisCoord ax p).val, by
              calc b.val * S + (bAxisCoord ax p).val < b.val * S + S := by omega
                _ = (b.val + 1) * S := by ring
                _ ≤ M * S := Nat.mul_le_mul_right S b.isLt⟩) src) ∧
      (∀ p r, r ≠ acc → r ≠ tmp → Mesh3D.runSteps P.trans (1 + k) cfg p r = cfg p r) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun p => ?_, fun p _ => ?_, fun p r hra hrt => ?_⟩
      · simp only [P, Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply,
          RingMesh3D.trans_toMesh3D, reduceSumAxisRing3D, ite_true, evalRingOp_load,
          evalRingSrc_self, add_zero, Fin.isLt, dite_true]
        congr 1
        exact (bAxisSet_bAxisCoord ax p).symm
      · simp only [P, Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply,
          RingMesh3D.trans_toMesh3D, reduceSumAxisRing3D, ite_true, hacc, ite_false,
          evalRingOp_zero, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
      · simp only [P, Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply,
          RingMesh3D.trans_toMesh3D, reduceSumAxisRing3D, ite_true, hrt, hra, ite_false,
          evalRingOp_load, evalRingSrc_self]
    | succ k ih =>
      intro hk
      obtain ⟨ihTmp, ihAcc, ihOther⟩ := ih (by omega)
      have hne0 : 1 + k ≠ 0 := by omega
      have hsub : 1 + k - 1 = k := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro p
        rw [show 1 + (k + 1) = (1 + k) + 1 by omega, Mesh3D.runSteps_succ, Mesh3D.step_apply,
          RingMesh3D.trans_toMesh3D]
        simp only [reduceSumAxisRing3D, hne0, ite_false, ite_true, evalRingOp_load,
          evalRingSrc_nbr]
        by_cases h1 : (bAxisCoord ax p).val + 1 < M * S
        · rw [neighbor3D_bAxisNext ax p h1, Option.map_some]
          dsimp only
          rw [ihTmp]
          have hcoord : (bAxisCoord ax (bAxisSet ax p ⟨(bAxisCoord ax p).val + 1, h1⟩)).val =
              (bAxisCoord ax p).val + 1 := by cases ax <;> rfl
          by_cases h2 : (bAxisCoord ax p).val + (k + 1) < M * S
          · have h2' : (bAxisCoord ax (bAxisSet ax p ⟨(bAxisCoord ax p).val + 1, h1⟩)).val + k <
                M * S := by omega
            simp only [h2, h2', dite_true]
            congr 1
            cases ax
            · exact Prod.ext (Fin.ext (by dsimp only [bAxisSet, bAxisCoord]; omega)) rfl
            · exact Prod.ext rfl (Prod.ext
                (Fin.ext (by dsimp only [bAxisSet, bAxisCoord]; omega)) rfl)
            · exact Prod.ext rfl (Prod.ext rfl
                (Fin.ext (by dsimp only [bAxisSet, bAxisCoord]; omega)))
          · have h2' : ¬ ((bAxisCoord ax (bAxisSet ax p ⟨(bAxisCoord ax p).val + 1, h1⟩)).val + k <
                M * S) := by omega
            simp only [h2, h2', dite_false]
        · have hnone : neighbor3D p (bAxisNextDir ax) = none := by
            cases ax <;> dsimp only [bAxisCoord, bAxisNextDir] at h1 ⊢ <;> simp [h1]
          have h2 : ¬ ((bAxisCoord ax p).val + (k + 1) < M * S) := by omega
          simp [hnone, h2]
      · intro p hp
        rw [show 1 + (k + 1) = (1 + k) + 1 by omega, Mesh3D.runSteps_succ, Mesh3D.step_apply,
          RingMesh3D.trans_toMesh3D]
        simp only [reduceSumAxisRing3D, hne0, ite_false, hacc, ite_true, hsub]
        by_cases hmod : k % S = 0
        · simp only [hmod, hp, and_self, ite_true, evalRingOp_add, evalRingSrc_self, ihAcc p hp,
            ihTmp p]
          have hqlt : k / S < M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          let b₀ : Fin M := ⟨k / S, hqlt⟩
          have hb0_mul : b₀.val * S = k := by
            have hdm := Nat.div_add_mod k S
            rw [hmod, add_zero, Nat.mul_comm] at hdm
            exact hdm
          have hltMS : (bAxisCoord ax p).val + k < M * S := by
            calc (bAxisCoord ax p).val + k < S + b₀.val * S := by omega
              _ = (b₀.val + 1) * S := by ring
              _ ≤ M * S := Nat.mul_le_mul_right S b₀.isLt
          simp only [hltMS, dite_true]
          have hfilt : (Finset.univ.filter (fun b : Fin M => b.val * S < k + 1)) =
              insert b₀ (Finset.univ.filter (fun b : Fin M => b.val * S < k)) := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            constructor
            · intro hlt
              by_cases heq : b.val * S = k
              · left
                have : b.val * S = b₀.val * S := heq.trans hb0_mul.symm
                exact Nat.eq_of_mul_eq_mul_right hS this
              · right; omega
            · rintro (heq | hlt)
              · rw [heq, hb0_mul]; omega
              · omega
          have hnot : b₀ ∉ Finset.univ.filter (fun b : Fin M => b.val * S < k) := by
            simp [hb0_mul]
          rw [hfilt, Finset.sum_insert hnot, add_comm]
          congr 1
          congr 1
          cases ax
          · exact Prod.ext (Fin.ext (by dsimp only [bAxisSet, bAxisCoord]; omega)) rfl
          · exact Prod.ext rfl (Prod.ext
              (Fin.ext (by dsimp only [bAxisSet, bAxisCoord]; omega)) rfl)
          · exact Prod.ext rfl (Prod.ext rfl
              (Fin.ext (by dsimp only [bAxisSet, bAxisCoord]; omega)))
        · simp only [hmod, false_and, ite_false, evalRingOp_load, evalRingSrc_self, ihAcc p hp]
          congr 1
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hlt; omega
          · intro hlt
            by_contra hge
            have heq : b.val * S = k := by omega
            have : k % S = 0 := by rw [← heq, Nat.mul_mod_left]
            exact hmod this
      · intro p r hra hrt
        rw [show 1 + (k + 1) = (1 + k) + 1 by omega, Mesh3D.runSteps_succ, Mesh3D.step_apply,
          RingMesh3D.trans_toMesh3D]
        simp only [reduceSumAxisRing3D, hne0, hrt, hra, ite_false, evalRingOp_load,
          evalRingSrc_self]
        exact ihOther p r hra hrt
  obtain ⟨_, haccEnd, hothEnd⟩ := hinv (M * S) le_rfl
  refine ⟨fun p hp => ?_, fun p r hra hrt => ?_⟩
  · rw [Mesh3D.run_eq_runSteps, RingMesh3D.steps_toMesh3D]
    change Mesh3D.runSteps P.trans (1 + M * S) cfg p acc = _
    rw [haccEnd p hp]
    have hfilt : (Finset.univ.filter fun b : Fin M => b.val * S < M * S) = Finset.univ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.mul_lt_mul_of_pos_right b.isLt hS
    rw [hfilt]
  · rw [Mesh3D.run_eq_runSteps, RingMesh3D.steps_toMesh3D]
    exact hothEnd p r hra hrt

/-- Sum register `src` across all `M × M × M` blocks of side `S` into register `acc` at block
`(0, 0, 0)` on `RingMesh3D (M * S) R` in `3 * (M * S + 1)` steps. -/
def RingMesh3D.reduceSumBlock3D {M S R : ℕ} (src acc tmp : Fin R) :
    RingMesh3D (M * S) R :=
  ((reduceSumAxisRing3D .axZ src acc tmp).seq (reduceSumAxisRing3D .axY acc acc tmp)).seq
    (reduceSumAxisRing3D .axX acc acc tmp)

@[simp] theorem RingMesh3D.steps_reduceSumBlock3D {M S R : ℕ} (src acc tmp : Fin R) :
    (RingMesh3D.reduceSumBlock3D (M := M) (S := S) src acc tmp).steps = 3 * (M * S + 1) := by
  dsimp only [RingMesh3D.reduceSumBlock3D]
  simp only [RingMesh3D.steps_seq]
  dsimp only [reduceSumAxisRing3D]
  ring

theorem RingMesh3D.run_reduceSumBlock3D {M S R : ℕ} (hM : 0 < M) (hS : 0 < S)
    (src acc tmp : Fin R) (hacc : acc ≠ tmp) (α : Type*) [Ring α]
    (cfg : Coord3D (M * S) → Fin R → α) :
    (∀ lp : Coord3D S,
      ((RingMesh3D.reduceSumBlock3D (M := M) (S := S) src acc tmp).toMesh3D α).run cfg
          (gridCoord3D 0 0 0 ⟨by omega, by omega, by omega⟩
            (⟨0, hM⟩, ⟨0, hM⟩, ⟨0, hM⟩) lp) acc =
        ∑ b : Coord3D M,
          cfg (gridCoord3D 0 0 0 ⟨by omega, by omega, by omega⟩ b lp) src) ∧
    (∀ p r, r ≠ acc → r ≠ tmp →
      ((RingMesh3D.reduceSumBlock3D (M := M) (S := S) src acc tmp).toMesh3D α).run cfg p r =
        cfg p r) := by
  dsimp only [RingMesh3D.reduceSumBlock3D]
  simp only [RingMesh3D.toMesh3D_seq, Mesh3D.run_seq]
  have h1 := run_reduceSumAxisRing3D (M := M) (S := S) hS .axZ src acc tmp hacc α cfg
  set cfg1 := ((reduceSumAxisRing3D (M := M) (S := S) .axZ src acc tmp).toMesh3D α).run cfg
  have h2 := run_reduceSumAxisRing3D (M := M) (S := S) hS .axY acc acc tmp hacc α cfg1
  set cfg2 := ((reduceSumAxisRing3D (M := M) (S := S) .axY acc acc tmp).toMesh3D α).run cfg1
  have h3 := run_reduceSumAxisRing3D (M := M) (S := S) hS .axX acc acc tmp hacc α cfg2
  refine ⟨fun lp => ?_, fun p r hra hrt => by
    rw [h3.2 p r hra hrt, h2.2 p r hra hrt, h1.2 p r hra hrt]⟩
  rw [h3.1 _ (by simp [bAxisCoord]), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun bx _ => ?_
  rw [h2.1 _ (by simp [bAxisCoord, bAxisSet]), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun by_ _ => ?_
  rw [h1.1 _ (by simp [bAxisCoord, bAxisSet])]
  refine Finset.sum_congr rfl fun bz _ => ?_
  congr 1
  exact Prod.ext (Fin.ext (by simp [bAxisSet, bAxisCoord]))
    (Prod.ext (Fin.ext (by simp [bAxisSet, bAxisCoord]))
      (Fin.ext (by simp [bAxisSet, bAxisCoord])))

end Papers.arxiv_2412_14441
