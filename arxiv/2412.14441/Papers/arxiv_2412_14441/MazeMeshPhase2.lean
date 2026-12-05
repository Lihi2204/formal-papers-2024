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

public import Papers.arxiv_2412_14441.MazeMeshOps
public import Papers.arxiv_2412_14441.MazeMeshPhase1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 (Theorem 5): Phase 2 Top-Down Refinement 3-D Mesh Program

This module implements **Phase 2** (`mazePhase2`) of Theorem 5 (`thm:3dmaze`) on the recursive
3-D mesh architecture from `MazeMeshOps` and `MazeMeshPhase1`. Starting from a configuration
satisfying `Phase1Post` (saved `dyadicUnionDist`, `wsActRow`, `wsActCol` at every internal level)
and an active-pair matrix `A` stored in `portalActivePair` at the root interface, `mazePhase2`:

1. Lifts `A` to `UnionPortal r × UnionPortal r` via 64 oblivious `routeTransfer` passes.
2. Runs `algASquareRounds (unionCount r)` rounds of 3-matmul binary midpoint halving
   (`halveLoop`) using `algAMatMulForN (c / 2) (unionCount r)`.
3. Computes inter-octant diagonal activation via 2 broadcast calls to `algAMatMulForN`.
4. Scatters `childActiveFromUnion` to the 8 children via 8 oblivious `routeTransfer` passes.
5. Recurses in parallel on all 8 children, reducing at level `0` to a 16-step `8 × 8` OR-sweep
   setting `marked` at every voxel `(0, 0, 0)` of its leaf box.

## Main definitions

* `Papers.arxiv_2412_14441.mazePhase2`: top-down Phase 2 synchronous 3-D mesh program.

## Main results

* `Papers.arxiv_2412_14441.steps_mazePhase2_zero`,
  `Papers.arxiv_2412_14441.steps_mazePhase2_succ`: exact step-count recurrence of Phase 2.
* `Papers.arxiv_2412_14441.run_mazePhase2`: exact correctness of Phase 2 matching
  `topDownMark` at every voxel of the subcube.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Base-Level (`r = 0`) OR-Reduction (`basePhase2`, 16 steps) -/

/-- One step OR-shifting `routeSlot.2.1` in the `-y` direction (reading from `.yp`). -/
private def orMinusY8 : Mesh3D 8 MazeState where
  steps := 1
  trans := fun _ _ s nbr =>
    match nbr .yp with
    | some ns =>
      { s with routeSlot := (s.routeSlot.1, s.routeSlot.2.1 || ns.routeSlot.2.1,
          s.routeSlot.2.2.1, s.routeSlot.2.2.2) }
    | none => s

/-- One step OR-shifting `routeSlot.2.1` in the `-x` direction (reading from `.xp`). -/
private def orMinusX8 : Mesh3D 8 MazeState where
  steps := 1
  trans := fun _ _ s nbr =>
    match nbr .xp with
    | some ns =>
      { s with routeSlot := (s.routeSlot.1, s.routeSlot.2.1 || ns.routeSlot.2.1,
          s.routeSlot.2.2.1, s.routeSlot.2.2.2) }
    | none => s

private theorem run_repeat_orMinusY8 (k : ℕ) (cfg : Coord3D 8 → MazeState) (p : Coord3D 8) :
    ((orMinusY8.repeatProg k).run cfg p).routeSlot.2.1 = true ↔
      ∃ dy ≤ k, ∃ h : p.2.1.val + dy < 8,
        (cfg (p.1, ⟨p.2.1.val + dy, h⟩, p.2.2)).routeSlot.2.1 = true := by
  induction k generalizing p with
  | zero =>
    simp only [Mesh3D.run_repeatProg, Function.iterate_zero_apply, Nat.le_zero]
    constructor
    · intro h; exact ⟨0, rfl, by simp, by simpa using h⟩
    · rintro ⟨dy, rfl, _, h⟩; simpa using h
  | succ k ih =>
    rw [Mesh3D.run_repeatProg, Function.iterate_succ_apply', ← Mesh3D.run_repeatProg]
    set prev := (orMinusY8.repeatProg k).run cfg
    change (orMinusY8.trans 0 p (prev p)
      (fun d => (neighbor3D p d).map prev)).routeSlot.2.1 = true ↔ _
    dsimp only [orMinusY8]
    by_cases hlt : p.2.1.val + 1 < 8
    · have hnbr : neighbor3D p .yp = some (p.1, ⟨p.2.1.val + 1, hlt⟩, p.2.2) := by
        simp [hlt]
      rw [hnbr, Option.map_some]
      have hp1 : (prev p).routeSlot.2.1 = true ↔ _ := ih p
      have hp2 : (prev (p.1, ⟨p.2.1.val + 1, hlt⟩, p.2.2)).routeSlot.2.1 = true ↔ _ :=
        ih (p.1, ⟨p.2.1.val + 1, hlt⟩, p.2.2)
      simp only [Bool.or_eq_true, hp1, hp2]
      constructor
      · rintro (⟨dy, hdy, hlt', h⟩ | ⟨dy, hdy, hlt', h⟩)
        · exact ⟨dy, Nat.le_succ_of_le hdy, hlt', h⟩
        · have hlt'' : p.2.1.val + 1 + dy < 8 := hlt'
          refine ⟨dy + 1, Nat.succ_le_succ hdy, by omega, ?_⟩
          have hfin : (⟨p.2.1.val + (dy + 1), by omega⟩ : Fin 8) =
              ⟨p.2.1.val + 1 + dy, hlt''⟩ := Fin.ext (by dsimp only; omega)
          rwa [hfin]
      · rintro ⟨dy, hdy, hlt', h⟩
        cases dy with
        | zero => exact Or.inl ⟨0, Nat.zero_le _, hlt', h⟩
        | succ d =>
          right
          have hlt'' : p.2.1.val + 1 + d < 8 := by omega
          refine ⟨d, Nat.le_of_succ_le_succ hdy, hlt'', ?_⟩
          have hfin : (⟨p.2.1.val + 1 + d, hlt''⟩ : Fin 8) =
              ⟨p.2.1.val + (d + 1), hlt'⟩ := Fin.ext (by dsimp only; omega)
          rwa [hfin]
    · have hnbr : neighbor3D p .yp = none := by
        simp [hlt]
      rw [hnbr, Option.map_none]
      have hp1 : (prev p).routeSlot.2.1 = true ↔ _ := ih p
      rw [hp1]
      constructor
      · rintro ⟨dy, hdy, hlt', h⟩; exact ⟨dy, Nat.le_succ_of_le hdy, hlt', h⟩
      · rintro ⟨dy, _, hlt', h⟩
        have hdy0 : dy = 0 := by omega
        subst hdy0; exact ⟨0, Nat.zero_le _, hlt', h⟩

private theorem run_repeat_orMinusX8 (k : ℕ) (cfg : Coord3D 8 → MazeState) (p : Coord3D 8) :
    ((orMinusX8.repeatProg k).run cfg p).routeSlot.2.1 = true ↔
      ∃ dx ≤ k, ∃ h : p.1.val + dx < 8,
        (cfg (⟨p.1.val + dx, h⟩, p.2.1, p.2.2)).routeSlot.2.1 = true := by
  induction k generalizing p with
  | zero =>
    simp only [Mesh3D.run_repeatProg, Function.iterate_zero_apply, Nat.le_zero]
    constructor
    · intro h; exact ⟨0, rfl, by simp, by simpa using h⟩
    · rintro ⟨dx, rfl, _, h⟩; simpa using h
  | succ k ih =>
    rw [Mesh3D.run_repeatProg, Function.iterate_succ_apply', ← Mesh3D.run_repeatProg]
    set prev := (orMinusX8.repeatProg k).run cfg
    change (orMinusX8.trans 0 p (prev p)
      (fun d => (neighbor3D p d).map prev)).routeSlot.2.1 = true ↔ _
    dsimp only [orMinusX8]
    by_cases hlt : p.1.val + 1 < 8
    · have hnbr : neighbor3D p .xp = some (⟨p.1.val + 1, hlt⟩, p.2.1, p.2.2) := by
        simp [hlt]
      rw [hnbr, Option.map_some]
      have hp1 : (prev p).routeSlot.2.1 = true ↔ _ := ih p
      have hp2 : (prev (⟨p.1.val + 1, hlt⟩, p.2.1, p.2.2)).routeSlot.2.1 = true ↔ _ :=
        ih (⟨p.1.val + 1, hlt⟩, p.2.1, p.2.2)
      simp only [Bool.or_eq_true, hp1, hp2]
      constructor
      · rintro (⟨dx, hdx, hlt', h⟩ | ⟨dx, hdx, hlt', h⟩)
        · exact ⟨dx, Nat.le_succ_of_le hdx, hlt', h⟩
        · have hlt'' : p.1.val + 1 + dx < 8 := hlt'
          refine ⟨dx + 1, Nat.succ_le_succ hdx, by omega, ?_⟩
          have hfin : (⟨p.1.val + (dx + 1), by omega⟩ : Fin 8) =
              ⟨p.1.val + 1 + dx, hlt''⟩ := Fin.ext (by dsimp only; omega)
          rwa [hfin]
      · rintro ⟨dx, hdx, hlt', h⟩
        cases dx with
        | zero => exact Or.inl ⟨0, Nat.zero_le _, hlt', h⟩
        | succ d =>
          right
          have hlt'' : p.1.val + 1 + d < 8 := by omega
          refine ⟨d, Nat.le_of_succ_le_succ hdx, hlt'', ?_⟩
          have hfin : (⟨p.1.val + 1 + d, hlt''⟩ : Fin 8) =
              ⟨p.1.val + (d + 1), hlt'⟩ := Fin.ext (by dsimp only; omega)
          rwa [hfin]
    · have hnbr : neighbor3D p .xp = none := by
        simp [hlt]
      rw [hnbr, Option.map_none]
      have hp1 : (prev p).routeSlot.2.1 = true ↔ _ := ih p
      rw [hp1]
      constructor
      · rintro ⟨dx, hdx, hlt', h⟩; exact ⟨dx, Nat.le_succ_of_le hdx, hlt', h⟩
      · rintro ⟨dx, _, hlt', h⟩
        have hdx0 : dx = 0 := by omega
        subst hdx0; exact ⟨0, Nat.zero_le _, hlt', h⟩

/-- Level-0 (`r = 0`) Phase 2 program (`16` steps): OR-reduces `portalActivePair` across the
`8 × 8` `z = 0` plane back to `(0, 0, 0)` and writes the result to `marked`. -/
def basePhase2 : Mesh3D 8 MazeState :=
  let stepLoad : Mesh3D 8 MazeState :=
    Mesh3D.localStep fun _ s => { s with routeSlot := (0, s.portalActivePair, false, false) }
  let stepMark : Mesh3D 8 MazeState :=
    Mesh3D.localStep fun p s =>
      if p = (0, 0, 0) then { s with marked := s.routeSlot.2.1 } else s
  ((stepLoad.seq (orMinusY8.repeatProg 7)).seq (orMinusX8.repeatProg 7)).seq stepMark

/-- Exact step count `16` of `basePhase2`. -/
theorem steps_basePhase2 : basePhase2.steps = 16 := by
  dsimp only [basePhase2]
  simp only [Mesh3D.steps_seq, Mesh3D.steps_localStep, Mesh3D.steps_repeatProg]
  rfl

/-- Exact semantics of `basePhase2` at `(0, 0, 0)`: `marked = true` iff some level-0 portal pair
`(p₁, p₂)` has `portalActivePair = true`. -/
theorem run_basePhase2 (cfg : Coord3D 8 → MazeState) :
    (basePhase2.run cfg (0, 0, 0)).marked = true ↔
      ∃ p₁ p₂ : Portal 0,
        (cfg (⟨p₁.val, p₁.isLt⟩, ⟨p₂.val, p₂.isLt⟩, 0)).portalActivePair = true := by
  dsimp only [basePhase2]
  simp only [Mesh3D.run_seq, Mesh3D.run_localStep, ite_true]
  rw [run_repeat_orMinusX8]
  constructor
  · rintro ⟨dx, _, hx, h⟩
    rw [run_repeat_orMinusY8] at h
    obtain ⟨dy, _, hy, h2⟩ := h
    have hx8 : dx < 8 := by simpa using hx
    have hy8 : dy < 8 := by simpa using hy
    refine ⟨⟨dx, hx8⟩, ⟨dy, hy8⟩, ?_⟩
    simpa only [Fin.val_zero, zero_add] using h2
  · rintro ⟨p₁, p₂, hp⟩
    have hp₁ : p₁.val < 8 := p₁.isLt
    have hp₂ : p₂.val < 8 := p₂.isLt
    refine ⟨p₁.val, by omega, by simp [hp₁], ?_⟩
    rw [run_repeat_orMinusY8]
    refine ⟨p₂.val, by omega, by simp [hp₂], ?_⟩
    simpa only [Fin.val_zero, zero_add] using hp

/-! ### Phase 2 Level-`(r + 1)` Building Blocks and Full `mazePhase2` Program -/

/-- Single `(k₁, k₂)` lift pass moving parent `portalActivePair` to workspace `wsActive`. -/
noncomputable def liftPass (c : ℝ) (r : ℕ) (k₁ k₂ : Fin 8) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  let P : Portal (r + 1) × Portal (r + 1) → Bool := fun pp =>
    (candAt r pp.1 k₁).isSome && (candAt r pp.2 k₂).isSome
  let defU : UnionPortal r := ⟨0, unionCount_pos r⟩
  let dst : Portal (r + 1) × Portal (r + 1) → Coord3D (mazeBoxSide c (r + 1)) := fun pp =>
    wsPos c r ((candAt r pp.1 k₁).getD defU, (candAt r pp.2 k₂).getD defU)
  let hdst : ∀ a b, P a = true → P b = true → dst a = dst b → a = b := by
    intro a b ha hb hEq
    have hws := wsPos_injective c r hEq
    simp only [P, Bool.and_eq_true, Option.isSome_iff_exists] at ha hb
    obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := ha
    obtain ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ := hb
    have h1 : u₁ = v₁ := by simpa [hu₁, hv₁] using (Prod.mk.inj hws).1
    have h2 : u₂ = v₂ := by simpa [hu₂, hv₂] using (Prod.mk.inj hws).2
    subst h1; subst h2
    exact Prod.ext
      (parentCandPortals_disjoint r ((mem_parentCandPortals_iff_candAt r a.1 u₁).mpr ⟨k₁, hu₁⟩)
        ((mem_parentCandPortals_iff_candAt r b.1 u₁).mpr ⟨k₁, hv₁⟩))
      (parentCandPortals_disjoint r ((mem_parentCandPortals_iff_candAt r a.2 u₂).mpr ⟨k₂, hu₂⟩)
        ((mem_parentCandPortals_iff_candAt r b.2 u₂).mpr ⟨k₂, hv₂⟩))
  routeTransfer P (portalPos c (r + 1)) dst
    (fun a b _ _ h => portalPos_injective c (r + 1) h) hdst
    (fun _ s => (0, s.portalActivePair, false, false))
    (fun _ s pkt => { s with wsActive := s.wsActive || (pkt.2.1 && s.wsActRow && s.wsActCol) })

/-- Phase 2 Step 1: Initialize `wsActive := false` and run all 64 `(k₁, k₂)` lift passes. -/
noncomputable def liftFromParent (c : ℝ) (r : ℕ) : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  let stepInit : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p s =>
      match wsLookup c r p with
      | some _ => { s with wsActive := false }
      | none => s
  let passes : List (Mesh3D (mazeBoxSide c (r + 1)) MazeState) :=
    (List.finRange 8).flatMap fun k₁ => (List.finRange 8).map fun k₂ => liftPass c r k₁ k₂
  stepInit.seq (Mesh3D.seqList passes)

private noncomputable def halveStage1 (c : ℝ) (r s : ℕ) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  let load1 : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p st =>
      match wsLookup c r p with
      | some (u₁, u₂) =>
        let aVal : Option (ℕ × ℕ) :=
          match readMazeWeight st.wsUnionDist with
          | some (d, hp) => if hp = 2 ^ s then some (d, u₂.val) else none
          | none => none
        let bVal : Option (ℕ × ℕ) :=
          match readMazeWeight st.wsUnionDist with
          | some (d, hp) => if hp ≤ 2 ^ s then some (d, u₁.val) else none
          | none => none
        { st with algM := fun reg =>
            if reg = 0 then some aVal else if reg = 1 then some bVal else st.algM reg }
      | none => st
  let mul1 : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    embedWsAlg c r (·.algM) (fun st v => { st with algM := v }) midOptAdd midOptMul
      (algAMatMulForN (c / 2) (unionCount r))
  let store1 : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p st =>
      match wsLookup c r p with
      | some _ => { st with wsMid := match st.algM 2 with | some v => v | none => none }
      | none => st
  (load1.seq mul1).seq store1

private noncomputable def wsAlgBStage (c : ℝ) (r : ℕ)
    (fA fB : UnionPortal r → UnionPortal r → MazeState → Bool × Option ℕ)
    (store : MazeState → Bool → MazeState) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  let load : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p st =>
      match wsLookup c r p with
      | some (u₁, u₂) =>
        { st with algB := fun reg =>
            if reg = 0 then some (fA u₁ u₂ st) else if reg = 1 then some (fB u₁ u₂ st)
            else st.algB reg }
      | none => st
  let mul : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    embedWsAlg c r (·.algB) (fun st v => { st with algB := v }) bcastAdd bcastMul
      (algAMatMulForN (c / 2) (unionCount r))
  let wr : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p st =>
      match wsLookup c r p with
      | some _ => store st (match st.algB 2 with | some v => v.1 | none => false)
      | none => st
  (load.seq mul).seq wr

private theorem steps_wsAlgBStage (c : ℝ) (r : ℕ)
    (fA fB : UnionPortal r → UnionPortal r → MazeState → Bool × Option ℕ)
    (store : MazeState → Bool → MazeState) :
    (wsAlgBStage c r fA fB store).steps = (algAMatMulForN (c / 2) (unionCount r)).steps + 2 := by
  dsimp only [wsAlgBStage]
  simp only [Mesh3D.steps_seq, Mesh3D.steps_localStep, steps_embedWsAlg]
  omega

private theorem run_wsAlgBStage (c : ℝ) (r : ℕ)
    (fA fB : UnionPortal r → UnionPortal r → MazeState → Bool × Option ℕ)
    (store : MazeState → Bool → MazeState)
    (A B : Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ))
    (cfg : Coord3D (mazeBoxSide c (r + 1)) → MazeState)
    (hA : ∀ a b, fA a b (cfg (wsPos c r (a, b))) = A a b)
    (hB : ∀ a b, fB a b (cfg (wsPos c r (a, b))) = B a b) :
    let cfg' := (wsAlgBStage c r fA fB store).run cfg
    (∀ p, p.1.val < 2 * mazeBoxSide c r → cfg' p = cfg p) ∧
    (∀ u₁ u₂, ∃ v,
      cfg' (wsPos c r (u₁, u₂)) =
        store { cfg (wsPos c r (u₁, u₂)) with algB := v }
          (match generalMatMulOpt bcastAdd bcastMul A B u₁ u₂ with
           | some x => x.1 | none => false)) := by
  dsimp only [wsAlgBStage]
  simp only [Mesh3D.run_seq, Mesh3D.run_localStep]
  set cL : Coord3D (mazeBoxSide c (r + 1)) → MazeState := fun p =>
    match wsLookup c r p with
    | some (u₁, u₂) =>
      { cfg p with algB := fun reg =>
          if reg = 0 then some (fA u₁ u₂ (cfg p)) else if reg = 1 then some (fB u₁ u₂ (cfg p))
          else (cfg p).algB reg }
    | none => cfg p
  have hm := run_embedWsAlg c r (·.algB) (fun st v => { st with algB := v })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) bcastAdd bcastMul
    (algAMatMulForN (c / 2) (unionCount r)) cL
  constructor
  · intro p hx
    rw [wsLookup_of_x_lt c r hx, hm.2 p hx]
    dsimp only [cL]; rw [wsLookup_of_x_lt c r hx]
  · intro u₁ u₂
    have hws := hm.1 (algAPos (c / 2) (unionCount r) (u₁, u₂))
    change (embedWsAlg c r (·.algB) (fun st v => { st with algB := v }) bcastAdd bcastMul
      (algAMatMulForN (c / 2) (unionCount r))).run cL (wsPos c r (u₁, u₂)) = _ at hws
    rw [wsLookup_wsPos, hws]
    set outB := ((algAMatMulForN (c / 2) (unionCount r)).toMesh3D bcastAdd bcastMul).run
      (fun q => (cL (shiftCoord3D (2 * mazeBoxSide c r) 0 0 (wsFit c r) q)).algB)
      (algAPos (c / 2) (unionCount r) (u₁, u₂))
    refine ⟨outB, ?_⟩
    have hmul : outB 2 = generalMatMulOpt bcastAdd bcastMul A B u₁ u₂ :=
      run_algAMatMulForN (c / 2) (unionCount r) bcastAdd bcastMul bcastAdd_assoc A B
        (fun q => (cL (shiftCoord3D (2 * mazeBoxSide c r) 0 0 (wsFit c r) q)).algB)
        (fun a b => by
          change (cL (wsPos c r (a, b))).algB 0 = some (A a b)
          dsimp only [cL]; rw [wsLookup_wsPos]; simp [hA a b])
        (fun a b => by
          change (cL (wsPos c r (a, b))).algB 1 = some (B a b)
          dsimp only [cL]; rw [wsLookup_wsPos]; simp [hB a b]) u₁ u₂
    dsimp only
    rw [hmul]
    congr 1
    change { cL (wsPos c r (u₁, u₂)) with algB := outB } = _
    dsimp only [cL]
    rw [wsLookup_wsPos]

private noncomputable def halveStage2 (c : ℝ) (r s : ℕ) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  wsAlgBStage c r
    (fun _ _ st =>
      let sp : Bool := match readMazeWeight st.wsUnionDist with
        | some (_, hp) => decide (2 ^ s < hp) | none => false
      if st.wsActive && sp then
        match st.wsMid with | some (_, m) => (false, some m) | none => (false, none)
      else (false, none))
    (fun _ u₂ _ => (false, some u₂.val))
    (fun st b => { st with wsBitL := b })

private noncomputable def halveStage3 (c : ℝ) (r s : ℕ) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  wsAlgBStage c r
    (fun u₁ _ _ => (false, some u₁.val))
    (fun _ _ st =>
      let sp : Bool := match readMazeWeight st.wsUnionDist with
        | some (_, hp) => decide (2 ^ s < hp) | none => false
      if st.wsActive && sp then
        match st.wsMid with | some (_, m) => (false, some m) | none => (false, none)
      else (false, none))
    (fun st b => { st with wsBitR := b })

private noncomputable def halveCombine (c : ℝ) (r s : ℕ) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  Mesh3D.localStep fun p st =>
    match wsLookup c r p with
    | some _ =>
      let sp : Bool := match readMazeWeight st.wsUnionDist with
        | some (_, hp) => decide (2 ^ s < hp) | none => false
      { st with wsActive := (st.wsActive && !sp) || st.wsBitL || st.wsBitR }
    | none => st

/-- Phase 2 Step 2 (single halving round at scale `s`): runs the 3 Algorithm A matrix products
(`midMatrix`, `bcastLeftA * bcastColId`, `bcastRowId * bcastLeftA`) and updates `wsActive` to
`halveStep DU s S`. -/
noncomputable def halveRoundMesh (c : ℝ) (r s : ℕ) : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  (((halveStage1 c r s).seq (halveStage2 c r s)).seq (halveStage3 c r s)).seq (halveCombine c r s)

/-- `k`-round top-down halving loop on the 3-D mesh (scales `k - 1, ..., 0`). -/
noncomputable def halveLoopMesh (c : ℝ) (r : ℕ) : ℕ → Mesh3D (mazeBoxSide c (r + 1)) MazeState
  | 0 => Mesh3D.noop _ _
  | s + 1 => (halveRoundMesh c r s).seq (halveLoopMesh c r s)

private noncomputable def interOutStage (c : ℝ) (r : ℕ) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  wsAlgBStage c r
    (fun u₁ u₂ st =>
      if unionOct u₂ != unionOct u₁ && st.wsActive then (false, some 0) else (false, none))
    (fun _ _ _ => (false, some 0))
    (fun st b => { st with wsBitL := b })

private noncomputable def interInStage (c : ℝ) (r : ℕ) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  wsAlgBStage c r
    (fun _ _ _ => (false, some 0))
    (fun u₁ u₂ st =>
      if unionOct u₁ != unionOct u₂ && st.wsActive then (false, some 0) else (false, none))
    (fun st b => { st with wsBitR := b })

private noncomputable def interCombineStage (c : ℝ) (r : ℕ) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  Mesh3D.localStep fun p st =>
    match wsLookup c r p with
    | some (u₁, u₂) =>
      { st with wsChildAct := st.wsActive || (decide (u₁ = u₂) && (st.wsBitL || st.wsBitR)) }
    | none => st

/-- Phase 2 Step 3: Compute inter-octant diagonal activation (`wsChildAct`) via 2 broadcast calls
to `algAMatMulForN (c / 2) (unionCount r)` plus 1 local combine step. -/
noncomputable def interOctantActMesh (c : ℝ) (r : ℕ) : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  ((interOutStage c r).seq (interInStage c r)).seq (interCombineStage c r)

/-- Phase 2 Step 4 (single octant): Scatter `wsChildAct` to child `oct`'s `portalActivePair`. -/
noncomputable def scatterOctant (c : ℝ) (r : ℕ) (oct : Coord3D 2) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  routeTransfer (D := Portal r × Portal r)
    (fun _ => true)
    (fun qq => wsPos c r (mkUnionPortal r oct qq.1, mkUnionPortal r oct qq.2))
    (childPortalPos c r oct)
    (fun a b _ _ h => by
      have hws := wsPos_injective c r h
      exact Prod.ext
        (by simpa using congrArg unionChild (Prod.mk.inj hws).1)
        (by simpa using congrArg unionChild (Prod.mk.inj hws).2))
    (fun a b _ _ h => childPortalPos_injective c r oct h)
    (fun _ s => (0, s.wsChildAct, false, false))
    (fun _ s pkt => { s with portalActivePair := pkt.2.1 })

/-- Phase 2 Step 4 (all 8 octants sequentially). -/
noncomputable def scatterAllOctants (c : ℝ) (r : ℕ) : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  Mesh3D.seqList ((List.finRange 8).map fun idx => scatterOctant c r (unflatOct idx))

/-- **Phase 2** (`mazePhase2 c r`): top-down recursive 3-D mesh program marking the exact shortest
path voxels matching `topDownMark`. -/
noncomputable def mazePhase2 (c : ℝ) : (r : ℕ) → Mesh3D (mazeBoxSide c r) MazeState
  | 0 => basePhase2
  | r + 1 =>
    let stepChildren : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
      Mesh3D.parallelGrid (M := 2) 0 0 0 (mazePhase2 c r).steps (fun _ => mazePhase2 c r)
    ((((liftFromParent c r).seq (halveLoopMesh c r (algASquareRounds (unionCount r)))).seq
      (interOctantActMesh c r)).seq (scatterAllOctants c r)).seq stepChildren

/-- Exact step count `16` of `mazePhase2 c 0`. -/
theorem steps_mazePhase2_zero (c : ℝ) : (mazePhase2 c 0).steps = 16 := by
  dsimp only [mazePhase2]
  exact steps_basePhase2

private theorem steps_halveLoopMesh (c : ℝ) (r k : ℕ) :
    (halveLoopMesh c r k).steps =
      k * (3 * (algAMatMulForN (c / 2) (unionCount r)).steps + 7) := by
  induction k with
  | zero => simp [halveLoopMesh]
  | succ k ih =>
    dsimp only [halveLoopMesh, halveRoundMesh, halveStage1, halveStage2, halveStage3, halveCombine]
    simp only [Mesh3D.steps_seq, Mesh3D.steps_localStep, steps_embedWsAlg, steps_wsAlgBStage]
    rw [ih]; ring

/-- Exact step-count recurrence of `mazePhase2 c (r + 1)`. -/
theorem steps_mazePhase2_succ (c : ℝ) (r : ℕ) :
    (mazePhase2 c (r + 1)).steps =
      (mazePhase2 c r).steps +
      72 * (14 * mazeBoxSide c (r + 1) + 2) +
      (3 * algASquareRounds (unionCount r) + 2) * (algAMatMulForN (c / 2) (unionCount r)).steps +
      7 * algASquareRounds (unionCount r) + 6 := by
  dsimp only [mazePhase2, liftFromParent, interOctantActMesh, interOutStage, interInStage,
    interCombineStage, scatterAllOctants]
  simp only [Mesh3D.steps_seq, Mesh3D.steps_seqList, Mesh3D.steps_localStep,
    steps_wsAlgBStage, Mesh3D.steps_parallelGrid, steps_halveLoopMesh]
  have hsum_const : ∀ {α : Type} (xs : List α) (f : α → ℕ) (k : ℕ),
      (∀ x ∈ xs, f x = k) → (xs.map f).sum = xs.length * k := by
    intro α xs f k hf
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
      ring
  have hsum_flatMap : ∀ {α β : Type} (xs : List α) (g : α → List β) (f : β → ℕ),
      ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
    intro α β xs g f
    induction xs with
    | nil => simp
    | cons a as ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, ih]
  have h8 : (((List.finRange 8).map fun idx => scatterOctant c r (unflatOct idx)).map
      Mesh3D.steps).sum = 8 * (14 * mazeBoxSide c (r + 1) + 2) := by
    rw [List.map_map]
    simpa [List.length_finRange, Function.comp_def] using hsum_const (α := Fin 8) (List.finRange 8)
      (fun idx => (scatterOctant c r (unflatOct idx)).steps) (14 * mazeBoxSide c (r + 1) + 2)
      (fun idx _ => steps_routeTransfer _ _ _ _ _ _ _)
  have h64 : ((((List.finRange 8).flatMap fun k₁ => (List.finRange 8).map fun k₂ =>
      liftPass c r k₁ k₂).map Mesh3D.steps).sum) = 64 * (14 * mazeBoxSide c (r + 1) + 2) := by
    rw [hsum_flatMap (α := Fin 8) (β := Mesh3D (mazeBoxSide c (r + 1)) MazeState)]
    have h1 : ∀ k₁ : Fin 8, (((List.finRange 8).map fun k₂ => liftPass c r k₁ k₂).map
        Mesh3D.steps).sum = 8 * (14 * mazeBoxSide c (r + 1) + 2) := fun k₁ => by
      rw [List.map_map]
      simpa [List.length_finRange, Function.comp_def] using
        hsum_const (α := Fin 8) (List.finRange 8)
          (fun k₂ => (liftPass c r k₁ k₂).steps) (14 * mazeBoxSide c (r + 1) + 2)
          (fun k₂ _ => steps_routeTransfer _ _ _ _ _ _ _)
    have houter := hsum_const (α := Fin 8) (List.finRange 8)
      (fun k₁ => (((List.finRange 8).map fun k₂ => liftPass c r k₁ k₂).map Mesh3D.steps).sum)
      (8 * (14 * mazeBoxSide c (r + 1) + 2)) (fun k₁ _ => h1 k₁)
    rw [houter, List.length_finRange]; ring
  rw [h8, h64]
  ring

/-! ### Phase 2 Correctness (`run_mazePhase2`) -/

private theorem run_halveStage1 (c : ℝ) (r s : ℕ)
    (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight)
    (S : Matrix (UnionPortal r) (UnionPortal r) Bool)
    (cfg : Coord3D (mazeBoxSide c (r + 1)) → MazeState)
    (hDU : ∀ u₁ u₂, (cfg (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂)
    (hS : ∀ u₁ u₂, (cfg (wsPos c r (u₁, u₂))).wsActive = S u₁ u₂) :
    let cfg' := (halveStage1 c r s).run cfg
    (∀ p, p.1.val < 2 * mazeBoxSide c r → cfg' p = cfg p) ∧
    (∀ u₁ u₂, (cfg' (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂ ∧
      (cfg' (wsPos c r (u₁, u₂))).wsActive = S u₁ u₂ ∧
      (cfg' (wsPos c r (u₁, u₂))).wsMid = midMatrix DU s u₁ u₂) := by
  dsimp only [halveStage1]
  simp only [Mesh3D.run_seq, Mesh3D.run_localStep]
  set cL : Coord3D (mazeBoxSide c (r + 1)) → MazeState := fun p =>
    match wsLookup c r p with
    | some (u₁, u₂) =>
      let aVal : Option (ℕ × ℕ) := match readMazeWeight (cfg p).wsUnionDist with
        | some (d, hp) => if hp = 2 ^ s then some (d, u₂.val) else none | none => none
      let bVal : Option (ℕ × ℕ) := match readMazeWeight (cfg p).wsUnionDist with
        | some (d, hp) => if hp ≤ 2 ^ s then some (d, u₁.val) else none | none => none
      { cfg p with algM := fun reg =>
          if reg = 0 then some aVal else if reg = 1 then some bVal else (cfg p).algM reg }
    | none => cfg p
  have hm := run_embedWsAlg c r (·.algM) (fun st v => { st with algM := v })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) midOptAdd midOptMul
    (algAMatMulForN (c / 2) (unionCount r)) cL
  constructor
  · intro p hx
    rw [wsLookup_of_x_lt c r hx, hm.2 p hx]
    dsimp only [cL]; rw [wsLookup_of_x_lt c r hx]
  · intro u₁ u₂
    have hws := hm.1 (algAPos (c / 2) (unionCount r) (u₁, u₂))
    change (embedWsAlg c r (·.algM) (fun st v => { st with algM := v }) midOptAdd midOptMul
      (algAMatMulForN (c / 2) (unionCount r))).run cL (wsPos c r (u₁, u₂)) = _ at hws
    rw [wsLookup_wsPos, hws]
    have hcL : (cL (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂ ∧
        (cL (wsPos c r (u₁, u₂))).wsActive = S u₁ u₂ := by
      dsimp only [cL]; rw [wsLookup_wsPos]; exact ⟨hDU u₁ u₂, hS u₁ u₂⟩
    refine ⟨hcL.1, hcL.2, ?_⟩
    dsimp only
    rw [run_algAMatMulForN (c / 2) (unionCount r) midOptAdd midOptMul midOptAdd_assoc
      (midMatA DU s) (midMatB DU s)
      (fun q => (cL (shiftCoord3D (2 * mazeBoxSide c r) 0 0 (wsFit c r) q)).algM)
      (fun a b => by
        change (cL (wsPos c r (a, b))).algM 0 = some (midMatA DU s a b)
        dsimp only [cL]; rw [wsLookup_wsPos, midMatA_apply]; simp [hDU a b]; rfl)
      (fun a b => by
        change (cL (wsPos c r (a, b))).algM 1 = some (midMatB DU s a b)
        dsimp only [cL]; rw [wsLookup_wsPos, midMatB_apply]; simp [hDU a b]; rfl) u₁ u₂]
    rfl

private theorem run_halveStage2 (c : ℝ) (r s : ℕ)
    (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight)
    (S : Matrix (UnionPortal r) (UnionPortal r) Bool)
    (cfg : Coord3D (mazeBoxSide c (r + 1)) → MazeState)
    (hws0 : ∀ u₁ u₂, (cfg (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂ ∧
      (cfg (wsPos c r (u₁, u₂))).wsActive = S u₁ u₂ ∧
      (cfg (wsPos c r (u₁, u₂))).wsMid = midMatrix DU s u₁ u₂) :
    let cfg' := (halveStage2 c r s).run cfg
    (∀ p, p.1.val < 2 * mazeBoxSide c r → cfg' p = cfg p) ∧
    (∀ u₁ u₂, (cfg' (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂ ∧
      (cfg' (wsPos c r (u₁, u₂))).wsActive = S u₁ u₂ ∧
      (cfg' (wsPos c r (u₁, u₂))).wsMid = midMatrix DU s u₁ u₂ ∧
      (cfg' (wsPos c r (u₁, u₂))).wsBitL =
        match generalMatMulOpt bcastAdd bcastMul (bcastLeftA DU s S) (bcastColId r) u₁ u₂ with
        | some v => v.1 | none => false) := by
  have h : (∀ p, p.1.val < 2 * mazeBoxSide c r → (halveStage2 c r s).run cfg p = cfg p) ∧ _ :=
    run_wsAlgBStage c r _ _ _ (bcastLeftA DU s S) (bcastColId r) cfg
      (fun a b => by
        dsimp only
        rw [bcastLeftA_apply, shouldSplit_apply, (hws0 a b).1, (hws0 a b).2.1, (hws0 a b).2.2]
        cases readMazeWeight (DU a b) <;> cases midMatrix DU s a b <;> rfl)
      (fun a b => by rw [bcastColId_apply])
  refine ⟨h.1, fun u₁ u₂ => ?_⟩
  obtain ⟨v, hv⟩ := h.2 u₁ u₂
  dsimp only [halveStage2]
  rw [hv]
  exact ⟨(hws0 u₁ u₂).1, (hws0 u₁ u₂).2.1, (hws0 u₁ u₂).2.2, rfl⟩

private theorem run_halveStage3 (c : ℝ) (r s : ℕ)
    (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight)
    (S : Matrix (UnionPortal r) (UnionPortal r) Bool)
    (cfg : Coord3D (mazeBoxSide c (r + 1)) → MazeState)
    (hws0 : ∀ u₁ u₂, (cfg (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂ ∧
      (cfg (wsPos c r (u₁, u₂))).wsActive = S u₁ u₂ ∧
      (cfg (wsPos c r (u₁, u₂))).wsMid = midMatrix DU s u₁ u₂ ∧
      (cfg (wsPos c r (u₁, u₂))).wsBitL =
        match generalMatMulOpt bcastAdd bcastMul (bcastLeftA DU s S) (bcastColId r) u₁ u₂ with
        | some v => v.1 | none => false) :
    let cfg' := (halveStage3 c r s).run cfg
    (∀ p, p.1.val < 2 * mazeBoxSide c r → cfg' p = cfg p) ∧
    (∀ u₁ u₂, (cfg' (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂ ∧
      (cfg' (wsPos c r (u₁, u₂))).wsActive = S u₁ u₂ ∧
      (cfg' (wsPos c r (u₁, u₂))).wsBitL =
        (match generalMatMulOpt bcastAdd bcastMul (bcastLeftA DU s S) (bcastColId r) u₁ u₂ with
         | some v => v.1 | none => false) ∧
      (cfg' (wsPos c r (u₁, u₂))).wsBitR =
        (match generalMatMulOpt bcastAdd bcastMul (bcastRowId r) (bcastLeftA DU s S) u₁ u₂ with
         | some v => v.1 | none => false)) := by
  have h : (∀ p, p.1.val < 2 * mazeBoxSide c r → (halveStage3 c r s).run cfg p = cfg p) ∧ _ :=
    run_wsAlgBStage c r _ _ _ (bcastRowId r) (bcastLeftA DU s S) cfg
      (fun a b => by rw [bcastRowId_apply])
      (fun a b => by
        dsimp only
        rw [bcastLeftA_apply, shouldSplit_apply, (hws0 a b).1, (hws0 a b).2.1, (hws0 a b).2.2.1]
        cases readMazeWeight (DU a b) <;> cases midMatrix DU s a b <;> rfl)
  refine ⟨h.1, fun u₁ u₂ => ?_⟩
  obtain ⟨v, hv⟩ := h.2 u₁ u₂
  dsimp only [halveStage3]
  rw [hv]
  exact ⟨(hws0 u₁ u₂).1, (hws0 u₁ u₂).2.1, (hws0 u₁ u₂).2.2.2, rfl⟩

private theorem run_halveRoundMesh (c : ℝ) (r s : ℕ)
    (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight)
    (S : Matrix (UnionPortal r) (UnionPortal r) Bool)
    (cfg : Coord3D (mazeBoxSide c (r + 1)) → MazeState)
    (hDU : ∀ u₁ u₂, (cfg (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂)
    (hS : ∀ u₁ u₂, (cfg (wsPos c r (u₁, u₂))).wsActive = S u₁ u₂) :
    let cfg' := (halveRoundMesh c r s).run cfg
    (∀ p, p.1.val < 2 * mazeBoxSide c r → cfg' p = cfg p) ∧
    (∀ u₁ u₂, (cfg' (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂) ∧
    (∀ u₁ u₂, (cfg' (wsPos c r (u₁, u₂))).wsActive = halveStep DU s S u₁ u₂) := by
  dsimp only [halveRoundMesh, halveCombine]
  simp only [Mesh3D.run_seq, Mesh3D.run_localStep]
  have h1 := run_halveStage1 c r s DU S cfg hDU hS
  have h2 := run_halveStage2 c r s DU S _ h1.2
  have h3 := run_halveStage3 c r s DU S _ h2.2
  refine ⟨fun p hx => ?_, fun u₁ u₂ => ?_, fun u₁ u₂ => ?_⟩
  · rw [wsLookup_of_x_lt c r hx, h3.1 p hx, h2.1 p hx, h1.1 p hx]
  · rw [wsLookup_wsPos]; exact (h3.2 u₁ u₂).1
  · rw [wsLookup_wsPos, halveStep_apply, shouldSplit_apply,
      (h3.2 u₁ u₂).1, (h3.2 u₁ u₂).2.1, (h3.2 u₁ u₂).2.2.1, (h3.2 u₁ u₂).2.2.2]
    cases readMazeWeight (DU u₁ u₂) <;> rfl

private theorem run_halveLoopMesh (c : ℝ) (r : ℕ)
    (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) :
    ∀ (k : ℕ) (S : Matrix (UnionPortal r) (UnionPortal r) Bool)
      (cfg : Coord3D (mazeBoxSide c (r + 1)) → MazeState),
      (∀ u₁ u₂, (cfg (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂) →
      (∀ u₁ u₂, (cfg (wsPos c r (u₁, u₂))).wsActive = S u₁ u₂) →
      let cfg' := (halveLoopMesh c r k).run cfg
      (∀ p, p.1.val < 2 * mazeBoxSide c r → cfg' p = cfg p) ∧
      (∀ u₁ u₂, (cfg' (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂) ∧
      (∀ u₁ u₂, (cfg' (wsPos c r (u₁, u₂))).wsActive = halveLoop DU k S u₁ u₂)
  | 0, _, _, hDU, hS => by
    dsimp only [halveLoopMesh]
    rw [halveLoop_zero, Mesh3D.run_noop]
    exact ⟨fun _ _ => rfl, hDU, hS⟩
  | s + 1, S, cfg, hDU, hS => by
    dsimp only [halveLoopMesh]
    rw [halveLoop_succ, Mesh3D.run_seq]
    have hr := run_halveRoundMesh c r s DU S cfg hDU hS
    have ih := run_halveLoopMesh c r DU s (halveStep DU s S) ((halveRoundMesh c r s).run cfg)
      hr.2.1 hr.2.2
    exact ⟨fun p hx => (ih.1 p hx).trans (hr.1 p hx), ih.2.1, ih.2.2⟩

private theorem run_interOutStage (c : ℝ) (r : ℕ)
    (H : Matrix (UnionPortal r) (UnionPortal r) Bool)
    (cfg : Coord3D (mazeBoxSide c (r + 1)) → MazeState)
    (hH : ∀ u₁ u₂, (cfg (wsPos c r (u₁, u₂))).wsActive = H u₁ u₂) :
    let cfg' := (interOutStage c r).run cfg
    (∀ p, p.1.val < 2 * mazeBoxSide c r → cfg' p = cfg p) ∧
    (∀ u₁ u₂ : UnionPortal r,
      (cfg' (wsPos c r (u₁, u₂))).wsActive = H u₁ u₂ ∧
      ((cfg' (wsPos c r (u₁, u₂))).wsBitL = true ↔
        ∃ w : UnionPortal r, unionOct w ≠ unionOct u₁ ∧ H u₁ w = true)) := by
  have hposU : 0 < unionCount r := unionCount_pos r
  let hA : Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ) := fun a b =>
    if unionOct b != unionOct a && H a b then (false, some 0) else (false, none)
  let hB : Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ) := fun _ _ => (false, some 0)
  have h : (∀ p, p.1.val < 2 * mazeBoxSide c r → (interOutStage c r).run cfg p = cfg p) ∧ _ :=
    run_wsAlgBStage c r _ _ _ hA hB cfg
      (fun a b => by simp [hA, hH a b]) (fun _ _ => rfl)
  refine ⟨h.1, fun u₁ u₂ => ?_⟩
  obtain ⟨v, hv⟩ := h.2 u₁ u₂
  dsimp only [interOutStage]
  rw [hv]
  refine ⟨hH u₁ u₂, ?_⟩
  obtain ⟨x, hx, hiff⟩ := foldOpt_bcastAdd_eq hposU (fun k => bcastMul (hA u₁ k) (hB k u₂))
  have hgm : generalMatMulOpt bcastAdd bcastMul hA hB u₁ u₂ = some x := hx
  dsimp only
  rw [hgm, hiff]
  constructor
  · rintro ⟨w, hw⟩
    rw [bcastMul_fst_eq_true] at hw
    obtain ⟨i, hi1, _⟩ := hw
    dsimp only [hA] at hi1
    split_ifs at hi1 with hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc; exact ⟨w, hc.1, hc.2⟩
  · rintro ⟨w, hne, hHw⟩
    refine ⟨w, ?_⟩
    rw [bcastMul_fst_eq_true]
    exact ⟨0, by simp [hA, hne, hHw], rfl⟩

private theorem run_interInStage (c : ℝ) (r : ℕ)
    (H : Matrix (UnionPortal r) (UnionPortal r) Bool)
    (cfg : Coord3D (mazeBoxSide c (r + 1)) → MazeState)
    (hws0 : ∀ u₁ u₂ : UnionPortal r,
      (cfg (wsPos c r (u₁, u₂))).wsActive = H u₁ u₂ ∧
      ((cfg (wsPos c r (u₁, u₂))).wsBitL = true ↔
        ∃ w : UnionPortal r, unionOct w ≠ unionOct u₁ ∧ H u₁ w = true)) :
    let cfg' := (interInStage c r).run cfg
    (∀ p, p.1.val < 2 * mazeBoxSide c r → cfg' p = cfg p) ∧
    (∀ u₁ u₂ : UnionPortal r,
      (cfg' (wsPos c r (u₁, u₂))).wsActive = H u₁ u₂ ∧
      ((cfg' (wsPos c r (u₁, u₂))).wsBitL = true ↔
        ∃ w : UnionPortal r, unionOct w ≠ unionOct u₁ ∧ H u₁ w = true) ∧
      ((cfg' (wsPos c r (u₁, u₂))).wsBitR = true ↔
        ∃ w : UnionPortal r, unionOct w ≠ unionOct u₂ ∧ H w u₂ = true)) := by
  have hposU : 0 < unionCount r := unionCount_pos r
  let hA : Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ) := fun _ _ => (false, some 0)
  let hB : Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ) := fun a b =>
    if unionOct a != unionOct b && H a b then (false, some 0) else (false, none)
  have h : (∀ p, p.1.val < 2 * mazeBoxSide c r → (interInStage c r).run cfg p = cfg p) ∧ _ :=
    run_wsAlgBStage c r _ _ _ hA hB cfg
      (fun _ _ => rfl) (fun a b => by simp [hB, (hws0 a b).1])
  refine ⟨h.1, fun u₁ u₂ => ?_⟩
  obtain ⟨v, hv⟩ := h.2 u₁ u₂
  dsimp only [interInStage]
  rw [hv]
  refine ⟨(hws0 u₁ u₂).1, (hws0 u₁ u₂).2, ?_⟩
  obtain ⟨x, hx, hiff⟩ := foldOpt_bcastAdd_eq hposU (fun k => bcastMul (hA u₁ k) (hB k u₂))
  have hgm : generalMatMulOpt bcastAdd bcastMul hA hB u₁ u₂ = some x := hx
  dsimp only
  rw [hgm, hiff]
  constructor
  · rintro ⟨w, hw⟩
    rw [bcastMul_fst_eq_true] at hw
    obtain ⟨i, _, hi2⟩ := hw
    dsimp only [hB] at hi2
    split_ifs at hi2 with hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc; exact ⟨w, hc.1, hc.2⟩
  · rintro ⟨w, hne, hHw⟩
    refine ⟨w, ?_⟩
    rw [bcastMul_fst_eq_true]
    exact ⟨0, rfl, by simp [hB, hne, hHw]⟩

private theorem run_interOctantActMesh (c : ℝ) (r : ℕ)
    (H : Matrix (UnionPortal r) (UnionPortal r) Bool)
    (cfg : Coord3D (mazeBoxSide c (r + 1)) → MazeState)
    (hH : ∀ u₁ u₂, (cfg (wsPos c r (u₁, u₂))).wsActive = H u₁ u₂) :
    let cfg' := (interOctantActMesh c r).run cfg
    (∀ p, p.1.val < 2 * mazeBoxSide c r → cfg' p = cfg p) ∧
    (∀ (oct : Coord3D 2) (q₁ q₂ : Portal r),
      (cfg' (wsPos c r (mkUnionPortal r oct q₁, mkUnionPortal r oct q₂))).wsChildAct =
        childActiveFromUnion r H oct q₁ q₂) := by
  dsimp only [interOctantActMesh, interCombineStage]
  simp only [Mesh3D.run_seq, Mesh3D.run_localStep]
  have h1 := run_interOutStage c r H cfg hH
  have h2 := run_interInStage c r H _ h1.2
  refine ⟨fun p hx => by rw [wsLookup_of_x_lt c r hx, h2.1 p hx, h1.1 p hx], fun oct q₁ q₂ => ?_⟩
  rw [wsLookup_wsPos]
  apply Bool.eq_iff_iff.mpr
  rw [childActiveFromUnion_apply]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_finRange, true_and, bne_iff_ne]
  rw [(h2.2 _ _).1, (h2.2 _ _).2.1, (h2.2 _ _).2.2]
  simp only [unionOct_mkUnionPortal]
  have hmk_iff : mkUnionPortal r oct q₁ = mkUnionPortal r oct q₂ ↔ q₁ = q₂ := by
    constructor
    · intro h; simpa using congrArg unionChild h
    · intro h; subst h; rfl
  rw [hmk_iff]
  constructor
  · rintro (h | ⟨rfl, ⟨w, hne, hHw⟩ | ⟨w, hne, hHw⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, w, hne, Or.inl hHw⟩
    · exact Or.inr ⟨rfl, w, hne, Or.inr hHw⟩
  · rintro (h | ⟨rfl, w, hne, hHw | hHw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl ⟨w, hne, hHw⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨w, hne, hHw⟩⟩

/-- **Phase 2 Exactness Theorem**: Starting from any configuration satisfying `Phase1Post` and
storing `A` in `portalActivePair` at `portalPos c r`, running `mazePhase2 c r` sets `marked` at
every voxel `lv : Coord3D (2 ^ r)` inside `(r, ox, oy, oz)` to `topDownMark M r ox oy oz hfit A v`.
-/
theorem run_mazePhase2 {q : ℕ} (c : ℝ) (M : Maze3D (2 ^ q)) :
    ∀ (r ox oy oz : ℕ)
      (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q)
      (A : Matrix (Portal r) (Portal r) Bool)
      (cfg : Coord3D (mazeBoxSide c r) → MazeState),
      Phase1Post c M r ox oy oz hfit cfg →
      (∀ p₁ p₂ : Portal r, (cfg (portalPos c r (p₁, p₂))).portalActivePair = A p₁ p₂) →
      ∀ lv : Coord3D (2 ^ r),
        let v : Coord3D (2 ^ q) :=
          (⟨ox + lv.1.val, by omega⟩, ⟨oy + lv.2.1.val, by omega⟩, ⟨oz + lv.2.2.val, by omega⟩)
        ((mazePhase2 c r).run cfg (mazeVoxelPos c r lv)).marked =
          topDownMark M r ox oy oz hfit A v
  | 0, ox, oy, oz, hfit, A, cfg, _, hA, lv => by
    dsimp only [mazePhase2]
    rw [topDownMark_zero]
    let cfg8 : Coord3D 8 → MazeState := cfg
    rw [mazeVoxelPos_zero]
    have hlv : lv.1.val = 0 ∧ lv.2.1.val = 0 ∧ lv.2.2.val = 0 := by omega
    apply Bool.eq_iff_iff.mpr
    change (basePhase2.run cfg8 (0, 0, 0)).marked = true ↔ _
    rw [run_basePhase2 cfg8]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and,
      hlv.1, hlv.2.1, hlv.2.2, Nat.add_zero]
    constructor
    · rintro ⟨p₁, p₂, hp⟩
      refine ⟨p₁, p₂, ?_⟩
      have ha := hA p₁ p₂
      rw [portalPos_zero] at ha
      dsimp only [cfg8] at hp
      rwa [ha] at hp
    · rintro ⟨p₁, p₂, hp⟩
      refine ⟨p₁, p₂, ?_⟩
      have ha := hA p₁ p₂
      rw [portalPos_zero] at ha
      dsimp only [cfg8]
      rwa [ha]
  | r + 1, ox, oy, oz, hfit, A, cfg, hP1, hA, lv => by
    dsimp only [mazePhase2]
    simp only [Mesh3D.run_seq]
    let act : UnionPortal r → Bool := fun u => (unionVoxel M r ox oy oz hfit u).isSome
    let DU := dyadicUnionDist M r ox oy oz hfit
    let L := algASquareRounds (unionCount r)
    have hposU : 0 < unionCount r := unionCount_pos r
    -- Stage 1: lift `A` from parent `portalActivePair` to workspace `wsActive`.
    set c1 := (liftFromParent c r).run cfg
    have hc1_spec :
        (∀ p, p.1.val < 2 * mazeBoxSide c r →
          (cfg p).portalDist = (c1 p).portalDist ∧ (cfg p).portalActRow = (c1 p).portalActRow ∧
          (cfg p).wsUnionDist = (c1 p).wsUnionDist ∧ (cfg p).wsActRow = (c1 p).wsActRow ∧
          (cfg p).wsActCol = (c1 p).wsActCol) ∧
        (∀ u₁ u₂ : UnionPortal r,
          (c1 (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂ ∧
          (c1 (wsPos c r (u₁, u₂))).wsActive = liftParentActive r act A u₁ u₂) := by
      dsimp only [c1, liftFromParent]
      rw [Mesh3D.run_seq, Mesh3D.run_localStep, Mesh3D.run_seqList]
      set cInit : Coord3D (mazeBoxSide c (r + 1)) → MazeState := fun p =>
        match wsLookup c r p with
        | some _ => { cfg p with wsActive := false }
        | none => cfg p
      let pairs : List (Fin 8 × Fin 8) :=
        (List.finRange 8).flatMap fun k₁ => (List.finRange 8).map fun k₂ => (k₁, k₂)
      have hpass_eq : ((List.finRange 8).flatMap fun k₁ =>
          (List.finRange 8).map fun k₂ => liftPass c r k₁ k₂) =
          pairs.map (fun kk => liftPass c r kk.1 kk.2) := by
        dsimp only [pairs]; rw [List.map_flatMap]; simp [List.map_map, Function.comp_def]
      rw [hpass_eq]
      let lterm (u₁ u₂ : UnionPortal r) (kk : Fin 8 × Fin 8) : Bool :=
        act u₁ && act u₂ &&
          (List.finRange (portalCount (r + 1))).any fun p₁ =>
            (List.finRange (portalCount (r + 1))).any fun p₂ =>
              A p₁ p₂ && decide (candAt r p₁ kk.1 = some u₁) && decide (candAt r p₂ kk.2 = some u₂)
      have hfold : ∀ (ks : List (Fin 8 × Fin 8)) (c0 : Coord3D (mazeBoxSide c (r + 1)) → MazeState),
          (∀ p, p.1.val < 2 * mazeBoxSide c r →
            (cfg p).portalDist = (c0 p).portalDist ∧ (cfg p).portalActRow = (c0 p).portalActRow ∧
            (cfg p).wsUnionDist = (c0 p).wsUnionDist ∧ (cfg p).wsActRow = (c0 p).wsActRow ∧
            (cfg p).wsActCol = (c0 p).wsActCol) →
          (∀ p₁ p₂ : Portal (r + 1),
            (c0 (portalPos c (r + 1) (p₁, p₂))).portalActivePair = A p₁ p₂) →
          (∀ u₁ u₂ : UnionPortal r,
            (c0 (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂ ∧
            (c0 (wsPos c r (u₁, u₂))).wsActRow = act u₁ ∧
            (c0 (wsPos c r (u₁, u₂))).wsActCol = act u₂) →
          let cf := (ks.map fun kk => liftPass c r kk.1 kk.2).foldl (fun acc P => P.run acc) c0
          (∀ p, p.1.val < 2 * mazeBoxSide c r →
            (cfg p).portalDist = (cf p).portalDist ∧ (cfg p).portalActRow = (cf p).portalActRow ∧
            (cfg p).wsUnionDist = (cf p).wsUnionDist ∧ (cfg p).wsActRow = (cf p).wsActRow ∧
            (cfg p).wsActCol = (cf p).wsActCol) ∧
          (∀ u₁ u₂ : UnionPortal r,
            (cf (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂ ∧
            (cf (wsPos c r (u₁, u₂))).wsActive =
              ks.foldl (fun acc kk => acc || lterm u₁ u₂ kk)
                (c0 (wsPos c r (u₁, u₂))).wsActive) := by
        intro ks
        induction ks with
        | nil =>
          intro c0 hpres _ hws
          exact ⟨hpres, fun u₁ u₂ => ⟨(hws u₁ u₂).1, rfl⟩⟩
        | cons kk tl ih =>
          intro c0 hpres hA0 hws
          simp only [List.map_cons, List.foldl_cons]
          set c0' := (liftPass c r kk.1 kk.2).run c0
          let defU : UnionPortal r := ⟨0, hposU⟩
          have hrt := run_routeTransfer
            (P := fun pp : Portal (r + 1) × Portal (r + 1) =>
              (candAt r pp.1 kk.1).isSome && (candAt r pp.2 kk.2).isSome)
            (src := portalPos c (r + 1))
            (dst := fun pp => wsPos c r ((candAt r pp.1 kk.1).getD defU,
              (candAt r pp.2 kk.2).getD defU))
            (fun a b _ _ h => portalPos_injective c (r + 1) h)
            (fun a b ha hb h => by
              have hws := wsPos_injective c r h
              simp only [Bool.and_eq_true, Option.isSome_iff_exists] at ha hb
              obtain ⟨⟨ua₁, hua₁⟩, ⟨ua₂, hua₂⟩⟩ := ha
              obtain ⟨⟨ub₁, hub₁⟩, ⟨ub₂, hub₂⟩⟩ := hb
              have h1 : ua₁ = ub₁ := by simpa [hua₁, hub₁] using (Prod.mk.inj hws).1
              have h2 : ua₂ = ub₂ := by simpa [hua₂, hub₂] using (Prod.mk.inj hws).2
              exact Prod.ext
                (parentCandPortals_disjoint r
                  ((mem_parentCandPortals_iff_candAt r a.1 ua₁).mpr ⟨kk.1, hua₁⟩)
                  ((mem_parentCandPortals_iff_candAt r b.1 ua₁).mpr ⟨kk.1, h1 ▸ hub₁⟩))
                (parentCandPortals_disjoint r
                  ((mem_parentCandPortals_iff_candAt r a.2 ua₂).mpr ⟨kk.2, hua₂⟩)
                  ((mem_parentCandPortals_iff_candAt r b.2 ua₂).mpr ⟨kk.2, h2 ▸ hub₂⟩)))
            (fun _ s => (0, s.portalActivePair, false, false))
            (fun _ s pkt =>
              { s with wsActive := s.wsActive || (pkt.2.1 && s.wsActRow && s.wsActCol) }) c0
          have hpres' : ∀ p, p.1.val < 2 * mazeBoxSide c r →
              (cfg p).portalDist = (c0' p).portalDist ∧
              (cfg p).portalActRow = (c0' p).portalActRow ∧
              (cfg p).wsUnionDist = (c0' p).wsUnionDist ∧ (cfg p).wsActRow = (c0' p).wsActRow ∧
              (cfg p).wsActCol = (c0' p).wsActCol := fun p hx => by
            have hnout : ∀ pp : Portal (r + 1) × Portal (r + 1),
                ((candAt r pp.1 kk.1).isSome && (candAt r pp.2 kk.2).isSome) = true →
                wsPos c r ((candAt r pp.1 kk.1).getD defU, (candAt r pp.2 kk.2).getD defU) ≠ p := by
              intro pp _ hEq
              have hge := wsPos_x_ge c r
                ((candAt r pp.1 kk.1).getD defU, (candAt r pp.2 kk.2).getD defU)
              rw [hEq] at hge; omega
            have hm := hrt.2 p hnout
            change c0' p = _ at hm; rw [hm]; exact hpres p hx
          have hA0' : ∀ p₁ p₂ : Portal (r + 1),
              (c0' (portalPos c (r + 1) (p₁, p₂))).portalActivePair = A p₁ p₂ := fun p₁ p₂ => by
            by_cases hex : ∃ pp : Portal (r + 1) × Portal (r + 1),
                ((candAt r pp.1 kk.1).isSome && (candAt r pp.2 kk.2).isSome) = true ∧
                wsPos c r ((candAt r pp.1 kk.1).getD defU, (candAt r pp.2 kk.2).getD defU) =
                  portalPos c (r + 1) (p₁, p₂)
            · obtain ⟨pp, hpp, hEq⟩ := hex
              have hhit := hrt.1 pp hpp
              change c0' (wsPos c r _) = _ at hhit
              rw [hEq] at hhit; rw [hhit]; exact hA0 p₁ p₂
            · have hm := hrt.2 (portalPos c (r + 1) (p₁, p₂)) (fun pp hpp hEq => hex ⟨pp, hpp, hEq⟩)
              change c0' (portalPos c (r + 1) (p₁, p₂)) = _ at hm
              rw [hm]; exact hA0 p₁ p₂
          have hws' : ∀ u₁ u₂ : UnionPortal r,
              (c0' (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂ ∧
              (c0' (wsPos c r (u₁, u₂))).wsActRow = act u₁ ∧
              (c0' (wsPos c r (u₁, u₂))).wsActCol = act u₂ := fun u₁ u₂ => by
            by_cases hex : ∃ pp : Portal (r + 1) × Portal (r + 1),
                ((candAt r pp.1 kk.1).isSome && (candAt r pp.2 kk.2).isSome) = true ∧
                wsPos c r ((candAt r pp.1 kk.1).getD defU, (candAt r pp.2 kk.2).getD defU) =
                  wsPos c r (u₁, u₂)
            · obtain ⟨pp, hpp, hEq⟩ := hex
              have hhit := hrt.1 pp hpp
              change c0' (wsPos c r _) = _ at hhit
              rw [hEq] at hhit; rw [hhit]; exact hws u₁ u₂
            · have hm := hrt.2 (wsPos c r (u₁, u₂)) (fun pp hpp hEq => hex ⟨pp, hpp, hEq⟩)
              change c0' (wsPos c r (u₁, u₂)) = _ at hm
              rw [hm]; exact hws u₁ u₂
          have hact_step : ∀ u₁ u₂ : UnionPortal r,
              (c0' (wsPos c r (u₁, u₂))).wsActive =
                ((c0 (wsPos c r (u₁, u₂))).wsActive || lterm u₁ u₂ kk) := by
            intro u₁ u₂
            by_cases hex : ∃ p₁ p₂ : Portal (r + 1),
                candAt r p₁ kk.1 = some u₁ ∧ candAt r p₂ kk.2 = some u₂
            · obtain ⟨p₁, p₂, hp₁, hp₂⟩ := hex
              have hP : ((candAt r p₁ kk.1).isSome && (candAt r p₂ kk.2).isSome) = true := by
                simp [hp₁, hp₂]
              have hdst_eq : wsPos c r ((candAt r p₁ kk.1).getD defU,
                  (candAt r p₂ kk.2).getD defU) = wsPos c r (u₁, u₂) := by
                simp [hp₁, hp₂]
              have hhit := hrt.1 (p₁, p₂) hP
              change c0' (wsPos c r _) = _ at hhit
              rw [hdst_eq] at hhit; rw [hhit]
              dsimp only
              rw [(hws u₁ u₂).2.1, (hws u₁ u₂).2.2, hA0 p₁ p₂]
              congr 1
              apply Bool.eq_iff_iff.mpr
              dsimp only [lterm]
              simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
                decide_eq_true_eq]
              constructor
              · rintro ⟨⟨hAp, ha₁⟩, ha₂⟩
                exact ⟨⟨ha₁, ha₂⟩, p₁, p₂, ⟨hAp, hp₁⟩, hp₂⟩
              · rintro ⟨⟨ha₁, ha₂⟩, q₁, q₂, ⟨hAq, hq₁⟩, hq₂⟩
                have heq₁ : q₁ = p₁ := parentCandPortals_disjoint r
                  ((mem_parentCandPortals_iff_candAt r q₁ u₁).mpr ⟨kk.1, hq₁⟩)
                  ((mem_parentCandPortals_iff_candAt r p₁ u₁).mpr ⟨kk.1, hp₁⟩)
                have heq₂ : q₂ = p₂ := parentCandPortals_disjoint r
                  ((mem_parentCandPortals_iff_candAt r q₂ u₂).mpr ⟨kk.2, hq₂⟩)
                  ((mem_parentCandPortals_iff_candAt r p₂ u₂).mpr ⟨kk.2, hp₂⟩)
                subst heq₁; subst heq₂
                exact ⟨⟨hAq, ha₁⟩, ha₂⟩
            · have hnout : ∀ pp : Portal (r + 1) × Portal (r + 1),
                  ((candAt r pp.1 kk.1).isSome && (candAt r pp.2 kk.2).isSome) = true →
                  wsPos c r ((candAt r pp.1 kk.1).getD defU,
                    (candAt r pp.2 kk.2).getD defU) ≠ wsPos c r (u₁, u₂) := by
                intro pp hpp hEq
                have hwsE := wsPos_injective c r hEq
                simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hpp
                obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := hpp
                have h1 : a₁ = u₁ := by simpa [ha₁] using (Prod.mk.inj hwsE).1
                have h2 : a₂ = u₂ := by simpa [ha₂] using (Prod.mk.inj hwsE).2
                exact hex ⟨pp.1, pp.2, h1 ▸ ha₁, h2 ▸ ha₂⟩
              have hm := hrt.2 (wsPos c r (u₁, u₂)) hnout
              change c0' (wsPos c r (u₁, u₂)) = _ at hm
              rw [hm]
              have hlfalse : lterm u₁ u₂ kk = false := by
                apply Bool.eq_false_iff.mpr
                intro ht
                dsimp only [lterm] at ht
                simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
                  decide_eq_true_eq] at ht
                obtain ⟨_, p₁, p₂, ⟨_, hp₁⟩, hp₂⟩ := ht
                exact hex ⟨p₁, p₂, hp₁, hp₂⟩
              simp [hlfalse]
          have hrec := ih c0' hpres' hA0' hws'
          refine ⟨hrec.1, fun u₁ u₂ => ⟨(hrec.2 u₁ u₂).1, ?_⟩⟩
          rw [(hrec.2 u₁ u₂).2, hact_step u₁ u₂]
      have hinit_pres : ∀ p, p.1.val < 2 * mazeBoxSide c r →
          (cfg p).portalDist = (cInit p).portalDist ∧
          (cfg p).portalActRow = (cInit p).portalActRow ∧
          (cfg p).wsUnionDist = (cInit p).wsUnionDist ∧ (cfg p).wsActRow = (cInit p).wsActRow ∧
          (cfg p).wsActCol = (cInit p).wsActCol := fun p hx => by
        dsimp only [cInit]; rw [wsLookup_of_x_lt c r hx]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hinit_A : ∀ p₁ p₂ : Portal (r + 1),
          (cInit (portalPos c (r + 1) (p₁, p₂))).portalActivePair = A p₁ p₂ := fun p₁ p₂ => by
        dsimp only [cInit]
        cases wsLookup c r (portalPos c (r + 1) (p₁, p₂)) <;> exact hA p₁ p₂
      have hinit_ws : ∀ u₁ u₂ : UnionPortal r,
          (cInit (wsPos c r (u₁, u₂))).wsUnionDist = DU u₁ u₂ ∧
          (cInit (wsPos c r (u₁, u₂))).wsActRow = act u₁ ∧
          (cInit (wsPos c r (u₁, u₂))).wsActCol = act u₂ := fun u₁ u₂ => by
        dsimp only [cInit]; rw [wsLookup_wsPos]; exact hP1.2.2.1 u₁ u₂
      have hres := hfold pairs cInit hinit_pres hinit_A hinit_ws
      refine ⟨hres.1, fun u₁ u₂ => ⟨(hres.2 u₁ u₂).1, ?_⟩⟩
      have hwa := (hres.2 u₁ u₂).2
      have hfalse : (cInit (wsPos c r (u₁, u₂))).wsActive = false := by
        dsimp only [cInit]; rw [wsLookup_wsPos]
      rw [hfalse] at hwa
      rw [hwa]
      have hfold_or : ∀ (xs : List (Fin 8 × Fin 8)) (b : Bool),
          xs.foldl (fun acc kk => acc || lterm u₁ u₂ kk) b = true ↔
            b = true ∨ ∃ kk ∈ xs, lterm u₁ u₂ kk = true := by
        intro xs
        induction xs with
        | nil => intro b; simp
        | cons a as iha =>
          intro b
          simp only [List.foldl_cons, iha, Bool.or_eq_true, List.mem_cons]
          constructor
          · rintro ((hb | ha) | ⟨kk, hkk, hkt⟩)
            · exact Or.inl hb
            · exact Or.inr ⟨a, Or.inl rfl, ha⟩
            · exact Or.inr ⟨kk, Or.inr hkk, hkt⟩
          · rintro (hb | ⟨kk, rfl | hkk, hkt⟩)
            · exact Or.inl (Or.inl hb)
            · exact Or.inl (Or.inr hkt)
            · exact Or.inr ⟨kk, hkk, hkt⟩
      apply Bool.eq_iff_iff.mpr
      rw [hfold_or, Bool.false_eq_true, false_or]
      rw [liftParentActive_apply]
      dsimp only [lterm]
      simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨kk, _, ⟨ha₁, ha₂⟩, p₁, p₂, ⟨hAp, hk₁⟩, hk₂⟩
        exact ⟨⟨ha₁, ha₂⟩, p₁, p₂,
          ⟨hAp, (mem_parentCandPortals_iff_candAt r p₁ u₁).mpr ⟨kk.1, hk₁⟩⟩,
          (mem_parentCandPortals_iff_candAt r p₂ u₂).mpr ⟨kk.2, hk₂⟩⟩
      · rintro ⟨⟨ha₁, ha₂⟩, p₁, p₂, ⟨hAp, hm₁⟩, hm₂⟩
        obtain ⟨k₁, hk₁⟩ := (mem_parentCandPortals_iff_candAt r p₁ u₁).mp hm₁
        obtain ⟨k₂, hk₂⟩ := (mem_parentCandPortals_iff_candAt r p₂ u₂).mp hm₂
        refine ⟨(k₁, k₂), ?_, ⟨ha₁, ha₂⟩, p₁, p₂, ⟨hAp, hk₁⟩, hk₂⟩
        dsimp only [pairs]
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨k₁, k₂, rfl⟩
    -- Stage 2: `L`-round binary halving loop (`halveLoop DU L S0`).
    let S0 := liftParentActive r act A
    let H := halveLoop DU L S0
    set c2 := (halveLoopMesh c r L).run c1
    have hc2_spec := run_halveLoopMesh c r DU L S0 c1
      (fun u₁ u₂ => (hc1_spec.2 u₁ u₂).1) (fun u₁ u₂ => (hc1_spec.2 u₁ u₂).2)
    -- Stage 3: inter-octant diagonal activation (`interOctantActMesh`).
    set c3 := (interOctantActMesh c r).run c2
    have hc3_spec := run_interOctantActMesh c r H c2 hc2_spec.2.2
    -- Stage 4: scatter `wsChildAct` to all 8 children's `portalActivePair`.
    set c4 := (scatterAllOctants c r).run c3
    have hc4_spec :
        (∀ p, p.1.val < 2 * mazeBoxSide c r →
          (c3 p).portalDist = (c4 p).portalDist ∧ (c3 p).portalActRow = (c4 p).portalActRow ∧
          (c3 p).wsUnionDist = (c4 p).wsUnionDist ∧ (c3 p).wsActRow = (c4 p).wsActRow ∧
          (c3 p).wsActCol = (c4 p).wsActCol) ∧
        (∀ (oct : Coord3D 2) (q₁ q₂ : Portal r),
          (c4 (childPortalPos c r oct (q₁, q₂))).portalActivePair =
            childActiveFromUnion r H oct q₁ q₂) := by
      have hfold : ∀ (idxs : List (Fin 8)) (c0 : Coord3D (mazeBoxSide c (r + 1)) → MazeState),
          (∀ p, p.1.val < 2 * mazeBoxSide c r →
            (c3 p).portalDist = (c0 p).portalDist ∧ (c3 p).portalActRow = (c0 p).portalActRow ∧
            (c3 p).wsUnionDist = (c0 p).wsUnionDist ∧ (c3 p).wsActRow = (c0 p).wsActRow ∧
            (c3 p).wsActCol = (c0 p).wsActCol) →
          (∀ (oct : Coord3D 2) (q₁ q₂ : Portal r),
            (c0 (wsPos c r (mkUnionPortal r oct q₁, mkUnionPortal r oct q₂))).wsChildAct =
              childActiveFromUnion r H oct q₁ q₂) →
          (∀ (oct : Coord3D 2) (q₁ q₂ : Portal r), flatOct oct ∉ idxs →
            (c0 (childPortalPos c r oct (q₁, q₂))).portalActivePair =
              childActiveFromUnion r H oct q₁ q₂) →
          let cf := (idxs.map fun idx => scatterOctant c r (unflatOct idx)).foldl
            (fun acc P => P.run acc) c0
          (∀ p, p.1.val < 2 * mazeBoxSide c r →
            (c3 p).portalDist = (cf p).portalDist ∧ (c3 p).portalActRow = (cf p).portalActRow ∧
            (c3 p).wsUnionDist = (cf p).wsUnionDist ∧ (c3 p).wsActRow = (cf p).wsActRow ∧
            (c3 p).wsActCol = (cf p).wsActCol) ∧
          (∀ (oct : Coord3D 2) (q₁ q₂ : Portal r),
            (cf (childPortalPos c r oct (q₁, q₂))).portalActivePair =
              childActiveFromUnion r H oct q₁ q₂) := by
        intro idxs
        induction idxs with
        | nil =>
          intro c0 hpres _ hdone
          exact ⟨hpres, fun oct q₁ q₂ => hdone oct q₁ q₂ (by simp)⟩
        | cons idx tl ih =>
          intro c0 hpres hws0 hdone
          simp only [List.map_cons, List.foldl_cons]
          set oct0 := unflatOct idx
          set c0' := (scatterOctant c r oct0).run c0
          have hrt := run_routeTransfer (D := Portal r × Portal r) (fun _ => true)
            (fun qq => wsPos c r (mkUnionPortal r oct0 qq.1, mkUnionPortal r oct0 qq.2))
            (childPortalPos c r oct0)
            (fun a b _ _ h => by
              have hws := wsPos_injective c r h
              exact Prod.ext
                (by simpa using congrArg unionChild (Prod.mk.inj hws).1)
                (by simpa using congrArg unionChild (Prod.mk.inj hws).2))
            (fun a b _ _ h => childPortalPos_injective c r oct0 h)
            (fun _ s => (0, s.wsChildAct, false, false))
            (fun _ s pkt => { s with portalActivePair := pkt.2.1 }) c0
          refine ih c0' ?_ ?_ ?_
          · intro p hx
            by_cases hex : ∃ qq : Portal r × Portal r, childPortalPos c r oct0 qq = p
            · obtain ⟨qq, hEq⟩ := hex
              have hhit := hrt.1 qq rfl
              change c0' (childPortalPos c r oct0 qq) = _ at hhit
              rw [hEq] at hhit; rw [hhit]; exact hpres p hx
            · have hm := hrt.2 p (fun qq _ hEq => hex ⟨qq, hEq⟩)
              change c0' p = _ at hm; rw [hm]; exact hpres p hx
          · intro oct q₁ q₂
            have hnout : ∀ qq : Portal r × Portal r, (fun _ => true) qq = true →
                childPortalPos c r oct0 qq ≠
                  wsPos c r (mkUnionPortal r oct q₁, mkUnionPortal r oct q₂) := by
              intro qq _ hEq
              have hlt := childGridPos_x_lt c r oct0 (portalPos c r qq)
              have hge := wsPos_x_ge c r (mkUnionPortal r oct q₁, mkUnionPortal r oct q₂)
              change (childPortalPos c r oct0 qq).1.val < _ at hlt
              rw [hEq] at hlt; omega
            have hm := hrt.2 _ hnout
            change c0' (wsPos c r _) = _ at hm; rw [hm]; exact hws0 oct q₁ q₂
          · intro oct q₁ q₂ hnot
            by_cases hsame : oct = oct0
            · subst hsame
              have hhit := hrt.1 (q₁, q₂) rfl
              change c0' (childPortalPos c r oct0 (q₁, q₂)) = _ at hhit
              rw [hhit]; exact hws0 oct0 q₁ q₂
            · have hnout : ∀ qq : Portal r × Portal r, (fun _ => true) qq = true →
                  childPortalPos c r oct0 qq ≠ childPortalPos c r oct (q₁, q₂) := by
                intro qq _ hEq
                have hcg := childGridPos_injective c r (a₁ := (oct0, portalPos c r qq))
                  (a₂ := (oct, portalPos c r (q₁, q₂))) hEq
                exact hsame (Prod.mk.inj hcg).1.symm
              have hm := hrt.2 _ hnout
              change c0' (childPortalPos c r oct (q₁, q₂)) = _ at hm
              have hnot' : flatOct oct ∉ idx :: tl := by
                intro hm'; rcases List.mem_cons.mp hm' with h1 | h2
                · exact hsame (by rw [← unflatOct_flatOct oct, h1])
                · exact hnot h2
              rw [hm]; exact hdone oct q₁ q₂ hnot'
      have hc4_eq : c4 = ((List.finRange 8).map fun idx => scatterOctant c r (unflatOct idx)).foldl
          (fun acc P => P.run acc) c3 := Mesh3D.run_seqList _ c3
      rw [hc4_eq]
      exact hfold (List.finRange 8) c3 (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hc3_spec.2
        (fun oct _ _ hnot => absurd (List.mem_finRange (flatOct oct)) hnot)
    -- Stage 5: parallel recursive Phase 2 on all 8 children.
    have h2pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    let oct : Coord3D 2 :=
      (⟨lv.1.val / 2 ^ r, Nat.div_lt_of_lt_mul (by have := lv.1.isLt; omega)⟩,
       ⟨lv.2.1.val / 2 ^ r, Nat.div_lt_of_lt_mul (by have := lv.2.1.isLt; omega)⟩,
       ⟨lv.2.2.val / 2 ^ r, Nat.div_lt_of_lt_mul (by have := lv.2.2.isLt; omega)⟩)
    let subLv : Coord3D (2 ^ r) :=
      (⟨lv.1.val % 2 ^ r, Nat.mod_lt _ h2pos⟩,
       ⟨lv.2.1.val % 2 ^ r, Nat.mod_lt _ h2pos⟩,
       ⟨lv.2.2.val % 2 ^ r, Nat.mod_lt _ h2pos⟩)
    have hlv_eq : lv =
        (⟨oct.1.val * 2 ^ r + subLv.1.val, by
            have := Nat.div_add_mod lv.1.val (2 ^ r)
            have := lv.1.isLt
            dsimp only [oct, subLv]; rw [Nat.mul_comm]; omega⟩,
         ⟨oct.2.1.val * 2 ^ r + subLv.2.1.val, by
            have := Nat.div_add_mod lv.2.1.val (2 ^ r)
            have := lv.2.1.isLt
            dsimp only [oct, subLv]; rw [Nat.mul_comm]; omega⟩,
         ⟨oct.2.2.val * 2 ^ r + subLv.2.2.val, by
            have := Nat.div_add_mod lv.2.2.val (2 ^ r)
            have := lv.2.2.isLt
            dsimp only [oct, subLv]; rw [Nat.mul_comm]; omega⟩) := by
      refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
        (dsimp only [oct, subLv]; rw [Nat.mul_comm, Nat.div_add_mod])
    have hvox_pos : mazeVoxelPos c (r + 1) lv = childGridPos c r oct (mazeVoxelPos c r subLv) := by
      conv_lhs => rw [hlv_eq]
      exact mazeVoxelPos_succ_child c r oct subLv _ _ _
    rw [hvox_pos]
    have hpg := (Mesh3D.runSteps_parallelGrid 0 0 0 (childGridFit c r) (mazePhase2 c r).steps
      (fun _ => mazePhase2 c r) (mazePhase2 c r).steps c4).1 oct (mazeVoxelPos c r subLv)
    have hrun_eq : (Mesh3D.parallelGrid (M := 2) 0 0 0 (mazePhase2 c r).steps
        (fun _ => mazePhase2 c r)).run c4 (childGridPos c r oct (mazeVoxelPos c r subLv)) =
        (mazePhase2 c r).run (fun lp => c4 (childGridPos c r oct lp)) (mazeVoxelPos c r subLv) := by
      rw [Mesh3D.run_eq_runSteps, Mesh3D.run_eq_runSteps, Mesh3D.steps_parallelGrid]; exact hpg
    rw [hrun_eq]
    have hc4_P1 : Phase1Post c M r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
        (childOrigin r ox oy oz oct).2.2 (childFit hfit oct)
        (fun lp => c4 (childGridPos c r oct lp)) := by
      refine phase1Post_congr (fun lp => ?_) (hP1.2.2.2 oct)
      have hx := childGridPos_x_lt c r oct lp
      have h01 := hc1_spec.1 _ hx
      have h12 : c2 (childGridPos c r oct lp) = c1 (childGridPos c r oct lp) := hc2_spec.1 _ hx
      have h23 : c3 (childGridPos c r oct lp) = c2 (childGridPos c r oct lp) := hc3_spec.1 _ hx
      have h34 := hc4_spec.1 _ hx
      rw [h23, h12] at h34
      exact ⟨h01.1.trans h34.1, h01.2.1.trans h34.2.1, h01.2.2.1.trans h34.2.2.1,
        h01.2.2.2.1.trans h34.2.2.2.1, h01.2.2.2.2.trans h34.2.2.2.2⟩
    have hih := run_mazePhase2 c M r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
      (childOrigin r ox oy oz oct).2.2 (childFit hfit oct) (childActiveFromUnion r H oct)
      (fun lp => c4 (childGridPos c r oct lp)) hc4_P1 (hc4_spec.2 oct) subLv
    have hcf := childFit hfit oct
    have hv_eq : ((⟨(childOrigin r ox oy oz oct).1 + subLv.1.val, by omega⟩,
        ⟨(childOrigin r ox oy oz oct).2.1 + subLv.2.1.val, by omega⟩,
        ⟨(childOrigin r ox oy oz oct).2.2 + subLv.2.2.val, by omega⟩) : Coord3D (2 ^ q)) =
        (⟨ox + lv.1.val, by omega⟩, ⟨oy + lv.2.1.val, by omega⟩, ⟨oz + lv.2.2.val, by omega⟩) := by
      refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · dsimp only [oct, subLv]; rw [childOrigin_fst]; dsimp only
        have := Nat.div_add_mod lv.1.val (2 ^ r); rw [Nat.mul_comm]; omega
      · dsimp only [oct, subLv]; rw [childOrigin_snd_fst]; dsimp only
        have := Nat.div_add_mod lv.2.1.val (2 ^ r); rw [Nat.mul_comm]; omega
      · dsimp only [oct, subLv]; rw [childOrigin_snd_snd]; dsimp only
        have := Nat.div_add_mod lv.2.2.val (2 ^ r); rw [Nat.mul_comm]; omega
    rw [hih, hv_eq]
    -- Show `topDownMark` at `r + 1` on `v` equals `topDownMark` in `v`'s unique child octant `oct`.
    set v : Coord3D (2 ^ q) :=
      (⟨ox + lv.1.val, by omega⟩, ⟨oy + lv.2.1.val, by omega⟩, ⟨oz + lv.2.2.val, by omega⟩)
    apply Bool.eq_iff_iff.mpr
    rw [topDownMark_succ]
    simp only [List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · intro hm
      refine ⟨flatOct oct, ?_⟩
      simpa only [unflatOct_flatOct] using hm
    · rintro ⟨idx, hidx⟩
      have hin := topDownMark_inSubcube M r _ _ _ (childFit hfit (unflatOct idx)) _ v hidx
      have hoct_eq : unflatOct idx = oct := by
        rw [inSubcube_iff] at hin
        simp only [childOrigin_fst, childOrigin_snd_fst, childOrigin_snd_snd] at hin
        dsimp only [v] at hin
        have hdiv_uniq : ∀ a b : ℕ, a * 2 ^ r ≤ b → b < a * 2 ^ r + 2 ^ r → a = b / 2 ^ r := by
          intro a b hlo hhi
          have hd := Nat.div_add_mod b (2 ^ r)
          rw [Nat.mul_comm] at hd
          have hmod : b % 2 ^ r < 2 ^ r := Nat.mod_lt b h2pos
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (a + 1) * 2 ^ r ≤ (b / 2 ^ r) * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) hlt
            rw [Nat.add_mul, one_mul] at h1; omega
          · have h1 : (b / 2 ^ r + 1) * 2 ^ r ≤ a * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) hgt
            rw [Nat.add_mul, one_mul] at h1; omega
        have h1 : (unflatOct idx).1.val = lv.1.val / 2 ^ r :=
          hdiv_uniq _ _ (by omega) (by omega)
        have h2 : (unflatOct idx).2.1.val = lv.2.1.val / 2 ^ r :=
          hdiv_uniq _ _ (by omega) (by omega)
        have h3 : (unflatOct idx).2.2.val = lv.2.2.val / 2 ^ r :=
          hdiv_uniq _ _ (by omega) (by omega)
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
      simpa only [hoct_eq] using hidx

end Papers.arxiv_2412_14441
