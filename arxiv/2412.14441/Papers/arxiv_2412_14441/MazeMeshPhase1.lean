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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 (Theorem 5): Phase 1 Bottom-Up 3-D Mesh Program

This module implements **Phase 1** (`mazePhase1`) of Theorem 5 (`thm:3dmaze`) on the recursive
3-D mesh architecture defined in `MazeMeshOps`, computing exact `dyadicPortalDist` at every
subcube interface and saving exact `dyadicUnionDist` plus row/column activity flags at every
internal workspace.

## Main definitions

* `Papers.arxiv_2412_14441.mazePhase1`: recursive bottom-up `Mesh3D` program.
* `Papers.arxiv_2412_14441.InitLeafCfg`, `Papers.arxiv_2412_14441.Phase1Post`: input and
  postcondition invariants for Phase 1.

## Main results

* `Papers.arxiv_2412_14441.steps_mazePhase1_zero`,
  `Papers.arxiv_2412_14441.steps_mazePhase1_succ`: exact step recurrence of Phase 1.
* `Papers.arxiv_2412_14441.run_mazePhase1`: exact correctness of Phase 1 establishing
  `Phase1Post`.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Phase 1 Level-`(r + 1)` Building Blocks and Full `mazePhase1` Program -/

/-- Phase 1 Step 2: Gather child `oct`'s `(portalDist, portalActRow)` into the `oct`-diagonal block
of level `r + 1`'s workspace via one `routeTransfer` pass. -/
noncomputable def gatherOctant (c : ℝ) (r : ℕ) (oct : Coord3D 2) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  routeTransfer (D := Portal r × Portal r)
    (fun _ => true)
    (childPortalPos c r oct)
    (fun qq => wsPos c r (mkUnionPortal r oct qq.1, mkUnionPortal r oct qq.2))
    (fun a b _ _ h => childPortalPos_injective c r oct h)
    (fun a b _ _ h => by
      have hws := wsPos_injective c r h
      exact Prod.ext
        (by simpa using congrArg unionChild (Prod.mk.inj hws).1)
        (by simpa using congrArg unionChild (Prod.mk.inj hws).2))
    (fun _ s => (s.portalDist, s.portalActRow, false, false))
    (fun _ s pkt => { s with wsChildDist := pkt.1, wsDiagAct := pkt.2.1 })

/-- Phase 1 Step 2 (all 8 octants sequentially). -/
noncomputable def gatherAllOctants (c : ℝ) (r : ℕ) : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  Mesh3D.seqList ((List.finRange 8).map fun idx => gatherOctant c r (unflatOct idx))

/-- Phase 1 Step 3a: Broadcast `wsDiagAct` across rows (`wsActRow := act u₁`) using one call to
`algAMatMulForN (c / 2) (unionCount r)` with `(bcastAdd, bcastMul)`. -/
noncomputable def bcastActRowMesh (c : ℝ) (r : ℕ) : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  let stepLoad : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p s =>
      match wsLookup c r p with
      | some (u₁, u₂) =>
        let aVal : Bool × Option ℕ :=
          if u₁ = u₂ ∧ s.wsDiagAct = true then (false, some 0) else (false, none)
        let bVal : Bool × Option ℕ := (false, some 0)
        { s with algB := fun reg =>
            if reg = 0 then some aVal else if reg = 1 then some bVal else s.algB reg }
      | none => s
  let stepMul : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    embedWsAlg c r (·.algB) (fun s v => { s with algB := v }) bcastAdd bcastMul
      (algAMatMulForN (c / 2) (unionCount r))
  let stepStore : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p s =>
      match wsLookup c r p with
      | some _ =>
        { s with wsActRow := match s.algB 2 with | some v => v.1 | none => false }
      | none => s
  (stepLoad.seq stepMul).seq stepStore

/-- Phase 1 Step 3b: Broadcast `wsDiagAct` down columns (`wsActCol := act u₂`) using one call to
`algAMatMulForN (c / 2) (unionCount r)` with `(bcastAdd, bcastMul)`. -/
noncomputable def bcastActColMesh (c : ℝ) (r : ℕ) : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  let stepLoad : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p s =>
      match wsLookup c r p with
      | some (u₁, u₂) =>
        let aVal : Bool × Option ℕ := (false, some 0)
        let bVal : Bool × Option ℕ :=
          if u₁ = u₂ ∧ s.wsDiagAct = true then (false, some 0) else (false, none)
        { s with algB := fun reg =>
            if reg = 0 then some aVal else if reg = 1 then some bVal else s.algB reg }
      | none => s
  let stepMul : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    embedWsAlg c r (·.algB) (fun s v => { s with algB := v }) bcastAdd bcastMul
      (algAMatMulForN (c / 2) (unionCount r))
  let stepStore : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p s =>
      match wsLookup c r p with
      | some _ =>
        { s with wsActCol := match s.algB 2 with | some v => v.1 | none => false }
      | none => s
  (stepLoad.seq stepMul).seq stepStore

/-- Phase 1 Step 4: Locally assemble `withOneDiag (unionStepMatrix ...)` into `algW 0`, run
`algARepeatSquare (c / 2) (unionCount r)` over `MazeWeight`, and save `DU` into `wsUnionDist`. -/
noncomputable def unionSquareMesh (c : ℝ) (r : ℕ) : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  let stepLoad : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p s =>
      match wsLookup c r p with
      | some (u₁, u₂) =>
        let wEntry : MazeWeight :=
          if u₁ = u₂ then 1
          else if unionOct u₁ = unionOct u₂ then
            match readMazeWeight s.wsChildDist with
            | some (d, _) => mkMazeWeight d 1
            | none => 0
          else if staticUnionAdj r u₁ u₂ && s.wsActRow && s.wsActCol then
            mkMazeWeight 1 1
          else 0
        { s with algW := fun reg => if reg = 0 then some wEntry else s.algW reg }
      | none => s
  let stepSq : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    embedWsAlg c r (·.algW) (fun s v => { s with algW := v }) (· + ·) (· * ·)
      (algARepeatSquare (c / 2) (unionCount r))
  let stepStore : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p s =>
      match wsLookup c r p with
      | some _ =>
        { s with wsUnionDist := match s.algW 2 with | some v => v | none => 0 }
      | none => s
  (stepLoad.seq stepSq).seq stepStore

/-- Single `(k₁, k₂)` projection pass from workspace `wsPos` to parent `portalPos c (r + 1)`. -/
noncomputable def projectPass (c : ℝ) (r : ℕ) (k₁ k₂ : Fin 8) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  let P : Portal (r + 1) × Portal (r + 1) → Bool := fun pp =>
    (candAt r pp.1 k₁).isSome && (candAt r pp.2 k₂).isSome
  let defU : UnionPortal r := ⟨0, unionCount_pos r⟩
  let src : Portal (r + 1) × Portal (r + 1) → Coord3D (mazeBoxSide c (r + 1)) := fun pp =>
    wsPos c r ((candAt r pp.1 k₁).getD defU, (candAt r pp.2 k₂).getD defU)
  let hsrc : ∀ a b, P a = true → P b = true → src a = src b → a = b := by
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
  routeTransfer P src (portalPos c (r + 1)) hsrc
    (fun a b _ _ h => portalPos_injective c (r + 1) h)
    (fun _ s => (s.wsUnionDist, s.wsActRow, s.wsActCol, false))
    (fun _ s pkt =>
      let contrib : MazeWeight :=
        if pkt.2.1 && pkt.2.2.1 then
          match readMazeWeight pkt.1 with
          | some (d, _) => mkMazeWeight d 0
          | none => 0
        else 0
      { s with
        portalDist := s.portalDist + contrib
        portalActRow := s.portalActRow || pkt.2.1 })

/-- Phase 1 Step 5: Initialize parent portal interface and run all 64 `(k₁, k₂)` passes. -/
noncomputable def projectToParent (c : ℝ) (r : ℕ) : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  let stepInit : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
    Mesh3D.localStep fun p s =>
      match portalLookup c (r + 1) p with
      | some _ => { s with portalDist := 0, portalActRow := false }
      | none => s
  let passes : List (Mesh3D (mazeBoxSide c (r + 1)) MazeState) :=
    (List.finRange 8).flatMap fun k₁ => (List.finRange 8).map fun k₂ => projectPass c r k₁ k₂
  stepInit.seq (Mesh3D.seqList passes)

/-- **Phase 1** (`mazePhase1 c r`): bottom-up recursive 3-D mesh program computing exact
`dyadicPortalDist` at `portalPos c r` and preserving exact `dyadicUnionDist`, `wsActRow`, and
`wsActCol` at every internal level's workspace. -/
noncomputable def mazePhase1 (c : ℝ) : (r : ℕ) → Mesh3D (mazeBoxSide c r) MazeState
  | 0 => basePhase1
  | r + 1 =>
    let stepChildren : Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
      Mesh3D.parallelGrid (M := 2) 0 0 0 (mazePhase1 c r).steps (fun _ => mazePhase1 c r)
    ((((stepChildren.seq (gatherAllOctants c r)).seq (bcastActRowMesh c r)).seq
      (bcastActColMesh c r)).seq (unionSquareMesh c r)).seq (projectToParent c r)

/-- Exact step count of `mazePhase1 c 0`. -/
theorem steps_mazePhase1_zero (c : ℝ) : (mazePhase1 c 0).steps = 16 := by
  dsimp only [mazePhase1]
  exact steps_basePhase1

/-- Exact step-count recurrence of `mazePhase1 c (r + 1)`. -/
theorem steps_mazePhase1_succ (c : ℝ) (r : ℕ) :
    (mazePhase1 c (r + 1)).steps =
      (mazePhase1 c r).steps +
      72 * (14 * mazeBoxSide c (r + 1) + 2) +
      2 * (algAMatMulForN (c / 2) (unionCount r)).steps +
      (algARepeatSquare (c / 2) (unionCount r)).steps + 7 := by
  dsimp only [mazePhase1, gatherAllOctants, bcastActRowMesh, bcastActColMesh, unionSquareMesh,
    projectToParent]
  simp only [Mesh3D.steps_seq, Mesh3D.steps_seqList, Mesh3D.steps_localStep, steps_embedWsAlg,
    Mesh3D.steps_parallelGrid]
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
  have h8 : (((List.finRange 8).map fun idx => gatherOctant c r (unflatOct idx)).map
      Mesh3D.steps).sum = 8 * (14 * mazeBoxSide c (r + 1) + 2) := by
    rw [List.map_map]
    simpa [List.length_finRange, Function.comp_def] using hsum_const (α := Fin 8) (List.finRange 8)
      (fun idx => (gatherOctant c r (unflatOct idx)).steps) (14 * mazeBoxSide c (r + 1) + 2)
      (fun idx _ => steps_routeTransfer _ _ _ _ _ _ _)
  have h64 : ((((List.finRange 8).flatMap fun k₁ => (List.finRange 8).map fun k₂ =>
      projectPass c r k₁ k₂).map Mesh3D.steps).sum) = 64 * (14 * mazeBoxSide c (r + 1) + 2) := by
    rw [hsum_flatMap (α := Fin 8) (β := Mesh3D (mazeBoxSide c (r + 1)) MazeState)]
    have h1 : ∀ k₁ : Fin 8, (((List.finRange 8).map fun k₂ => projectPass c r k₁ k₂).map
        Mesh3D.steps).sum = 8 * (14 * mazeBoxSide c (r + 1) + 2) := fun k₁ => by
      rw [List.map_map]
      simpa [List.length_finRange, Function.comp_def] using
        hsum_const (α := Fin 8) (List.finRange 8)
          (fun k₂ => (projectPass c r k₁ k₂).steps) (14 * mazeBoxSide c (r + 1) + 2)
          (fun k₂ _ => steps_routeTransfer _ _ _ _ _ _ _)
    have houter := hsum_const (α := Fin 8) (List.finRange 8)
      (fun k₁ => (((List.finRange 8).map fun k₂ => projectPass c r k₁ k₂).map Mesh3D.steps).sum)
      (8 * (14 * mazeBoxSide c (r + 1) + 2)) (fun k₁ _ => h1 k₁)
    rw [houter, List.length_finRange]; ring
  rw [h8, h64]
  ring

/-! ### Phase 1 Correctness (`InitLeafCfg`, `Phase1Post`, and `run_mazePhase1`) -/

/-- Leaf initialization predicate: every voxel `lv : Coord3D (2 ^ r)` inside `(r, ox, oy, oz)`
carries its exact `(isWhite, isStart, isFinish)` flags at `mazeVoxelPos c r lv`. -/
@[expose] def InitLeafCfg {q : ℕ} (c : ℝ) (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q)
    (cfg : Coord3D (mazeBoxSide c r) → MazeState) : Prop :=
  ∀ lv : Coord3D (2 ^ r),
    let v : Coord3D (2 ^ q) :=
      (⟨ox + lv.1.val, by omega⟩, ⟨oy + lv.2.1.val, by omega⟩, ⟨oz + lv.2.2.val, by omega⟩)
    let s := cfg (mazeVoxelPos c r lv)
    s.isWhite = M.isWhite v ∧
    s.isStart = decide (v = M.start) ∧
    s.isFinish = decide (v = M.finish)

/-- Recursive Phase 1 postcondition: exact `dyadicPortalDist` and `portalActRow` at `portalPos`,
exact `dyadicUnionDist`, `wsActRow`, `wsActCol` at every internal level's workspace, and the same
invariant recursively inside all 8 child octants. -/
@[expose] def Phase1Post {q : ℕ} (c : ℝ) (M : Maze3D (2 ^ q)) :
    (r ox oy oz : ℕ) →
    (ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q) →
    (Coord3D (mazeBoxSide c r) → MazeState) → Prop
  | 0, ox, oy, oz, hfit, cfg =>
    (∀ p₁ p₂ : Portal 0,
      (cfg (portalPos c 0 (p₁, p₂))).portalDist = dyadicPortalDist M 0 ox oy oz hfit p₁ p₂) ∧
    (∀ p₁ : Portal 0,
      (cfg (portalPos c 0 (p₁, p₁))).portalActRow = (portalVoxel M 0 ox oy oz hfit p₁).isSome)
  | r + 1, ox, oy, oz, hfit, cfg =>
    (∀ p₁ p₂ : Portal (r + 1),
      (cfg (portalPos c (r + 1) (p₁, p₂))).portalDist =
        dyadicPortalDist M (r + 1) ox oy oz hfit p₁ p₂) ∧
    (∀ p₁ : Portal (r + 1),
      (cfg (portalPos c (r + 1) (p₁, p₁))).portalActRow =
        (portalVoxel M (r + 1) ox oy oz hfit p₁).isSome) ∧
    (∀ u₁ u₂ : UnionPortal r,
      (cfg (wsPos c r (u₁, u₂))).wsUnionDist = dyadicUnionDist M r ox oy oz hfit u₁ u₂ ∧
      (cfg (wsPos c r (u₁, u₂))).wsActRow = (unionVoxel M r ox oy oz hfit u₁).isSome ∧
      (cfg (wsPos c r (u₁, u₂))).wsActCol = (unionVoxel M r ox oy oz hfit u₂).isSome) ∧
    (∀ oct : Coord3D 2,
      let o := childOrigin r ox oy oz oct
      Phase1Post c M r o.1 o.2.1 o.2.2 (childFit hfit oct)
        (fun lp => cfg (childGridPos c r oct lp)))

/-- `Phase1Post` is invariant under changes to `routeSlot` and `portalActivePair` (and any other
fields not observed by `Phase1Post`). -/
theorem phase1Post_congr {q : ℕ} {c : ℝ} {M : Maze3D (2 ^ q)} :
    ∀ {r ox oy oz : ℕ}
      {hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q}
      {cfg₁ cfg₂ : Coord3D (mazeBoxSide c r) → MazeState},
      (∀ p, (cfg₁ p).portalDist = (cfg₂ p).portalDist ∧
            (cfg₁ p).portalActRow = (cfg₂ p).portalActRow ∧
            (cfg₁ p).wsUnionDist = (cfg₂ p).wsUnionDist ∧
            (cfg₁ p).wsActRow = (cfg₂ p).wsActRow ∧
            (cfg₁ p).wsActCol = (cfg₂ p).wsActCol) →
      Phase1Post c M r ox oy oz hfit cfg₁ → Phase1Post c M r ox oy oz hfit cfg₂
  | 0, _, _, _, _, _, _, heq, ⟨h1, h2⟩ =>
    ⟨fun p₁ p₂ => (heq _).1 ▸ h1 p₁ p₂, fun p₁ => (heq _).2.1 ▸ h2 p₁⟩
  | r + 1, _, _, _, _, _, _, heq, ⟨h1, h2, h3, h4⟩ =>
    ⟨fun p₁ p₂ => (heq _).1 ▸ h1 p₁ p₂,
     fun p₁ => (heq _).2.1 ▸ h2 p₁,
     fun u₁ u₂ => ⟨(heq _).2.2.1 ▸ (h3 u₁ u₂).1, (heq _).2.2.2.1 ▸ (h3 u₁ u₂).2.1,
       (heq _).2.2.2.2 ▸ (h3 u₁ u₂).2.2⟩,
     fun oct => phase1Post_congr (fun lp => heq (childGridPos c r oct lp)) (h4 oct)⟩

/-- **Phase 1 Exactness Theorem**: Starting from any `InitLeafCfg`, running `mazePhase1 c r`
establishes `Phase1Post c M r ox oy oz hfit`. -/
theorem run_mazePhase1 {q : ℕ} (c : ℝ) (M : Maze3D (2 ^ q)) :
    ∀ (r ox oy oz : ℕ)
      (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q)
      (cfg : Coord3D (mazeBoxSide c r) → MazeState),
      InitLeafCfg c M r ox oy oz hfit cfg →
      Phase1Post c M r ox oy oz hfit ((mazePhase1 c r).run cfg)
  | 0, ox, oy, oz, hfit, cfg, hinit => by
    dsimp only [mazePhase1, Phase1Post]
    let cfg8 : Coord3D 8 → MazeState := cfg
    have hv0 := hinit (0, 0, 0)
    rw [mazeVoxelPos_zero] at hv0
    have hact : ∀ p : Portal 0,
        basePortalAct (cfg8 (0, 0, 0)).isWhite (cfg8 (0, 0, 0)).isStart
          (cfg8 (0, 0, 0)).isFinish p = (portalVoxel M 0 ox oy oz hfit p).isSome := fun p => by
      dsimp only [cfg8]
      rw [hv0.1, hv0.2.1, hv0.2.2]
      have hadd : ((⟨ox + 0, by omega⟩, ⟨oy + 0, by omega⟩, ⟨oz + 0, by omega⟩) : Coord3D (2 ^ q)) =
          (⟨ox, by omega⟩, ⟨oy, by omega⟩, ⟨oz, by omega⟩) := rfl
      simpa only [Fin.val_zero, hadd] using basePortalAct_eq M ox oy oz hfit p
    constructor
    · intro p₁ p₂
      rw [portalPos_zero]
      change (basePhase1.run cfg8 (⟨p₁.val, p₁.isLt⟩, ⟨p₂.val, p₂.isLt⟩, 0)).portalDist = _
      rw [(run_basePhase1 cfg8 p₁ p₂).1, hact p₁, hact p₂, dyadicPortalDist_zero,
        basePortalDist_apply]
      by_cases h1 : (portalVoxel M 0 ox oy oz hfit p₁).isSome <;>
      by_cases h2 : (portalVoxel M 0 ox oy oz hfit p₂).isSome <;>
        simp [h1, h2]
    · intro p₁
      rw [portalPos_zero]
      change (basePhase1.run cfg8 (⟨p₁.val, p₁.isLt⟩, ⟨p₁.val, p₁.isLt⟩, 0)).portalActRow = _
      rw [(run_basePhase1 cfg8 p₁ p₁).2, hact p₁]
  | r + 1, ox, oy, oz, hfit, cfg, hinit => by
    dsimp only [mazePhase1]
    simp only [Mesh3D.run_seq]
    -- Stage 1: parallel recursive Phase 1 on all 8 child octants.
    set c1 := (Mesh3D.parallelGrid (M := 2) 0 0 0 (mazePhase1 c r).steps
      (fun _ => mazePhase1 c r)).run cfg
    have hc1_child : ∀ oct : Coord3D 2,
        Phase1Post c M r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
          (childOrigin r ox oy oz oct).2.2 (childFit hfit oct)
          (fun lp => c1 (childGridPos c r oct lp)) := by
      intro oct
      have hpg := (Mesh3D.runSteps_parallelGrid 0 0 0 (childGridFit c r) (mazePhase1 c r).steps
        (fun _ => mazePhase1 c r) (mazePhase1 c r).steps cfg).1 oct
      have heq : (fun lp => c1 (childGridPos c r oct lp)) =
          (mazePhase1 c r).run (fun q => cfg (childGridPos c r oct q)) := by
        funext lp
        dsimp only [c1]
        rw [Mesh3D.run_eq_runSteps, Mesh3D.run_eq_runSteps, Mesh3D.steps_parallelGrid]
        exact hpg lp
      rw [heq]
      refine run_mazePhase1 c M r _ _ _ (childFit hfit oct) _ fun lv => ?_
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
      have hx : oct.1.val * 2 ^ r + lv.1.val < 2 ^ (r + 1) := by
        have ho : oct.1.val ≤ 1 := Nat.lt_succ_iff.mp oct.1.isLt
        have hlv := lv.1.isLt
        have hm : oct.1.val * 2 ^ r ≤ 2 ^ r := by simpa using Nat.mul_le_mul_right (2 ^ r) ho
        omega
      have hy : oct.2.1.val * 2 ^ r + lv.2.1.val < 2 ^ (r + 1) := by
        have ho : oct.2.1.val ≤ 1 := Nat.lt_succ_iff.mp oct.2.1.isLt
        have hlv := lv.2.1.isLt
        have hm : oct.2.1.val * 2 ^ r ≤ 2 ^ r := by simpa using Nat.mul_le_mul_right (2 ^ r) ho
        omega
      have hz : oct.2.2.val * 2 ^ r + lv.2.2.val < 2 ^ (r + 1) := by
        have ho : oct.2.2.val ≤ 1 := Nat.lt_succ_iff.mp oct.2.2.isLt
        have hlv := lv.2.2.isLt
        have hm : oct.2.2.val * 2 ^ r ≤ 2 ^ r := by simpa using Nat.mul_le_mul_right (2 ^ r) ho
        omega
      let vBig : Coord3D (2 ^ (r + 1)) :=
        (⟨oct.1.val * 2 ^ r + lv.1.val, hx⟩,
         ⟨oct.2.1.val * 2 ^ r + lv.2.1.val, hy⟩,
         ⟨oct.2.2.val * 2 ^ r + lv.2.2.val, hz⟩)
      have hi := hinit vBig
      rw [mazeVoxelPos_succ_child c r oct lv hx hy hz] at hi
      have hcf := childFit hfit oct
      have hveq : ((⟨ox + vBig.1.val, by omega⟩, ⟨oy + vBig.2.1.val, by omega⟩,
          ⟨oz + vBig.2.2.val, by omega⟩) : Coord3D (2 ^ q)) =
          (⟨(childOrigin r ox oy oz oct).1 + lv.1.val, by omega⟩,
           ⟨(childOrigin r ox oy oz oct).2.1 + lv.2.1.val, by omega⟩,
           ⟨(childOrigin r ox oy oz oct).2.2 + lv.2.2.val, by omega⟩) := by
        dsimp only [vBig]
        simp only [childOrigin_fst, childOrigin_snd_fst, childOrigin_snd_snd]
        exact Prod.ext (Fin.ext (by dsimp only; ring))
          (Prod.ext (Fin.ext (by dsimp only; ring)) (Fin.ext (by dsimp only; ring)))
      simpa only [hveq] using hi
    -- Helper: child `Phase1Post` preserved when non-`routeSlot` fields at `x < 2*H_r` are kept.
    have hpres_children : ∀ (cfgA cfgB : Coord3D (mazeBoxSide c (r + 1)) → MazeState),
        (∀ p, p.1.val < 2 * mazeBoxSide c r →
          (cfgA p).portalDist = (cfgB p).portalDist ∧
          (cfgA p).portalActRow = (cfgB p).portalActRow ∧
          (cfgA p).wsUnionDist = (cfgB p).wsUnionDist ∧
          (cfgA p).wsActRow = (cfgB p).wsActRow ∧
          (cfgA p).wsActCol = (cfgB p).wsActCol) →
        (∀ oct, Phase1Post c M r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
          (childOrigin r ox oy oz oct).2.2 (childFit hfit oct)
          (fun lp => cfgA (childGridPos c r oct lp))) →
        (∀ oct, Phase1Post c M r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
          (childOrigin r ox oy oz oct).2.2 (childFit hfit oct)
          (fun lp => cfgB (childGridPos c r oct lp))) := fun cfgA cfgB hEq hA oct =>
      phase1Post_congr (fun lp => hEq _ (childGridPos_x_lt c r oct lp)) (hA oct)
    -- Stage 2: gather all 8 child portal interfaces into workspace diagonal blocks.
    set c2 := (gatherAllOctants c r).run c1
    have hc2_spec :
        (∀ p, p.1.val < 2 * mazeBoxSide c r →
          (c1 p).portalDist = (c2 p).portalDist ∧ (c1 p).portalActRow = (c2 p).portalActRow ∧
          (c1 p).wsUnionDist = (c2 p).wsUnionDist ∧ (c1 p).wsActRow = (c2 p).wsActRow ∧
          (c1 p).wsActCol = (c2 p).wsActCol) ∧
        (∀ (oct : Coord3D 2) (q₁ q₂ : Portal r),
          (c2 (wsPos c r (mkUnionPortal r oct q₁, mkUnionPortal r oct q₂))).wsChildDist =
            dyadicPortalDist M r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
              (childOrigin r ox oy oz oct).2.2 (childFit hfit oct) q₁ q₂) ∧
        (∀ u : UnionPortal r,
          (c2 (wsPos c r (u, u))).wsDiagAct = (unionVoxel M r ox oy oz hfit u).isSome) := by
      have hfold : ∀ (idxs : List (Fin 8)) (c0 : Coord3D (mazeBoxSide c (r + 1)) → MazeState),
          (∀ p, p.1.val < 2 * mazeBoxSide c r →
            (c1 p).portalDist = (c0 p).portalDist ∧ (c1 p).portalActRow = (c0 p).portalActRow ∧
            (c1 p).wsUnionDist = (c0 p).wsUnionDist ∧ (c1 p).wsActRow = (c0 p).wsActRow ∧
            (c1 p).wsActCol = (c0 p).wsActCol) →
          (∀ (oct : Coord3D 2) (q₁ q₂ : Portal r), flatOct oct ∉ idxs →
            (c0 (wsPos c r (mkUnionPortal r oct q₁, mkUnionPortal r oct q₂))).wsChildDist =
              dyadicPortalDist M r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
                (childOrigin r ox oy oz oct).2.2 (childFit hfit oct) q₁ q₂ ∧
            (q₁ = q₂ →
              (c0 (wsPos c r (mkUnionPortal r oct q₁, mkUnionPortal r oct q₁))).wsDiagAct =
                (portalVoxel M r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
                  (childOrigin r ox oy oz oct).2.2 (childFit hfit oct) q₁).isSome)) →
          let cf := (idxs.map fun idx => gatherOctant c r (unflatOct idx)).foldl
            (fun acc P => P.run acc) c0
          (∀ p, p.1.val < 2 * mazeBoxSide c r →
            (c1 p).portalDist = (cf p).portalDist ∧ (c1 p).portalActRow = (cf p).portalActRow ∧
            (c1 p).wsUnionDist = (cf p).wsUnionDist ∧ (c1 p).wsActRow = (cf p).wsActRow ∧
            (c1 p).wsActCol = (cf p).wsActCol) ∧
          (∀ (oct : Coord3D 2) (q₁ q₂ : Portal r),
            (cf (wsPos c r (mkUnionPortal r oct q₁, mkUnionPortal r oct q₂))).wsChildDist =
              dyadicPortalDist M r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
                (childOrigin r ox oy oz oct).2.2 (childFit hfit oct) q₁ q₂ ∧
            (q₁ = q₂ →
              (cf (wsPos c r (mkUnionPortal r oct q₁, mkUnionPortal r oct q₁))).wsDiagAct =
                (portalVoxel M r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
                  (childOrigin r ox oy oz oct).2.2 (childFit hfit oct) q₁).isSome)) := by
        intro idxs
        induction idxs with
        | nil =>
          intro c0 hpres hdone
          exact ⟨hpres, fun oct q₁ q₂ => hdone oct q₁ q₂ (by simp)⟩
        | cons idx tl ih =>
          intro c0 hpres hdone
          simp only [List.map_cons, List.foldl_cons]
          set oct0 := unflatOct idx
          set c0' := (gatherOctant c r oct0).run c0
          have hrt := run_routeTransfer (D := Portal r × Portal r) (fun _ => true)
            (childPortalPos c r oct0)
            (fun qq => wsPos c r (mkUnionPortal r oct0 qq.1, mkUnionPortal r oct0 qq.2))
            (fun a b _ _ h => childPortalPos_injective c r oct0 h)
            (fun a b _ _ h => by
              have hws := wsPos_injective c r h
              exact Prod.ext
                (by simpa using congrArg unionChild (Prod.mk.inj hws).1)
                (by simpa using congrArg unionChild (Prod.mk.inj hws).2))
            (fun _ s => (s.portalDist, s.portalActRow, false, false))
            (fun _ s pkt => { s with wsChildDist := pkt.1, wsDiagAct := pkt.2.1 }) c0
          refine ih c0' ?_ ?_
          · intro p hx
            have hnout : ∀ qq : Portal r × Portal r, (fun _ => true) qq = true →
                wsPos c r (mkUnionPortal r oct0 qq.1, mkUnionPortal r oct0 qq.2) ≠ p := by
              intro qq _ hEq
              have hge := wsPos_x_ge c r (mkUnionPortal r oct0 qq.1, mkUnionPortal r oct0 qq.2)
              rw [hEq] at hge; omega
            have hp0 := hrt.2 p hnout
            change c0' p = _ at hp0
            rw [hp0]; exact hpres p hx
          · intro oct q₁ q₂ hnot
            by_cases hsame : oct = oct0
            · subst hsame
              have hhit := hrt.1 (q₁, q₂) rfl
              change c0' (wsPos c r (mkUnionPortal r oct0 q₁, mkUnionPortal r oct0 q₂)) = _ at hhit
              have hch := hpres (childPortalPos c r oct0 (q₁, q₂))
                (childGridPos_x_lt c r oct0 (portalPos c r (q₁, q₂)))
              have hp1 := hc1_child oct0
              have hpd : (c1 (childPortalPos c r oct0 (q₁, q₂))).portalDist =
                  dyadicPortalDist M r (childOrigin r ox oy oz oct0).1
                    (childOrigin r ox oy oz oct0).2.1 (childOrigin r ox oy oz oct0).2.2
                    (childFit hfit oct0) q₁ q₂ := by
                cases r with
                | zero => exact hp1.1 q₁ q₂
                | succ r' => exact hp1.1 q₁ q₂
              have hpa : q₁ = q₂ → (c1 (childPortalPos c r oct0 (q₁, q₁))).portalActRow =
                  (portalVoxel M r (childOrigin r ox oy oz oct0).1
                    (childOrigin r ox oy oz oct0).2.1 (childOrigin r ox oy oz oct0).2.2
                    (childFit hfit oct0) q₁).isSome := fun _ => by
                cases r with
                | zero => exact hp1.2 q₁
                | succ r' => exact hp1.2.1 q₁
              constructor
              · rw [hhit]; exact hch.1.symm.trans hpd
              · intro hq; subst hq
                rw [hhit]; exact hch.2.1.symm.trans (hpa rfl)
            · have hnout : ∀ qq : Portal r × Portal r, (fun _ => true) qq = true →
                  wsPos c r (mkUnionPortal r oct0 qq.1, mkUnionPortal r oct0 qq.2) ≠
                  wsPos c r (mkUnionPortal r oct q₁, mkUnionPortal r oct q₂) := by
                intro qq _ hEq
                have hws := wsPos_injective c r hEq
                have ho := congrArg unionOct (Prod.mk.inj hws).1
                simp only [unionOct_mkUnionPortal] at ho
                exact hsame ho.symm
              have hmiss := hrt.2 _ hnout
              change c0' (wsPos c r (mkUnionPortal r oct q₁, mkUnionPortal r oct q₂)) = _ at hmiss
              have hnot' : flatOct oct ∉ idx :: tl := by
                intro hm
                rcases List.mem_cons.mp hm with h1 | h2
                · exact hsame (by rw [← unflatOct_flatOct oct, h1])
                · exact hnot h2
              refine ⟨by rw [hmiss]; exact (hdone oct q₁ q₂ hnot').1, fun hq => by
                subst hq; rw [hmiss]; exact (hdone oct q₁ q₁ hnot').2 rfl⟩
      have hres := hfold (List.finRange 8) c1 (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (fun oct _ _ hnot => absurd (List.mem_finRange (flatOct oct)) hnot)
      have hc2_eq : c2 = ((List.finRange 8).map fun idx => gatherOctant c r (unflatOct idx)).foldl
          (fun acc P => P.run acc) c1 := Mesh3D.run_seqList _ c1
      rw [hc2_eq]
      refine ⟨hres.1, fun oct q₁ q₂ => (hres.2 oct q₁ q₂).1, fun u => ?_⟩
      have h2 := (hres.2 (unionOct u) (unionChild u) (unionChild u)).2 rfl
      rw [unionVoxel_eq]
      simpa only [mkUnionPortal_eta] using h2
    -- Stage 3: row and column broadcasts of `wsDiagAct` via Algorithm A.
    set c3a := (bcastActRowMesh c r).run c2
    have hposU : 0 < unionCount r := unionCount_pos r
    have hc3a_spec :
        (∀ p, p.1.val < 2 * mazeBoxSide c r → c3a p = c2 p) ∧
        (∀ u₁ u₂ : UnionPortal r,
          (c3a (wsPos c r (u₁, u₂))).wsChildDist = (c2 (wsPos c r (u₁, u₂))).wsChildDist ∧
          (c3a (wsPos c r (u₁, u₂))).wsDiagAct = (c2 (wsPos c r (u₁, u₂))).wsDiagAct ∧
          (c3a (wsPos c r (u₁, u₂))).wsActRow = (unionVoxel M r ox oy oz hfit u₁).isSome) := by
      dsimp only [c3a, bcastActRowMesh]
      simp only [Mesh3D.run_seq, Mesh3D.run_localStep]
      set cLoad : Coord3D (mazeBoxSide c (r + 1)) → MazeState := fun p =>
        match wsLookup c r p with
        | some (u₁, u₂) =>
          let aVal : Bool × Option ℕ :=
            if u₁ = u₂ ∧ (c2 p).wsDiagAct = true then (false, some 0) else (false, none)
          { c2 p with
            algB := fun reg =>
              if reg = 0 then some aVal else if reg = 1 then some (false, some 0)
              else (c2 p).algB reg }
        | none => c2 p
      have hmul := run_embedWsAlg c r (·.algB) (fun s v => { s with algB := v })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) bcastAdd bcastMul
        (algAMatMulForN (c / 2) (unionCount r)) cLoad
      constructor
      · intro p hx
        rw [hmul.2 p hx, wsLookup_of_x_lt c r hx]
        dsimp only [cLoad]; rw [wsLookup_of_x_lt c r hx]
      · intro u₁ u₂
        have hws := hmul.1 (algAPos (c / 2) (unionCount r) (u₁, u₂))
        change (embedWsAlg c r (·.algB) (fun s v => { s with algB := v }) bcastAdd bcastMul
          (algAMatMulForN (c / 2) (unionCount r))).run cLoad (wsPos c r (u₁, u₂)) = _ at hws
        rw [wsLookup_wsPos, hws]
        let hA : Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ) := fun a b =>
          if a = b ∧ (c2 (wsPos c r (a, b))).wsDiagAct = true then (false, some 0)
          else (false, none)
        let hB : Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ) := fun _ _ =>
          (false, some 0)
        have hrun := run_algAMatMulForN (c / 2) (unionCount r) bcastAdd bcastMul bcastAdd_assoc
          hA hB (fun q => (cLoad (shiftCoord3D (2 * mazeBoxSide c r) 0 0 (wsFit c r) q)).algB)
          (fun a b => by
            change (cLoad (wsPos c r (a, b))).algB 0 = some (hA a b)
            dsimp only [cLoad]; rw [wsLookup_wsPos]; simp [hA])
          (fun a b => by
            change (cLoad (wsPos c r (a, b))).algB 1 = some (hB a b)
            dsimp only [cLoad]; rw [wsLookup_wsPos]; simp [hB]) u₁ u₂
        have hcL : (cLoad (wsPos c r (u₁, u₂))).wsChildDist =
              (c2 (wsPos c r (u₁, u₂))).wsChildDist ∧
            (cLoad (wsPos c r (u₁, u₂))).wsDiagAct = (c2 (wsPos c r (u₁, u₂))).wsDiagAct := by
          dsimp only [cLoad]; rw [wsLookup_wsPos]; exact ⟨rfl, rfl⟩
        refine ⟨hcL.1, hcL.2, ?_⟩
        dsimp only
        rw [hrun]
        obtain ⟨v, hv, hiff⟩ := foldOpt_bcastAdd_eq hposU (fun k => bcastMul (hA u₁ k) (hB k u₂))
        have hgm : generalMatMulOpt bcastAdd bcastMul hA hB u₁ u₂ = some v := by
          rw [generalMatMulOpt_apply]; exact hv
        rw [hgm]
        apply Bool.eq_iff_iff.mpr
        rw [hiff]
        constructor
        · rintro ⟨k, hk⟩
          rw [bcastMul_fst_eq_true] at hk
          obtain ⟨i, hi1, hi2⟩ := hk
          dsimp only [hA, hB] at hi1
          split_ifs at hi1 with hc
          rw [← hc.1] at hc
          rw [← hc2_spec.2.2 u₁]; exact hc.2
        · intro hact
          refine ⟨u₁, ?_⟩
          rw [bcastMul_fst_eq_true]
          have hd : (c2 (wsPos c r (u₁, u₁))).wsDiagAct = true := by
            rw [hc2_spec.2.2 u₁]; exact hact
          exact ⟨0, by simp [hA, hd], rfl⟩
    set c3b := (bcastActColMesh c r).run c3a
    have hc3b_spec :
        (∀ p, p.1.val < 2 * mazeBoxSide c r → c3b p = c3a p) ∧
        (∀ u₁ u₂ : UnionPortal r,
          (c3b (wsPos c r (u₁, u₂))).wsChildDist = (c3a (wsPos c r (u₁, u₂))).wsChildDist ∧
          (c3b (wsPos c r (u₁, u₂))).wsActRow = (unionVoxel M r ox oy oz hfit u₁).isSome ∧
          (c3b (wsPos c r (u₁, u₂))).wsActCol = (unionVoxel M r ox oy oz hfit u₂).isSome) := by
      dsimp only [c3b, bcastActColMesh]
      simp only [Mesh3D.run_seq, Mesh3D.run_localStep]
      set cLoad : Coord3D (mazeBoxSide c (r + 1)) → MazeState := fun p =>
        match wsLookup c r p with
        | some (u₁, u₂) =>
          let bVal : Bool × Option ℕ :=
            if u₁ = u₂ ∧ (c3a p).wsDiagAct = true then (false, some 0) else (false, none)
          { c3a p with
            algB := fun reg =>
              if reg = 0 then some (false, some 0) else if reg = 1 then some bVal
              else (c3a p).algB reg }
        | none => c3a p
      have hmul := run_embedWsAlg c r (·.algB) (fun s v => { s with algB := v })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) bcastAdd bcastMul
        (algAMatMulForN (c / 2) (unionCount r)) cLoad
      constructor
      · intro p hx
        rw [hmul.2 p hx, wsLookup_of_x_lt c r hx]
        dsimp only [cLoad]; rw [wsLookup_of_x_lt c r hx]
      · intro u₁ u₂
        have hws := hmul.1 (algAPos (c / 2) (unionCount r) (u₁, u₂))
        change (embedWsAlg c r (·.algB) (fun s v => { s with algB := v }) bcastAdd bcastMul
          (algAMatMulForN (c / 2) (unionCount r))).run cLoad (wsPos c r (u₁, u₂)) = _ at hws
        rw [wsLookup_wsPos, hws]
        let hA : Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ) := fun _ _ =>
          (false, some 0)
        let hB : Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ) := fun a b =>
          if a = b ∧ (c3a (wsPos c r (a, b))).wsDiagAct = true then (false, some 0)
          else (false, none)
        have hrun := run_algAMatMulForN (c / 2) (unionCount r) bcastAdd bcastMul bcastAdd_assoc
          hA hB (fun q => (cLoad (shiftCoord3D (2 * mazeBoxSide c r) 0 0 (wsFit c r) q)).algB)
          (fun a b => by
            change (cLoad (wsPos c r (a, b))).algB 0 = some (hA a b)
            dsimp only [cLoad]; rw [wsLookup_wsPos]; simp [hA])
          (fun a b => by
            change (cLoad (wsPos c r (a, b))).algB 1 = some (hB a b)
            dsimp only [cLoad]; rw [wsLookup_wsPos]; simp [hB]) u₁ u₂
        have hcL : (cLoad (wsPos c r (u₁, u₂))).wsChildDist =
              (c3a (wsPos c r (u₁, u₂))).wsChildDist ∧
            (cLoad (wsPos c r (u₁, u₂))).wsActRow = (c3a (wsPos c r (u₁, u₂))).wsActRow := by
          dsimp only [cLoad]; rw [wsLookup_wsPos]; exact ⟨rfl, rfl⟩
        refine ⟨hcL.1, hcL.2.trans (hc3a_spec.2 u₁ u₂).2.2, ?_⟩
        dsimp only
        rw [hrun]
        obtain ⟨v, hv, hiff⟩ := foldOpt_bcastAdd_eq hposU (fun k => bcastMul (hA u₁ k) (hB k u₂))
        have hgm : generalMatMulOpt bcastAdd bcastMul hA hB u₁ u₂ = some v := by
          rw [generalMatMulOpt_apply]; exact hv
        rw [hgm]
        apply Bool.eq_iff_iff.mpr
        rw [hiff]
        constructor
        · rintro ⟨k, hk⟩
          rw [bcastMul_fst_eq_true] at hk
          obtain ⟨i, hi1, hi2⟩ := hk
          dsimp only [hB] at hi2
          split_ifs at hi2 with hc
          rw [hc.1] at hc
          rw [← hc2_spec.2.2 u₂, ← (hc3a_spec.2 u₂ u₂).2.1]; exact hc.2
        · intro hact
          refine ⟨u₂, ?_⟩
          rw [bcastMul_fst_eq_true]
          have hd : (c3a (wsPos c r (u₂, u₂))).wsDiagAct = true := by
            rw [(hc3a_spec.2 u₂ u₂).2.1, hc2_spec.2.2 u₂]; exact hact
          exact ⟨0, rfl, by simp [hB, hd]⟩
    -- Stage 4: assemble `withOneDiag (dyadicUnionStep ...)` and run `algARepeatSquare`.
    set c4 := (unionSquareMesh c r).run c3b
    have hc4_spec :
        (∀ p, p.1.val < 2 * mazeBoxSide c r → c4 p = c3b p) ∧
        (∀ u₁ u₂ : UnionPortal r,
          (c4 (wsPos c r (u₁, u₂))).wsUnionDist = dyadicUnionDist M r ox oy oz hfit u₁ u₂ ∧
          (c4 (wsPos c r (u₁, u₂))).wsActRow = (unionVoxel M r ox oy oz hfit u₁).isSome ∧
          (c4 (wsPos c r (u₁, u₂))).wsActCol = (unionVoxel M r ox oy oz hfit u₂).isSome) := by
      dsimp only [c4, unionSquareMesh]
      simp only [Mesh3D.run_seq, Mesh3D.run_localStep]
      set cLoad : Coord3D (mazeBoxSide c (r + 1)) → MazeState := fun p =>
        match wsLookup c r p with
        | some (u₁, u₂) =>
          let wEntry : MazeWeight :=
            if u₁ = u₂ then 1
            else if unionOct u₁ = unionOct u₂ then
              match readMazeWeight (c3b p).wsChildDist with
              | some (d, _) => mkMazeWeight d 1
              | none => 0
            else if staticUnionAdj r u₁ u₂ && (c3b p).wsActRow && (c3b p).wsActCol then
              mkMazeWeight 1 1
            else 0
          { c3b p with algW := fun reg => if reg = 0 then some wEntry else (c3b p).algW reg }
        | none => c3b p
      have hsq := run_embedWsAlg c r (·.algW) (fun s v => { s with algW := v })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (· + ·) (· * ·)
        (algARepeatSquare (c / 2) (unionCount r)) cLoad
      constructor
      · intro p hx
        rw [hsq.2 p hx, wsLookup_of_x_lt c r hx]
        dsimp only [cLoad]; rw [wsLookup_of_x_lt c r hx]
      · intro u₁ u₂
        have hws := hsq.1 (algAPos (c / 2) (unionCount r) (u₁, u₂))
        change (embedWsAlg c r (·.algW) (fun s v => { s with algW := v }) (· + ·) (· * ·)
          (algARepeatSquare (c / 2) (unionCount r))).run cLoad (wsPos c r (u₁, u₂)) = _ at hws
        rw [wsLookup_wsPos, hws]
        have hrun := run_algARepeatSquare_semiring (c / 2) hposU
          (Cslib.Algorithms.ShortestPaths.withOneDiag (dyadicUnionStep M r ox oy oz hfit))
          (fun q => (cLoad (shiftCoord3D (2 * mazeBoxSide c r) 0 0 (wsFit c r) q)).algW)
          (fun a b => by
            change (cLoad (wsPos c r (a, b))).algW 0 =
              some (Cslib.Algorithms.ShortestPaths.withOneDiag
                (dyadicUnionStep M r ox oy oz hfit) a b)
            dsimp only [cLoad]
            rw [wsLookup_wsPos]
            simp only [ite_true, Option.some.injEq]
            dsimp only [Cslib.Algorithms.ShortestPaths.withOneDiag]
            rw [dyadicUnionStep_eq]
            rw [unionStepMatrix_apply]
            by_cases hab : a = b
            · simp only [hab, ite_true]
            · simp only [hab, ite_false]
              by_cases hsame : unionOct a = unionOct b
              · have hst : (unionOct a = unionOct b) = True := eq_true hsame
                simp only [hst, ite_true]
                have hcd : (c3b (wsPos c r (a, b))).wsChildDist =
                    dyadicPortalDist M r (childOrigin r ox oy oz (unionOct a)).1
                      (childOrigin r ox oy oz (unionOct a)).2.1
                      (childOrigin r ox oy oz (unionOct a)).2.2
                      (childFit hfit (unionOct a)) (unionChild a) (unionChild b) := by
                  rw [(hc3b_spec.2 a b).1, (hc3a_spec.2 a b).1]
                  have hg := hc2_spec.2.1 (unionOct a) (unionChild a) (unionChild b)
                  have ha_eta : mkUnionPortal r (unionOct a) (unionChild a) = a :=
                    mkUnionPortal_eta a
                  have hb_eta : mkUnionPortal r (unionOct a) (unionChild b) = b := by
                    rw [hsame]; exact mkUnionPortal_eta b
                  rwa [ha_eta, hb_eta] at hg
                rw [hcd]; rfl
              · have hsf : (unionOct a = unionOct b) = False := eq_false hsame
                simp only [hsf, ite_false]
                rw [(hc3b_spec.2 a b).2.1, (hc3b_spec.2 a b).2.2]) u₁ u₂
        have hcL : (cLoad (wsPos c r (u₁, u₂))).wsActRow = (c3b (wsPos c r (u₁, u₂))).wsActRow ∧
            (cLoad (wsPos c r (u₁, u₂))).wsActCol = (c3b (wsPos c r (u₁, u₂))).wsActCol := by
          dsimp only [cLoad]; rw [wsLookup_wsPos]; exact ⟨rfl, rfl⟩
        refine ⟨?_, hcL.1.trans (hc3b_spec.2 u₁ u₂).2.1, hcL.2.trans (hc3b_spec.2 u₁ u₂).2.2⟩
        dsimp only
        rw [hrun, dyadicUnionDist_eq]
    -- Stage 5: project `DU` and activity flags from workspace to parent `portalPos c (r + 1)`.
    set c5 := (projectToParent c r).run c4
    have hproj_step :
        (∀ p, p.1.val < 2 * mazeBoxSide c r →
          (c4 p).portalDist = (c5 p).portalDist ∧ (c4 p).portalActRow = (c5 p).portalActRow ∧
          (c4 p).wsUnionDist = (c5 p).wsUnionDist ∧ (c4 p).wsActRow = (c5 p).wsActRow ∧
          (c4 p).wsActCol = (c5 p).wsActCol) ∧
        (∀ u₁ u₂ : UnionPortal r,
          (c5 (wsPos c r (u₁, u₂))).wsUnionDist = (c4 (wsPos c r (u₁, u₂))).wsUnionDist ∧
          (c5 (wsPos c r (u₁, u₂))).wsActRow = (c4 (wsPos c r (u₁, u₂))).wsActRow ∧
          (c5 (wsPos c r (u₁, u₂))).wsActCol = (c4 (wsPos c r (u₁, u₂))).wsActCol) ∧
        (∀ p₁ p₂ : Portal (r + 1),
          (c5 (portalPos c (r + 1) (p₁, p₂))).portalDist =
            dyadicPortalDist M (r + 1) ox oy oz hfit p₁ p₂) ∧
        (∀ p₁ : Portal (r + 1),
          (c5 (portalPos c (r + 1) (p₁, p₁))).portalActRow =
            (portalVoxel M (r + 1) ox oy oz hfit p₁).isSome) := by
      dsimp only [c5, projectToParent]
      rw [Mesh3D.run_seq, Mesh3D.run_localStep, Mesh3D.run_seqList]
      set cInit : Coord3D (mazeBoxSide c (r + 1)) → MazeState := fun p =>
        match portalLookup c (r + 1) p with
        | some _ => { c4 p with portalDist := 0, portalActRow := false }
        | none => c4 p
      let pairs : List (Fin 8 × Fin 8) :=
        (List.finRange 8).flatMap fun k₁ => (List.finRange 8).map fun k₂ => (k₁, k₂)
      have hpass_eq : ((List.finRange 8).flatMap fun k₁ =>
          (List.finRange 8).map fun k₂ => projectPass c r k₁ k₂) =
          pairs.map (fun kk => projectPass c r kk.1 kk.2) := by
        dsimp only [pairs]; rw [List.map_flatMap]; simp [List.map_map, Function.comp_def]
      rw [hpass_eq]
      let term (p₁ p₂ : Portal (r + 1)) (kk : Fin 8 × Fin 8) : MazeWeight :=
        match candAt r p₁ kk.1, candAt r p₂ kk.2 with
        | some u₁, some u₂ =>
          if (unionVoxel M r ox oy oz hfit u₁).isSome &&
             (unionVoxel M r ox oy oz hfit u₂).isSome then
            match readMazeWeight (dyadicUnionDist M r ox oy oz hfit u₁ u₂) with
            | some (d, _) => mkMazeWeight d 0
            | none => 0
          else 0
        | _, _ => 0
      let actTerm (p₁ p₂ : Portal (r + 1)) (kk : Fin 8 × Fin 8) : Bool :=
        match candAt r p₁ kk.1, candAt r p₂ kk.2 with
        | some u₁, some _ => (unionVoxel M r ox oy oz hfit u₁).isSome
        | _, _ => false
      have hfold : ∀ (ks : List (Fin 8 × Fin 8)) (c0 : Coord3D (mazeBoxSide c (r + 1)) → MazeState),
          (∀ p, p.1.val < 2 * mazeBoxSide c r →
            (c4 p).portalDist = (c0 p).portalDist ∧ (c4 p).portalActRow = (c0 p).portalActRow ∧
            (c4 p).wsUnionDist = (c0 p).wsUnionDist ∧ (c4 p).wsActRow = (c0 p).wsActRow ∧
            (c4 p).wsActCol = (c0 p).wsActCol) →
          (∀ u₁ u₂ : UnionPortal r,
            (c0 (wsPos c r (u₁, u₂))).wsUnionDist = dyadicUnionDist M r ox oy oz hfit u₁ u₂ ∧
            (c0 (wsPos c r (u₁, u₂))).wsActRow = (unionVoxel M r ox oy oz hfit u₁).isSome ∧
            (c0 (wsPos c r (u₁, u₂))).wsActCol = (unionVoxel M r ox oy oz hfit u₂).isSome) →
          let cf := (ks.map fun kk => projectPass c r kk.1 kk.2).foldl (fun acc P => P.run acc) c0
          (∀ p, p.1.val < 2 * mazeBoxSide c r →
            (c4 p).portalDist = (cf p).portalDist ∧ (c4 p).portalActRow = (cf p).portalActRow ∧
            (c4 p).wsUnionDist = (cf p).wsUnionDist ∧ (c4 p).wsActRow = (cf p).wsActRow ∧
            (c4 p).wsActCol = (cf p).wsActCol) ∧
          (∀ u₁ u₂ : UnionPortal r,
            (cf (wsPos c r (u₁, u₂))).wsUnionDist = dyadicUnionDist M r ox oy oz hfit u₁ u₂ ∧
            (cf (wsPos c r (u₁, u₂))).wsActRow = (unionVoxel M r ox oy oz hfit u₁).isSome ∧
            (cf (wsPos c r (u₁, u₂))).wsActCol = (unionVoxel M r ox oy oz hfit u₂).isSome) ∧
          (∀ p₁ p₂ : Portal (r + 1),
            (cf (portalPos c (r + 1) (p₁, p₂))).portalDist =
              ks.foldl (fun acc kk => acc + term p₁ p₂ kk)
                (c0 (portalPos c (r + 1) (p₁, p₂))).portalDist ∧
            (cf (portalPos c (r + 1) (p₁, p₂))).portalActRow =
              ks.foldl (fun acc kk => acc || actTerm p₁ p₂ kk)
                (c0 (portalPos c (r + 1) (p₁, p₂))).portalActRow) := by
        intro ks
        induction ks with
        | nil =>
          intro c0 hpres hws
          exact ⟨hpres, hws, fun _ _ => ⟨rfl, rfl⟩⟩
        | cons kk tl ih =>
          intro c0 hpres hws
          simp only [List.map_cons, List.foldl_cons]
          set c0' := (projectPass c r kk.1 kk.2).run c0
          have hrt := run_routeTransfer
            (P := fun pp : Portal (r + 1) × Portal (r + 1) =>
              (candAt r pp.1 kk.1).isSome && (candAt r pp.2 kk.2).isSome)
            (src := fun pp => wsPos c r ((candAt r pp.1 kk.1).getD
              ⟨0, unionCount_pos r⟩,
              (candAt r pp.2 kk.2).getD ⟨0, unionCount_pos r⟩))
            (dst := portalPos c (r + 1))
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
            (fun a b _ _ h => portalPos_injective c (r + 1) h)
            (fun _ s => (s.wsUnionDist, s.wsActRow, s.wsActCol, false))
            (fun _ s pkt =>
              let contrib : MazeWeight :=
                if pkt.2.1 && pkt.2.2.1 then
                  match readMazeWeight pkt.1 with
                  | some (d, _) => mkMazeWeight d 0
                  | none => 0
                else 0
              { s with
                portalDist := s.portalDist + contrib
                portalActRow := s.portalActRow || pkt.2.1 })
            c0
          have hpres' : ∀ p, p.1.val < 2 * mazeBoxSide c r →
              (c4 p).portalDist = (c0' p).portalDist ∧ (c4 p).portalActRow = (c0' p).portalActRow ∧
              (c4 p).wsUnionDist = (c0' p).wsUnionDist ∧ (c4 p).wsActRow = (c0' p).wsActRow ∧
              (c4 p).wsActCol = (c0' p).wsActCol := by
            intro p hx
            have hnout : ∀ pp : Portal (r + 1) × Portal (r + 1),
                ((candAt r pp.1 kk.1).isSome && (candAt r pp.2 kk.2).isSome) = true →
                portalPos c (r + 1) pp ≠ p := by
              intro pp _ hEq; have hge := portalPos_succ_x_ge c r pp; rw [hEq] at hge; omega
            have hm := hrt.2 p hnout
            change c0' p = _ at hm
            rw [hm]; exact hpres p hx
          have hws' : ∀ u₁ u₂ : UnionPortal r,
              (c0' (wsPos c r (u₁, u₂))).wsUnionDist = dyadicUnionDist M r ox oy oz hfit u₁ u₂ ∧
              (c0' (wsPos c r (u₁, u₂))).wsActRow = (unionVoxel M r ox oy oz hfit u₁).isSome ∧
              (c0' (wsPos c r (u₁, u₂))).wsActCol = (unionVoxel M r ox oy oz hfit u₂).isSome := by
            intro u₁ u₂
            by_cases hex : ∃ pp : Portal (r + 1) × Portal (r + 1),
                ((candAt r pp.1 kk.1).isSome && (candAt r pp.2 kk.2).isSome) = true ∧
                portalPos c (r + 1) pp = wsPos c r (u₁, u₂)
            · obtain ⟨pp, hpp, hEq⟩ := hex
              have hhit := hrt.1 pp hpp
              change c0' (portalPos c (r + 1) pp) = _ at hhit
              rw [hEq] at hhit; rw [hhit]; exact hws u₁ u₂
            · have hnout : ∀ pp : Portal (r + 1) × Portal (r + 1),
                  ((candAt r pp.1 kk.1).isSome && (candAt r pp.2 kk.2).isSome) = true →
                  portalPos c (r + 1) pp ≠ wsPos c r (u₁, u₂) := fun pp hpp hEq =>
                hex ⟨pp, hpp, hEq⟩
              have hm := hrt.2 _ hnout
              change c0' (wsPos c r (u₁, u₂)) = _ at hm
              rw [hm]; exact hws u₁ u₂
          have hstep_pp : ∀ p₁ p₂ : Portal (r + 1),
              (c0' (portalPos c (r + 1) (p₁, p₂))).portalDist =
                (c0 (portalPos c (r + 1) (p₁, p₂))).portalDist + term p₁ p₂ kk ∧
              (c0' (portalPos c (r + 1) (p₁, p₂))).portalActRow =
                ((c0 (portalPos c (r + 1) (p₁, p₂))).portalActRow || actTerm p₁ p₂ kk) := by
            intro p₁ p₂
            cases hc1 : candAt r p₁ kk.1 with
            | none =>
              have hnout : ∀ pp : Portal (r + 1) × Portal (r + 1),
                  ((candAt r pp.1 kk.1).isSome && (candAt r pp.2 kk.2).isSome) = true →
                  portalPos c (r + 1) pp ≠ portalPos c (r + 1) (p₁, p₂) := by
                intro pp hpp hEq
                have heq := portalPos_injective c (r + 1) hEq
                subst heq; simp [hc1] at hpp
              have hm := hrt.2 _ hnout
              change c0' (portalPos c (r + 1) (p₁, p₂)) = _ at hm
              rw [hm]
              simp [term, actTerm, hc1]
            | some u₁ =>
              cases hc2 : candAt r p₂ kk.2 with
              | none =>
                have hnout : ∀ pp : Portal (r + 1) × Portal (r + 1),
                    ((candAt r pp.1 kk.1).isSome && (candAt r pp.2 kk.2).isSome) = true →
                    portalPos c (r + 1) pp ≠ portalPos c (r + 1) (p₁, p₂) := by
                  intro pp hpp hEq
                  have heq := portalPos_injective c (r + 1) hEq
                  subst heq; simp [hc2] at hpp
                have hm := hrt.2 _ hnout
                change c0' (portalPos c (r + 1) (p₁, p₂)) = _ at hm
                rw [hm]
                simp [term, actTerm, hc2]
              | some u₂ =>
                have hhit := hrt.1 (p₁, p₂) (by simp [hc1, hc2])
                change c0' (portalPos c (r + 1) (p₁, p₂)) = _ at hhit
                rw [hhit]
                dsimp only [term, actTerm]
                simp only [hc1, hc2, Option.getD_some, (hws u₁ u₂).1, (hws u₁ u₂).2.1,
                  (hws u₁ u₂).2.2, and_self]
          have hrec := ih c0' hpres' hws'
          refine ⟨hrec.1, hrec.2.1, fun p₁ p₂ => ?_⟩
          rw [(hrec.2.2 p₁ p₂).1, (hrec.2.2 p₁ p₂).2, (hstep_pp p₁ p₂).1, (hstep_pp p₁ p₂).2]
          exact ⟨rfl, rfl⟩
      have hinit_pres : ∀ p, p.1.val < 2 * mazeBoxSide c r →
          (c4 p).portalDist = (cInit p).portalDist ∧ (c4 p).portalActRow = (cInit p).portalActRow ∧
          (c4 p).wsUnionDist = (cInit p).wsUnionDist ∧ (c4 p).wsActRow = (cInit p).wsActRow ∧
          (c4 p).wsActCol = (cInit p).wsActCol := fun p hx => by
        dsimp only [cInit]; rw [portalLookup_succ_of_x_lt c r hx]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hinit_ws : ∀ u₁ u₂ : UnionPortal r,
          (cInit (wsPos c r (u₁, u₂))).wsUnionDist = dyadicUnionDist M r ox oy oz hfit u₁ u₂ ∧
          (cInit (wsPos c r (u₁, u₂))).wsActRow = (unionVoxel M r ox oy oz hfit u₁).isSome ∧
          (cInit (wsPos c r (u₁, u₂))).wsActCol = (unionVoxel M r ox oy oz hfit u₂).isSome := by
        intro u₁ u₂
        dsimp only [cInit]
        cases portalLookup c (r + 1) (wsPos c r (u₁, u₂)) <;> exact hc4_spec.2 u₁ u₂
      have hres := hfold pairs cInit hinit_pres hinit_ws
      refine ⟨hres.1, fun u₁ u₂ => ?_, fun p₁ p₂ => ?_, fun p₁ => ?_⟩
      · rw [(hres.2.1 u₁ u₂).1, (hres.2.1 u₁ u₂).2.1, (hres.2.1 u₁ u₂).2.2,
          (hc4_spec.2 u₁ u₂).1, (hc4_spec.2 u₁ u₂).2.1, (hc4_spec.2 u₁ u₂).2.2]
        exact ⟨rfl, rfl, rfl⟩
      · -- Show `pairs.foldl (fun acc kk => acc + term p₁ p₂ kk) 0 = dyadicPortalDist M (r+1) ...`.
        have hpd := (hres.2.2 p₁ p₂).1
        have hzero : (cInit (portalPos c (r + 1) (p₁, p₂))).portalDist = 0 := by
          dsimp only [cInit]; rw [portalLookup_portalPos]
        rw [hzero] at hpd
        rw [hpd, dyadicPortalDist_succ]
        have hproj := projectUnionDistActive_eq M r ox oy oz hfit
          (dyadicUnionDist M r ox oy oz hfit) p₁ p₂
        have hfold_zero : ∀ (xs : List (Fin 8 × Fin 8)),
            (∀ kk ∈ xs, term p₁ p₂ kk = 0) →
            xs.foldl (fun acc kk => acc + term p₁ p₂ kk) 0 = 0 := by
          intro xs h0
          induction xs with
          | nil => rfl
          | cons a as iha =>
            simp only [List.foldl_cons, h0 a (List.mem_cons_self ..), zero_add]
            exact iha (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
        have hfold_uniq : ∀ (xs : List (Fin 8 × Fin 8)) (v : MazeWeight),
            (∀ kk ∈ xs, term p₁ p₂ kk = 0 ∨ term p₁ p₂ kk = v) →
            (∃ kk ∈ xs, term p₁ p₂ kk = v) →
            xs.foldl (fun acc kk => acc + term p₁ p₂ kk) 0 = v := by
          intro xs v h0 hex
          have hgen : ∀ (acc : MazeWeight) (ys : List (Fin 8 × Fin 8)),
              (acc = 0 ∨ acc = v) →
              (∀ kk ∈ ys, term p₁ p₂ kk = 0 ∨ term p₁ p₂ kk = v) →
              (acc = v ∨ ∃ kk ∈ ys, term p₁ p₂ kk = v) →
              ys.foldl (fun a kk => a + term p₁ p₂ kk) acc = v := by
            intro acc ys
            induction ys generalizing acc with
            | nil =>
              intro _ _ h
              rcases h with rfl | ⟨_, h, _⟩
              · rfl
              · simp at h
            | cons y yt ihy =>
              intro hacc hall hhas
              simp only [List.foldl_cons]
              have hy := hall y (List.mem_cons_self ..)
              have hacc' : acc + term p₁ p₂ y = 0 ∨ acc + term p₁ p₂ y = v := by
                rcases hacc with ha | ha <;> rcases hy with h1 | h1 <;> rw [ha, h1]
                · left; exact add_zero 0
                · right; exact zero_add v
                · right; exact add_zero v
                · right; exact min_self v
              have hhas' : acc + term p₁ p₂ y = v ∨ ∃ kk ∈ yt, term p₁ p₂ kk = v := by
                rcases hhas with ha | ⟨kk, hkk, hkkv⟩
                · left; rcases hy with h1 | h1 <;> rw [ha, h1]
                  · exact add_zero v
                  · exact min_self v
                · rcases List.mem_cons.mp hkk with rfl | hmem
                  · left; rw [hkkv]; rcases hacc with ha | ha <;> rw [ha]
                    · exact zero_add v
                    · exact min_self v
                  · exact Or.inr ⟨kk, hmem, hkkv⟩
              exact ihy (acc + term p₁ p₂ y) hacc'
                (fun z hz => hall z (List.mem_cons_of_mem _ hz)) hhas'
          exact hgen 0 xs (Or.inl rfl) h0 (Or.inr hex)
        cases hv₁ : portalVoxel M (r + 1) ox oy oz hfit p₁ with
        | none =>
          rw [hproj.2 (Or.inl hv₁)]
          refine hfold_zero pairs fun kk _ => ?_
          dsimp only [term]
          cases hc1 : candAt r p₁ kk.1 with
          | none => rfl
          | some u₁ =>
            cases hc2 : candAt r p₂ kk.2 with
            | none => rfl
            | some u₂ =>
              have hu1_none : unionVoxel M r ox oy oz hfit u₁ = none := by
                cases h : unionVoxel M r ox oy oz hfit u₁ with
                | none => rfl
                | some w =>
                  have := (parentCandPortals_spec M r ox oy oz hfit p₁).1 u₁
                    ((mem_parentCandPortals_iff_candAt r p₁ u₁).mpr ⟨kk.1, hc1⟩) w h
                  rw [hv₁] at this; simp at this
              simp [hu1_none]
        | some v₁ =>
          cases hv₂ : portalVoxel M (r + 1) ox oy oz hfit p₂ with
          | none =>
            rw [hproj.2 (Or.inr hv₂)]
            refine hfold_zero pairs fun kk _ => ?_
            dsimp only [term]
            cases hc1 : candAt r p₁ kk.1 with
            | none => rfl
            | some u₁ =>
              cases hc2 : candAt r p₂ kk.2 with
              | none => rfl
              | some u₂ =>
                have hu2_none : unionVoxel M r ox oy oz hfit u₂ = none := by
                  cases h : unionVoxel M r ox oy oz hfit u₂ with
                  | none => rfl
                  | some w =>
                    have := (parentCandPortals_spec M r ox oy oz hfit p₂).1 u₂
                      ((mem_parentCandPortals_iff_candAt r p₂ u₂).mpr ⟨kk.2, hc2⟩) w h
                    rw [hv₂] at this; simp at this
                simp [hu2_none]
          | some v₂ =>
            obtain ⟨u₁, ⟨hu₁_mem, hu₁_vox⟩, hu₁_uniq⟩ :=
              (parentCandPortals_spec M r ox oy oz hfit p₁).2 v₁ hv₁
            obtain ⟨u₂, ⟨hu₂_mem, hu₂_vox⟩, hu₂_uniq⟩ :=
              (parentCandPortals_spec M r ox oy oz hfit p₂).2 v₂ hv₂
            rw [hproj.1 v₁ v₂ u₁ u₂ hv₁ hv₂ hu₁_mem hu₁_vox hu₂_mem hu₂_vox]
            obtain ⟨k₁, hk₁⟩ := (mem_parentCandPortals_iff_candAt r p₁ u₁).mp hu₁_mem
            obtain ⟨k₂, hk₂⟩ := (mem_parentCandPortals_iff_candAt r p₂ u₂).mp hu₂_mem
            refine hfold_uniq pairs _ (fun kk _ => ?_) ⟨(k₁, k₂), ?_, ?_⟩
            · dsimp only [term]
              cases hc1 : candAt r p₁ kk.1 with
              | none => exact Or.inl rfl
              | some a₁ =>
                cases hc2 : candAt r p₂ kk.2 with
                | none => exact Or.inl rfl
                | some a₂ =>
                  cases hwa₁ : unionVoxel M r ox oy oz hfit a₁ with
                  | none => left; dsimp only; simp [hwa₁]
                  | some wa₁ =>
                    cases hwa₂ : unionVoxel M r ox oy oz hfit a₂ with
                    | none => left; dsimp only; simp [hwa₂]
                    | some wa₂ =>
                      have ha₁_mem := (mem_parentCandPortals_iff_candAt r p₁ a₁).mpr ⟨kk.1, hc1⟩
                      have ha₂_mem := (mem_parentCandPortals_iff_candAt r p₂ a₂).mpr ⟨kk.2, hc2⟩
                      have h1 := (parentCandPortals_spec M r ox oy oz hfit p₁).1 a₁ ha₁_mem wa₁ hwa₁
                      have h2 := (parentCandPortals_spec M r ox oy oz hfit p₂).1 a₂ ha₂_mem wa₂ hwa₂
                      have heq₁ : a₁ = u₁ := hu₁_uniq a₁ ⟨ha₁_mem,
                        (Option.some.inj (h1.symm.trans hv₁)) ▸ hwa₁⟩
                      have heq₂ : a₂ = u₂ := hu₂_uniq a₂ ⟨ha₂_mem,
                        (Option.some.inj (h2.symm.trans hv₂)) ▸ hwa₂⟩
                      right; subst heq₁; subst heq₂; dsimp only; simp [hwa₁, hwa₂]; rfl
            · dsimp only [pairs]
              simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
              exact ⟨k₁, k₂, rfl⟩
            · dsimp only [term]
              rw [hk₁, hk₂]; dsimp only; rw [hu₁_vox, hu₂_vox]; simp; rfl
      · -- Show `portalActRow` at `(p₁, p₁)` equals `(portalVoxel M (r+1) ... p₁).isSome`.
        have hpa := (hres.2.2 p₁ p₁).2
        have hfalse : (cInit (portalPos c (r + 1) (p₁, p₁))).portalActRow = false := by
          dsimp only [cInit]; rw [portalLookup_portalPos]
        rw [hfalse] at hpa
        rw [hpa]
        have hfold_or : ∀ (xs : List (Fin 8 × Fin 8)) (b : Bool),
            xs.foldl (fun acc kk => acc || actTerm p₁ p₁ kk) b = true ↔
              b = true ∨ ∃ kk ∈ xs, actTerm p₁ p₁ kk = true := by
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
        rw [hfold_or, Bool.false_eq_true, false_or, Option.isSome_iff_exists]
        constructor
        · rintro ⟨kk, _, hact⟩
          dsimp only [actTerm] at hact
          cases hc1 : candAt r p₁ kk.1 with
          | none => simp [hc1] at hact
          | some u₁ =>
            cases hc2 : candAt r p₁ kk.2 with
            | none => simp [hc1, hc2] at hact
            | some u₂ =>
              simp only [hc1, hc2, Option.isSome_iff_exists] at hact
              obtain ⟨v, hv⟩ := hact
              exact ⟨v, (parentCandPortals_spec M r ox oy oz hfit p₁).1 u₁
                ((mem_parentCandPortals_iff_candAt r p₁ u₁).mpr ⟨kk.1, hc1⟩) v hv⟩
        · rintro ⟨v, hv⟩
          obtain ⟨u₁, ⟨hu₁_mem, hu₁_vox⟩, _⟩ :=
            (parentCandPortals_spec M r ox oy oz hfit p₁).2 v hv
          obtain ⟨k₁, hk₁⟩ := (mem_parentCandPortals_iff_candAt r p₁ u₁).mp hu₁_mem
          refine ⟨(k₁, k₁), ?_, ?_⟩
          · dsimp only [pairs]
            simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨k₁, k₁, rfl⟩
          · dsimp only [actTerm]; rw [hk₁]; dsimp only; rw [hu₁_vox]; rfl
    -- Assemble all 4 fields of `Phase1Post c M (r + 1)`.
    refine ⟨hproj_step.2.2.1, hproj_step.2.2.2, fun u₁ u₂ => ?_, ?_⟩
    · rw [(hproj_step.2.1 u₁ u₂).1, (hproj_step.2.1 u₁ u₂).2.1, (hproj_step.2.1 u₁ u₂).2.2]
      exact hc4_spec.2 u₁ u₂
    · refine hpres_children c1 c5 (fun p hx => ?_) hc1_child
      have h12 := hc2_spec.1 p hx
      have h23a := hc3a_spec.1 p hx
      have h3ab := hc3b_spec.1 p hx
      have h3b4 := hc4_spec.1 p hx
      have h45 := hproj_step.1 p hx
      rw [h3b4, h3ab, h23a] at h45
      exact ⟨h12.1.trans h45.1, h12.2.1.trans h45.2.1, h12.2.2.1.trans h45.2.2.1,
        h12.2.2.2.1.trans h45.2.2.2.1, h12.2.2.2.2.trans h45.2.2.2.2⟩

end Papers.arxiv_2412_14441
