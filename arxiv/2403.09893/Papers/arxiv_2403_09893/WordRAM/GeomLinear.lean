module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09893.WordRAM.GeomLinearUpdate

import CslibFrontier.Tactic.Realize

/-!
# Word-RAM `O(n)`-Space, `O(log³ n)`-Time 5-Sided Query (`arXiv:2403.09893`, §5)

This module implements `query5Sided1Prog` (`O(log³ n)` 5-sided orthogonal range witness query) on
the `O(n)`-word `Geom1Work` structure constructed in `WordRAM.GeomLinearBuild` and updated in
`WordRAM.GeomLinearUpdate` (Section 5, `main.tex:482–551`) of Zsuzsanna Lipták, Francesco
Masillo, and Gonzalo Navarro, *"BAT-LZ Out of Hell"* (`arXiv:2403.09893`).

## Main definitions

* `query5Sided1Prog`, `Query5Sided1Safe`: `O(log³ n)` 5-sided witness query returning `(1, S[j])`
  or `(0, 0)`.

## Main results

* `query5Sided1Prog_realizes`, `query5Sided1Prog_spec`: correctness and `O(log³ n)` cost of
  `query5Sided1Prog`.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## `O(log³ n)` 5-Sided Orthogonal Range Witness Query (`query5Sided1Prog`) -/

private def checkNode1Prog (x : (Geom1Work × (ℕ × (ℕ × ℕ))) × (ℕ × Hit2)) : Memory.Prog Hit2 := do
  let g1 := x.1.1
  let lvl := x.1.2.1
  let yPref := x.1.2.2.1
  let ell := x.1.2.2.2
  let node := x.2.1
  let hit := x.2.2
  if hit.found = 0 then
    let pos ← navigateHeap1Prog ((g1, lvl), node)
    if pos < g1.wm.n then
      let tr ← wmTrackDownProg (g1.wm, (lvl, pos))
      let d ← Memory.read (g1.wm.bDbot + tr.1)
      if ell ≤ d then
        pure ⟨1, lvl, pos, yPref⟩
      else pure hit
    else pure hit
  else pure hit

private abbrev CheckNode1Safe (w : ℕ) (x : (Geom1Work × (ℕ × (ℕ × ℕ))) × (ℕ × Hit2))
    (s : Memory.State) : Prop :=
  let g1 := x.1.1
  let lvl := x.1.2.1
  let node := x.2.1
  let pos := (Memory.spec 0).clientResult s (navigateHeap1Prog ((g1, lvl), node))
  let tr := (Memory.spec 0).clientResult s (wmTrackDownProg (g1.wm, (lvl, pos)))
  x.2.2.found = 0 →
    Fits w 1 ∧
    NavHeap1Safe w ((g1, lvl), node) s ∧
    (pos < g1.wm.n →
      WMTrackDownSafe w (g1.wm, (lvl, pos)) s ∧
      Fits w (g1.wm.bDbot + tr.1))

private theorem checkNode1Prog_realizes :
    Realizes .exact checkNode1Prog
      (appendWords (appendWords encGeom1Work (appendWords wordWords
        (appendWords wordWords wordWords))) (appendWords wordWords encHit2))
      encHit2 CheckNode1Safe (fun x _ => x.1.1.wm.L) := by
  unfold checkNode1Prog
  realize [navigateHeap1Prog_realizes, wmTrackDownProg_realizes]
  all_goals
    first
    | (split_ifs <;> omega)
    | (rcases h ‹_› with ⟨h1, hN, hlt⟩
       try rw [clientState_navigateHeap1Prog] at *
       try rw [clientState_wmTrackDownProg] at *
       first | exact h1 | exact hN | exact (hlt ‹_›).1 | exact (hlt ‹_›).2)

private theorem clientState_checkNode1Prog (x : (Geom1Work × (ℕ × (ℕ × ℕ))) × (ℕ × Hit2))
    (s : Memory.State) : (Memory.spec 0).clientState s (checkNode1Prog x) = s := by
  unfold checkNode1Prog; dsimp only
  split_ifs
  · rw [clientState_bind, clientState_navigateHeap1Prog]
    split_ifs
    · rw [clientState_bind, clientState_wmTrackDownProg, clientState_bind, clientState_read]
      split_ifs <;> rfl
    · rfl
  · rfl

private def checkOptNode1Prog (x : (Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2)) :
    Memory.Prog Hit2 :=
  if x.2.1.1 = 1 then
    checkNode1Prog (x.1, (x.2.1.2, x.2.2))
  else pure x.2.2

private abbrev CheckOptNode1Safe (w : ℕ) (x : (Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2))
    (s : Memory.State) : Prop :=
  Fits w 1 ∧ (x.2.1.1 = 1 → CheckNode1Safe w (x.1, (x.2.1.2, x.2.2)) s)

private theorem checkOptNode1Prog_realizes :
    Realizes .exact checkOptNode1Prog
      (appendWords (appendWords encGeom1Work (appendWords wordWords
        (appendWords wordWords wordWords)))
        (appendWords (appendWords wordWords wordWords) encHit2))
      encHit2 CheckOptNode1Safe (fun x _ => x.1.1.wm.L) := by
  unfold checkOptNode1Prog
  realize [checkNode1Prog_realizes]
  all_goals
    first
    | (split_ifs <;> omega)
    | exact h.1
    | exact h.2 ‹_›

private theorem clientState_checkOptNode1Prog
    (x : (Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2)) (s : Memory.State) :
    (Memory.spec 0).clientState s (checkOptNode1Prog x) = s := by
  unfold checkOptNode1Prog; dsimp only
  split_ifs
  · exact clientState_checkNode1Prog _ _
  · rfl

private def segScan1Prep (lr : ℕ × ℕ) : Memory.Prog ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  let lOdd := lr.1 % 2
  let rOdd := lr.2 % 2
  let l1 := lr.1 + lOdd
  let r1 := lr.2 - rOdd
  pure ((lOdd, lr.1), ((rOdd, r1), (l1 / 2, r1 / 2)))

private theorem segScan1Prep_realizes :
    Realizes .exact segScan1Prep (appendWords wordWords wordWords)
      (appendWords (appendWords wordWords wordWords)
        (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords)))
      (fun w lr _ => Fits w 2 ∧ Fits w (lr.1 + lr.1 % 2) ∧ lr.2 % 2 ≤ lr.2)
      (fun _ _ => 0) := by
  unfold segScan1Prep
  realize
  all_goals
    rcases h with ⟨h2, hl1, hr1⟩
    first | exact h2 | exact hl1 | exact hr1 | exact Nat.succ_ne_zero 1

private def retPairHit1 (x : (ℕ × ℕ) × Hit2) : Memory.Prog ((ℕ × ℕ) × Hit2) := pure x

private theorem retPairHit1_realizes :
    Realizes .exact retPairHit1 (appendWords (appendWords wordWords wordWords) encHit2)
      (appendWords (appendWords wordWords wordWords) encHit2)
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold retPairHit1
  realize

private def segScan1Step (x : (Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2)) :
    Memory.Prog ((ℕ × ℕ) × Hit2) := do
  let l := x.2.1.1
  let r := x.2.1.2
  let hit := x.2.2
  if l < r then
    let lOdd := l % 2
    let rOdd := r % 2
    let hit1 ← checkOptNode1Prog (x.1, ((lOdd, l), hit))
    let l1 := l + lOdd
    let r1 := r - rOdd
    let hit2 ← checkOptNode1Prog (x.1, ((rOdd, r1), hit1))
    pure ((l1 / 2, r1 / 2), hit2)
  else
    pure ((l, r), hit)

private abbrev SegScan1Safe (w : ℕ) (x : (Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2))
    (s : Memory.State) : Prop :=
  let l := x.2.1.1
  let r := x.2.1.2
  let hit := x.2.2
  l < r →
    let lOdd := l % 2
    let rOdd := r % 2
    let hit1 := (Memory.spec 0).clientResult s (checkOptNode1Prog (x.1, ((lOdd, l), hit)))
    Fits w 2 ∧ Fits w (l + lOdd) ∧ rOdd ≤ r ∧
    CheckOptNode1Safe w (x.1, ((lOdd, l), hit)) s ∧
    CheckOptNode1Safe w (x.1, ((rOdd, r - rOdd), hit1)) s

private theorem segScan1Step_realizes :
    Realizes .exact segScan1Step
      (appendWords (appendWords encGeom1Work (appendWords wordWords
        (appendWords wordWords wordWords)))
        (appendWords (appendWords wordWords wordWords) encHit2))
      (appendWords (appendWords wordWords wordWords) encHit2)
      SegScan1Safe (fun x _ => x.1.1.wm.L + x.1.1.wm.L + 5) := by
  let encE := appendWords encGeom1Work
    (appendWords wordWords (appendWords wordWords wordWords))
  let encS := appendWords (appendWords wordWords wordWords) encHit2
  let encX := appendWords encE encS
  let encP := appendWords (appendWords wordWords wordWords)
    (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords))
  let encX1 := appendWords encX encP
  let encX2 := appendWords encX1 encHit2
  let encX3 := appendWords encX2 encHit2
  let kE := 15 + (1 + (1 + 1))
  let kS := (1 + 1) + 4
  let kP := (1 + 1) + ((1 + 1) + (1 + 1))
  have hPrep : Realizes .exact
      (fun x : (Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2) => segScan1Prep x.2.1)
      encX encP
      (fun w x _ => Fits w 2 ∧ Fits w (x.2.1.1 + x.2.1.1 % 2) ∧ x.2.1.2 % 2 ≤ x.2.1.2)
      (fun _ _ => 0) :=
    segScan1Prep_realizes.reindex (fun x => x.2.1) encX
      (fun i => Fin.natAdd kE (Fin.castAdd 4 i)) fun x i => by
        rw [appendWords_natAdd, appendWords_castAdd]
  have hC1 : Realizes .exact
      (fun e : ((Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2)) ×
          ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) =>
        checkOptNode1Prog (e.1.1, (e.2.1, e.1.2.2)))
      encX1 encHit2 (fun w e s => CheckOptNode1Safe w (e.1.1, (e.2.1, e.1.2.2)) s)
      (fun e _ => e.1.1.1.wm.L) := by
    let ix : Fin (kE + ((1 + 1) + 4)) → Fin ((kE + kS) + kP) :=
      Fin.addCases (fun i => Fin.castAdd kP (Fin.castAdd kS i))
        (Fin.addCases (fun j => Fin.natAdd (kE + kS) (Fin.castAdd ((1 + 1) + (1 + 1)) j))
          (fun k => Fin.castAdd kP (Fin.natAdd kE (Fin.natAdd (1 + 1) k))))
    refine checkOptNode1Prog_realizes.reindex (fun e => (e.1.1, (e.2.1, e.1.2.2))) encX1 ix
      fun e i => ?_
    refine Fin.addCases (fun a => ?_) (Fin.addCases (fun b => ?_) (fun c => ?_)) i
    · dsimp only [ix]; rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd,
        appendWords_castAdd]
    · dsimp only [ix]; rw [Fin.addCases_right, Fin.addCases_left, appendWords_natAdd,
        appendWords_castAdd, appendWords_natAdd, appendWords_castAdd]
    · dsimp only [ix]; rw [Fin.addCases_right, Fin.addCases_right, appendWords_natAdd,
        appendWords_natAdd, appendWords_castAdd, appendWords_natAdd, appendWords_natAdd]
  have hC2 : Realizes .exact
      (fun e : (((Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2)) ×
          ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))) × Hit2 =>
        checkOptNode1Prog (e.1.1.1, (e.1.2.2.1, e.2)))
      encX2 encHit2 (fun w e s => CheckOptNode1Safe w (e.1.1.1, (e.1.2.2.1, e.2)) s)
      (fun e _ => e.1.1.1.1.wm.L) := by
    let ix : Fin (kE + ((1 + 1) + 4)) → Fin (((kE + kS) + kP) + 4) :=
      Fin.addCases (fun i => Fin.castAdd 4 (Fin.castAdd kP (Fin.castAdd kS i)))
        (Fin.addCases
          (fun j => Fin.castAdd 4 (Fin.natAdd (kE + kS)
            (Fin.natAdd (1 + 1) (Fin.castAdd (1 + 1) j))))
          (fun k => Fin.natAdd ((kE + kS) + kP) k))
    refine checkOptNode1Prog_realizes.reindex (fun e => (e.1.1.1, (e.1.2.2.1, e.2))) encX2 ix
      fun e i => ?_
    refine Fin.addCases (fun a => ?_) (Fin.addCases (fun b => ?_) (fun c => ?_)) i
    · dsimp only [ix]; rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd,
        appendWords_castAdd, appendWords_castAdd]
    · dsimp only [ix]; rw [Fin.addCases_right, Fin.addCases_left, appendWords_natAdd,
        appendWords_castAdd, appendWords_castAdd, appendWords_natAdd, appendWords_natAdd,
        appendWords_castAdd]
    · dsimp only [ix]; rw [Fin.addCases_right, Fin.addCases_right, appendWords_natAdd,
        appendWords_natAdd, appendWords_natAdd]
  have hRet : Realizes .exact
      (fun e : ((((Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2)) ×
          ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))) × Hit2) × Hit2 =>
        retPairHit1 (e.1.1.2.2.2, e.2))
      encX3 encS (fun _ _ _ => True) (fun _ _ => 0) := by
    let ix : Fin ((1 + 1) + 4) → Fin ((((kE + kS) + kP) + 4) + 4) :=
      Fin.addCases
        (fun i => Fin.castAdd 4 (Fin.castAdd 4 (Fin.natAdd (kE + kS)
          (Fin.natAdd (1 + 1) (Fin.natAdd (1 + 1) i)))))
        (fun j => Fin.natAdd (((kE + kS) + kP) + 4) j)
    refine retPairHit1_realizes.reindex (fun e => (e.1.1.2.2.2, e.2)) encX3 ix fun e i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix]; rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd,
        appendWords_castAdd, appendWords_natAdd, appendWords_natAdd, appendWords_natAdd]
    · dsimp only [ix, encX3, kE, kS, kP]; rw [Fin.addCases_right, appendWords_natAdd,
        appendWords_natAdd]
  have hBody := hPrep.bind (hC1.bind (hC2.bind hRet))
  have hElse : Realizes .exact
      (fun x : (Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2) => retPairHit1 x.2)
      encX encS (fun _ _ _ => True) (fun _ _ => 0) :=
    retPairHit1_realizes.reindex Prod.snd encX (Fin.natAdd kE) fun x i =>
      (appendWords_natAdd encE encS x i).symm
  let cLt : Cond (kE + kS) :=
    .lt (Fin.natAdd kE (Fin.castAdd 4 (Fin.castAdd 1 0)))
        (Fin.natAdd kE (Fin.castAdd 4 (Fin.natAdd 1 0)))
  have hcLt : ∀ x, test cLt (encX x) ↔ x.2.1.1 < x.2.1.2 := fun x => by
    simp only [test, Cond.Holds, cLt, encX, encS, kE, appendWords_natAdd, appendWords_castAdd]
    rfl
  have hBr := Realizes.branch cLt hBody hElse
  have hprog : (fun d : (Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2) =>
      if test cLt (encX d) then
        PFunctor.FreeM.bind (segScan1Prep d.2.1) fun a =>
          PFunctor.FreeM.bind (checkOptNode1Prog ((d, a).1.1, (d, a).2.1, (d, a).1.2.2)) fun a_1 =>
            PFunctor.FreeM.bind
              (checkOptNode1Prog (((d, a), a_1).1.1.1, ((d, a), a_1).1.2.2.1, ((d, a), a_1).2))
              fun a_2 => retPairHit1 ((((d, a), a_1), a_2).1.1.2.2.2, (((d, a), a_1), a_2).2)
      else retPairHit1 d.2) = segScan1Step := by
    funext x
    by_cases hlt : x.2.1.1 < x.2.1.2
    · rw [ite_eq_left ((hcLt x).mpr hlt)]
      unfold segScan1Step segScan1Prep retPairHit1
      simp only [hlt, ↓reduceIte, PFunctor.FreeM.bind_eq_bind, pure_bind]
    · rw [ite_eq_right (fun h => hlt ((hcLt x).mp h))]
      unfold segScan1Step retPairHit1; simp [hlt]
  rw [hprog] at hBr
  refine hBr.consequence_work (fun w d s _ _ _ h => ?_) (fun _ d _ _ _ _ _ => ?_)
  · by_cases hlt : d.2.1.1 < d.2.1.2
    · rw [ite_eq_left ((hcLt d).mpr hlt)]
      rcases h hlt with ⟨h2, hl1, hr1, hC1', hC2'⟩
      refine ⟨⟨h2, hl1, hr1⟩, ?_⟩
      change CheckOptNode1Safe w (d.1, ((d.2.1.1 % 2, d.2.1.1), d.2.2)) s ∧ _
      refine ⟨hC1', ?_⟩
      rw [clientState_checkOptNode1Prog]
      exact ⟨hC2', trivial⟩
    · rw [ite_eq_right (fun h => hlt ((hcLt d).mp h))]
      trivial
  · dsimp only
    split_ifs <;> omega

private theorem clientState_segScan1Step (x : (Geom1Work × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2))
    (s : Memory.State) : (Memory.spec 0).clientState s (segScan1Step x) = s := by
  unfold segScan1Step; dsimp only
  split_ifs
  · rw [clientState_bind, clientState_checkOptNode1Prog, clientState_bind,
      clientState_checkOptNode1Prog, clientState_pure]
  · rfl

private def rangeScan1Step (x : (Geom1Work × ℕ) × (ℕ × Hit2)) : Memory.Prog (ℕ × Hit2) := do
  let g1 := x.1.1
  let ell := x.1.2
  let k := x.2.1
  let hit := x.2.2
  let off := k + k
  let base := g1.bBuf + off + off
  let lvl ← Memory.read base
  let sp ← Memory.read (base + 1)
  let ep ← Memory.read (base + 2)
  let yPref ← Memory.read (base + 3)
  let res ← iterate segScan1Step (g1, (lvl, (yPref, ell))) (g1.wm.L + 1)
    ((g1.powL + sp, g1.powL + ep), hit)
  pure (k + 1, res.2)

private abbrev RangeScan1Safe (w : ℕ) (x : (Geom1Work × ℕ) × (ℕ × Hit2))
    (s : Memory.State) : Prop :=
  let g1 := x.1.1
  let ell := x.1.2
  let k := x.2.1
  let hit := x.2.2
  let base := g1.bBuf + 4 * k
  let lvl := s.mem base
  let sp := s.mem (base + 1)
  let ep := s.mem (base + 2)
  let yPref := s.mem (base + 3)
  Fits w (base + 3) ∧ Fits w (g1.powL + sp) ∧ Fits w (g1.powL + ep) ∧
  Fits w (g1.wm.L + 1) ∧ Fits w (k + 1) ∧
  iterationSafe segScan1Step SegScan1Safe w (g1, (lvl, (yPref, ell))) (g1.wm.L + 1)
    ((g1.powL + sp, g1.powL + ep), hit) s

private theorem iterationWork_const_g1q {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (c : ℕ) (d : δ) (m : ℕ) (a : σ) (t : Memory.State) :
    iterationWork body (fun _ _ => c) d m a t = m * (c + 1) := by
  induction m generalizing a t with
  | zero => simp [iterationWork]
  | succ m ih => simp only [iterationWork, ih]; rw [Nat.succ_mul]; omega

private theorem rangeScan1Step_realizes :
    Realizes .exact rangeScan1Step
      (appendWords (appendWords encGeom1Work wordWords) (appendWords wordWords encHit2))
      (appendWords wordWords encHit2) RangeScan1Safe
      (fun x _ => (x.1.1.wm.L + 1) * (x.1.1.wm.L + x.1.1.wm.L + 6)) := by
  unfold rangeScan1Step
  realize [segScan1Step_realizes]
  all_goals
    rcases h with ⟨hb, hsp, hep, hL1, hk1, hit⟩
    have h4 : d.1.1.bBuf + (d.2.1 + d.2.1) + (d.2.1 + d.2.1) = d.1.1.bBuf + 4 * d.2.1 := by omega
    rw [h4] at *
    first
    | exact hb
    | exact hsp
    | exact hep
    | exact hL1
    | exact hk1
    | exact hb.of_le (by omega)
    | exact (iterationWork_const_g1q segScan1Step (d.1.1.wm.L + d.1.1.wm.L + 5) _ _ _ _).le
    | (apply iterationSafe_map_wm
        (f := fun d' : (((((Geom1Work × ℕ) × (ℕ × Hit2)) × ℕ) × ℕ) × ℕ) × ℕ =>
          (d'.1.1.1.1.1.1, (d'.1.1.1.2, (d'.2, d'.1.1.1.1.1.2))))
        segScan1Step SegScan1Safe; exact hit)

private theorem clientState_rangeScan1Step (x : (Geom1Work × ℕ) × (ℕ × Hit2))
    (s : Memory.State) : (Memory.spec 0).clientState s (rangeScan1Step x) = s := by
  have hit_st : ∀ env n a t,
      (Memory.spec 0).clientState t (iterate segScan1Step env n a) = t := by
    intro env n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro a t
      change (Memory.spec 0).clientState t (segScan1Step (env, a) >>= iterate segScan1Step env n) =
        t
      rw [clientState_bind, clientState_segScan1Step, ih]
  unfold rangeScan1Step; dsimp only
  rw [clientState_bind, clientState_read, clientState_bind, clientState_read,
    clientState_bind, clientState_read, clientState_bind, clientState_read,
    clientState_bind, hit_st, clientState_pure]

/-- Answer a 5-sided orthogonal range witness query `[q.x1, q.x2) × [q.y1, q.y2) × [q.ell, ∞)`
on `g1` in `O(log³ n)` memory operations, returning `(1, S[j])` if a point exists and `(0, 0)`
otherwise. -/
def query5Sided1Prog (x : Geom1Work × GeomQuery) : Memory.Prog (ℕ × ℕ) := do
  let g1 := x.1
  let q := x.2
  let cnt ← wmDecompProg (g1.wm, ⟨g1.bBuf, q.x1, q.x2, q.y1, q.y2⟩)
  let res ← iterate rangeScan1Step (g1, q.ell) cnt (0, ⟨0, 0, 0, 0⟩)
  let hit := res.2
  if hit.found = 1 then
    let tr ← wmTrackDownProg (g1.wm, (hit.hitLvl, hit.hitPos))
    let sh := g1.wm.L - hit.hitLvl
    pure (1, (hit.hitPref <<< sh) + tr.2)
  else
    pure (0, 0)

/-- Domain predicate for `query5Sided1Prog`. -/
def Query5Sided1Safe (w : ℕ) (x : Geom1Work × GeomQuery) (s₀ : Memory.State) : Prop :=
  let g1 := x.1
  let q := x.2
  let dq : WMDecompQuery := ⟨g1.bBuf, q.x1, q.x2, q.y1, q.y2⟩
  let cnt := (Memory.spec 0).clientResult s₀ (wmDecompProg (g1.wm, dq))
  let s1 := (Memory.spec 0).clientState s₀ (wmDecompProg (g1.wm, dq))
  let res := (Memory.spec 0).clientResult s1
    (iterate rangeScan1Step (g1, q.ell) cnt (0, ⟨0, 0, 0, 0⟩))
  let hit := res.2
  Fits w 0 ∧ Fits w 1 ∧ cnt ≤ 2 * g1.wm.L ∧
  WMDecompSafe w (g1.wm, dq) s₀ ∧
  iterationSafe rangeScan1Step RangeScan1Safe w (g1, q.ell) cnt (0, ⟨0, 0, 0, 0⟩) s1 ∧
  (hit.found = 1 →
    WMTrackDownSafe w (g1.wm, (hit.hitLvl, hit.hitPos)) s1 ∧
    hit.hitLvl ≤ g1.wm.L ∧
    Fits w ((hit.hitPref <<< (g1.wm.L - hit.hitLvl)) +
      ((Memory.spec 0).clientResult s1 (wmTrackDownProg (g1.wm, (hit.hitLvl, hit.hitPos)))).2))

/-- Word-RAM realization certificate for `query5Sided1Prog`
(`work = 2 * L * ((L + 1) * (2 * L + 6) + 1) = O(log³ n)`). -/
theorem query5Sided1Prog_realizes :
    Realizes .exact query5Sided1Prog (appendWords encGeom1Work encGeomQuery)
      (appendWords wordWords wordWords) Query5Sided1Safe
      (fun x _ => 2 * x.1.wm.L * ((x.1.wm.L + 1) * (x.1.wm.L + x.1.wm.L + 6) + 1)) := by
  unfold query5Sided1Prog
  realize [wmDecompProg_realizes, rangeScan1Step_realizes, wmTrackDownProg_realizes]
  all_goals
    rcases h with ⟨_h0, h1, hcnt, hDec, hScan, hHit⟩
    have hstScan : ∀ env n a t,
        (Memory.spec 0).clientState t (iterate rangeScan1Step env n a) = t := by
      intro env n; induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro a t
        change (Memory.spec 0).clientState t
          (rangeScan1Step (env, a) >>= iterate rangeScan1Step env n) = t
        rw [clientState_bind, clientState_rangeScan1Step, ih]
    try rw [hstScan] at *
    first
    | exact h1
    | exact hDec
    | exact (hHit ‹_›).1
    | exact (hHit ‹_›).2.1
    | exact (hHit ‹_›).2.2
    | exact (iterationWork_const_g1q rangeScan1Step
        ((d.1.wm.L + 1) * (d.1.wm.L + d.1.wm.L + 6)) _ _ _ _).trans_le
        (Nat.mul_le_mul_right _ hcnt)
    | (apply iterationSafe_map_wm
        (f := fun d' : (Geom1Work × GeomQuery) × ℕ => (d'.1.1, d'.1.2.ell))
        rangeScan1Step RangeScan1Safe; exact hScan)

private theorem checkNode1Prog_spec {w : ℕ} (g1 : Geom1Work) (S : List ℕ) (D : ℕ → ℕ)
    (q : GeomQuery) (s1 : Memory.State) (hv1 : Geom1Valid g1 S D s1)
    (r : WMRange) (hrl : r.level ≤ g1.wm.L) (node : ℕ) (hn1 : 1 ≤ node) (hn2 : node < 2 * g1.powL)
    (hsub1 : r.sp ≤ (segSubtreeRange g1.wm.L node).1)
    (hsub2 : (segSubtreeRange g1.wm.L node).2 ≤ r.ep)
    (hit : Hit2) (hfit_fr : Fits w s1.frontier) (hfit_2pow : Fits w (2 * g1.powL))
    (hfit1 : Fits w 1)
    (hf_bin : hit.found = 0 ∨ hit.found = 1) :
    CheckNode1Safe w ((g1, (r.level, (r.yPrefix, q.ell))), (node, hit)) s1 ∧
    (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
      (checkNode1Prog ((g1, (r.level, (r.yPrefix, q.ell))), (node, hit)))) ∧
    memoryCost (checkNode1Prog ((g1, (r.level, (r.yPrefix, q.ell))), (node, hit))) s1 ≤
      7 * g1.wm.L + 1 ∧
    let hit' := (Memory.spec 0).clientResult s1
      (checkNode1Prog ((g1, (r.level, (r.yPrefix, q.ell))), (node, hit)))
    (hit' = hit ∨
      (hit'.found = 1 ∧ hit'.hitLvl = r.level ∧ hit'.hitPref = r.yPrefix ∧
        r.sp ≤ hit'.hitPos ∧ hit'.hitPos < r.ep ∧
        q.ell + 1 ≤ geomVal g1.wm.L S D r.level hit'.hitPos)) ∧
    (hit.found = 1 → hit' = hit) ∧
    ((∃ pos, (segSubtreeRange g1.wm.L node).1 ≤ pos ∧ pos < (segSubtreeRange g1.wm.L node).2 ∧
        q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos) → hit'.found = 1) := by
  have hL_pos := hv1.hWM.hL_pos
  have hn_eq := hv1.hWM.hn_eq
  have hpowL := hv1.hpowL
  have hwordsH := hv1.hwordsH
  have hfit_pow : Fits w (2 ^ g1.wm.L) := hfit_2pow.of_le (by omega)
  have hH_fr1 : g1.bH + (g1.wm.L + 1) * g1.wordsH ≤ s1.frontier := by
    have := hv1.hbBuf; have := hv1.hfr; omega
  obtain ⟨hsN, hvN, hmcN, hstN, hpos_lo, hpos_hi, hvalN⟩ :=
    navigateHeap1Prog_subtree_spec (w := w) g1 (geomVal g1.wm.L S D r.level) s1 hrl
      hL_pos hpowL hwordsH hH_fr1 hn1 hn2 hfit_fr hfit_2pow hfit1
      (fun p hp1 hp2 _ _ => hv1.hHeap r.level hrl p hp1 (by omega))
  set pos := (Memory.spec 0).clientResult s1 (navigateHeap1Prog ((g1, r.level), node))
  have hlt_case : pos < g1.wm.n →
      WMTrackDownSafe w (g1.wm, (r.level, pos)) s1 ∧
      (Memory.spec w).ValidHistory s1
        ((Memory.spec w).clientHistory s1 (wmTrackDownProg (g1.wm, (r.level, pos)))) ∧
      memoryCost (wmTrackDownProg (g1.wm, (r.level, pos))) s1 ≤ 6 * g1.wm.L ∧
      let tr := (Memory.spec 0).clientResult s1 (wmTrackDownProg (g1.wm, (r.level, pos)))
      g1.wm.bDbot + tr.1 < s1.frontier ∧
      s1.mem (g1.wm.bDbot + tr.1) + 1 = geomVal g1.wm.L S D r.level pos := by
    intro hpos
    obtain ⟨hsT, hvT, hmcT, _, hresT⟩ :=
      wmTrackDownProg_spec g1.wm S s1 hv1.hWM hrl hpos hfit_fr hfit_pow hfit1
    obtain ⟨hbot_lt, hget_bot, _⟩ :=
      wmTrackDown_spec g1.wm.L S hrl (by rw [hn_eq]; exact hpos)
    have hbot_n : (wmTrackDown g1.wm.L S r.level pos).1 < g1.wm.n := by omega
    have hdbot_eq : s1.mem (g1.wm.bDbot + (wmTrackDown g1.wm.L S r.level pos).1) =
        D ((wmLevel g1.wm.L S r.level)[pos]'(by rw [length_wmLevel, hn_eq]; exact hpos)).1 := by
      rw [hv1.hDbot _ hbot_n]; congr 1; exact congrArg Prod.fst hget_bot
    have hpos_S : pos < S.length := by rw [hn_eq]; exact hpos
    have hgv : geomVal g1.wm.L S D r.level pos =
        D ((wmLevel g1.wm.L S r.level)[pos]'(by rw [length_wmLevel]; exact hpos_S)).1 + 1 :=
      geomVal_of_lt hpos_S
    have hfr_db : g1.wm.bDbot + (wmTrackDown g1.wm.L S r.level pos).1 < s1.frontier := by
      have := hv1.hWM.hfr; omega
    exact ⟨hsT, hvT, by omega, by rw [hresT]; exact hfr_db, by rw [hresT, hdbot_eq, hgv]⟩
  refine ⟨fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [CheckNode1Safe]
    exact ⟨hfit1, hsN, fun hpos =>
      let h := hlt_case hpos; ⟨h.1, hfit_fr.of_le (le_of_lt h.2.2.2.1)⟩⟩
  · unfold checkNode1Prog; dsimp only
    exact validHistory_ite
      (fun _ => validHistory_bind_step hvN (by
        rw [hstN]
        exact validHistory_ite
          (fun hpos =>
            let h := hlt_case hpos
            validHistory_bind_step h.2.1 (by
              rw [clientState_wmTrackDownProg]
              exact validHistory_read_bind h.2.2.2.1 (validHistory_ite
                (fun _ => validHistory_pure w _ _) (fun _ => validHistory_pure w _ _))))
          (fun _ => validHistory_pure w _ _)))
      (fun _ => validHistory_pure w _ _)
  · unfold checkNode1Prog; dsimp only
    refine memoryCost_ite_le ?_ (by rw [memoryCost_pure]; exact Nat.zero_le _)
    rw [memoryCost_bind', hstN]
    have htail : memoryCost
        (if pos < g1.wm.n then do
          let tr ← wmTrackDownProg (g1.wm, (r.level, pos))
          let d ← Memory.read (g1.wm.bDbot + tr.1)
          if q.ell ≤ d then pure ⟨1, r.level, pos, r.yPrefix⟩ else pure hit
         else pure hit) s1 ≤ 6 * g1.wm.L + 1 := by
      split_ifs with hpos
      · rw [memoryCost_bind', clientState_wmTrackDownProg, memoryCost_bind', memoryCost_read,
          clientState_read, clientResult_read]
        have h0 : memoryCost (if q.ell ≤ s1.mem (g1.wm.bDbot +
            ((Memory.spec 0).clientResult s1 (wmTrackDownProg (g1.wm, (r.level, pos)))).1)
            then pure (Hit2.mk 1 r.level pos r.yPrefix) else pure hit) s1 ≤ 0 :=
          memoryCost_ite_le (by rw [memoryCost_pure]) (by rw [memoryCost_pure])
        have := (hlt_case hpos).2.2.1; omega
      · rw [memoryCost_pure]; exact Nat.zero_le _
    exact le_trans (Nat.add_le_add hmcN htail) (by omega)
  · unfold checkNode1Prog; dsimp only
    by_cases hf0 : hit.found = 0
    · rw [ite_eq_left hf0, clientResult_bind, hstN]
      by_cases hpos : pos < g1.wm.n
      · rw [ite_eq_left hpos, clientResult_bind, clientState_wmTrackDownProg, clientResult_bind,
          clientState_read, clientResult_read]
        by_cases hge : q.ell ≤ s1.mem (g1.wm.bDbot +
            ((Memory.spec 0).clientResult s1 (wmTrackDownProg (g1.wm, (r.level, pos)))).1)
        · rw [ite_eq_left hge, clientResult_pure]
          have hgv := (hlt_case hpos).2.2.2.2
          exact Or.inr ⟨rfl, rfl, rfl, le_trans hsub1 hpos_lo, lt_of_lt_of_le hpos_hi hsub2,
            by dsimp only; rw [← hgv]; omega⟩
        · rw [ite_eq_right hge, clientResult_pure]; exact Or.inl rfl
      · rw [ite_eq_right hpos, clientResult_pure]; exact Or.inl rfl
    · rw [ite_eq_right hf0, clientResult_pure]; exact Or.inl rfl
  · intro hf1; unfold checkNode1Prog; dsimp only; rw [ite_eq_right (by omega), clientResult_pure]
  · rintro ⟨p', hp1, hp2, hge⟩
    unfold checkNode1Prog; dsimp only
    by_cases hf0 : hit.found = 0
    · rw [ite_eq_left hf0, clientResult_bind, hstN]
      have hval_ge : q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos := by
        rw [hvalN]; exact le_trans hge (le_segSubtreeMax g1.wm.L _ node p' hp1 hp2)
      have hpos : pos < g1.wm.n := by
        by_contra hnot
        have h0 : geomVal g1.wm.L S D r.level pos = 0 := geomVal_of_ge (by omega)
        omega
      rw [ite_eq_left hpos, clientResult_bind, clientState_wmTrackDownProg, clientResult_bind,
        clientState_read, clientResult_read]
      have hge' : q.ell ≤ s1.mem (g1.wm.bDbot +
          ((Memory.spec 0).clientResult s1 (wmTrackDownProg (g1.wm, (r.level, pos)))).1) := by
        have hgv := (hlt_case hpos).2.2.2.2; omega
      rw [ite_eq_left hge', clientResult_pure]
    · rw [ite_eq_right hf0, clientResult_pure]
      rcases hf_bin with h0 | h1
      · exact absurd h0 hf0
      · exact h1

/-- **End-to-end correctness and `O(log³ n)` complexity of `query5Sided1Prog`:**
1. uses `≤ 28 * L³ + 32 * L² + 44 * L + 8` memory operations and preserves `Geom1Valid g1 S D`;
2. returns `(1, s)` iff `∃ j < n, q.x1 ≤ j < q.x2 ∧ S[j] = s ∧ q.y1 ≤ s < q.y2 ∧ q.ell ≤ D j`;
3. returns `(0, 0)` iff no such `j` exists. -/
theorem query5Sided1Prog_spec {w : ℕ} (g1 : Geom1Work) (S : List ℕ) (D : ℕ → ℕ)
    (q : GeomQuery) (s₀ : Memory.State) (hv : Geom1Valid g1 S D s₀)
    (hx1 : q.x1 ≤ q.x2) (hx2 : q.x2 ≤ g1.wm.n) (hy2 : q.y2 ≤ 2 ^ g1.wm.L)
    (hfit_fr : Fits w s₀.frontier) (hfit_2pow : Fits w (2 * g1.powL))
    (hfit_2 : Fits w 2) :
    let p := query5Sided1Prog (g1, q)
    let res := (Memory.spec 0).clientResult s₀ p
    let s' := (Memory.spec 0).clientState s₀ p
    Query5Sided1Safe w (g1, q) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 28 * g1.wm.L * g1.wm.L * g1.wm.L + 32 * g1.wm.L * g1.wm.L +
        44 * g1.wm.L + 8 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(g1.bBuf ≤ a ∧ a < g1.bBuf + 8 * g1.wm.L) → s'.mem a = s₀.mem a) ∧
      Geom1Valid g1 S D s' ∧
      (res.1 = 0 ∨ res.1 = 1) ∧
      (res.1 = 1 →
        ∃ (j : ℕ) (hj : j < S.length), q.x1 ≤ j ∧ j < q.x2 ∧ S[j] = res.2 ∧
          q.y1 ≤ res.2 ∧ res.2 < q.y2 ∧ q.ell ≤ D j) ∧
      ((∃ (j : ℕ) (hj : j < S.length), q.x1 ≤ j ∧ j < q.x2 ∧
          q.y1 ≤ S[j] ∧ S[j] < q.y2 ∧ q.ell ≤ D j) → res.1 = 1) := by
  have hfit1 : Fits w 1 := hfit_2.of_le (by decide)
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hL_pos := hv.hWM.hL_pos
  have hn_eq := hv.hWM.hn_eq
  have hn_le_pow := hv.hWM.hn_le
  have hpowL := hv.hpowL
  have hwordsH := hv.hwordsH
  have hfit_pow : Fits w (2 ^ g1.wm.L) := hfit_2pow.of_le (by omega)
  -- Step 1: wmDecompProg
  let dq : WMDecompQuery := ⟨g1.bBuf, q.x1, q.x2, q.y1, q.y2⟩
  obtain ⟨hsDec, hvDec, hmcDec, hfrDec, hframeDec, hcnt_le, hdecomp_mem⟩ :=
    wmDecompProg_spec g1.wm S dq s₀ hv.hWM hv.hfr
      (Or.inl (by dsimp only [dq]; have := hv.hbH; have := hv.hbBuf; omega))
      hx1 hx2 hy2 hfit_fr hfit_pow hfit1
  set cnt := (Memory.spec 0).clientResult s₀ (wmDecompProg (g1.wm, dq))
  set s1 := (Memory.spec 0).clientState s₀ (wmDecompProg (g1.wm, dq))
  have hv1 : Geom1Valid g1 S D s1 :=
    hv.of_frame (by rw [hfrDec]) fun a h1 h2 => hframeDec a (by dsimp only [dq]; omega)
  obtain ⟨hval_decomp, _, hcov_decomp⟩ :=
    wmRangeDecomp_spec g1.wm.L hL_pos S hv.hWM.hS_lt hx1 (by rw [hn_eq]; exact hx2) hy2
  let HitOk (hit : Hit2) : Prop :=
    (hit.found = 0 ∨ hit.found = 1) ∧
    (hit.found = 1 →
      ∃ r ∈ wmRangeDecomp g1.wm.L S q.x1 q.x2 q.y1 q.y2,
        hit.hitLvl = r.level ∧ hit.hitPref = r.yPrefix ∧
        r.sp ≤ hit.hitPos ∧ hit.hitPos < r.ep ∧
        q.ell + 1 ≤ geomVal g1.wm.L S D r.level hit.hitPos)
  have hcheck_spec : ∀ (r : WMRange), r ∈ wmRangeDecomp g1.wm.L S q.x1 q.x2 q.y1 q.y2 →
      ∀ node, 1 ≤ node → node < 2 * g1.powL →
      r.sp ≤ (segSubtreeRange g1.wm.L node).1 → (segSubtreeRange g1.wm.L node).2 ≤ r.ep →
      ∀ hit, HitOk hit →
      CheckNode1Safe w ((g1, (r.level, (r.yPrefix, q.ell))), (node, hit)) s1 ∧
      (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
        (checkNode1Prog ((g1, (r.level, (r.yPrefix, q.ell))), (node, hit)))) ∧
      memoryCost (checkNode1Prog ((g1, (r.level, (r.yPrefix, q.ell))), (node, hit))) s1 ≤
        7 * g1.wm.L + 1 ∧
      let hit' := (Memory.spec 0).clientResult s1
        (checkNode1Prog ((g1, (r.level, (r.yPrefix, q.ell))), (node, hit)))
      HitOk hit' ∧
      (hit.found = 1 → hit' = hit) ∧
      ((∃ pos, (segSubtreeRange g1.wm.L node).1 ≤ pos ∧ pos < (segSubtreeRange g1.wm.L node).2 ∧
          q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos) → hit'.found = 1) := by
    intro r hr_mem node hn1 hn2 hsub1 hsub2 hit hhit
    obtain ⟨hsC, hvC, hmcC, hresC, hkC, hwC⟩ :=
      checkNode1Prog_spec g1 S D q s1 hv1 r (hval_decomp r hr_mem).level_le node hn1 hn2 hsub1
        hsub2 hit (hfrDec.symm ▸ hfit_fr) hfit_2pow hfit1 hhit.1
    refine ⟨hsC, hvC, hmcC, ?_, hkC, hwC⟩
    rcases hresC with heq | ⟨hf1, hl, hp, h1, h2, hv'⟩
    · rw [heq]; exact hhit
    · exact ⟨Or.inr hf1, fun _ => ⟨r, hr_mem, hl, hp, h1, h2, hv'⟩⟩
  -- Helper: scanning one canonical `WMRange` across `L + 1` segment-tree steps
  have hseg_spec : ∀ (r : WMRange), r ∈ wmRangeDecomp g1.wm.L S q.x1 q.x2 q.y1 q.y2 →
      ∀ hit0, HitOk hit0 →
      let envS := (g1, (r.level, (r.yPrefix, q.ell)))
      let pS := iterate segScan1Step envS (g1.wm.L + 1) ((g1.powL + r.sp, g1.powL + r.ep), hit0)
      iterationSafe segScan1Step SegScan1Safe w envS (g1.wm.L + 1)
        ((g1.powL + r.sp, g1.powL + r.ep), hit0) s1 ∧
      (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 pS) ∧
      memoryCost pS s1 ≤ (g1.wm.L + 1) * (14 * g1.wm.L + 2) ∧
      (Memory.spec 0).clientState s1 pS = s1 ∧
      let hit' := ((Memory.spec 0).clientResult s1 pS).2
      HitOk hit' ∧
      (hit0.found = 1 → hit' = hit0) ∧
      ((∃ pos, r.sp ≤ pos ∧ pos < r.ep ∧ q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos) →
        hit'.found = 1) := by
    intro r hr_mem hit0 hhit0
    have hrv := hval_decomp r hr_mem
    have hep_pow : r.ep ≤ g1.powL := by have := hrv.ep_le; omega
    have hsp_ep : r.sp ≤ r.ep := hrv.sp_le_ep
    let envS := (g1, (r.level, (r.yPrefix, q.ell)))
    let InvS : ℕ → ((ℕ × ℕ) × Hit2) → Memory.State → Prop := fun rem st t =>
      t = s1 ∧ rem ≤ g1.wm.L + 1 ∧
      HitOk st.2 ∧ (hit0.found = 1 → st.2 = hit0) ∧
      (rem = 0 →
        (∃ pos, r.sp ≤ pos ∧ pos < r.ep ∧ q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos) →
        st.2.found = 1) ∧
      (∀ d, rem = d + 1 →
        (st.1.1 = st.1.2 ∧
          ∀ pos, r.sp ≤ pos → pos < r.ep →
            q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos → st.2.found = 1) ∨
        (2 ^ d ≤ st.1.1 ∧ st.1.1 ≤ st.1.2 ∧ st.1.2 ≤ 2 ^ (d + 1) ∧
          r.sp ≤ (st.1.1 - 2 ^ d) * 2 ^ (g1.wm.L - d) ∧
          (st.1.2 - 2 ^ d) * 2 ^ (g1.wm.L - d) ≤ r.ep ∧
          (∀ pos, r.sp ≤ pos → pos < r.ep →
            ¬((st.1.1 - 2 ^ d) * 2 ^ (g1.wm.L - d) ≤ pos ∧
              pos < (st.1.2 - 2 ^ d) * 2 ^ (g1.wm.L - d)) →
            q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos → st.2.found = 1)))
    have hstepS : ∀ rem st t, InvS (rem + 1) st t →
        SegScan1Safe w (envS, st) t ∧
        (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (segScan1Step (envS, st))) ∧
        memoryCost (segScan1Step (envS, st)) t ≤ 14 * g1.wm.L + 2 ∧
        InvS rem ((Memory.spec 0).clientResult t (segScan1Step (envS, st)))
                 ((Memory.spec 0).clientState t (segScan1Step (envS, st))) := by
      intro rem ⟨⟨l, rr⟩, hit⟩ t ⟨ht, hrem_le, hhit, hkeep, _, hinvD⟩
      subst ht
      dsimp only at hhit hkeep hinvD
      rcases hinvD rem rfl with ⟨heq, hall⟩ | ⟨hl1, hlr, hr2, hsp_lo, hep_hi, hcov_out⟩
      · have hlt : ¬l < rr := by omega
        refine ⟨fun h => absurd h hlt,
          by unfold segScan1Step; dsimp only; rw [ite_eq_right hlt]; exact validHistory_pure w _ _,
          by unfold segScan1Step; dsimp only; rw [ite_eq_right hlt,
            memoryCost_pure]; exact Nat.zero_le _,
          ?_⟩
        have hres_eq : (Memory.spec 0).clientResult s1 (segScan1Step (envS, ((l, rr), hit))) =
            ((l, rr), hit) := by
          unfold segScan1Step; dsimp only; rw [ite_eq_right hlt, clientResult_pure]
        rw [clientState_segScan1Step, hres_eq]; dsimp only [InvS]
        exact ⟨rfl, by omega, hhit, hkeep, fun _ ⟨pos, hp1, hp2, hge⟩ => hall pos hp1 hp2 hge,
          fun _ _ => Or.inl ⟨heq, hall⟩⟩
      have hnode_rng : ∀ x, 2 ^ rem ≤ x → x < 2 ^ (rem + 1) →
          segSubtreeRange g1.wm.L x =
            ((x - 2 ^ rem) * 2 ^ (g1.wm.L - rem), (x - 2 ^ rem + 1) * 2 ^ (g1.wm.L - rem)) ∧
          1 ≤ x ∧ x < 2 * g1.powL := by
        intro x hx1 hx2
        have hpd : 0 < 2 ^ rem := Nat.two_pow_pos rem
        have hlogx : Nat.log 2 x = rem := le_antisymm
          (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hx2))
          (Nat.le_log_of_pow_le (by decide) hx1)
        have hx_hi : x < 2 * g1.powL := by
          have : 2 ^ (rem + 1) ≤ 2 ^ (g1.wm.L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at this; omega
        exact ⟨by rw [segSubtreeRange_eq_pair, hlogx], by omega, hx_hi⟩
      by_cases hlt : l < rr
      · set lOdd := l % 2
        set rOdd := rr % 2
        set l1 := l + lOdd
        set r1 := rr - rOdd
        have hl1_even : l1 % 2 = 0 := by dsimp only [l1, lOdd]; omega
        have hr1_even : r1 % 2 = 0 := by dsimp only [r1, rOdd]; omega
        have hl1_le_r1 : l1 ≤ r1 := by dsimp only [l1, r1, lOdd, rOdd]; omega
        have hchkL : CheckOptNode1Safe w (envS, ((lOdd, l), hit)) s1 ∧
            (Memory.spec w).ValidHistory s1
              ((Memory.spec w).clientHistory s1 (checkOptNode1Prog (envS, ((lOdd, l), hit)))) ∧
            memoryCost (checkOptNode1Prog (envS, ((lOdd, l), hit))) s1 ≤ 7 * g1.wm.L + 1 ∧
            let hit1 := (Memory.spec 0).clientResult s1 (checkOptNode1Prog (envS, ((lOdd, l), hit)))
            HitOk hit1 ∧ (hit.found = 1 → hit1 = hit) ∧
            (lOdd = 1 → (∃ pos, (l - 2 ^ rem) * 2 ^ (g1.wm.L - rem) ≤ pos ∧
              pos < (l1 - 2 ^ rem) * 2 ^ (g1.wm.L - rem) ∧
              q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos) → hit1.found = 1) := by
          by_cases ho : lOdd = 1
          · obtain ⟨hrng, hx1', hx2'⟩ := hnode_rng l hl1 (by omega)
            have hsub1 : r.sp ≤ (segSubtreeRange g1.wm.L l).1 := by rw [hrng]; exact hsp_lo
            have hsub2 : (segSubtreeRange g1.wm.L l).2 ≤ r.ep := by
              rw [hrng]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hep_hi
            obtain ⟨hsC, hvC, hmcC, hokC, hkC, hwC⟩ :=
              hcheck_spec r hr_mem l hx1' hx2' hsub1 hsub2 hit hhit
            unfold checkOptNode1Prog; dsimp only; rw [ite_eq_left ho]
            exact ⟨⟨hfit1, fun _ => hsC⟩, hvC, hmcC, hokC, hkC, fun _ ⟨pos, hp1, hp2, hge⟩ =>
              hwC ⟨pos, by rw [hrng]; exact hp1, by
                rw [hrng]; dsimp only
                have h1 : l - 2 ^ rem + 1 = l1 - 2 ^ rem := by dsimp only [l1, lOdd] at *; omega
                rw [h1]; exact hp2, hge⟩⟩
          · unfold checkOptNode1Prog; dsimp only; rw [ite_eq_right ho]
            exact ⟨⟨hfit1, fun h => absurd h ho⟩, validHistory_pure w _ _,
              by rw [memoryCost_pure]; exact Nat.zero_le _, hhit, fun _ => rfl,
                fun h => absurd h ho⟩
        set hit1 := (Memory.spec 0).clientResult s1 (checkOptNode1Prog (envS, ((lOdd, l), hit)))
        have hchkR : CheckOptNode1Safe w (envS, ((rOdd, r1), hit1)) s1 ∧
            (Memory.spec w).ValidHistory s1
              ((Memory.spec w).clientHistory s1 (checkOptNode1Prog (envS, ((rOdd, r1), hit1)))) ∧
            memoryCost (checkOptNode1Prog (envS, ((rOdd, r1), hit1))) s1 ≤ 7 * g1.wm.L + 1 ∧
            let hit2 := (Memory.spec 0).clientResult s1
              (checkOptNode1Prog (envS, ((rOdd, r1), hit1)))
            HitOk hit2 ∧ (hit1.found = 1 → hit2 = hit1) ∧
            (rOdd = 1 → (∃ pos, (r1 - 2 ^ rem) * 2 ^ (g1.wm.L - rem) ≤ pos ∧
              pos < (rr - 2 ^ rem) * 2 ^ (g1.wm.L - rem) ∧
              q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos) → hit2.found = 1) := by
          by_cases ho : rOdd = 1
          · obtain ⟨hrng, hx1', hx2'⟩ := hnode_rng r1 (by dsimp only [r1]; rw [ho]; omega)
              (by dsimp only [r1]; rw [ho]; omega)
            have hsub1 : r.sp ≤ (segSubtreeRange g1.wm.L r1).1 := by
              rw [hrng]; exact le_trans hsp_lo (Nat.mul_le_mul_right _
                (by dsimp only [r1]; rw [ho]; omega))
            have hsub2 : (segSubtreeRange g1.wm.L r1).2 ≤ r.ep := by
              rw [hrng]; dsimp only
              have h1 : r1 - 2 ^ rem + 1 = rr - 2 ^ rem := by dsimp only [r1]; rw [ho]; omega
              rw [h1]; exact hep_hi
            obtain ⟨hsC, hvC, hmcC, hokC, hkC, hwC⟩ :=
              hcheck_spec r hr_mem r1 hx1' hx2' hsub1 hsub2 hit1 hchkL.2.2.2.1
            unfold checkOptNode1Prog; dsimp only; rw [ite_eq_left ho]
            exact ⟨⟨hfit1, fun _ => hsC⟩, hvC, hmcC, hokC, hkC, fun _ ⟨pos, hp1, hp2, hge⟩ =>
              hwC ⟨pos, by rw [hrng]; exact hp1, by
                rw [hrng]; dsimp only
                have h1 : r1 - 2 ^ rem + 1 = rr - 2 ^ rem := by dsimp only [r1]; rw [ho]; omega
                rw [h1]; exact hp2, hge⟩⟩
          · unfold checkOptNode1Prog; dsimp only; rw [ite_eq_right ho]
            exact ⟨⟨hfit1, fun h => absurd h ho⟩, validHistory_pure w _ _,
              by rw [memoryCost_pure]; exact Nat.zero_le _, hchkL.2.2.2.1, fun _ => rfl,
              fun h => absurd h ho⟩
        set hit2 := (Memory.spec 0).clientResult s1 (checkOptNode1Prog (envS, ((rOdd, r1), hit1)))
        have hst_eq : (Memory.spec 0).clientState s1 (segScan1Step (envS, ((l, rr), hit))) = s1 :=
          clientState_segScan1Step _ _
        have hres_eq : (Memory.spec 0).clientResult s1 (segScan1Step (envS, ((l, rr), hit))) =
            ((l1 / 2, r1 / 2), hit2) := by
          unfold segScan1Step; dsimp only; rw [ite_eq_left hlt, clientResult_bind,
            clientState_checkOptNode1Prog, clientResult_bind, clientState_checkOptNode1Prog,
            clientResult_pure]
        have hcov_mid : ∀ pos, r.sp ≤ pos → pos < r.ep →
            ¬((l1 - 2 ^ rem) * 2 ^ (g1.wm.L - rem) ≤ pos ∧
              pos < (r1 - 2 ^ rem) * 2 ^ (g1.wm.L - rem)) →
            q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos → hit2.found = 1 := by
          intro pos hp1 hp2 hnot hge
          by_cases hin0 : (l - 2 ^ rem) * 2 ^ (g1.wm.L - rem) ≤ pos ∧
              pos < (rr - 2 ^ rem) * 2 ^ (g1.wm.L - rem)
          · by_cases hleft : pos < (l1 - 2 ^ rem) * 2 ^ (g1.wm.L - rem)
            · have ho : lOdd = 1 := by
                by_contra hne
                have h1 : l1 = l := by dsimp only [l1, lOdd] at *; omega
                rw [h1] at hleft; omega
              have hf1 := hchkL.2.2.2.2.2 ho ⟨pos, hin0.1, hleft, hge⟩
              rw [hchkR.2.2.2.2.1 hf1]; exact hf1
            · have hright : (r1 - 2 ^ rem) * 2 ^ (g1.wm.L - rem) ≤ pos := by omega
              have ho : rOdd = 1 := by
                by_contra hne
                have hr0 : rOdd = 0 := by dsimp only [rOdd] at hne ⊢; omega
                have h1 : r1 = rr := by dsimp only [r1]; rw [hr0, Nat.sub_zero]
                rw [h1] at hright; omega
              exact hchkR.2.2.2.2.2 ho ⟨pos, hright, hin0.2, hge⟩
          · have hf0 := hcov_out pos hp1 hp2 hin0 hge
            have hf1 : hit1.found = 1 := by rw [hchkL.2.2.2.2.1 hf0]; exact hf0
            rw [hchkR.2.2.2.2.1 hf1]; exact hf1
        have hfit_l1 : Fits w l1 := by
          have : 2 ^ (rem + 1) ≤ 2 ^ (g1.wm.L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at this; exact hfit_2pow.of_le (by dsimp only [l1, lOdd]; omega)
        refine ⟨fun _ => ⟨hfit_2, hfit_l1, by dsimp only [rOdd]; omega, hchkL.1, hchkR.1⟩,
          ?_, ?_, ?_⟩
        · unfold segScan1Step; dsimp only; rw [ite_eq_left hlt]
          refine validHistory_bind_step hchkL.2.1 ?_; rw [clientState_checkOptNode1Prog]
          refine validHistory_bind_step hchkR.2.1 ?_; rw [clientState_checkOptNode1Prog]
          exact validHistory_pure w _ _
        · unfold segScan1Step; dsimp only; rw [ite_eq_left hlt, memoryCost_bind',
            clientState_checkOptNode1Prog, memoryCost_bind', clientState_checkOptNode1Prog,
            memoryCost_pure, Nat.add_zero]
          exact le_trans (Nat.add_le_add hchkL.2.2.1 hchkR.2.2.1) (by omega)
        · rw [hst_eq, hres_eq]; dsimp only [InvS]
          refine ⟨rfl, by omega, hchkR.2.2.2.1, fun hf0 => by
            have h1 := hkeep hf0
            rw [hchkR.2.2.2.2.1 (by rw [hchkL.2.2.2.2.1 (by rw [h1]; exact hf0), h1]; exact hf0),
              hchkL.2.2.2.2.1 (by rw [h1]; exact hf0), h1], ?_, ?_⟩
          · intro hrem0 ⟨pos, hp1, hp2, hge⟩
            subst hrem0
            have hl1_2 : l1 = 2 := by dsimp only [l1, lOdd]; omega
            have hr1_2 : r1 = 2 := by dsimp only [r1, rOdd]; omega
            exact hcov_mid pos hp1 hp2 (by rw [hl1_2, hr1_2]; omega) hge
          · intro d hd
            right
            have hpow_d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
            have hpow_L : 2 ^ (g1.wm.L - d) = 2 * 2 ^ (g1.wm.L - (d + 1)) := by
              have : g1.wm.L - d = (g1.wm.L - (d + 1)) + 1 := by omega
              rw [this, Nat.pow_succ, Nat.mul_comm]
            have hmul_l' : (l1 / 2 - 2 ^ d) * 2 ^ (g1.wm.L - d) =
                (l1 - 2 ^ (d + 1)) * 2 ^ (g1.wm.L - (d + 1)) := by
              have h1 : (l1 / 2 - 2 ^ d) * 2 ^ (g1.wm.L - d) =
                  2 * (l1 / 2 - 2 ^ d) * 2 ^ (g1.wm.L - (d + 1)) := by rw [hpow_L]; ring
              rw [h1, Nat.mul_sub, ← hpow_d, show 2 * (l1 / 2) = l1 by omega]
            have hmul_r' : (r1 / 2 - 2 ^ d) * 2 ^ (g1.wm.L - d) =
                (r1 - 2 ^ (d + 1)) * 2 ^ (g1.wm.L - (d + 1)) := by
              have h1 : (r1 / 2 - 2 ^ d) * 2 ^ (g1.wm.L - d) =
                  2 * (r1 / 2 - 2 ^ d) * 2 ^ (g1.wm.L - (d + 1)) := by rw [hpow_L]; ring
              rw [h1, Nat.mul_sub, ← hpow_d, show 2 * (r1 / 2) = r1 by omega]
            have hr2' : rr ≤ 2 * 2 ^ (d + 1) := by
              have : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ]; ring
              rw [hd] at hr2; omega
            refine ⟨by rw [hd] at hl1; dsimp only [l1, lOdd]; omega,
              Nat.div_le_div_right hl1_le_r1, by dsimp only [r1, rOdd]; omega,
              by rw [hmul_l', ← hd]; exact le_trans hsp_lo (Nat.mul_le_mul_right _
                (by dsimp only [l1, lOdd]; omega)),
              by rw [hmul_r', ← hd]; exact le_trans (Nat.mul_le_mul_right _
                (by dsimp only [r1, rOdd]; omega)) hep_hi,
              fun pos hp1 hp2 hnot hge => hcov_mid pos hp1 hp2
                (by rw [hd, ← hmul_l', ← hmul_r']; exact hnot) hge⟩
      · have heq : l = rr := by omega
        have hall : ∀ pos, r.sp ≤ pos → pos < r.ep →
            q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos → hit.found = 1 :=
          fun pos hp1 hp2 hge => hcov_out pos hp1 hp2 (by rw [heq]; omega) hge
        refine ⟨fun h => absurd h hlt,
          by unfold segScan1Step; dsimp only; rw [ite_eq_right hlt]; exact validHistory_pure w _ _,
          by unfold segScan1Step; dsimp only; rw [ite_eq_right hlt,
            memoryCost_pure]; exact Nat.zero_le _,
          ?_⟩
        have hres_eq : (Memory.spec 0).clientResult s1 (segScan1Step (envS, ((l, rr), hit))) =
            ((l, rr), hit) := by
          unfold segScan1Step; dsimp only; rw [ite_eq_right hlt, clientResult_pure]
        rw [clientState_segScan1Step, hres_eq]; dsimp only [InvS]
        exact ⟨rfl, by omega, hhit, hkeep, fun _ ⟨pos, hp1, hp2, hge⟩ => hall pos hp1 hp2 hge,
          fun _ _ => Or.inl ⟨heq, hall⟩⟩
    have hinitS : InvS (g1.wm.L + 1) ((g1.powL + r.sp, g1.powL + r.ep), hit0) s1 := by
      refine ⟨rfl, le_rfl, hhit0, fun _ => rfl, fun h => by omega, fun d hd => Or.inr ?_⟩
      have hd_eq : d = g1.wm.L := by omega
      subst hd_eq
      have hsub1 : (g1.powL + r.sp - 2 ^ g1.wm.L) * 2 ^ (g1.wm.L - g1.wm.L) = r.sp := by
        rw [hpowL, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, Nat.mul_one]
      have hsub2 : (g1.powL + r.ep - 2 ^ g1.wm.L) * 2 ^ (g1.wm.L - g1.wm.L) = r.ep := by
        rw [hpowL, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, Nat.mul_one]
      dsimp only
      refine ⟨by omega, by omega, by rw [Nat.pow_succ]; omega,
        by rw [hsub1], by rw [hsub2], fun pos hp1 hp2 hnot _ => by rw [hsub1, hsub2] at hnot; omega⟩
    have hsS := iterationSafe_of_stepInv segScan1Step SegScan1Safe w envS InvS
      (fun rem st t hI => let h := hstepS rem st t hI; ⟨h.1, h.2.2.2⟩) hinitS
    have hvS := validHistory_iterate_wm segScan1Step w envS InvS
      (fun rem st t hI => let h := hstepS rem st t hI; ⟨h.2.1, h.2.2.2⟩)
      (g1.wm.L + 1) ((g1.powL + r.sp, g1.powL + r.ep), hit0) s1 hinitS
    have hmcS : ∀ rem st t, InvS rem st t →
        memoryCost (iterate segScan1Step envS rem st) t ≤ rem * (14 * g1.wm.L + 2) := by
      intro rem; induction rem with
      | zero => intro _ _ _; simp [iterate]
      | succ rem ih =>
        intro st t hI; obtain ⟨_, _, hmc1, hI'⟩ := hstepS rem st t hI
        change memoryCost (segScan1Step (envS, st) >>= iterate segScan1Step envS rem) t ≤ _
        rw [memoryCost_bind']; have h2 := ih _ _ hI'; rw [Nat.succ_mul]; omega
    obtain ⟨hstF, _, hokF, hkeepF, hcovF, _⟩ :=
      iterate_invariant_of segScan1Step envS InvS
        (fun rem st t hI => (hstepS rem st t hI).2.2.2) hinitS
    exact ⟨hsS, hvS, hmcS _ _ _ hinitS, hstF, hokF, hkeepF, hcovF rfl⟩
  -- Step 2: outer range-scan loop over all `cnt` canonical `WMRange`s in `g1.bBuf`
  let InvR : ℕ → ℕ × Hit2 → Memory.State → Prop := fun rem st t =>
    t = s1 ∧ st.1 + rem = cnt ∧ HitOk st.2 ∧
    (∀ k < st.1,
      let r := readWMRange s1.mem g1.bBuf k
      ∀ pos, r.sp ≤ pos → pos < r.ep →
        q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos → st.2.found = 1)
  have hstepR : ∀ rem st t, InvR (rem + 1) st t →
      RangeScan1Safe w ((g1, q.ell), st) t ∧
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (rangeScan1Step ((g1, q.ell), st))) ∧
      memoryCost (rangeScan1Step ((g1, q.ell), st)) t ≤
        14 * g1.wm.L * g1.wm.L + 16 * g1.wm.L + 6 ∧
      InvR rem ((Memory.spec 0).clientResult t (rangeScan1Step ((g1, q.ell), st)))
               ((Memory.spec 0).clientState t (rangeScan1Step ((g1, q.ell), st))) := by
    intro rem ⟨k, hit⟩ t ⟨ht, hsum, hhit, hprev⟩
    subst ht
    dsimp only at hsum hhit hprev
    have hk_lt : k < cnt := by omega
    set r := readWMRange s1.mem g1.bBuf k
    have hr_mem : r ∈ wmRangeDecomp g1.wm.L S q.x1 q.x2 q.y1 q.y2 :=
      (hdecomp_mem r).mpr ⟨k, hk_lt, rfl⟩
    have hrv := hval_decomp r hr_mem
    have hep_pow : r.ep ≤ g1.powL := by have := hrv.ep_le; omega
    have hsp_pow : r.sp ≤ g1.powL := le_trans hrv.sp_le_ep hep_pow
    have hbase_fr : g1.bBuf + 4 * k + 3 < s1.frontier := by rw [hfrDec]; have := hv.hfr; omega
    have hbase_eq : g1.bBuf + (k + k) + (k + k) = g1.bBuf + 4 * k := by omega
    obtain ⟨hsSeg, hvSeg, hmcSeg, hstSeg, hokSeg, hkeepSeg, hcovSeg⟩ := hseg_spec r hr_mem hit hhit
    have hr_l : s1.mem (g1.bBuf + 4 * k) = r.level := rfl
    have hr_sp : s1.mem (g1.bBuf + 4 * k + 1) = r.sp := rfl
    have hr_ep : s1.mem (g1.bBuf + 4 * k + 2) = r.ep := rfl
    have hr_yp : s1.mem (g1.bBuf + 4 * k + 3) = r.yPrefix := rfl
    have hsafeR : RangeScan1Safe w ((g1, q.ell), (k, hit)) s1 := by
      dsimp only [RangeScan1Safe]
      rw [hr_l, hr_sp, hr_ep, hr_yp]
      refine ⟨hfit_fr.of_le (by rw [← hfrDec]; omega), hfit_2pow.of_le (by omega),
        hfit_2pow.of_le (by omega), hfit_fr.of_le (by have := hv.hfr; omega),
        hfit_fr.of_le (by have := hv.hfr; omega), ?_⟩
      exact hsSeg
    have hvhR : (Memory.spec w).ValidHistory s1
        ((Memory.spec w).clientHistory s1 (rangeScan1Step ((g1, q.ell), (k, hit)))) := by
      unfold rangeScan1Step; dsimp only; rw [hbase_eq]
      exact validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
        (validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_bind_step hvSeg (validHistory_pure w _ _)))))
    have hmcR : memoryCost (rangeScan1Step ((g1, q.ell), (k, hit))) s1 ≤
        14 * g1.wm.L * g1.wm.L + 16 * g1.wm.L + 6 := by
      unfold rangeScan1Step; dsimp only; rw [hbase_eq]
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_pure, hr_l, hr_sp, hr_ep, hr_yp]
      have hexp : (g1.wm.L + 1) * (14 * g1.wm.L + 2) =
          14 * g1.wm.L * g1.wm.L + 16 * g1.wm.L + 2 := by ring
      omega
    have hresR : (Memory.spec 0).clientResult s1 (rangeScan1Step ((g1, q.ell), (k, hit))) =
        (k + 1, ((Memory.spec 0).clientResult s1
          (iterate segScan1Step (g1, (r.level, (r.yPrefix, q.ell))) (g1.wm.L + 1)
            ((g1.powL + r.sp, g1.powL + r.ep), hit))).2) := by
      unfold rangeScan1Step; dsimp only; rw [hbase_eq]
      rw [clientResult_bind, clientState_read, clientResult_read,
        clientResult_bind, clientState_read, clientResult_read,
        clientResult_bind, clientState_read, clientResult_read,
        clientResult_bind, clientState_read, clientResult_read,
        clientResult_bind, clientResult_pure]
      rfl
    refine ⟨hsafeR, hvhR, hmcR, ?_⟩
    rw [clientState_rangeScan1Step, hresR]; dsimp only [InvR]
    refine ⟨rfl, by omega, hokSeg, fun k' hk' pos hp1 hp2 hge => ?_⟩
    by_cases hkk : k' = k
    · subst hkk; exact hcovSeg ⟨pos, hp1, hp2, hge⟩
    · have hf0 := hprev k' (by omega) pos hp1 hp2 hge
      rw [hkeepSeg hf0]; exact hf0
  have hinitR : InvR cnt (0, ⟨0, 0, 0, 0⟩) s1 :=
    ⟨rfl, Nat.zero_add _, ⟨Or.inl rfl, fun h => by cases h⟩, fun _ h => by omega⟩
  have hsR := iterationSafe_of_stepInv rangeScan1Step RangeScan1Safe w (g1, q.ell) InvR
    (fun rem st t hI => let h := hstepR rem st t hI; ⟨h.1, h.2.2.2⟩) hinitR
  have hvR := validHistory_iterate_wm rangeScan1Step w (g1, q.ell) InvR
    (fun rem st t hI => let h := hstepR rem st t hI; ⟨h.2.1, h.2.2.2⟩)
    cnt (0, ⟨0, 0, 0, 0⟩) s1 hinitR
  have hmcR : ∀ rem st t, InvR rem st t →
      memoryCost (iterate rangeScan1Step (g1, q.ell) rem st) t ≤
        rem * (14 * g1.wm.L * g1.wm.L + 16 * g1.wm.L + 6) := by
    intro rem; induction rem with
    | zero => intro _ _ _; simp [iterate]
    | succ rem ih =>
      intro st t hI; obtain ⟨_, _, hmc1, hI'⟩ := hstepR rem st t hI
      change memoryCost (rangeScan1Step ((g1, q.ell), st) >>=
        iterate rangeScan1Step (g1, q.ell) rem) t ≤ _
      rw [memoryCost_bind']; have h2 := ih _ _ hI'; rw [Nat.succ_mul]; omega
  obtain ⟨hstScanF, hkScanF, hokScanF, hallScanF⟩ :=
    iterate_invariant_of rangeScan1Step (g1, q.ell) InvR
      (fun rem st t hI => (hstepR rem st t hI).2.2.2) hinitR
  set resScan := (Memory.spec 0).clientResult s1
    (iterate rangeScan1Step (g1, q.ell) cnt (0, ⟨0, 0, 0, 0⟩))
  set hit := resScan.2
  have hk_end : resScan.1 = cnt := by simpa only [Nat.add_zero] using hkScanF
  rw [hk_end] at hallScanF
  -- Step 3: decode witness if `hit.found = 1`
  have hhit_track : hit.found = 1 →
      WMTrackDownSafe w (g1.wm, (hit.hitLvl, hit.hitPos)) s1 ∧
      (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
        (wmTrackDownProg (g1.wm, (hit.hitLvl, hit.hitPos)))) ∧
      memoryCost (wmTrackDownProg (g1.wm, (hit.hitLvl, hit.hitPos))) s1 ≤ 6 * g1.wm.L ∧
      hit.hitLvl ≤ g1.wm.L ∧
      let tr := (Memory.spec 0).clientResult s1 (wmTrackDownProg (g1.wm, (hit.hitLvl, hit.hitPos)))
      let yVal := (hit.hitPref <<< (g1.wm.L - hit.hitLvl)) + tr.2
      Fits w yVal ∧
      ∃ (j : ℕ) (hj : j < S.length), q.x1 ≤ j ∧ j < q.x2 ∧ S[j] = yVal ∧
        q.y1 ≤ yVal ∧ yVal < q.y2 ∧ q.ell ≤ D j := by
    intro hf1
    obtain ⟨r, hr_mem, hrl, hrp, hpos1, hpos2, hval_ge⟩ := hokScanF.2 hf1
    have hrv := hval_decomp r hr_mem
    have hpos_lt : hit.hitPos < S.length := lt_of_lt_of_le hpos2 hrv.ep_le
    obtain ⟨hsT, hvT, hmcT, _, hresT⟩ := wmTrackDownProg_spec (l := hit.hitLvl) (pos := hit.hitPos)
      g1.wm S s1 hv1.hWM (by rw [hrl]; exact hrv.level_le) (by rw [← hn_eq]; exact hpos_lt)
      (hfrDec.symm ▸ hfit_fr) hfit_pow hfit1
    obtain ⟨_, _, htr_mod⟩ := wmTrackDown_spec g1.wm.L S hrv.level_le hpos_lt
    have hpos_lvl : hit.hitPos < (wmLevel g1.wm.L S r.level).length := by
      rw [length_wmLevel]; exact hpos_lt
    set pt := (wmLevel g1.wm.L S r.level)[hit.hitPos]'hpos_lvl
    have hpt_slice : pt ∈ ((wmLevel g1.wm.L S r.level).drop r.sp).take (r.ep - r.sp) := by
      rw [List.mem_iff_getElem]
      have hlen_sl : (((wmLevel g1.wm.L S r.level).drop r.sp).take (r.ep - r.sp)).length =
          r.ep - r.sp := by
        rw [List.length_take, List.length_drop, length_wmLevel]; have := hrv.ep_le; omega
      refine ⟨hit.hitPos - r.sp, by omega, ?_⟩
      rw [List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [hrv.slice_eq, List.mem_filter] at hpt_slice
    obtain ⟨hpt_lvl0, hpt_pref⟩ := hpt_slice
    rw [decide_eq_true_iff] at hpt_pref
    rw [List.mem_iff_getElem] at hpt_lvl0
    obtain ⟨idx, hidx_lt, hpt_eq0⟩ := hpt_lvl0
    have hlen0 : (((wmLevel g1.wm.L S 0).drop q.x1).take (q.x2 - q.x1)).length = q.x2 - q.x1 := by
      rw [List.length_take, List.length_drop, length_wmLevel]; omega
    have hj_lt : q.x1 + idx < S.length := by omega
    have hpt_pair : pt = (q.x1 + idx, S[q.x1 + idx]'hj_lt) := by
      rw [← hpt_eq0, List.getElem_take, List.getElem_drop]
      exact wmLevel_zero_getElem g1.wm.L S hj_lt
    have hj_eq : pt.1 = q.x1 + idx := congrArg Prod.fst hpt_pair
    have hy_eq : pt.2 = S[q.x1 + idx]'hj_lt := congrArg Prod.snd hpt_pair
    have hget_some : (wmLevel g1.wm.L S r.level)[hit.hitPos]? =
        some (q.x1 + idx, S[q.x1 + idx]'hj_lt) := by
      rw [List.getElem?_eq_getElem hpos_lvl, ← hpt_pair]
    have hbox := (hcov_decomp (q.x1 + idx) hj_lt).mpr
      ⟨r, hr_mem, hit.hitPos, hpos1, hpos2, hget_some, by rw [← hy_eq]; exact hpt_pref⟩
    have hyVal_eq : (hit.hitPref <<< (g1.wm.L - hit.hitLvl)) +
        ((Memory.spec 0).clientResult s1 (wmTrackDownProg (g1.wm, (hit.hitLvl, hit.hitPos)))).2 =
        S[q.x1 + idx]'hj_lt := by
      rw [hresT, hrl, hrp, htr_mod, Nat.shiftLeft_eq]
      change r.yPrefix * 2 ^ (g1.wm.L - r.level) + pt.2 % 2 ^ (g1.wm.L - r.level) = _
      rw [← hpt_pref, Nat.mul_comm, Nat.div_add_mod, hy_eq]
    have hD_ge : q.ell ≤ D (q.x1 + idx) := by
      rw [geomVal_of_lt hpos_lt] at hval_ge
      change q.ell + 1 ≤ D pt.1 + 1 at hval_ge
      rw [hj_eq] at hval_ge; omega
    have hSj_lt : S[q.x1 + idx]'hj_lt < 2 ^ g1.wm.L := hv.hWM.hS_lt _ (List.getElem_mem hj_lt)
    refine ⟨hsT, hvT, by omega, by rw [hrl]; exact hrv.level_le,
      by rw [hyVal_eq]; exact hfit_pow.of_le (le_of_lt hSj_lt),
      q.x1 + idx, hj_lt, hbox.1, hbox.2.1, hyVal_eq.symm,
      by rw [hyVal_eq]; exact hbox.2.2.1, by rw [hyVal_eq]; exact hbox.2.2.2, hD_ge⟩
  have hst_all : (Memory.spec 0).clientState s₀ (query5Sided1Prog (g1, q)) = s1 := by
    unfold query5Sided1Prog; dsimp only
    rw [clientState_bind, clientState_bind, hstScanF]
    split_ifs with hf1
    · rw [clientState_bind, clientState_wmTrackDownProg, clientState_pure]
    · rw [clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (query5Sided1Prog (g1, q)) =
      if hit.found = 1 then
        (1, (hit.hitPref <<< (g1.wm.L - hit.hitLvl)) +
          ((Memory.spec 0).clientResult s1 (wmTrackDownProg (g1.wm, (hit.hitLvl, hit.hitPos)))).2)
      else (0, 0) := by
    unfold query5Sided1Prog; dsimp only
    rw [clientResult_bind, clientResult_bind, hstScanF]
    split_ifs with hf1
    · rw [clientResult_bind, clientResult_pure]
    · rw [clientResult_pure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hfit0, hfit1, hcnt_le, hsDec, hsR, fun hf1 => ?_⟩
    obtain ⟨hsT, _, _, hleT, hfitY, _⟩ := hhit_track hf1
    exact ⟨hsT, hleT, hfitY⟩
  · unfold query5Sided1Prog; dsimp only
    refine validHistory_bind_step hvDec (validHistory_bind_step hvR ?_)
    rw [hstScanF]
    exact validHistory_ite
      (fun hf1 => validHistory_bind_step (hhit_track hf1).2.1 (validHistory_pure w _ _))
      (fun _ => validHistory_pure w _ _)
  · unfold query5Sided1Prog; dsimp only
    rw [memoryCost_bind', memoryCost_bind', hstScanF]
    have hmc_scan := hmcR cnt (0, ⟨0, 0, 0, 0⟩) s1 hinitR
    have hmc_scan' : cnt * (14 * g1.wm.L * g1.wm.L + 16 * g1.wm.L + 6) ≤
        28 * g1.wm.L * g1.wm.L * g1.wm.L + 32 * g1.wm.L * g1.wm.L + 12 * g1.wm.L := by
      calc cnt * (14 * g1.wm.L * g1.wm.L + 16 * g1.wm.L + 6)
            ≤ (2 * g1.wm.L) * (14 * g1.wm.L * g1.wm.L + 16 * g1.wm.L + 6) :=
              Nat.mul_le_mul_right _ hcnt_le
        _ = 28 * g1.wm.L * g1.wm.L * g1.wm.L + 32 * g1.wm.L * g1.wm.L + 12 * g1.wm.L := by ring
    have hmc_tail : memoryCost
        (if hit.found = 1 then do
          let tr ← wmTrackDownProg (g1.wm, (hit.hitLvl, hit.hitPos))
          pure (1, (hit.hitPref <<< (g1.wm.L - hit.hitLvl)) + tr.2)
         else pure (0, 0)) s1 ≤ 6 * g1.wm.L := by
      split_ifs with hf1
      · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact (hhit_track hf1).2.2.1
      · rw [memoryCost_pure]; exact Nat.zero_le _
    exact le_trans (Nat.add_le_add hmcDec
      (Nat.add_le_add (le_trans hmc_scan hmc_scan') hmc_tail)) (by omega)
  · rw [hst_all, hfrDec]
  · intro a ha; rw [hst_all]; exact hframeDec a ha
  · rw [hst_all]; exact hv1
  · rw [hres_all]; split_ifs <;> simp
  · intro h1; rw [hres_all] at h1 ⊢
    split_ifs at h1 ⊢ with hf1
    exact (hhit_track hf1).2.2.2.2.2
  · rintro ⟨j, hj, hxj1, hxj2, hyj1, hyj2, hDj⟩
    obtain ⟨r, hr_mem, pos, hp1, hp2, hget, _⟩ :=
      (hcov_decomp j hj).mp ⟨hxj1, hxj2, hyj1, hyj2⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := (hdecomp_mem r).mp hr_mem
    have hrv := hval_decomp r hr_mem
    have hpos_lt : pos < S.length := lt_of_lt_of_le hp2 hrv.ep_le
    have hpos_lvl : pos < (wmLevel g1.wm.L S r.level).length := by
      rw [length_wmLevel]; exact hpos_lt
    rw [List.getElem?_eq_getElem hpos_lvl, Option.some.injEq] at hget
    have hval_pos : q.ell + 1 ≤ geomVal g1.wm.L S D r.level pos := by
      rw [geomVal_of_lt hpos_lt, hget]; dsimp only; omega
    have hf1 : hit.found = 1 := hallScanF k hk_lt pos (hk_eq.symm ▸ hp1) (hk_eq.symm ▸ hp2)
      (hk_eq.symm ▸ hval_pos)
    rw [hres_all, ite_eq_left hf1]

end Papers.arxiv_2403_09893
