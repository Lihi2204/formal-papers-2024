module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10546.IntervalDisjointness
import Mathlib.Tactic.Ring

/-!
# Simulation Invariant for `Inc[a,b]-DecNZ[c,d]-PZ` Soundness (Theorem 2.5)

This module defines the step-simulation invariant `IvSimInv` and proves its vector preservation
lemmas (`ivVecOk_*` and `ivSimInv_init`), factored out from `IntervalSoundness` to stay well
within the module line limit.
-/

public section

namespace Papers.arxiv_2405_10546

section IntervalInvariant

/-- Sub-phase within an edge-duplicator step (`preG`, `atG`, `postG`). -/
inductive IvStage : Type
  | preG
  | atG
  | postG
  deriving DecidableEq

/-- Whether an `IvStage` is `postG`. -/
@[expose] def IvStage.isPost : IvStage → Bool
  | .postG => true
  | _ => false

/-- Definitional equation for `IvStage.isPost`. -/
theorem IvStage.isPost_eq (s : IvStage) :
    s.isPost = match s with | .postG => true | _ => false := by
  cases s <;> rfl

/-- Interval invariant on `(g0, g1)` tracking simulated counter `q` through `pos` duplicator
steps (`max(G_0) ≤ a*b*c*d*q ≤ min(G_1)`). -/
@[expose] def ivBoundsOk (a b c d : ℕ) (q g0 g1 pos : ℕ) (isInc isPost : Bool) : Prop :=
  let M0I := a * c * d
  let M0D := a * b * d
  let mI := M0I + b * c * d
  let sc := a * b * c * d
  if isInc then
    let eff := if isPost then pos + 1 else pos
    if eff ≤ M0I then g0 ≤ sc * q + eff * b ∧ sc * q ≤ g1
    else g0 ≤ sc * (q + 1) ∧ sc * q + (eff - M0I) * a ≤ g1
  else
    let eff := (if isPost then pos + 1 else pos) - mI
    if eff = 0 then g0 ≤ sc * q ∧ sc * q ≤ g1
    else if eff ≤ M0D then 1 ≤ q ∧ g0 ≤ sc * q - eff * c ∧ sc * q ≤ g1
    else 1 ≤ q ∧ g0 ≤ sc * (q - 1) ∧ sc * q - (eff - M0D) * d ≤ g1

/-- Definitional equation for `ivBoundsOk`. -/
theorem ivBoundsOk_eq (a b c d q g0 g1 pos : ℕ) (isInc isPost : Bool) :
    ivBoundsOk a b c d q g0 g1 pos isInc isPost =
      let M0I := a * c * d
      let M0D := a * b * d
      let mI := M0I + b * c * d
      let sc := a * b * c * d
      if isInc then
        let eff := if isPost then pos + 1 else pos
        if eff ≤ M0I then g0 ≤ sc * q + eff * b ∧ sc * q ≤ g1
        else g0 ≤ sc * (q + 1) ∧ sc * q + (eff - M0I) * a ≤ g1
      else
        let eff := (if isPost then pos + 1 else pos) - mI
        if eff = 0 then g0 ≤ sc * q ∧ sc * q ≤ g1
        else if eff ≤ M0D then 1 ≤ q ∧ g0 ≤ sc * q - eff * c ∧ sc * q ≤ g1
        else 1 ≤ q ∧ g0 ≤ sc * (q - 1) ∧ sc * q - (eff - M0D) * d ≤ g1 := rfl

/-- State-vector invariant for the interval reduction relating compiled counters `s` to abstract
counters `s0`. -/
@[expose] def IvVecOk (a b c d : ℕ) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (s0 s : List ℕ) (actK : Option ℕ) (actPos : ℕ) (isInc isPost : Bool) : Prop :=
  let M := a * c * d + b * c * d + (a * b * d + a * b * c)
  let blk := 4 + 3 * M
  let sc := a * b * c * d
  s0.length = prob.system.gadgets.length ∧
  s.length = blk * prob.system.gadgets.length ∧
  ∀ j < prob.system.gadgets.length,
    s[blk * j + 2]? = some 0 ∧
    s[blk * j + 3]? = some 0 ∧
    (∀ p < M,
      (if actK = some j ∧ p = actPos then True
       else s[blk * j + (4 + 3 * p)]? = some 0) ∧
      s[blk * j + (4 + 3 * p + 1)]? = some 0 ∧
      s[blk * j + (4 + 3 * p + 2)]? = some 0) ∧
    ∃ g0 g1, s[blk * j]? = some g0 ∧ s[blk * j + 1]? = some g1 ∧
      if actK = some j then
        ivBoundsOk a b c d (s0.getD j 0) g0 g1 actPos isInc isPost
      else g0 ≤ sc * s0.getD j 0 ∧ sc * s0.getD j 0 ≤ g1

/-- Allowed agent locations inside step `pos` of simulated gadget `k` at phase `stg`. -/
@[expose] def IvStageLoc (a b c d st k pos : ℕ) : IvStage → ℕ → Prop
  | .preG, loc =>
      loc = ivStepIn a b c d st k pos ∨
      loc = ivOddId st k (20 + 12 * pos + 0) ∨
      loc = ivOddId st k (20 + 12 * pos + 5)
  | .atG, loc => loc = (ivStepShared a b c d st k pos).1
  | .postG, loc =>
      let M := a * c * d + b * c * d + (a * b * d + a * b * c)
      loc = (ivStepShared a b c d st k pos).2 ∨
      loc = ivOddId st k (20 + 12 * pos + 2) ∨
      loc = ivOddId st k (20 + 12 * pos + 3) ∨
      loc = ivOddId st k (20 + 12 * pos + 8) ∨
      (∃ pos' < M,
        (ivStepShared a b c d st k pos').2 = (ivStepShared a b c d st k pos).2 ∧
        loc = ivOddId st k (20 + 12 * pos' + 1))

/-- Definitional equation for `IvStageLoc`. -/
theorem IvStageLoc_eq (a b c d st k pos : ℕ) (stg : IvStage) (loc : ℕ) :
    IvStageLoc a b c d st k pos stg loc =
      match stg with
      | .preG =>
          loc = ivStepIn a b c d st k pos ∨
          loc = ivOddId st k (20 + 12 * pos + 0) ∨
          loc = ivOddId st k (20 + 12 * pos + 5)
      | .atG => loc = (ivStepShared a b c d st k pos).1
      | .postG =>
          let M := a * c * d + b * c * d + (a * b * d + a * b * c)
          loc = (ivStepShared a b c d st k pos).2 ∨
          loc = ivOddId st k (20 + 12 * pos + 2) ∨
          loc = ivOddId st k (20 + 12 * pos + 3) ∨
          loc = ivOddId st k (20 + 12 * pos + 8) ∨
          (∃ pos' < M,
            (ivStepShared a b c d st k pos').2 = (ivStepShared a b c d st k pos).2 ∧
            loc = ivOddId st k (20 + 12 * pos' + 1)) := by
  cases stg <;> rfl

/-- Inductive simulation invariant for soundness of the `Inc[a,b]-DecNZ[c,d]-PZ` reduction. -/
inductive IvSimInv (a b c d : ℕ) (prob : ReachProblem ℕ IncDecNZPZLoc) :
    SysConfig ℕ → Prop
  | idle (s0 s : List ℕ) (v : ℕ)
      (hr : SysReaches incDecNZPZ prob.system (prob.system.initConfig prob.start) ⟨s0, v⟩)
      (hvec : IvVecOk a b c d prob s0 s none 0 false false) :
      IvSimInv a b c d prob ⟨s, 2 * v⟩
  | pzMid (s0 s : List ℕ) (k : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc)
      (hk : k < prob.system.gadgets.length)
      (hgk : prob.system.gadgets[k]? = some g)
      (hzero : s0[k]? = some 0)
      (hr : SysReaches incDecNZPZ prob.system
        (prob.system.initConfig prob.start) ⟨s0, g.port .pzIn⟩)
      (hvec : IvVecOk a b c d prob s0 s none 0 false false) :
      IvSimInv a b c d prob
        ⟨s, ivOddId (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k 4⟩
  | inStep (s0 s : List ℕ) (k pos : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc)
      (isInc : Bool) (stg : IvStage) (loc : ℕ)
      (hk : k < prob.system.gadgets.length)
      (hgk : prob.system.gadgets[k]? = some g)
      (hpos : if isInc then pos < a * c * d + b * c * d
        else a * c * d + b * c * d ≤ pos ∧
          pos < a * c * d + b * c * d + (a * b * d + a * b * c))
      (hr : SysReaches incDecNZPZ prob.system (prob.system.initConfig prob.start)
        ⟨s0, if isInc then g.port .incIn else g.port .decNZIn⟩)
      (hvec : IvVecOk a b c d prob s0 s (some k) pos isInc stg.isPost)
      (hloc : IvStageLoc a b c d
        (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k pos stg loc) :
      IvSimInv a b c d prob ⟨s, loc⟩

theorem ivStageLoc_preG_ne_two_mul {a b c d k pos loc w : ℕ}
    (hl : IvStageLoc a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k pos .preG loc) :
    loc ≠ 2 * w := by
  rcases hl with rfl | rfl | rfl
  · exact ivStepIn_ne_two_mul
  · exact ivOddId_ne_two_mul _ _ _ _
  · exact ivOddId_ne_two_mul _ _ _ _

theorem ivStageLoc_preG_ne_core {a b c d k k' pos idx loc : ℕ}
    (hp : pos < a * c * d + b * c * d + (a * b * d + a * b * c))
    (h10 : idx ≠ 10) (h11 : idx ≠ 11) (hlt : idx < 20)
    (hl : IvStageLoc a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k pos .preG loc) :
    loc ≠ ivOddId (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k' idx := by
  rcases hl with rfl | rfl | rfl
  · exact ivStepIn_ne_core hp h10 h11 hlt rfl
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega

theorem ivStageLoc_preG_ne_stepOff {a b c d k k' pos pos' off loc : ℕ}
    (hp : pos < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hp' : pos' < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hoff : off < 12) (h0 : off ≠ 0) (h4 : off ≠ 4) (h5 : off ≠ 5)
    (hl : IvStageLoc a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k pos .preG loc) :
    loc ≠ ivOddId (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k'
      (20 + 12 * pos' + off) := by
  rcases hl with rfl | rfl | rfl
  · exact ivStepIn_ne_stepOff hp hp' hoff h4 rfl
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega

theorem ivStageLoc_postG_ne_two_mul {a b c d k pos loc w : ℕ}
    (hl : IvStageLoc a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k pos .postG loc) :
    loc ≠ 2 * w := by
  rcases hl with rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩
  · rcases ivStepShared_two_lt (a := a) (b := b) (c := c) (d := d) (st := 20 + 12 *
        (a * c * d + b * c * d + (a * b * d + a * b * c))) (k := k) (pos := pos) with
      h | h | h | h <;> · rw [h]; exact ivOddId_ne_two_mul _ _ _ _
  · exact ivOddId_ne_two_mul _ _ _ _
  · exact ivOddId_ne_two_mul _ _ _ _
  · exact ivOddId_ne_two_mul _ _ _ _
  · exact ivOddId_ne_two_mul _ _ _ _

theorem ivStageLoc_postG_ne_core {a b c d k k' pos idx loc : ℕ}
    (hp : pos < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hlt : idx < 20) (h1 : idx ≠ 1) (h3 : idx ≠ 3) (h7 : idx ≠ 7) (h9 : idx ≠ 9)
    (hl : IvStageLoc a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k pos .postG loc) :
    loc ≠ ivOddId (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k' idx := by
  rcases hl with rfl | rfl | rfl | rfl | ⟨pos₂, hp₂, _, rfl⟩
  · intro h
    rcases ivStepShared_two_lt (a := a) (b := b) (c := c) (d := d) (st := 20 + 12 *
        (a * c * d + b * c * d + (a * b * d + a * b * c))) (k := k) (pos := pos) with
      h0 | h0 | h0 | h0 <;>
    · rw [h0] at h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega

theorem ivStageLoc_postG_ne_stepIn {a b c d k k' pos pos' loc : ℕ}
    (hp : pos < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hp' : pos' < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hl : IvStageLoc a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k pos .postG loc) :
    loc ≠ ivStepIn a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k' pos' := by
  rcases hl with rfl | rfl | rfl | rfl | ⟨pos₂, hp₂, _, rfl⟩
  · exact ivStepShared_two_ne_ivStepIn hp' rfl
  · exact Ne.symm (ivStepIn_ne_stepOff hp' hp (by omega) (by omega) rfl)
  · exact Ne.symm (ivStepIn_ne_stepOff hp' hp (by omega) (by omega) rfl)
  · exact Ne.symm (ivStepIn_ne_stepOff hp' hp (by omega) (by omega) rfl)
  · exact Ne.symm (ivStepIn_ne_stepOff hp' hp₂ (by omega) (by omega) rfl)

theorem ivStageLoc_postG_ne_stepOff {a b c d k k' pos pos' off loc : ℕ}
    (hp : pos < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hp' : pos' < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hoff : off < 12) (h1 : off ≠ 1) (h2 : off ≠ 2) (h3 : off ≠ 3) (h8 : off ≠ 8)
    (hl : IvStageLoc a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k pos .postG loc) :
    loc ≠ ivOddId (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k'
      (20 + 12 * pos' + off) := by
  rcases hl with rfl | rfl | rfl | rfl | ⟨pos₂, hp₂, _, rfl⟩
  · exact (ivStepShared_ne_stepOff hp' hoff rfl).2
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  · intro h; have := (ivOddId_inj (by omega) (by omega) h).2; omega

private lemma ivVecOk_set_base {a b c d : ℕ} (prob : ReachProblem ℕ IncDecNZPZLoc)
    {s0 s : List ℕ} {k pos idx val : ℕ} {isInc isPost isPost' : Bool}
    (hvec : IvVecOk a b c d prob s0 s (some k) pos isInc isPost)
    (h2ne : ∀ j < prob.system.gadgets.length,
      idx ≠ (4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * j + 2)
    (h3ne : ∀ j < prob.system.gadgets.length,
      idx ≠ (4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * j + 3)
    (hDne : ∀ j < prob.system.gadgets.length,
      ∀ p < a * c * d + b * c * d + (a * b * d + a * b * c),
        ¬(k = j ∧ p = pos) →
        idx ≠ (4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * j + (4 + 3 * p))
    (hXne : ∀ j < prob.system.gadgets.length,
      ∀ p < a * c * d + b * c * d + (a * b * d + a * b * c),
        idx ≠ (4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * j + (4 + 3 * p + 1))
    (hYne : ∀ j < prob.system.gadgets.length,
      ∀ p < a * c * d + b * c * d + (a * b * d + a * b * c),
        idx ≠ (4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * j + (4 + 3 * p + 2))
    (hG : ∀ j < prob.system.gadgets.length, ∀ g0 g1 : ℕ,
      s[(4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * j]? = some g0 →
      s[(4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * j + 1]? = some g1 →
      (if some k = some j then
         ivBoundsOk a b c d (s0.getD j 0) g0 g1 pos isInc isPost
       else g0 ≤ (a * b * c * d) * s0.getD j 0 ∧ (a * b * c * d) * s0.getD j 0 ≤ g1) →
      ∃ g0' g1' : ℕ,
        (s.set idx val)[(4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * j]? =
          some g0' ∧
        (s.set idx val)[(4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * j + 1]? =
          some g1' ∧
        if some k = some j then
          ivBoundsOk a b c d (s0.getD j 0) g0' g1' pos isInc isPost'
        else g0' ≤ (a * b * c * d) * s0.getD j 0 ∧ (a * b * c * d) * s0.getD j 0 ≤ g1') :
    IvVecOk a b c d prob s0 (s.set idx val) (some k) pos isInc isPost' := by
  dsimp [IvVecOk] at hvec ⊢
  rcases hvec with ⟨hs0, hs, hblk⟩
  refine ⟨hs0, by simp [List.length_set, hs], ?_⟩
  intro j hj
  rcases hblk j hj with ⟨h2, h3, hDXY, g0, g1, hg0, hg1, hB⟩
  refine ⟨?_, ?_, ?_, hG j hj g0 g1 hg0 hg1 hB⟩
  · rw [List.getElem?_set_ne (h2ne j hj)]; exact h2
  · rw [List.getElem?_set_ne (h3ne j hj)]; exact h3
  · intro p hp'
    rcases hDXY p hp' with ⟨hD, hX, hY⟩
    refine ⟨?_, ?_, ?_⟩
    · by_cases hjp : k = j ∧ p = pos
      · simp [hjp]
      · simp only [Option.some.injEq, hjp, ↓reduceIte] at hD ⊢
        rw [List.getElem?_set_ne (hDne j hj p hp' hjp)]; exact hD
    · rw [List.getElem?_set_ne (hXne j hj p hp')]; exact hX
    · rw [List.getElem?_set_ne (hYne j hj p hp')]; exact hY

theorem ivVecOk_set_D_zero {a b c d : ℕ} (prob : ReachProblem ℕ IncDecNZPZLoc)
    {s0 s : List ℕ} {k pos : ℕ} {isInc isPost : Bool}
    (hp : pos < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hvec : IvVecOk a b c d prob s0 s (some k) pos isInc isPost) (dVal : ℕ) :
    IvVecOk a b c d prob s0
      (s.set ((4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * k +
        (4 + 3 * pos)) dVal)
      (some k) pos isInc isPost := by
  set M := a * c * d + b * c * d + (a * b * d + a * b * c)
  set blk := 4 + 3 * M
  have hoff : 4 + 3 * pos < blk := by dsimp [blk]; omega
  refine ivVecOk_set_base prob hvec
    (fun j _ => (blk_add_ne (by dsimp [blk]; omega) hoff (Or.inr (by omega))).symm)
    (fun j _ => (blk_add_ne (by dsimp [blk]; omega) hoff (Or.inr (by omega))).symm)
    (fun j _ p hp' hjp => (blk_add_ne (by dsimp [blk]; omega) hoff
      (if hjk : j = k then Or.inr fun he => hjp ⟨hjk.symm, by omega⟩ else Or.inl hjk)).symm)
    (fun j _ p hp' => (blk_add_ne (by dsimp [blk]; omega) hoff (Or.inr (by omega))).symm)
    (fun j _ p hp' => (blk_add_ne (by dsimp [blk]; omega) hoff (Or.inr (by omega))).symm)
    (fun j _ g0 g1 hg0 hg1 hB => ⟨g0, g1, ?_, ?_, hB⟩)
  · rw [List.getElem?_set_ne
      (by simpa using (blk_add_ne (off₁ := 0) (by dsimp [blk]; omega) hoff
        (Or.inr (by omega))).symm)]
    exact hg0
  · rw [List.getElem?_set_ne (blk_add_ne (by dsimp [blk]; omega) hoff (Or.inr (by omega))).symm]
    exact hg1

theorem ivVecOk_step_G0 {a b c d : ℕ} (prob : ReachProblem ℕ IncDecNZPZLoc)
    {s0 s : List ℕ} {k pos : ℕ} {isInc isPost : Bool}
    (hk : k < prob.system.gadgets.length)
    (hvec : IvVecOk a b c d prob s0 s (some k) pos isInc isPost) (g0' : ℕ)
    (hB' : ivBoundsOk a b c d (s0.getD k 0) g0'
      ((s[(4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * k + 1]?).getD 0)
      pos isInc true) :
    IvVecOk a b c d prob s0
      (s.set ((4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * k) g0')
      (some k) pos isInc true := by
  set M := a * c * d + b * c * d + (a * b * d + a * b * c)
  set blk := 4 + 3 * M
  have hb : 0 < blk := by dsimp [blk]; omega
  have hne : ∀ {off₁ : ℕ}, off₁ < blk → off₁ ≠ 0 → ∀ j : ℕ, blk * k ≠ blk * j + off₁ :=
    fun h1 hnz j => by
      simpa using (blk_add_ne (off₂ := 0) h1 hb (Or.inr hnz)).symm
  have hs : s.length = blk * prob.system.gadgets.length := hvec.2.1
  refine ivVecOk_set_base prob hvec
    (fun j _ => hne (by dsimp [blk]; omega) (by omega) j)
    (fun j _ => hne (by dsimp [blk]; omega) (by omega) j)
    (fun j _ p hp' _ => hne (by dsimp [blk]; omega) (by omega) j)
    (fun j _ p hp' => hne (by dsimp [blk]; omega) (by omega) j)
    (fun j _ p hp' => hne (by dsimp [blk]; omega) (by omega) j)
    (fun j _ g0 g1 hg0 hg1 hB => ?_)
  by_cases hjk : j = k
  · subst hjk
    refine ⟨g0', g1, ?_, ?_, ?_⟩
    · exact List.getElem?_set_self (by
        rw [hs]
        calc blk * j < blk * (j + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hb
          _ ≤ blk * prob.system.gadgets.length := Nat.mul_le_mul_left _ hk)
    · rw [List.getElem?_set_ne (by dsimp [blk, M]; omega)]; exact hg1
    · simp only [↓reduceIte]
      have hg1_d : (s[blk * j + 1]?).getD 0 = g1 := by rw [hg1]; rfl
      rw [← hg1_d]; exact hB'
  · refine ⟨g0, g1, ?_, ?_, ?_⟩
    · rw [List.getElem?_set_ne (by
        dsimp [blk, M]
        intro he
        exact hjk ((Nat.mul_left_cancel hb he).symm))]
      exact hg0
    · rw [List.getElem?_set_ne
        (by simpa using (blk_add_ne (off₂ := 0) (by dsimp [blk]; omega) hb (Or.inl hjk)).symm)]
      exact hg1
    · simp only [Option.some.injEq, Ne.symm hjk, ↓reduceIte] at hB ⊢; exact hB

theorem ivVecOk_step_G1 {a b c d : ℕ} (prob : ReachProblem ℕ IncDecNZPZLoc)
    {s0 s : List ℕ} {k pos : ℕ} {isInc isPost : Bool}
    (hk : k < prob.system.gadgets.length)
    (hvec : IvVecOk a b c d prob s0 s (some k) pos isInc isPost) (g1' : ℕ)
    (hB' : ivBoundsOk a b c d (s0.getD k 0)
      ((s[(4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * k]?).getD 0)
      g1' pos isInc true) :
    IvVecOk a b c d prob s0
      (s.set ((4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * k + 1) g1')
      (some k) pos isInc true := by
  set M := a * c * d + b * c * d + (a * b * d + a * b * c)
  set blk := 4 + 3 * M
  have h1 : 1 < blk := by dsimp [blk]; omega
  have hs : s.length = blk * prob.system.gadgets.length := hvec.2.1
  refine ivVecOk_set_base prob hvec
    (fun j _ => (blk_add_ne (by dsimp [blk]; omega) h1 (Or.inr (by omega))).symm)
    (fun j _ => (blk_add_ne (by dsimp [blk]; omega) h1 (Or.inr (by omega))).symm)
    (fun j _ p hp' _ => (blk_add_ne (by dsimp [blk]; omega) h1 (Or.inr (by omega))).symm)
    (fun j _ p hp' => (blk_add_ne (by dsimp [blk]; omega) h1 (Or.inr (by omega))).symm)
    (fun j _ p hp' => (blk_add_ne (by dsimp [blk]; omega) h1 (Or.inr (by omega))).symm)
    (fun j _ g0 g1 hg0 hg1 hB => ?_)
  by_cases hjk : j = k
  · subst hjk
    refine ⟨g0, g1', ?_, ?_, ?_⟩
    · rw [List.getElem?_set_ne (by dsimp [blk, M]; omega)]; exact hg0
    · exact List.getElem?_set_self (by
        rw [hs]
        have hlt : blk * j + 1 < blk * (j + 1) := by
          calc blk * j + 1 < blk * j + blk := Nat.add_lt_add_left h1 _
            _ = blk * (j + 1) := by ring
        exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ hk))
    · simp only [↓reduceIte]
      have hg0_d : (s[blk * j]?).getD 0 = g0 := by rw [hg0]; rfl
      rw [← hg0_d]; exact hB'
  · refine ⟨g0, g1, ?_, ?_, ?_⟩
    · rw [List.getElem?_set_ne
        (by simpa using (blk_add_ne (off₁ := 0) (by dsimp [blk]; omega) h1 (Or.inl hjk)).symm)]
      exact hg0
    · rw [List.getElem?_set_ne (blk_add_ne h1 h1 (Or.inl hjk)).symm]
      exact hg1
    · simp only [Option.some.injEq, Ne.symm hjk, ↓reduceIte] at hB ⊢; exact hB

theorem ivVecOk_advance_pos {a b c d : ℕ} (prob : ReachProblem ℕ IncDecNZPZLoc)
    {s0 s : List ℕ} {k pos : ℕ} {isInc : Bool}
    (hD_zero : s[(4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * k +
      (4 + 3 * pos)]? = some 0)
    (hvec : IvVecOk a b c d prob s0 s (some k) pos isInc true) :
    IvVecOk a b c d prob s0 s (some k) (pos + 1) isInc false := by
  dsimp [IvVecOk] at hvec ⊢
  rcases hvec with ⟨hs0, hs, hblk⟩
  refine ⟨hs0, hs, ?_⟩
  intro j hj
  rcases hblk j hj with ⟨h2, h3, hDXY, g0, g1, hg0, hg1, hB⟩
  refine ⟨h2, h3, ?_, g0, g1, hg0, hg1, ?_⟩
  · intro p hp'
    rcases hDXY p hp' with ⟨hD, hX, hY⟩
    refine ⟨?_, hX, hY⟩
    by_cases hc : k = j ∧ p = pos + 1
    · simp [hc]
    · simp only [Option.some.injEq, hc, ↓reduceIte]
      by_cases hjp : k = j ∧ p = pos
      · rw [← hjp.1, hjp.2]; exact hD_zero
      · simp only [Option.some.injEq, hjp, ↓reduceIte] at hD; exact hD
  · by_cases hjk : k = j
    · subst hjk
      simp only [↓reduceIte] at hB ⊢
      dsimp [ivBoundsOk] at hB ⊢
      cases isInc <;> exact hB
    · simp only [Option.some.injEq, hjk, ↓reduceIte] at hB ⊢; exact hB

theorem ivVecOk_exit_inc {a b c d : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (prob : ReachProblem ℕ IncDecNZPZLoc)
    {s0 s : List ℕ} {k : ℕ} (hk : k < prob.system.gadgets.length)
    (hD_zero : s[(4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * k +
      (4 + 3 * (a * c * d + b * c * d - 1))]? = some 0)
    (hvec : IvVecOk a b c d prob s0 s (some k) (a * c * d + b * c * d - 1) true true) :
    IvVecOk a b c d prob (s0.set k (s0.getD k 0 + 1)) s none 0 false false := by
  let M0I := a * c * d
  let M1I := b * c * d
  let mI := M0I + M1I
  let sc := a * b * c * d
  have hM0I : 0 < M0I := Nat.mul_pos (Nat.mul_pos ha hc) (by omega)
  have hM1I : 0 < M1I := Nat.mul_pos (Nat.mul_pos (by omega) hc) (by omega)
  rcases hvec with ⟨hs0, hs, hblk⟩
  refine ⟨by simp [List.length_set, hs0], hs, ?_⟩
  intro j hj
  rcases hblk j hj with ⟨h2, h3, hDXY, g0, g1, hg0, hg1, hB⟩
  refine ⟨h2, h3, ?_, g0, g1, hg0, hg1, ?_⟩
  · intro p hp'
    rcases hDXY p hp' with ⟨hD, hX, hY⟩
    refine ⟨?_, hX, hY⟩
    simp only [reduceCtorEq, false_and, ↓reduceIte]
    simp only [Option.some.injEq] at hD
    by_cases hjp : k = j ∧ p = mI - 1
    · rw [← hjp.1, hjp.2]; exact hD_zero
    · dsimp [mI, M0I, M1I] at hjp; simp only [hjp, ↓reduceIte] at hD; exact hD
  · simp only [reduceCtorEq, ↓reduceIte]
    simp only [Option.some.injEq] at hB
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte] at hB
      rw [list_getD_set_eq (by rw [hs0]; exact hk)]
      dsimp [ivBoundsOk] at hB
      have heq1 : mI - 1 + 1 = mI := by omega
      rw [heq1] at hB
      dsimp [mI, M0I, M1I] at hB
      simp only [show ¬ (a * c * d + b * c * d ≤ a * c * d) by omega, ↓reduceIte] at hB
      rw [show a * c * d + b * c * d - a * c * d = M1I by dsimp [M1I]; omega] at hB
      have hsc_id : sc * (s0.getD j 0 + 1) = sc * s0.getD j 0 + M1I * a := by
        simp [sc, M1I]; ring
      dsimp [sc] at hsc_id
      refine ⟨hB.1, ?_⟩
      rw [hsc_id]; exact hB.2
    · simp only [Ne.symm hjk, ↓reduceIte] at hB
      rw [list_getD_set_ne (Ne.symm hjk)]; exact hB

theorem ivVecOk_exit_decNZ {a b c d : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (prob : ReachProblem ℕ IncDecNZPZLoc)
    {s0 s : List ℕ} {k : ℕ} (hk : k < prob.system.gadgets.length)
    (hD_zero : s[(4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * k +
      (4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c) - 1))]? = some 0)
    (hvec : IvVecOk a b c d prob s0 s (some k)
      (a * c * d + b * c * d + (a * b * d + a * b * c) - 1) false true) :
    1 ≤ s0.getD k 0 ∧
      IvVecOk a b c d prob (s0.set k (s0.getD k 0 - 1)) s none 0 false false := by
  let M0I := a * c * d; let M1I := b * c * d; let mI := M0I + M1I
  let M0D := a * b * d; let M1D := a * b * c; let M := mI + (M0D + M1D); let sc := a * b * c * d
  have hM0D : 0 < M0D := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  have hM1D : 0 < M1D := Nat.mul_pos (Nat.mul_pos ha (by omega)) hc
  rcases hvec with ⟨hs0, hs, hblk⟩
  rcases (hblk k hk).2.2.2 with ⟨_, _, _, _, hBk⟩
  simp only [↓reduceIte] at hBk
  dsimp [ivBoundsOk] at hBk
  have heff : M - 1 + 1 - mI = M0D + M1D := by omega
  rw [heff] at hBk; dsimp [M0D, M1D] at hBk
  simp only [show ¬ (a * b * d + a * b * c = 0) by omega,
    show ¬ (a * b * d + a * b * c ≤ a * b * d) by omega, ↓reduceIte] at hBk
  refine ⟨hBk.1, by simp [List.length_set, hs0], hs, ?_⟩
  intro j hj
  rcases hblk j hj with ⟨h2, h3, hDXY, g0, g1, hg0, hg1, hB⟩
  refine ⟨h2, h3, ?_, g0, g1, hg0, hg1, ?_⟩
  · intro p hp'
    rcases hDXY p hp' with ⟨hD, hX, hY⟩
    refine ⟨?_, hX, hY⟩
    simp only [reduceCtorEq, false_and, ↓reduceIte]
    simp only [Option.some.injEq] at hD
    by_cases hjp : k = j ∧ p = M - 1
    · rw [← hjp.1, hjp.2]; exact hD_zero
    · dsimp [M, mI, M0I, M1I, M0D, M1D] at hjp
      simp only [hjp, ↓reduceIte] at hD; exact hD
  · simp only [reduceCtorEq, ↓reduceIte]
    simp only [Option.some.injEq] at hB
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte] at hB
      rw [list_getD_set_eq (by rw [hs0]; exact hk)]
      dsimp [ivBoundsOk] at hB
      rw [heff] at hB; dsimp [M0D, M1D] at hB
      simp only [show ¬ (a * b * d + a * b * c = 0) by omega,
        show ¬ (a * b * d + a * b * c ≤ a * b * d) by omega, ↓reduceIte] at hB
      have hsc_id : sc * (s0.getD j 0 - 1) = sc * s0.getD j 0 - M1D * d := by
        have hq : s0.getD j 0 = (s0.getD j 0 - 1) + 1 := by omega
        have hmd : M1D * d = sc := rfl
        conv_rhs => rw [hq, Nat.mul_add, Nat.mul_one, ← hmd, Nat.add_sub_cancel]
      dsimp [sc] at hsc_id
      refine ⟨hB.2.1, ?_⟩
      rw [hsc_id]
      rw [show a * b * d + a * b * c - a * b * d = M1D by dsimp [M1D]; omega] at hB; exact hB.2.2
    · simp only [Ne.symm hjk, ↓reduceIte] at hB
      rw [list_getD_set_ne (Ne.symm hjk)]; exact hB

theorem ivSimInv_init (a b c d : ℕ) (prob : ReachProblem ℕ IncDecNZPZLoc) :
    IvSimInv a b c d prob
      ((compileDecNZPZToInterval a b c d prob).system.initConfig (2 * prob.start)) := by
  set sys := (compileDecNZPZToInterval a b c d prob).system
  set M := a * c * d + b * c * d + (a * b * d + a * b * c)
  set st := 20 + 12 * M; set blk := 4 + 3 * M; set sc := a * b * c * d
  refine IvSimInv.idle (prob.system.initConfig prob.start).states
    (sys.initConfig (2 * prob.start)).states prob.start Relation.ReflTransGen.refl ?_
  dsimp [IvVecOk]
  have hsys_len : sys.gadgets.length = blk * prob.system.gadgets.length := by
    simp only [sys, compileDecNZPZToInterval_eq]
    rw [List.length_flatten, List.map_map]
    have aux : ∀ n : ℕ, ((List.range n).map (List.length ∘ fun k =>
        mkIvBlockGads a b c d k
          (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩))).sum = blk * n := by
      intro n; induction n with
      | zero => simp [blk]
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
          List.sum_singleton, Function.comp_apply]
        have hml : (mkIvBlockGads a b c d n
            (prob.system.gadgets[n]?.getD ⟨0, fun _ => 0⟩)).length = blk := by
          simp only [mkIvBlockGads_eq, mkIvCoreGads_eq, List.length_append, List.length_cons,
            List.length_nil]
          have ax : ∀ m g0, ((List.range m).map (mkIvStepGads a b c d st g0 n)).flatten.length =
              3 * m := by
            intro m g0; induction m with
            | zero => rfl
            | succ m ih =>
              rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
                List.map_singleton, List.flatten_singleton]; rfl
          dsimp [blk]; rw [ax M _]
        rw [hml]; dsimp [blk]; ring
    exact aux prob.system.gadgets.length
  refine ⟨by simp [System.initConfig_eq],
    by simp only [System.initConfig_eq, sys]; rw [List.length_map, hsys_len], ?_⟩
  intro j hj
  let g := prob.system.gadgets[j]
  have hgk : prob.system.gadgets[j]? = some g := List.getElem?_eq_getElem hj
  have hG0 := (compileIv_gadget_at a b c d prob (idx := blk * j)).2
    ⟨j, hj, g, hgk, Or.inl ⟨rfl, rfl⟩⟩
  have hG1 := (compileIv_gadget_at a b c d prob (idx := blk * j + 1)).2
    ⟨j, hj, g, hgk, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hZI := (compileIv_gadget_at a b c d prob (idx := blk * j + 2)).2
    ⟨j, hj, g, hgk, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hZD := (compileIv_gadget_at a b c d prob (idx := blk * j + 3)).2
    ⟨j, hj, g, hgk, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  refine ⟨?_, ?_, ?_, sc * g.init, sc * g.init, ?_, ?_, ?_⟩
  · simp only [System.initConfig_eq, sys]; rw [List.getElem?_map, hZI]; rfl
  · simp only [System.initConfig_eq, sys]; rw [List.getElem?_map, hZD]; rfl
  · intro p hp
    have hD := (compileIv_gadget_at a b c d prob (idx := blk * j + (4 + 3 * p))).2
      ⟨j, hj, g, hgk, Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)))⟩
    have hX := (compileIv_gadget_at a b c d prob (idx := blk * j + (4 + 3 * p + 1))).2
      ⟨j, hj, g, hgk, Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))⟩
    have hY := (compileIv_gadget_at a b c d prob (idx := blk * j + (4 + 3 * p + 2))).2
      ⟨j, hj, g, hgk, Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)))⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [System.initConfig_eq, sys]; rw [List.getElem?_map, hD]; rfl
    · simp only [System.initConfig_eq, sys]; rw [List.getElem?_map, hX]; rfl
    · simp only [System.initConfig_eq, sys]; rw [List.getElem?_map, hY]; rfl
  · simp only [System.initConfig_eq, sys]; rw [List.getElem?_map, hG0]; rfl
  · simp only [System.initConfig_eq, sys]; rw [List.getElem?_map, hG1]; rfl
  · have hq : (prob.system.initConfig prob.start).states.getD j 0 = g.init := by
      simp [System.initConfig_eq, List.getD_eq_getElem?_getD, hgk]
    rw [hq]; exact ⟨le_rfl, le_rfl⟩

end IntervalInvariant

end Papers.arxiv_2405_10546
