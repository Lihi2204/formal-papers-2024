module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_12199.GameDeterminacy

/-!
# Section 6 Local Recurrences and Measurability of Game Outcomes

Exact $\S 6.1$–$\S 6.2$ local recurrence relations (`genOutcome_eq_localGenRule`,
`bondOutcome_eq_localBondRule`) and measurability of game outcome fields on generalized and bond
percolation boards (`arXiv:2405.12199`).
-/

@[expose] public section

open Function MeasureTheory

namespace Papers.arxiv_2405_12199

/-- Pre-round-1 outcome on a generalized board (trap gives P1 win, target gives P2 win). -/
def genInitOutcome (ω : GenBoard) (v₀ : ℤ × ℤ) : Option EnvelopeState :=
  match (ω v₀).1 with | .trap => some .W | .target => some .L | .openSite => none

/-- Single-step termination check in round `t + 1` of the generalized game from `v` along `d`. -/
def genStepOutcome (ω : GenBoard) (t : ℕ) (v : ℤ × ℤ) (d : MoveDir) : Option EnvelopeState :=
  let v' := MoveDir.moveFrom v d
  if genEdgeAt ω v d = .trap ∨ (ω v').1 = .trap then some (if Even t then .L else .W)
  else if (ω v').1 = .target then some (if Even t then .W else .L) else none

/-- Outcome after `t` rounds of play on `GenBoard` (`none` if the game has not yet terminated). -/
def genPlayAt (ω : GenBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) :
    ℕ → Option EnvelopeState
  | 0 => genInitOutcome ω v₀
  | t + 1 => match genPlayAt ω v₀ σ₁ σ₂ t with
      | some s => some s | none => genStepOutcome ω t (playPath v₀ σ₁ σ₂ t) (playMove σ₁ σ₂ t)

/-- Payoff (`W`, `L`, or `D`) from Player 1's perspective for generalized game play `(σ₁, σ₂)`. -/
noncomputable def genGamePayoff (ω : GenBoard) (v₀ : ℤ × ℤ)
    (σ₁ σ₂ : List MoveDir → MoveDir) : EnvelopeState := by
  classical
  exact if ∃ t, genPlayAt ω v₀ σ₁ σ₂ t = some .W then .W
    else if ∃ t, genPlayAt ω v₀ σ₁ σ₂ t = some .L then .L else .D

/-- Player 1 has a winning strategy from `v₀` on generalized board `ω`. -/
def GenPlayer1Wins (ω : GenBoard) (v₀ : ℤ × ℤ) : Prop := ∃ σ₁, ∀ σ₂, genGamePayoff ω v₀ σ₁ σ₂ = .W
/-- Player 2 has a winning strategy from `v₀` on generalized board `ω`. -/
def GenPlayer2Wins (ω : GenBoard) (v₀ : ℤ × ℤ) : Prop := ∃ σ₂, ∀ σ₁, genGamePayoff ω v₀ σ₁ σ₂ = .L
/-- Neither player can force a win from `v₀` on generalized board `ω` (draw). -/
def GenIsDraw (ω : GenBoard) (v₀ : ℤ × ℤ) : Prop :=
  (∃ σ₁, ∀ σ₂, genGamePayoff ω v₀ σ₁ σ₂ ≠ .L) ∧ (∃ σ₂, ∀ σ₁, genGamePayoff ω v₀ σ₁ σ₂ ≠ .W)

/-- Single-step termination check in round `t + 1` of the bond game from `v` along `d`. -/
def bondStepOutcome (ω : BondBoard) (t : ℕ) (v : ℤ × ℤ) (d : MoveDir) : Option EnvelopeState :=
  match bondEdgeAt ω v d with
  | .trap => some (if Even t then .L else .W)
  | .target => some (if Even t then .W else .L) | .openSite => none

/-- Outcome after `t` rounds of play on `BondBoard` (`none` if the game has not yet terminated). -/
def bondPlayAt (ω : BondBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) :
    ℕ → Option EnvelopeState
  | 0 => none
  | t + 1 => match bondPlayAt ω v₀ σ₁ σ₂ t with
      | some s => some s | none => bondStepOutcome ω t (playPath v₀ σ₁ σ₂ t) (playMove σ₁ σ₂ t)

/-- Payoff (`W`, `L`, or `D`) from Player 1's perspective for bond game play `(σ₁, σ₂)`. -/
noncomputable def bondGamePayoff (ω : BondBoard) (v₀ : ℤ × ℤ)
    (σ₁ σ₂ : List MoveDir → MoveDir) : EnvelopeState := by
  classical
  exact if ∃ t, bondPlayAt ω v₀ σ₁ σ₂ t = some .W then .W
    else if ∃ t, bondPlayAt ω v₀ σ₁ σ₂ t = some .L then .L else .D

/-- Player 1 has a winning strategy from `v₀` on bond board `ω`. -/
def BondPlayer1Wins (ω : BondBoard) (v₀ : ℤ × ℤ) : Prop :=
  ∃ σ₁, ∀ σ₂, bondGamePayoff ω v₀ σ₁ σ₂ = .W
/-- Player 2 has a winning strategy from `v₀` on bond board `ω`. -/
def BondPlayer2Wins (ω : BondBoard) (v₀ : ℤ × ℤ) : Prop :=
  ∃ σ₂, ∀ σ₁, bondGamePayoff ω v₀ σ₁ σ₂ = .L
/-- Neither player can force a win from `v₀` on bond board `ω` (draw). -/
def BondIsDraw (ω : BondBoard) (v₀ : ℤ × ℤ) : Prop :=
  (∃ σ₁, ∀ σ₂, bondGamePayoff ω v₀ σ₁ σ₂ ≠ .L) ∧ (∃ σ₂, ∀ σ₁, bondGamePayoff ω v₀ σ₁ σ₂ ≠ .W)


/-- Edge transition outcome on a generalized board (`some .L` / `some .W` / `none`). -/
def genEdgeOut (ω : GenBoard) (v : ℤ × ℤ) (d : MoveDir) : Option EnvelopeState :=
  let v' := MoveDir.moveFrom v d
  if genEdgeAt ω v d = .trap ∨ (ω v').1 = .trap then some .L
  else if (ω v').1 = .target then some .W else none

private lemma genEdgeOut_ne_some_D (ω : GenBoard) (v : ℤ × ℤ) (d : MoveDir) :
    genEdgeOut ω v d ≠ some .D := by dsimp [genEdgeOut]; split_ifs <;> simp

private lemma genInitOutcome_ne_some_D (ω : GenBoard) (v : ℤ × ℤ) :
    genInitOutcome ω v ≠ some .D := by dsimp [genInitOutcome]; cases (ω v).1 <;> simp

private lemma genEdgeOut_compat (ω : GenBoard) (v : ℤ × ℤ) (d : MoveDir)
    (he : genEdgeOut ω v d = none) : genInitOutcome ω (MoveDir.moveFrom v d) = none := by
  dsimp [genEdgeOut] at he; split_ifs at he
  cases hs : (ω (MoveDir.moveFrom v d)).1 <;> simp_all [genInitOutcome]

private lemma genPlayAt_eq_gPlayAt (ω : GenBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir)
    (t : ℕ) : genPlayAt ω v₀ σ₁ σ₂ t = gPlayAt (genInitOutcome ω) (genEdgeOut ω) v₀ σ₁ σ₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [genPlayAt, gPlayAt_succ, ih]
    cases gPlayAt (genInitOutcome ω) (genEdgeOut ω) v₀ σ₁ σ₂ t with
    | some _ => rfl
    | none =>
      dsimp [genStepOutcome, genEdgeOut]; by_cases Even t <;> split_ifs <;> simp [swapEnv_def]

/-- Edge transition outcome on a bond board (`some .L` / `some .W` / `none`). -/
def bondEdgeOut (ω : BondBoard) (v : ℤ × ℤ) (d : MoveDir) : Option EnvelopeState :=
  match bondEdgeAt ω v d with | .trap => some .L | .target => some .W | .openSite => none

private lemma bondEdgeOut_ne_some_D (ω : BondBoard) (v : ℤ × ℤ) (d : MoveDir) :
    bondEdgeOut ω v d ≠ some .D := by dsimp [bondEdgeOut]; cases bondEdgeAt ω v d <;> simp

private lemma bondPlayAt_eq_gPlayAt (ω : BondBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir)
    (t : ℕ) :
    bondPlayAt ω v₀ σ₁ σ₂ t =
      gPlayAt (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω) v₀ σ₁ σ₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [bondPlayAt, gPlayAt_succ, ih]
    cases gPlayAt (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω) v₀ σ₁ σ₂ t with
    | some _ => rfl
    | none =>
      dsimp [bondStepOutcome, bondEdgeOut]
      cases bondEdgeAt ω (playPath v₀ σ₁ σ₂ t) (playMove σ₁ σ₂ t) <;>
        by_cases ht : Even t <;> simp [ht, swapEnv_def]

private lemma genGamePayoff_eq_eval (ω : GenBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) :
    genGamePayoff ω v₀ σ₁ σ₂ =
      evalPayoff (gPlayAt (genInitOutcome ω) (genEdgeOut ω) v₀ σ₁ σ₂) := by
  classical
  simp only [genGamePayoff, evalPayoff_def, genPlayAt_eq_gPlayAt]

private lemma bondGamePayoff_eq_eval (ω : BondBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) :
    bondGamePayoff ω v₀ σ₁ σ₂ =
      evalPayoff (gPlayAt (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω) v₀ σ₁ σ₂) := by
  classical
  simp only [bondGamePayoff, evalPayoff_def, bondPlayAt_eq_gPlayAt]

lemma genGamePayoff_eq_W_iff (ω : GenBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) :
    genGamePayoff ω v₀ σ₁ σ₂ = .W ↔ ∃ t, genPlayAt ω v₀ σ₁ σ₂ t = some .W := by
  simp_rw [genGamePayoff_eq_eval, evalPayoff_eq_W_iff, genPlayAt_eq_gPlayAt]

lemma genGamePayoff_eq_L_iff (ω : GenBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) :
    genGamePayoff ω v₀ σ₁ σ₂ = .L ↔ ∃ t, genPlayAt ω v₀ σ₁ σ₂ t = some .L := by
  simp_rw [genGamePayoff_eq_eval, evalPayoff_eq_L_iff gPlayAt_mono_some, genPlayAt_eq_gPlayAt]

lemma genGamePayoff_eq_D_iff (ω : GenBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) :
    genGamePayoff ω v₀ σ₁ σ₂ = .D ↔ ∀ t, genPlayAt ω v₀ σ₁ σ₂ t = none := by
  simp_rw [genGamePayoff_eq_eval, evalPayoff_eq_D_iff
    (gPlayAt_ne_some_D (genInitOutcome_ne_some_D ω) (genEdgeOut_ne_some_D ω) v₀ σ₁ σ₂)
    gPlayAt_mono_some, genPlayAt_eq_gPlayAt]

lemma bondGamePayoff_eq_W_iff (ω : BondBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) :
    bondGamePayoff ω v₀ σ₁ σ₂ = .W ↔ ∃ t, bondPlayAt ω v₀ σ₁ σ₂ t = some .W := by
  simp_rw [bondGamePayoff_eq_eval, evalPayoff_eq_W_iff, bondPlayAt_eq_gPlayAt]

lemma bondGamePayoff_eq_L_iff (ω : BondBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) :
    bondGamePayoff ω v₀ σ₁ σ₂ = .L ↔ ∃ t, bondPlayAt ω v₀ σ₁ σ₂ t = some .L := by
  simp_rw [bondGamePayoff_eq_eval, evalPayoff_eq_L_iff gPlayAt_mono_some, bondPlayAt_eq_gPlayAt]

lemma bondGamePayoff_eq_D_iff (ω : BondBoard) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) :
    bondGamePayoff ω v₀ σ₁ σ₂ = .D ↔ ∀ t, bondPlayAt ω v₀ σ₁ σ₂ t = none := by
  have hne := gPlayAt_ne_some_D (I := fun _ ↦ (none : Option EnvelopeState)) (fun _ ↦ by simp)
    (bondEdgeOut_ne_some_D ω) v₀ σ₁ σ₂
  simp_rw [bondGamePayoff_eq_eval, evalPayoff_eq_D_iff hne gPlayAt_mono_some, bondPlayAt_eq_gPlayAt]

/-- Player 1 can force a win within `≤ n` moves from `v` on generalized board `ω`. -/
def genWinBy (ω : GenBoard) (v : ℤ × ℤ) (n : ℕ) : Prop :=
  latticeWinBy (genInitOutcome ω) (genEdgeOut ω) v n

/-- Player 2 can force a win within `≤ n` moves from `v` on generalized board `ω`. -/
def genLoseBy (ω : GenBoard) (v : ℤ × ℤ) (n : ℕ) : Prop :=
  latticeLoseBy (genInitOutcome ω) (genEdgeOut ω) v n

private lemma genWinLose_of_site (ω : GenBoard) (v : ℤ × ℤ) (n : ℕ) :
    ((ω v).1 = .trap → genWinBy ω v n ∧ ¬ genLoseBy ω v n) ∧
      ((ω v).1 = .target → genLoseBy ω v n ∧ ¬ genWinBy ω v n) := by
  cases n with
  | zero => exact ⟨fun h ↦ ⟨by simp [genWinBy, latticeWinBy_zero, genInitOutcome, h],
        by simp [genLoseBy, latticeLoseBy_zero, genInitOutcome, h]⟩,
      fun h ↦ ⟨by simp [genLoseBy, latticeLoseBy_zero, genInitOutcome, h],
        by simp [genWinBy, latticeWinBy_zero, genInitOutcome, h]⟩⟩
  | succ _ => exact ⟨fun h ↦ ⟨Or.inl (by simp [genInitOutcome, h]),
        by rintro (h' | ⟨h', _⟩) <;> simp [genInitOutcome, h] at h'⟩,
      fun h ↦ ⟨Or.inl (by simp [genInitOutcome, h]),
        by rintro (h' | ⟨h', _⟩) <;> simp [genInitOutcome, h] at h'⟩⟩

@[simp] lemma genWinBy_zero (ω : GenBoard) (v : ℤ × ℤ) : genWinBy ω v 0 ↔ (ω v).1 = .trap := by
  rw [genWinBy, latticeWinBy_zero]; dsimp [genInitOutcome]; cases (ω v).1 <;> simp

@[simp] lemma genLoseBy_zero (ω : GenBoard) (v : ℤ × ℤ) : genLoseBy ω v 0 ↔ (ω v).1 = .target := by
  rw [genLoseBy, latticeLoseBy_zero]; dsimp [genInitOutcome]; cases (ω v).1 <;> simp

lemma genWinBy_succ (ω : GenBoard) (v : ℤ × ℤ) (n : ℕ) :
    genWinBy ω v (n + 1) ↔ (ω v).1 = .trap ∨ ((ω v).1 = .openSite ∧
      (((ω v).2.1 = .openEdge ∧ genLoseBy ω (v.1 + 1, v.2) n) ∨
        ((ω v).2.2 = .openEdge ∧ genLoseBy ω (v.1, v.2 + 1) n))) := by
  have hd : ∀ d, (genEdgeOut ω v d = some .W ∨
      (genEdgeOut ω v d = none ∧ latticeLoseBy (genInitOutcome ω) (genEdgeOut ω)
        (MoveDir.moveFrom v d) n)) ↔
      (genEdgeAt ω v d = .openEdge ∧ genLoseBy ω (MoveDir.moveFrom v d) n) := fun d ↦ by
    change _ ∨ (_ ∧ genLoseBy ω _ n) ↔ _
    dsimp [genEdgeOut]; cases genEdgeAt ω v d <;> cases hs : (ω (MoveDir.moveFrom v d)).1 <;>
      simp [hs, genWinLose_of_site ω (MoveDir.moveFrom v d) n]
  have hiW : genInitOutcome ω v = some .W ↔ (ω v).1 = .trap := by
    dsimp [genInitOutcome]; cases (ω v).1 <;> simp
  have hiN : genInitOutcome ω v = none ↔ (ω v).1 = .openSite := by
    dsimp [genInitOutcome]; cases (ω v).1 <;> simp
  change latticeWinBy (genInitOutcome ω) (genEdgeOut ω) v (n + 1) ↔ _
  simp only [latticeWinBy_succ, hiW, hiN, hd, exists_moveDir_iff, genEdgeAt_right, genEdgeAt_up,
    MoveDir.moveFrom_right, MoveDir.moveFrom_up]

lemma genLoseBy_succ (ω : GenBoard) (v : ℤ × ℤ) (n : ℕ) :
    genLoseBy ω v (n + 1) ↔ (ω v).1 = .target ∨ ((ω v).1 = .openSite ∧
      ((ω v).2.1 = .trap ∨ genWinBy ω (v.1 + 1, v.2) n) ∧
      ((ω v).2.2 = .trap ∨ genWinBy ω (v.1, v.2 + 1) n)) := by
  have hd : ∀ d, (genEdgeOut ω v d = some .L ∨
      (genEdgeOut ω v d = none ∧ latticeWinBy (genInitOutcome ω) (genEdgeOut ω)
        (MoveDir.moveFrom v d) n)) ↔
      (genEdgeAt ω v d = .trap ∨ genWinBy ω (MoveDir.moveFrom v d) n) := fun d ↦ by
    change _ ∨ (_ ∧ genWinBy ω _ n) ↔ _
    dsimp [genEdgeOut]; cases genEdgeAt ω v d <;> cases hs : (ω (MoveDir.moveFrom v d)).1 <;>
      simp [hs, genWinLose_of_site ω (MoveDir.moveFrom v d) n]
  have hiL : genInitOutcome ω v = some .L ↔ (ω v).1 = .target := by
    dsimp [genInitOutcome]; cases (ω v).1 <;> simp
  have hiN : genInitOutcome ω v = none ↔ (ω v).1 = .openSite := by
    dsimp [genInitOutcome]; cases (ω v).1 <;> simp
  change latticeLoseBy (genInitOutcome ω) (genEdgeOut ω) v (n + 1) ↔ _
  simp only [latticeLoseBy_succ, hiL, hiN, hd, forall_moveDir_iff, genEdgeAt_right, genEdgeAt_up,
    MoveDir.moveFrom_right, MoveDir.moveFrom_up]

lemma genWinBy_mono {ω : GenBoard} {v : ℤ × ℤ} {m n : ℕ} (hmn : m ≤ n)
    (hm : genWinBy ω v m) : genWinBy ω v n := gWinBy_mono hmn hm
lemma genLoseBy_mono {ω : GenBoard} {v : ℤ × ℤ} {m n : ℕ} (hmn : m ≤ n)
    (hm : genLoseBy ω v m) : genLoseBy ω v n := gLoseBy_mono hmn hm

theorem GenPlayer1Wins_iff_exists_genWinBy (ω : GenBoard) (v : ℤ × ℤ) :
    GenPlayer1Wins ω v ↔ ∃ n, genWinBy ω v n := by
  simp only [GenPlayer1Wins, genGamePayoff_eq_eval]
  exact gPlayer1Wins_iff_exists_gWinBy (genEdgeOut_ne_some_D ω) (genEdgeOut_compat ω) v

theorem GenPlayer2Wins_iff_exists_genLoseBy (ω : GenBoard) (v : ℤ × ℤ) :
    GenPlayer2Wins ω v ↔ ∃ n, genLoseBy ω v n := by
  simp only [GenPlayer2Wins, genGamePayoff_eq_eval]
  exact gPlayer2Wins_iff_exists_gLoseBy (genInitOutcome_ne_some_D ω)
    (genEdgeOut_ne_some_D ω) (genEdgeOut_compat ω) v

theorem GenIsDraw_iff (ω : GenBoard) (v : ℤ × ℤ) :
    GenIsDraw ω v ↔ ¬ GenPlayer1Wins ω v ∧ ¬ GenPlayer2Wins ω v := by
  simp only [GenPlayer1Wins, GenPlayer2Wins, GenIsDraw, genGamePayoff_eq_eval]
  exact gIsDraw_iff (genInitOutcome_ne_some_D ω) (genEdgeOut_ne_some_D ω) (genEdgeOut_compat ω) v

lemma not_genPlayer1Wins_and_player2Wins (ω : GenBoard) (v : ℤ × ℤ) :
    ¬ (GenPlayer1Wins ω v ∧ GenPlayer2Wins ω v) := by
  rintro ⟨⟨σ₁, h₁⟩, ⟨σ₂, h₂⟩⟩; have hw := h₁ σ₂; have hl := h₂ σ₁; rw [hw] at hl; cases hl

lemma genWinLose_not_both (ω : GenBoard) (v : ℤ × ℤ) (n : ℕ) :
    ¬ (genWinBy ω v n ∧ genLoseBy ω v n) := gWinLose_not_both (genEdgeOut_compat ω) v n

/-- Classification of vertex `v` on generalized board `ω` into `{W, D, L}` (§6.1). -/
noncomputable def genOutcome (ω : GenBoard) (v : ℤ × ℤ) : EnvelopeState := by
  classical
  exact if GenPlayer1Wins ω v then .W else if GenPlayer2Wins ω v then .L else .D

@[simp] lemma genOutcome_eq_W_iff (ω : GenBoard) (v : ℤ × ℤ) :
    genOutcome ω v = .W ↔ GenPlayer1Wins ω v := by
  classical
  dsimp [genOutcome]; split_ifs <;> simp_all

@[simp] lemma genOutcome_eq_L_iff (ω : GenBoard) (v : ℤ × ℤ) :
    genOutcome ω v = .L ↔ GenPlayer2Wins ω v := by
  classical
  dsimp [genOutcome]; split_ifs with h1 h2
  · exact ⟨fun h ↦ (by cases h),
      fun h2' ↦ absurd ⟨h1, h2'⟩ (not_genPlayer1Wins_and_player2Wins ω v)⟩
  · simp [h2]
  · simp [h2]

@[simp] lemma genOutcome_eq_D_iff (ω : GenBoard) (v : ℤ × ℤ) :
    genOutcome ω v = .D ↔ GenIsDraw ω v := by
  classical
  rw [GenIsDraw_iff]; dsimp [genOutcome]; split_ifs <;> simp_all

lemma genOutcome_eq_gOutcome (ω : GenBoard) (v : ℤ × ℤ) :
    genOutcome ω v = gOutcome (genInitOutcome ω) (genEdgeOut ω) v := by
  have h1 : genOutcome ω v = .W ↔ gOutcome (genInitOutcome ω) (genEdgeOut ω) v = .W := by
    rw [genOutcome_eq_W_iff, gOutcome_eq_W_iff, GenPlayer1Wins_iff_exists_genWinBy]; rfl
  have h2 : genOutcome ω v = .L ↔ gOutcome (genInitOutcome ω) (genEdgeOut ω) v = .L := by
    rw [genOutcome_eq_L_iff, gOutcome_eq_L_iff (genEdgeOut_compat ω),
      GenPlayer2Wins_iff_exists_genLoseBy]; rfl
  cases hx : genOutcome ω v <;>
    (cases hy : gOutcome (genInitOutcome ω) (genEdgeOut ω) v <;> simp_all)

/-- Local §6.1 deterministic recurrence update for generalized percolation games. -/
def localGenRule (lbl : GenLocalLabel) (a₀ a₁ : EnvelopeState) : EnvelopeState :=
  match lbl.1 with
  | .trap => .W | .target => .L
  | .openSite =>
      if (lbl.2.1 = .openEdge ∧ a₀ = .L) ∨ (lbl.2.2 = .openEdge ∧ a₁ = .L) then .W
      else if (lbl.2.1 = .openEdge ∧ a₀ = .D) ∨ (lbl.2.2 = .openEdge ∧ a₁ = .D) then .D else .L

lemma localGenRule_eq_W_iff (lbl : GenLocalLabel) (a₀ a₁ : EnvelopeState) :
    localGenRule lbl a₀ a₁ = .W ↔ lbl.1 = .trap ∨ (lbl.1 = .openSite ∧
      ((lbl.2.1 = .openEdge ∧ a₀ = .L) ∨ (lbl.2.2 = .openEdge ∧ a₁ = .L))) := by
  rcases lbl with ⟨s, e₀, e₁⟩
  cases s <;> cases e₀ <;> cases e₁ <;> cases a₀ <;> cases a₁ <;> decide

lemma localGenRule_eq_L_iff (lbl : GenLocalLabel) (a₀ a₁ : EnvelopeState) :
    localGenRule lbl a₀ a₁ = .L ↔ lbl.1 = .target ∨ (lbl.1 = .openSite ∧
      (lbl.2.1 = .trap ∨ a₀ = .W) ∧ (lbl.2.2 = .trap ∨ a₁ = .W)) := by
  rcases lbl with ⟨s, e₀, e₁⟩
  cases s <;> cases e₀ <;> cases e₁ <;> cases a₀ <;> cases a₁ <;> decide

/-- Exact §6.1 recurrence relation for `genOutcome` on generalized boards. -/
theorem genOutcome_eq_localGenRule (ω : GenBoard) (v : ℤ × ℤ) :
    genOutcome ω v =
      localGenRule (ω v) (genOutcome ω (v.1 + 1, v.2)) (genOutcome ω (v.1, v.2 + 1)) := by
  simp only [genOutcome_eq_gOutcome]
  have htrap : ∀ d, (ω (MoveDir.moveFrom v d)).1 = .trap →
      gOutcome (genInitOutcome ω) (genEdgeOut ω) (MoveDir.moveFrom v d) = .W := fun d h ↦
    (gOutcome_eq_W_iff _ _ _).2 ⟨0, (genWinLose_of_site ω _ 0).1 h |>.1⟩
  have htarg : ∀ d, (ω (MoveDir.moveFrom v d)).1 = .target →
      gOutcome (genInitOutcome ω) (genEdgeOut ω) (MoveDir.moveFrom v d) = .L := fun d h ↦
    (gOutcome_eq_L_iff (genEdgeOut_compat ω) _).2 ⟨0, (genWinLose_of_site ω _ 0).2 h |>.1⟩
  have hN : genInitOutcome ω v = none ↔ (ω v).1 = .openSite := by
    dsimp [genInitOutcome]; cases (ω v).1 <;> simp
  refine gOutcome_eq_local (genEdgeOut_compat ω) (fun u ↦ localGenRule (ω u)) v ?_ ?_
  · rw [localGenRule_eq_W_iff]
    have hI : genInitOutcome ω v = some .W ↔ (ω v).1 = .trap := by
      dsimp [genInitOutcome]; cases (ω v).1 <;> simp
    have hdir : ∀ d : MoveDir, (genEdgeOut ω v d = some .W ∨ (genEdgeOut ω v d = none ∧
          gOutcome (genInitOutcome ω) (genEdgeOut ω) (MoveDir.moveFrom v d) = .L)) ↔
        (genEdgeAt ω v d = .openEdge ∧
          gOutcome (genInitOutcome ω) (genEdgeOut ω) (MoveDir.moveFrom v d) = .L) := fun d ↦ by
      dsimp [genEdgeOut]; cases genEdgeAt ω v d <;> cases hs : (ω (MoveDir.moveFrom v d)).1 <;>
        simp [htrap d, htarg d, hs]
    have hR := hdir .right; have hU := hdir .up
    simp only [genEdgeAt_right, genEdgeAt_up, MoveDir.moveFrom_right, MoveDir.moveFrom_up] at hR hU
    rw [hI, hN, hR, hU]
  · rw [localGenRule_eq_L_iff]
    have hI : genInitOutcome ω v = some .L ↔ (ω v).1 = .target := by
      dsimp [genInitOutcome]; cases (ω v).1 <;> simp
    have hdir : ∀ d : MoveDir, (genEdgeOut ω v d = some .L ∨ (genEdgeOut ω v d = none ∧
          gOutcome (genInitOutcome ω) (genEdgeOut ω) (MoveDir.moveFrom v d) = .W)) ↔
        (genEdgeAt ω v d = .trap ∨
          gOutcome (genInitOutcome ω) (genEdgeOut ω) (MoveDir.moveFrom v d) = .W) := fun d ↦ by
      dsimp [genEdgeOut]; cases genEdgeAt ω v d <;> cases hs : (ω (MoveDir.moveFrom v d)).1 <;>
        simp [htrap d, htarg d, hs]
    have hR := hdir .right; have hU := hdir .up
    simp only [genEdgeAt_right, genEdgeAt_up, MoveDir.moveFrom_right, MoveDir.moveFrom_up] at hR hU
    rw [hI, hN, hR, hU]

lemma measurable_genOutcome (v : ℤ × ℤ) : Measurable (fun ω : GenBoard ↦ genOutcome ω v) := by
  simp_rw [genOutcome_eq_gOutcome]
  refine measurable_gOutcome genInitOutcome genEdgeOut genEdgeOut_compat (fun u a ↦ ?_)
    (fun u d a ↦ ?_) v
  · rw [show {ω : GenBoard | genInitOutcome ω u = a} =
        (fun ω : GenBoard ↦ ω u) ⁻¹' {l : GenLocalLabel |
          (match l.1 with | .trap => some .W | .target => some .L | .openSite => none) = a}
        from rfl]
    exact (measurable_pi_apply u) MeasurableSet.of_discrete
  · rw [show {ω : GenBoard | genEdgeOut ω u d = a} =
        (fun ω : GenBoard ↦ (ω u, ω (MoveDir.moveFrom u d))) ⁻¹'
          {p : GenLocalLabel × GenLocalLabel |
            (let e := match d with | .right => p.1.2.1 | .up => p.1.2.2
             if e = .trap ∨ p.2.1 = .trap then some .L
             else if p.2.1 = .target then some .W else none) = a} from rfl]
    exact ((measurable_pi_apply u).prodMk (measurable_pi_apply (MoveDir.moveFrom u d)))
      MeasurableSet.of_discrete

/-- Player 1 can force a win within `≤ n` moves from `v` on bond board `ω`. -/
def bondWinBy (ω : BondBoard) (v : ℤ × ℤ) (n : ℕ) : Prop :=
  latticeWinBy (fun _ ↦ none) (bondEdgeOut ω) v n

/-- Player 2 can force a win within `≤ n` moves from `v` on bond board `ω`. -/
def bondLoseBy (ω : BondBoard) (v : ℤ × ℤ) (n : ℕ) : Prop :=
  latticeLoseBy (fun _ ↦ none) (bondEdgeOut ω) v n

@[simp] lemma bondWinBy_zero (ω : BondBoard) (v : ℤ × ℤ) : bondWinBy ω v 0 ↔ False := by
  simp [bondWinBy, latticeWinBy_zero]

@[simp] lemma bondLoseBy_zero (ω : BondBoard) (v : ℤ × ℤ) : bondLoseBy ω v 0 ↔ False := by
  simp [bondLoseBy, latticeLoseBy_zero]

lemma bondWinBy_succ (ω : BondBoard) (v : ℤ × ℤ) (n : ℕ) :
    bondWinBy ω v (n + 1) ↔ (ω v).1 = .target ∨ (ω v).2 = .target ∨
      ((ω v).1 = .openSite ∧ bondLoseBy ω (v.1 + 1, v.2) n) ∨
      ((ω v).2 = .openSite ∧ bondLoseBy ω (v.1, v.2 + 1) n) := by
  have hd : ∀ d, (bondEdgeOut ω v d = some .W ∨
      (bondEdgeOut ω v d = none ∧ latticeLoseBy (fun _ ↦ none) (bondEdgeOut ω)
        (MoveDir.moveFrom v d) n)) ↔
      (bondEdgeAt ω v d = .target ∨
        (bondEdgeAt ω v d = .openSite ∧ bondLoseBy ω (MoveDir.moveFrom v d) n)) := fun d ↦ by
    change _ ∨ (_ ∧ bondLoseBy ω _ n) ↔ _
    dsimp [bondEdgeOut]; cases bondEdgeAt ω v d <;> simp
  change (none : Option EnvelopeState) = some .W ∨ (none = none ∧ ∃ d : MoveDir, _) ↔ _
  simp only [reduceCtorEq, false_or, true_and, hd, exists_moveDir_iff, bondEdgeAt_right,
    bondEdgeAt_up, MoveDir.moveFrom_right, MoveDir.moveFrom_up]; tauto

lemma bondLoseBy_succ (ω : BondBoard) (v : ℤ × ℤ) (n : ℕ) :
    bondLoseBy ω v (n + 1) ↔
      ((ω v).1 = .trap ∨ ((ω v).1 = .openSite ∧ bondWinBy ω (v.1 + 1, v.2) n)) ∧
      ((ω v).2 = .trap ∨ ((ω v).2 = .openSite ∧ bondWinBy ω (v.1, v.2 + 1) n)) := by
  have hd : ∀ d, (bondEdgeOut ω v d = some .L ∨
      (bondEdgeOut ω v d = none ∧ latticeWinBy (fun _ ↦ none) (bondEdgeOut ω)
        (MoveDir.moveFrom v d) n)) ↔
      (bondEdgeAt ω v d = .trap ∨
        (bondEdgeAt ω v d = .openSite ∧ bondWinBy ω (MoveDir.moveFrom v d) n)) := fun d ↦ by
    change _ ∨ (_ ∧ bondWinBy ω _ n) ↔ _
    dsimp [bondEdgeOut]; cases bondEdgeAt ω v d <;> simp
  change (none : Option EnvelopeState) = some .L ∨ (none = none ∧ ∀ d : MoveDir, _) ↔ _
  simp only [reduceCtorEq, false_or, true_and, hd, forall_moveDir_iff, bondEdgeAt_right,
    bondEdgeAt_up, MoveDir.moveFrom_right, MoveDir.moveFrom_up]

lemma bondWinBy_mono {ω : BondBoard} {v : ℤ × ℤ} {m n : ℕ} (hmn : m ≤ n)
    (hm : bondWinBy ω v m) : bondWinBy ω v n := gWinBy_mono hmn hm
lemma bondLoseBy_mono {ω : BondBoard} {v : ℤ × ℤ} {m n : ℕ} (hmn : m ≤ n)
    (hm : bondLoseBy ω v m) : bondLoseBy ω v n := gLoseBy_mono hmn hm

theorem BondPlayer1Wins_iff_exists_bondWinBy (ω : BondBoard) (v : ℤ × ℤ) :
    BondPlayer1Wins ω v ↔ ∃ n, bondWinBy ω v n := by
  simp only [BondPlayer1Wins, bondGamePayoff_eq_eval]
  exact gPlayer1Wins_iff_exists_gWinBy (bondEdgeOut_ne_some_D ω) (fun _ _ _ ↦ rfl) v

theorem BondPlayer2Wins_iff_exists_bondLoseBy (ω : BondBoard) (v : ℤ × ℤ) :
    BondPlayer2Wins ω v ↔ ∃ n, bondLoseBy ω v n := by
  simp only [BondPlayer2Wins, bondGamePayoff_eq_eval]
  exact gPlayer2Wins_iff_exists_gLoseBy (fun _ ↦ by simp) (bondEdgeOut_ne_some_D ω)
    (fun _ _ _ ↦ rfl) v

theorem BondIsDraw_iff (ω : BondBoard) (v : ℤ × ℤ) :
    BondIsDraw ω v ↔ ¬ BondPlayer1Wins ω v ∧ ¬ BondPlayer2Wins ω v := by
  simp only [BondPlayer1Wins, BondPlayer2Wins, BondIsDraw, bondGamePayoff_eq_eval]
  exact gIsDraw_iff (fun _ ↦ by simp) (bondEdgeOut_ne_some_D ω) (fun _ _ _ ↦ rfl) v

lemma not_bondPlayer1Wins_and_player2Wins (ω : BondBoard) (v : ℤ × ℤ) :
    ¬ (BondPlayer1Wins ω v ∧ BondPlayer2Wins ω v) := by
  rintro ⟨⟨σ₁, h₁⟩, ⟨σ₂, h₂⟩⟩; have hw := h₁ σ₂; have hl := h₂ σ₁; rw [hw] at hl; cases hl

lemma bondWinLose_not_both (ω : BondBoard) (v : ℤ × ℤ) (n : ℕ) :
    ¬ (bondWinBy ω v n ∧ bondLoseBy ω v n) :=
  gWinLose_not_both (I := fun _ ↦ (none : Option EnvelopeState)) (fun _ _ _ ↦ rfl) v n

/-- Classification of vertex `v` on bond board `ω` into `{W, D, L}` (§6.2). -/
noncomputable def bondOutcome (ω : BondBoard) (v : ℤ × ℤ) : EnvelopeState := by
  classical
  exact if BondPlayer1Wins ω v then .W else if BondPlayer2Wins ω v then .L else .D

@[simp] lemma bondOutcome_eq_W_iff (ω : BondBoard) (v : ℤ × ℤ) :
    bondOutcome ω v = .W ↔ BondPlayer1Wins ω v := by
  classical
  dsimp [bondOutcome]; split_ifs <;> simp_all

@[simp] lemma bondOutcome_eq_L_iff (ω : BondBoard) (v : ℤ × ℤ) :
    bondOutcome ω v = .L ↔ BondPlayer2Wins ω v := by
  classical
  dsimp [bondOutcome]; split_ifs with h1 h2
  · exact ⟨fun h ↦ (by cases h),
      fun h2' ↦ absurd ⟨h1, h2'⟩ (not_bondPlayer1Wins_and_player2Wins ω v)⟩
  · simp [h2]
  · simp [h2]

@[simp] lemma bondOutcome_eq_D_iff (ω : BondBoard) (v : ℤ × ℤ) :
    bondOutcome ω v = .D ↔ BondIsDraw ω v := by
  classical
  rw [BondIsDraw_iff]; dsimp [bondOutcome]; split_ifs <;> simp_all

lemma bondOutcome_eq_gOutcome (ω : BondBoard) (v : ℤ × ℤ) :
    bondOutcome ω v = gOutcome (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω) v := by
  have h1 : bondOutcome ω v = .W ↔
      gOutcome (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω) v = .W := by
    rw [bondOutcome_eq_W_iff, gOutcome_eq_W_iff, BondPlayer1Wins_iff_exists_bondWinBy]; rfl
  have h2 : bondOutcome ω v = .L ↔
      gOutcome (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω) v = .L := by
    rw [bondOutcome_eq_L_iff, gOutcome_eq_L_iff (fun _ _ _ ↦ rfl),
      BondPlayer2Wins_iff_exists_bondLoseBy]; rfl
  cases hx : bondOutcome ω v <;>
    (cases hy : gOutcome (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω) v <;> simp_all)

/-- Local §6.2 deterministic recurrence update for bond percolation games. -/
def localBondRule (lbl : BondLocalLabel) (a₀ a₁ : EnvelopeState) : EnvelopeState :=
  if (lbl.1 = .target ∨ (lbl.1 = .openSite ∧ a₀ = .L)) ∨
      (lbl.2 = .target ∨ (lbl.2 = .openSite ∧ a₁ = .L)) then .W
  else if (lbl.1 = .trap ∨ (lbl.1 = .openSite ∧ a₀ = .W)) ∧
      (lbl.2 = .trap ∨ (lbl.2 = .openSite ∧ a₁ = .W)) then .L else .D

lemma localBondRule_eq_W_iff (lbl : BondLocalLabel) (a₀ a₁ : EnvelopeState) :
    localBondRule lbl a₀ a₁ = .W ↔ lbl.1 = .target ∨ lbl.2 = .target ∨
      (lbl.1 = .openSite ∧ a₀ = .L) ∨ (lbl.2 = .openSite ∧ a₁ = .L) := by
  rcases lbl with ⟨e₀, e₁⟩; cases e₀ <;> cases e₁ <;> cases a₀ <;> cases a₁ <;> decide

lemma localBondRule_eq_L_iff (lbl : BondLocalLabel) (a₀ a₁ : EnvelopeState) :
    localBondRule lbl a₀ a₁ = .L ↔ (lbl.1 = .trap ∨ (lbl.1 = .openSite ∧ a₀ = .W)) ∧
      (lbl.2 = .trap ∨ (lbl.2 = .openSite ∧ a₁ = .W)) := by
  rcases lbl with ⟨e₀, e₁⟩; cases e₀ <;> cases e₁ <;> cases a₀ <;> cases a₁ <;> decide

/-- Exact §6.2 recurrence relation for `bondOutcome` on bond boards. -/
theorem bondOutcome_eq_localBondRule (ω : BondBoard) (v : ℤ × ℤ) :
    bondOutcome ω v =
      localBondRule (ω v) (bondOutcome ω (v.1 + 1, v.2)) (bondOutcome ω (v.1, v.2 + 1)) := by
  simp only [bondOutcome_eq_gOutcome]
  refine gOutcome_eq_local (fun _ _ _ ↦ rfl) (fun u ↦ localBondRule (ω u)) v ?_ ?_
  · rw [localBondRule_eq_W_iff]
    have hdir : ∀ (d : MoveDir) (a : EnvelopeState),
        (bondEdgeOut ω v d = some .W ∨ (bondEdgeOut ω v d = none ∧ a = .L)) ↔
        (bondEdgeAt ω v d = .target ∨ (bondEdgeAt ω v d = .openSite ∧ a = .L)) := fun d a ↦ by
      dsimp [bondEdgeOut]; cases bondEdgeAt ω v d <;> cases a <;> decide
    have hR := hdir .right (gOutcome (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω)
      (v.1 + 1, v.2))
    have hU := hdir .up (gOutcome (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω)
      (v.1, v.2 + 1))
    simp only [bondEdgeAt_right, bondEdgeAt_up] at hR hU
    simp only [reduceCtorEq, true_and, false_or, hR, hU]; tauto
  · rw [localBondRule_eq_L_iff]
    have hdir : ∀ (d : MoveDir) (a : EnvelopeState),
        (bondEdgeOut ω v d = some .L ∨ (bondEdgeOut ω v d = none ∧ a = .W)) ↔
        (bondEdgeAt ω v d = .trap ∨ (bondEdgeAt ω v d = .openSite ∧ a = .W)) := fun d a ↦ by
      dsimp [bondEdgeOut]; cases bondEdgeAt ω v d <;> cases a <;> decide
    have hR := hdir .right (gOutcome (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω)
      (v.1 + 1, v.2))
    have hU := hdir .up (gOutcome (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω)
      (v.1, v.2 + 1))
    simp only [bondEdgeAt_right, bondEdgeAt_up] at hR hU; simp [hR, hU]

lemma measurable_bondOutcome (v : ℤ × ℤ) : Measurable (fun ω : BondBoard ↦ bondOutcome ω v) := by
  simp_rw [bondOutcome_eq_gOutcome]
  refine measurable_gOutcome (fun _ _ ↦ (none : Option EnvelopeState)) bondEdgeOut
    (fun _ _ _ ↦ by simp) (fun _ a ↦ by by_cases h : (none : Option EnvelopeState) = a <;> simp [h])
    (fun u d a ↦ ?_) v
  rw [show {ω : BondBoard | bondEdgeOut ω u d = a} =
      (fun ω : BondBoard ↦ ω u) ⁻¹' {l : BondLocalLabel |
        (match (match d with | .right => l.1 | .up => l.2) with
          | .trap => some .L | .target => some .W | .openSite => none) = a} from rfl]
  exact (measurable_pi_apply u) MeasurableSet.of_discrete



lemma genInitOutcome_def (ω : GenBoard) (v₀ : ℤ × ℤ) :
    genInitOutcome ω v₀ = match (ω v₀).1 with
      | .trap => some .W | .target => some .L | .openSite => none := rfl
lemma genEdgeOut_def (ω : GenBoard) (v : ℤ × ℤ) (d : MoveDir) :
    genEdgeOut ω v d =
      if genEdgeAt ω v d = .trap ∨ (ω (MoveDir.moveFrom v d)).1 = .trap then some .L
      else if (ω (MoveDir.moveFrom v d)).1 = .target then some .W else none := rfl
lemma bondEdgeOut_def (ω : BondBoard) (v : ℤ × ℤ) (d : MoveDir) :
    bondEdgeOut ω v d = match bondEdgeAt ω v d with
      | .trap => some .L | .target => some .W | .openSite => none := rfl

lemma localGenRule_def (lbl : GenLocalLabel) (a₀ a₁ : EnvelopeState) :
    localGenRule lbl a₀ a₁ =
      match lbl.1 with
      | .trap => .W | .target => .L
      | .openSite =>
          if (lbl.2.1 = .openEdge ∧ a₀ = .L) ∨ (lbl.2.2 = .openEdge ∧ a₁ = .L) then .W
          else if (lbl.2.1 = .openEdge ∧ a₀ = .D) ∨ (lbl.2.2 = .openEdge ∧ a₁ = .D)
          then .D else .L := rfl
lemma localBondRule_def (lbl : BondLocalLabel) (a₀ a₁ : EnvelopeState) :
    localBondRule lbl a₀ a₁ =
      if (lbl.1 = .target ∨ (lbl.1 = .openSite ∧ a₀ = .L)) ∨
          (lbl.2 = .target ∨ (lbl.2 = .openSite ∧ a₁ = .L)) then .W
      else if (lbl.1 = .trap ∨ (lbl.1 = .openSite ∧ a₀ = .W)) ∧
          (lbl.2 = .trap ∨ (lbl.2 = .openSite ∧ a₁ = .W)) then .L else .D := rfl

end Papers.arxiv_2405_12199
