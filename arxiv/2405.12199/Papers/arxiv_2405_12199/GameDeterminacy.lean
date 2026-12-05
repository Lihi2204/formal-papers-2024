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


public import Papers.arxiv_2405_12199.GameBoards

/-!
# Finite-Horizon Determinacy and Game Value Classification

Two-player sequential percolation game plays on `ℤ²`, finite-horizon minimax predicates
`latticeWinBy` / `latticeLoseBy`, determinacy equivalence (`gPlayer1Wins_iff_exists_gWinBy`,
`gPlayer2Wins_iff_exists_gLoseBy`, `gIsDraw_iff`), local recurrence bridge `gOutcome_eq_local`,
and measurability `measurable_gOutcome` (`arXiv:2405.12199`).
-/

@[expose] public section

open Function MeasureTheory

namespace Papers.arxiv_2405_12199

/-! ### 2. Two-Player Sequential Percolation Games, Determinacy, and Recurrences -/

/-- Sequence of moves played during the first `t` rounds under strategy profile `(σ₁, σ₂)`. -/
def playHistory (σ₁ σ₂ : List MoveDir → MoveDir) : ℕ → List MoveDir
  | 0 => []
  | t + 1 => playHistory σ₁ σ₂ t ++
      [if Even t then σ₁ (playHistory σ₁ σ₂ t) else σ₂ (playHistory σ₁ σ₂ t)]

/-- Direction chosen in round `t + 1` (moved by Player 1 when `Even t`, Player 2 when `Odd t`). -/
def playMove (σ₁ σ₂ : List MoveDir → MoveDir) (t : ℕ) : MoveDir :=
  if Even t then σ₁ (playHistory σ₁ σ₂ t) else σ₂ (playHistory σ₁ σ₂ t)

/-- Vertex trajectory `(v_t)_{t ≥ 0}` from initial vertex `v₀` under `(σ₁, σ₂)`. -/
def playPath (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) : ℕ → ℤ × ℤ
  | 0 => v₀
  | t + 1 => MoveDir.moveFrom (playPath v₀ σ₁ σ₂ t) (playMove σ₁ σ₂ t)

/-- Subgame strategy obtained by fixing the first move `d₀`. -/
def shiftStrat (d₀ : MoveDir) (σ : List MoveDir → MoveDir) : List MoveDir → MoveDir :=
  fun h ↦ σ (d₀ :: h)

private lemma foldl_moveFrom_playHistory (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) (t : ℕ) :
    List.foldl MoveDir.moveFrom v₀ (playHistory σ₁ σ₂ t) = playPath v₀ σ₁ σ₂ t := by
  induction t with | zero => rfl | succ t ih => simp [playHistory, playPath, playMove, ih]

private lemma playHistory_shift (σ₁ σ₂ : List MoveDir → MoveDir) (t : ℕ) :
    σ₁ [] :: playHistory (shiftStrat (σ₁ []) σ₂) (shiftStrat (σ₁ []) σ₁) t =
      playHistory σ₁ σ₂ (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change σ₁ [] :: (playHistory (shiftStrat (σ₁ []) σ₂) (shiftStrat (σ₁ []) σ₁) t ++
      [if Even t then shiftStrat (σ₁ []) σ₂ _ else shiftStrat (σ₁ []) σ₁ _]) =
      playHistory σ₁ σ₂ (t + 1) ++ [if Even (t + 1) then σ₁ _ else σ₂ _]
    dsimp [shiftStrat]; rw [← List.cons_append, ih]
    by_cases ht : Even t
    · simp [ht, show ¬ Even (t + 1) by simpa [Nat.even_add_one] using ht]
    · simp [ht, show Even (t + 1) by simpa [Nat.even_add_one] using ht]

private lemma playMove_shift (σ₁ σ₂ : List MoveDir → MoveDir) (t : ℕ) :
    playMove (shiftStrat (σ₁ []) σ₂) (shiftStrat (σ₁ []) σ₁) t = playMove σ₁ σ₂ (t + 1) := by
  dsimp [playMove, shiftStrat]; rw [playHistory_shift]
  by_cases ht : Even t
  · simp [ht, show ¬ Even (t + 1) by simpa [Nat.even_add_one] using ht]
  · simp [ht, show Even (t + 1) by simpa [Nat.even_add_one] using ht]

private lemma playPath_shift (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) (t : ℕ) :
    playPath (MoveDir.moveFrom v₀ (σ₁ [])) (shiftStrat (σ₁ []) σ₂) (shiftStrat (σ₁ []) σ₁) t =
      playPath v₀ σ₁ σ₂ (t + 1) := by
  induction t with
  | zero => simp [playPath, playMove, playHistory]
  | succ t ih => simp [playPath, ih, playMove_shift]

/-- Perspective-swapping involution on `EnvelopeState` (`W ↔ L`, fixing `D`). -/
def swapEnv : EnvelopeState → EnvelopeState | .W => .L | .L => .W | .D => .D

/-- First-termination outcome of an abstract infinite-horizon play sequence `p`. -/
noncomputable def evalPayoff (p : ℕ → Option EnvelopeState) : EnvelopeState := by
  classical
  exact if ∃ t, p t = some .W then .W else if ∃ t, p t = some .L then .L else .D

lemma evalPayoff_eq_W_iff (p : ℕ → Option EnvelopeState) :
    evalPayoff p = .W ↔ ∃ t, p t = some .W := by
  classical
  dsimp [evalPayoff]; split_ifs <;> simp_all

lemma evalPayoff_eq_L_iff {p : ℕ → Option EnvelopeState}
    (hmono : ∀ {t₁ t₂ s}, t₁ ≤ t₂ → p t₁ = some s → p t₂ = some s) :
    evalPayoff p = .L ↔ ∃ t, p t = some .L := by
  classical
  dsimp [evalPayoff]; split_ifs with hw hl
  · refine ⟨fun h ↦ (by cases h), fun ⟨t₂, ht₂⟩ ↦ ?_⟩
    obtain ⟨t₁, ht₁⟩ := hw
    exact absurd ((hmono (Nat.le_max_left t₁ t₂) ht₁).symm.trans
      (hmono (Nat.le_max_right t₁ t₂) ht₂)) (by decide)
  · simp [hl]
  · simp [hl]

lemma evalPayoff_eq_D_iff {p : ℕ → Option EnvelopeState} (hne : ∀ t, p t ≠ some .D)
    (hmono : ∀ {t₁ t₂ s}, t₁ ≤ t₂ → p t₁ = some s → p t₂ = some s) :
    evalPayoff p = .D ↔ ∀ t, p t = none := by
  refine ⟨fun h t ↦ ?_, fun h ↦ ?_⟩
  · have hW := (evalPayoff_eq_W_iff p).not.1 (by simp [h])
    have hL := (evalPayoff_eq_L_iff hmono).not.1 (by simp [h])
    cases hg : p t with
    | none => rfl | some a => cases a <;> simp_all
  · cases hpay : evalPayoff p with
    | D => rfl
    | W => obtain ⟨t, ht⟩ := (evalPayoff_eq_W_iff p).1 hpay; simp [h t] at ht
    | L => obtain ⟨t, ht⟩ := (evalPayoff_eq_L_iff hmono).1 hpay; simp [h t] at ht

/-- Abstract finite-horizon play outcome after `t` rounds from `v₀` under `(σ₁, σ₂)`. -/
def gPlayAt (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState)
    (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) : ℕ → Option EnvelopeState
  | 0 => I v₀
  | t + 1 => match gPlayAt I E v₀ σ₁ σ₂ t with
      | some s => some s
      | none => (E (playPath v₀ σ₁ σ₂ t) (playMove σ₁ σ₂ t)).map (if Even t then id else swapEnv)

lemma gPlayAt_ne_some_D {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState} (hinit : ∀ v, I v ≠ some .D)
    (hedge : ∀ v d, E v d ≠ some .D) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) (t : ℕ) :
    gPlayAt I E v₀ σ₁ σ₂ t ≠ some .D := by
  induction t with
  | zero => exact hinit v₀
  | succ t ih =>
    dsimp [gPlayAt]; cases h : gPlayAt I E v₀ σ₁ σ₂ t with
    | some _ => rw [h] at ih; exact ih
    | none =>
      cases he : E (playPath v₀ σ₁ σ₂ t) (playMove σ₁ σ₂ t) with
      | none => simp
      | some a => cases a with
        | D => exact absurd he (hedge _ _)
        | W | L => by_cases hE : Even t <;> simp [hE, swapEnv]

lemma gPlayAt_mono_some {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState} {v₀ : ℤ × ℤ} {σ₁ σ₂ : List MoveDir → MoveDir}
    {t₁ t₂ : ℕ} {s : EnvelopeState} (hle : t₁ ≤ t₂)
    (ht : gPlayAt I E v₀ σ₁ σ₂ t₁ = some s) : gPlayAt I E v₀ σ₁ σ₂ t₂ = some s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction k with | zero => simpa using ht | succ k ih => simp [gPlayAt, ih]

private lemma gPlayAt_shift {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState}
    (hcompat : ∀ v d, E v d = none → I (MoveDir.moveFrom v d) = none)
    {v₀ : ℤ × ℤ} {σ₁ σ₂ : List MoveDir → MoveDir}
    (hv₀ : I v₀ = none) (he : E v₀ (σ₁ []) = none) (t : ℕ) :
    gPlayAt I E v₀ σ₁ σ₂ (t + 1) =
      (gPlayAt I E (MoveDir.moveFrom v₀ (σ₁ []))
        (shiftStrat (σ₁ []) σ₂) (shiftStrat (σ₁ []) σ₁) t).map swapEnv := by
  induction t with
  | zero => simp [gPlayAt, hv₀, hcompat v₀ (σ₁ []) he, playPath, playMove, playHistory, he]
  | succ t ih =>
    change (match gPlayAt I E v₀ σ₁ σ₂ (t + 1) with
        | some s => some s | none => (E _ _).map (if Even (t + 1) then id else swapEnv)) =
      (match gPlayAt I E _ (shiftStrat (σ₁ []) σ₂) (shiftStrat (σ₁ []) σ₁) t with
        | some s => some s | none => (E _ _).map (if Even t then id else swapEnv)).map swapEnv
    rw [ih]
    cases gPlayAt I E _ (shiftStrat (σ₁ []) σ₂) (shiftStrat (σ₁ []) σ₁) t with
    | some _ => simp
    | none =>
      simp only [Option.map_none, playPath_shift, playMove_shift, Option.map_map]; congr 1; ext a
      by_cases ht : Even t
      · have ht1 : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
        cases a <;> simp [ht, ht1, swapEnv]
      · have ht1 : Even (t + 1) := by simpa [Nat.even_add_one] using ht
        cases a <;> simp [ht, ht1, swapEnv]

mutual
/-- Abstract finite-horizon winning predicate for Player 1 within `≤ n` moves. -/
def latticeWinBy (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) : ℕ → Prop
  | 0 => I v = some .W
  | n + 1 => I v = some .W ∨ (I v = none ∧ ∃ d : MoveDir,
      E v d = some .W ∨ (E v d = none ∧ latticeLoseBy I E (MoveDir.moveFrom v d) n))

/-- Abstract finite-horizon winning predicate for Player 2 within `≤ n` moves. -/
def latticeLoseBy (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) : ℕ → Prop
  | 0 => I v = some .L
  | n + 1 => I v = some .L ∨ (I v = none ∧ ∀ d : MoveDir,
      E v d = some .L ∨ (E v d = none ∧ latticeWinBy I E (MoveDir.moveFrom v d) n))
end

private lemma gWinLose_mono_succ (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (n : ℕ) :
    (∀ v, latticeWinBy I E v n → latticeWinBy I E v (n + 1)) ∧
      (∀ v, latticeLoseBy I E v n → latticeLoseBy I E v (n + 1)) := by
  induction n with
  | zero => exact ⟨fun _ hv ↦ Or.inl hv, fun _ hv ↦ Or.inl hv⟩
  | succ _ ih =>
    exact ⟨fun _ hv ↦ hv.elim Or.inl fun ⟨ho, d, hd⟩ ↦
        Or.inr ⟨ho, d, hd.elim Or.inl fun ⟨he, hl⟩ ↦ Or.inr ⟨he, ih.2 _ hl⟩⟩,
      fun _ hv ↦ hv.elim Or.inl fun ⟨ho, hd⟩ ↦
        Or.inr ⟨ho, fun d ↦ (hd d).elim Or.inl fun ⟨he, hw⟩ ↦ Or.inr ⟨he, ih.1 _ hw⟩⟩⟩

lemma gWinBy_mono {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState} {v : ℤ × ℤ} {m n : ℕ}
    (hmn : m ≤ n) (hm : latticeWinBy I E v m) : latticeWinBy I E v n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction k with | zero => simpa using hm | succ k ih => exact (gWinLose_mono_succ I E _).1 v ih

lemma gLoseBy_mono {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState} {v : ℤ × ℤ} {m n : ℕ}
    (hmn : m ≤ n) (hm : latticeLoseBy I E v m) : latticeLoseBy I E v n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction k with | zero => simpa using hm | succ k ih => exact (gWinLose_mono_succ I E _).2 v ih

private lemma gWinLose_strategies {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState}
    (hcompat : ∀ v d, E v d = none → I (MoveDir.moveFrom v d) = none) (n : ℕ) :
    (∀ v, latticeWinBy I E v n → ∃ σ₁, ∀ σ₂, ∃ t ≤ n, gPlayAt I E v σ₁ σ₂ t = some .W) ∧
      (∀ v, latticeLoseBy I E v n → ∃ σ₂, ∀ σ₁, ∃ t ≤ n, gPlayAt I E v σ₁ σ₂ t = some .L) := by
  induction n with
  | zero => exact ⟨fun _ hv ↦ ⟨fun _ ↦ .right, fun _ ↦ ⟨0, le_rfl, hv⟩⟩,
      fun _ hv ↦ ⟨fun _ ↦ .right, fun _ ↦ ⟨0, le_rfl, hv⟩⟩⟩
  | succ n ih =>
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rcases hv with hW | ⟨ho, d, hWd | ⟨he, hl⟩⟩
      · exact ⟨fun _ ↦ .right, fun _ ↦ ⟨0, Nat.zero_le _, hW⟩⟩
      · exact ⟨fun _ ↦ d, fun _ ↦ ⟨1, Nat.succ_le_succ (Nat.zero_le _),
          by simp [gPlayAt, ho, playPath, playMove, hWd]⟩⟩
      · obtain ⟨σ₂', hσ⟩ := ih.2 _ hl
        refine ⟨fun | [] => d | _ :: r => σ₂' r, fun σ₂ ↦ ?_⟩
        obtain ⟨t, ht, hplay⟩ := hσ (shiftStrat d σ₂)
        refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
        rw [gPlayAt_shift hcompat ho he t]
        change (gPlayAt I E _ (shiftStrat d σ₂) σ₂' t).map swapEnv = some (swapEnv .L)
        rw [hplay]; rfl
    · rcases hv with hL | ⟨ho, hd⟩
      · exact ⟨fun _ ↦ .right, fun _ ↦ ⟨0, Nat.zero_le _, hL⟩⟩
      · classical
        have hdir : ∀ d : MoveDir, ∃ σ : List MoveDir → MoveDir, E v d = none →
            ∀ σ₁', ∃ t ≤ n, gPlayAt I E (MoveDir.moveFrom v d) σ σ₁' t = some .W :=
          fun d ↦ match hd d with
            | .inl hLd => ⟨fun _ ↦ .right, fun he ↦ absurd (hLd.symm.trans he) (by decide)⟩
            | .inr ⟨_, hwd⟩ => let ⟨σ, hσ⟩ := ih.1 _ hwd; ⟨σ, fun _ ↦ hσ⟩
        obtain ⟨σR, hσR⟩ := hdir .right; obtain ⟨σU, hσU⟩ := hdir .up
        let σ₂ : List MoveDir → MoveDir | .right :: r => σR r | .up :: r => σU r | [] => .right
        refine ⟨σ₂, fun σ₁ ↦ ?_⟩
        have hgo : ∀ d : MoveDir, σ₁ [] = d →
            shiftStrat d σ₂ = (match d with | .right => σR | .up => σU) →
            ∃ t ≤ n + 1, gPlayAt I E v σ₁ σ₂ t = some .L := fun d hsd hsh ↦ by
          rcases hd d with hLd | ⟨he, _⟩
          · exact ⟨1, Nat.succ_le_succ (Nat.zero_le _),
              by simp [gPlayAt, ho, playPath, playMove, playHistory, hsd, hLd]⟩
          · have hσ' : E v d = none → ∀ σ₁', ∃ t ≤ n,
                gPlayAt I E (MoveDir.moveFrom v d) (match d with | .right => σR | .up => σU)
                  σ₁' t = some .W := by cases d <;> [exact hσR; exact hσU]
            obtain ⟨t, ht, hplay⟩ := hσ' he (shiftStrat d σ₁)
            refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
            rw [gPlayAt_shift hcompat ho (by simpa [hsd] using he) t]; simp only [hsd, hsh]
            rw [hplay]; rfl
        cases hsd : σ₁ [] <;> [exact hgo .right hsd rfl; exact hgo .up hsd rfl]

private noncomputable def gAvoidLoseStep (E : ℤ × ℤ → MoveDir → Option EnvelopeState)
    (I : ℤ × ℤ → Option EnvelopeState) (w : ℤ × ℤ) : MoveDir := by
  classical
  exact if E w .right = some .W ∨
      (E w .right = none ∧ ∀ n, ¬ latticeWinBy I E (MoveDir.moveFrom w .right) n)
    then .right else .up

private lemma gAvoidLoseStep_spec {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState} (hedge : ∀ v d, E v d ≠ some .D)
    {w : ℤ × ℤ} (ho : I w = none) (hsafe : ∀ n, ¬ latticeLoseBy I E w n) :
    E w (gAvoidLoseStep E I w) = some .W ∨ (E w (gAvoidLoseStep E I w) = none ∧
      ∀ n, ¬ latticeWinBy I E (MoveDir.moveFrom w (gAvoidLoseStep E I w)) n) := by
  classical
  dsimp [gAvoidLoseStep]; split_ifs with h
  · exact h
  · by_contra _
    have hfail : ∀ d : MoveDir, ∃ n, E w d = some .L ∨
        (E w d = none ∧ latticeWinBy I E (MoveDir.moveFrom w d) n) := fun d ↦ by
      have hnd : ¬ (E w d = some .W ∨
          (E w d = none ∧ ∀ n, ¬ latticeWinBy I E (MoveDir.moveFrom w d) n)) := by
        cases d <;> assumption
      cases he : E w d with
      | none =>
        have hex : ∃ n, latticeWinBy I E (MoveDir.moveFrom w d) n := by
          by_contra hnone; exact hnd (Or.inr ⟨he, fun n hn ↦ hnone ⟨n, hn⟩⟩)
        exact let ⟨n, hn⟩ := hex; ⟨n, Or.inr ⟨rfl, hn⟩⟩
      | some a => cases a with
        | W => exact absurd (Or.inl he) hnd | D => exact absurd he (hedge w d)
        | L => exact ⟨0, Or.inl rfl⟩
    obtain ⟨nR, hnR⟩ := hfail .right; obtain ⟨nU, hnU⟩ := hfail .up
    refine hsafe (max nR nU + 1) (Or.inr ⟨ho, fun d ↦ ?_⟩)
    cases d
    · exact hnR.elim Or.inl fun ⟨he, hw⟩ ↦ Or.inr ⟨he, gWinBy_mono (le_max_left _ _) hw⟩
    · exact hnU.elim Or.inl fun ⟨he, hw⟩ ↦ Or.inr ⟨he, gWinBy_mono (le_max_right _ _) hw⟩

private lemma gNonloss_from_safe {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState} (hedge : ∀ v d, E v d ≠ some .D)
    (hcompat : ∀ v d, E v d = none → I (MoveDir.moveFrom v d) = none)
    {v₀ : ℤ × ℤ} (hsafe : ∀ n, ¬ latticeWinBy I E v₀ n) :
    ∃ σ₂, ∀ σ₁ t, gPlayAt I E v₀ σ₁ σ₂ t ≠ some .W := by
  let σ₂ : List MoveDir → MoveDir := fun h ↦ gAvoidLoseStep E I (List.foldl MoveDir.moveFrom v₀ h)
  refine ⟨σ₂, fun σ₁ T ↦ ?_⟩
  have hinv : ∀ t, gPlayAt I E v₀ σ₁ σ₂ t ≠ some .W ∧
      (gPlayAt I E v₀ σ₁ σ₂ t = none → I (playPath v₀ σ₁ σ₂ t) = none ∧
        (Even t → ∀ n, ¬ latticeWinBy I E (playPath v₀ σ₁ σ₂ t) n) ∧
        (Odd t → ∀ n, ¬ latticeLoseBy I E (playPath v₀ σ₁ σ₂ t) n)) := by
    intro t; induction t with
    | zero => exact ⟨fun h ↦ hsafe 0 h, fun h ↦ ⟨h, fun _ ↦ hsafe, fun ho ↦ by simp at ho⟩⟩
    | succ t ih =>
      obtain ⟨ih_ne, ih_none⟩ := ih
      cases hprev : gPlayAt I E v₀ σ₁ σ₂ t with
      | some s =>
        rw [show gPlayAt I E v₀ σ₁ σ₂ (t + 1) = some s by simp [gPlayAt, hprev]]
        exact ⟨by simpa [hprev] using ih_ne, fun habs ↦ by simp at habs⟩
      | none =>
        obtain ⟨hopen, ih_even, ih_odd⟩ := ih_none hprev
        rw [show gPlayAt I E v₀ σ₁ σ₂ (t + 1) =
            (E (playPath v₀ σ₁ σ₂ t) (playMove σ₁ σ₂ t)).map
              (if Even t then id else swapEnv) by simp [gPlayAt, hprev]]
        by_cases ht : Even t
        · have ht1 : Odd (t + 1) := ht.add_one; have hP2 := ih_even ht
          let d := playMove σ₁ σ₂ t
          cases he : E (playPath v₀ σ₁ σ₂ t) d with
          | none => exact ⟨by simp, fun _ ↦ ⟨hcompat _ _ he,
              fun hev ↦ absurd hev (Nat.not_even_iff_odd.2 ht1),
              fun _ n hn ↦ hP2 (n + 1) (Or.inr ⟨hopen, d, Or.inr ⟨he, hn⟩⟩)⟩⟩
          | some a => cases a with
            | D => exact absurd he (hedge _ _)
            | W => exact absurd (hP2 1 (Or.inr ⟨hopen, d, Or.inl he⟩)) False.elim
            | L => exact ⟨by simp [ht], fun habs ↦ by simp at habs⟩
        · have ht_odd : Odd t := Nat.not_even_iff_odd.1 ht
          have hmv : playMove σ₁ σ₂ t = gAvoidLoseStep E I (playPath v₀ σ₁ σ₂ t) := by
            simp [playMove, ht, σ₂, foldl_moveFrom_playHistory]
          have hspec := gAvoidLoseStep_spec hedge hopen (ih_odd ht_odd)
          rw [← hmv] at hspec
          rcases hspec with hW | ⟨he, hnext⟩
          · rw [hW]; exact ⟨by simp [ht, swapEnv], fun habs ↦ by simp at habs⟩
          · rw [he]; exact ⟨by simp, fun _ ↦ ⟨hcompat _ _ he,
              fun _ ↦ hnext, fun ho ↦ absurd ho (Nat.not_odd_iff_even.2 ht_odd.add_one)⟩⟩
  exact (hinv T).1

private lemma gNonloss_P1_from_safe {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState}
    (hinit : ∀ v, I v ≠ some .D) (hedge : ∀ v d, E v d ≠ some .D)
    (hcompat : ∀ v d, E v d = none → I (MoveDir.moveFrom v d) = none)
    {v₀ : ℤ × ℤ} (hsafe : ∀ n, ¬ latticeLoseBy I E v₀ n) :
    ∃ σ₁, ∀ σ₂ t, gPlayAt I E v₀ σ₁ σ₂ t ≠ some .L := by
  cases ho : I v₀ with
  | some a => cases a with
    | L => exact absurd (ho : latticeLoseBy I E v₀ 0) (hsafe 0)
    | D => exact absurd ho (hinit v₀)
    | W => exact ⟨fun _ ↦ .right, fun σ₂ t ht ↦
        absurd ((gPlayAt_mono_some (Nat.zero_le t) ho).symm.trans ht) (by decide)⟩
  | none =>
    let d₀ := gAvoidLoseStep E I v₀
    rcases gAvoidLoseStep_spec hedge ho hsafe with hW | ⟨he, hnext⟩
    · refine ⟨fun _ ↦ d₀, fun σ₂ t ht ↦ ?_⟩
      cases t with
      | zero => simp [gPlayAt, ho] at ht
      | succ t =>
        have h1 : gPlayAt I E v₀ (fun _ ↦ d₀) σ₂ 1 = some .W := by
          simp [gPlayAt, ho, playPath, playMove, d₀, hW]
        exact absurd ((gPlayAt_mono_some (Nat.succ_le_succ (Nat.zero_le t)) h1).symm.trans ht)
          (by decide)
    · obtain ⟨σ₂', hσ₂'⟩ := gNonloss_from_safe hedge hcompat hnext
      let σ₁ : List MoveDir → MoveDir | [] => d₀ | _ :: r => σ₂' r
      refine ⟨σ₁, fun σ₂ t ht ↦ ?_⟩
      cases t with
      | zero => simp [gPlayAt, ho] at ht
      | succ t =>
        rw [gPlayAt_shift hcompat ho he t] at ht
        cases hg : gPlayAt I E (MoveDir.moveFrom v₀ d₀) (shiftStrat d₀ σ₂) σ₂' t with
        | none =>
          change (gPlayAt I E (MoveDir.moveFrom v₀ (σ₁ [])) (shiftStrat (σ₁ []) σ₂)
            (shiftStrat (σ₁ []) σ₁) t).map swapEnv = some .L at ht
          rw [show σ₁ [] = d₀ from rfl, show shiftStrat d₀ σ₁ = σ₂' from rfl, hg] at ht
          simp at ht
        | some s =>
          change (gPlayAt I E _ (shiftStrat d₀ σ₂) σ₂' t).map swapEnv = some .L at ht
          rw [hg] at ht; cases s with
          | W => exact hσ₂' (shiftStrat d₀ σ₂) t hg
          | D | L => simp [swapEnv] at ht

/-- Abstract winning-strategy existence for Player 1 from `v`. -/
def gPlayer1Wins (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) : Prop :=
  ∃ σ₁, ∀ σ₂, evalPayoff (gPlayAt I E v σ₁ σ₂) = .W

/-- Abstract winning-strategy existence for Player 2 from `v`. -/
def gPlayer2Wins (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) : Prop :=
  ∃ σ₂, ∀ σ₁, evalPayoff (gPlayAt I E v σ₁ σ₂) = .L

/-- Abstract draw predicate (neither player can force a win) from `v`. -/
def gIsDraw (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) : Prop :=
  (∃ σ₁, ∀ σ₂, evalPayoff (gPlayAt I E v σ₁ σ₂) ≠ .L) ∧
    (∃ σ₂, ∀ σ₁, evalPayoff (gPlayAt I E v σ₁ σ₂) ≠ .W)

/-- Abstract minimax outcome classification `{W, D, L}` of vertex `v`. -/
noncomputable def gOutcome (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) : EnvelopeState := by
  classical
  exact if ∃ n, latticeWinBy I E v n then .W else if ∃ n, latticeLoseBy I E v n then .L else .D

lemma gPlayer1Wins_iff_exists_gWinBy {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState} (hedge : ∀ v d, E v d ≠ some .D)
    (hcompat : ∀ v d, E v d = none → I (MoveDir.moveFrom v d) = none) (v : ℤ × ℤ) :
    gPlayer1Wins I E v ↔ ∃ n, latticeWinBy I E v n := by
  refine ⟨fun ⟨σ₁, hσ₁⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · by_contra hnone
    obtain ⟨σ₂, hσ₂⟩ := gNonloss_from_safe hedge hcompat (fun n hn ↦ hnone ⟨n, hn⟩)
    obtain ⟨t, ht⟩ := (evalPayoff_eq_W_iff _).1 (hσ₁ σ₂); exact hσ₂ σ₁ t ht
  · obtain ⟨σ₁, hσ₁⟩ := (gWinLose_strategies hcompat n).1 v hn
    exact ⟨σ₁, fun σ₂ ↦ (evalPayoff_eq_W_iff _).2 (let ⟨t, _, ht⟩ := hσ₁ σ₂; ⟨t, ht⟩)⟩

lemma gPlayer2Wins_iff_exists_gLoseBy {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState}
    (hinit : ∀ v, I v ≠ some .D) (hedge : ∀ v d, E v d ≠ some .D)
    (hcompat : ∀ v d, E v d = none → I (MoveDir.moveFrom v d) = none) (v : ℤ × ℤ) :
    gPlayer2Wins I E v ↔ ∃ n, latticeLoseBy I E v n := by
  refine ⟨fun ⟨σ₂, hσ₂⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · by_contra hnone
    obtain ⟨σ₁, hσ₁⟩ := gNonloss_P1_from_safe hinit hedge hcompat (fun n hn ↦ hnone ⟨n, hn⟩)
    obtain ⟨t, ht⟩ := (evalPayoff_eq_L_iff gPlayAt_mono_some).1 (hσ₂ σ₁); exact hσ₁ σ₂ t ht
  · obtain ⟨σ₂, hσ₂⟩ := (gWinLose_strategies hcompat n).2 v hn
    exact ⟨σ₂, fun σ₁ ↦
      (evalPayoff_eq_L_iff gPlayAt_mono_some).2 (let ⟨t, _, ht⟩ := hσ₂ σ₁; ⟨t, ht⟩)⟩

lemma gIsDraw_iff {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState}
    (hinit : ∀ v, I v ≠ some .D) (hedge : ∀ v d, E v d ≠ some .D)
    (hcompat : ∀ v d, E v d = none → I (MoveDir.moveFrom v d) = none) (v : ℤ × ℤ) :
    gIsDraw I E v ↔ ¬ gPlayer1Wins I E v ∧ ¬ gPlayer2Wins I E v := by
  constructor
  · rintro ⟨⟨σ₁, h₁⟩, ⟨σ₂, h₂⟩⟩
    exact ⟨fun ⟨σ₁', h₁'⟩ ↦ h₂ σ₁' (h₁' σ₂), fun ⟨σ₂', h₂'⟩ ↦ h₁ σ₂' (h₂' σ₁)⟩
  · rintro ⟨h1, h2⟩
    rw [gPlayer1Wins_iff_exists_gWinBy hedge hcompat] at h1
    rw [gPlayer2Wins_iff_exists_gLoseBy hinit hedge hcompat] at h2
    obtain ⟨σ₁, hσ₁⟩ := gNonloss_P1_from_safe hinit hedge hcompat (fun n hn ↦ h2 ⟨n, hn⟩)
    obtain ⟨σ₂, hσ₂⟩ := gNonloss_from_safe hedge hcompat (fun n hn ↦ h1 ⟨n, hn⟩)
    exact ⟨⟨σ₁, fun σ₂' hL ↦
        let ⟨t, ht⟩ := (evalPayoff_eq_L_iff gPlayAt_mono_some).1 hL; hσ₁ σ₂' t ht⟩,
      ⟨σ₂, fun σ₁' hW ↦ let ⟨t, ht⟩ := (evalPayoff_eq_W_iff _).1 hW; hσ₂ σ₁' t ht⟩⟩

lemma gWinLose_not_both {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState}
    (hcompat : ∀ v d, E v d = none → I (MoveDir.moveFrom v d) = none)
    (v : ℤ × ℤ) (n : ℕ) : ¬ (latticeWinBy I E v n ∧ latticeLoseBy I E v n) := by
  rintro ⟨hw, hl⟩
  obtain ⟨σ₁, h₁⟩ := (gWinLose_strategies hcompat n).1 v hw
  obtain ⟨σ₂, h₂⟩ := (gWinLose_strategies hcompat n).2 v hl
  obtain ⟨t₁, _, ht₁⟩ := h₁ σ₂; obtain ⟨t₂, _, ht₂⟩ := h₂ σ₁
  exact absurd ((gPlayAt_mono_some (Nat.le_max_left t₁ t₂) ht₁).symm.trans
    (gPlayAt_mono_some (Nat.le_max_right t₁ t₂) ht₂)) (by decide)

lemma gOutcome_eq_W_iff (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) :
    gOutcome I E v = .W ↔ ∃ n, latticeWinBy I E v n := by
  classical
  dsimp [gOutcome]; split_ifs <;> simp_all

lemma gOutcome_eq_L_iff {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState}
    (hcompat : ∀ v d, E v d = none → I (MoveDir.moveFrom v d) = none)
    (v : ℤ × ℤ) : gOutcome I E v = .L ↔ ∃ n, latticeLoseBy I E v n := by
  classical
  dsimp [gOutcome]; split_ifs with h1 h2
  · refine ⟨fun h ↦ (by cases h), fun ⟨n₂, hn₂⟩ ↦ ?_⟩
    obtain ⟨n₁, hn₁⟩ := h1
    exact absurd ⟨gWinBy_mono (Nat.le_max_left n₁ n₂) hn₁,
      gLoseBy_mono (Nat.le_max_right n₁ n₂) hn₂⟩ (gWinLose_not_both hcompat v _)
  · simp [h2]
  · simp [h2]

lemma gOutcome_eq_local {I : ℤ × ℤ → Option EnvelopeState}
    {E : ℤ × ℤ → MoveDir → Option EnvelopeState}
    (hcompat : ∀ v d, E v d = none → I (MoveDir.moveFrom v d) = none)
    (rule : ℤ × ℤ → EnvelopeState → EnvelopeState → EnvelopeState) (v : ℤ × ℤ)
    (hW : rule v (gOutcome I E (v.1 + 1, v.2)) (gOutcome I E (v.1, v.2 + 1)) = .W ↔
      I v = some .W ∨ (I v = none ∧
        ((E v .right = some .W ∨ (E v .right = none ∧ gOutcome I E (v.1 + 1, v.2) = .L)) ∨
          (E v .up = some .W ∨ (E v .up = none ∧ gOutcome I E (v.1, v.2 + 1) = .L)))))
    (hL : rule v (gOutcome I E (v.1 + 1, v.2)) (gOutcome I E (v.1, v.2 + 1)) = .L ↔
      I v = some .L ∨ (I v = none ∧
        (E v .right = some .L ∨ (E v .right = none ∧ gOutcome I E (v.1 + 1, v.2) = .W)) ∧
        (E v .up = some .L ∨ (E v .up = none ∧ gOutcome I E (v.1, v.2 + 1) = .W)))) :
    gOutcome I E v = rule v (gOutcome I E (v.1 + 1, v.2)) (gOutcome I E (v.1, v.2 + 1)) := by
  have hgW : gOutcome I E v = .W ↔
      rule v (gOutcome I E (v.1 + 1, v.2)) (gOutcome I E (v.1, v.2 + 1)) = .W := by
    rw [gOutcome_eq_W_iff, hW, gOutcome_eq_L_iff hcompat, gOutcome_eq_L_iff hcompat]
    simp only [← MoveDir.moveFrom_right v, ← MoveDir.moveFrom_up v]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
    · cases n with
      | zero => exact Or.inl hn
      | succ _ =>
        rcases hn with h | ⟨ho, d, hd⟩
        · exact Or.inl h
        · cases d
          · exact Or.inr ⟨ho, Or.inl (hd.elim Or.inl fun ⟨he, hl⟩ ↦ Or.inr ⟨he, _, hl⟩)⟩
          · exact Or.inr ⟨ho, Or.inr (hd.elim Or.inl fun ⟨he, hl⟩ ↦ Or.inr ⟨he, _, hl⟩)⟩
    · rintro (h | ⟨ho, (hr | ⟨he, n, hl⟩) | (hu | ⟨he, n, hl⟩)⟩)
      · exact ⟨0, h⟩
      · exact ⟨1, Or.inr ⟨ho, .right, Or.inl hr⟩⟩
      · exact ⟨n + 1, Or.inr ⟨ho, .right, Or.inr ⟨he, hl⟩⟩⟩
      · exact ⟨1, Or.inr ⟨ho, .up, Or.inl hu⟩⟩
      · exact ⟨n + 1, Or.inr ⟨ho, .up, Or.inr ⟨he, hl⟩⟩⟩
  have hgL : gOutcome I E v = .L ↔
      rule v (gOutcome I E (v.1 + 1, v.2)) (gOutcome I E (v.1, v.2 + 1)) = .L := by
    rw [gOutcome_eq_L_iff hcompat, hL, gOutcome_eq_W_iff, gOutcome_eq_W_iff]
    simp only [← MoveDir.moveFrom_right v, ← MoveDir.moveFrom_up v]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
    · cases n with
      | zero => exact Or.inl hn
      | succ _ =>
        rcases hn with h | ⟨ho, hd⟩
        · exact Or.inl h
        · exact Or.inr ⟨ho, (hd .right).elim Or.inl fun ⟨he, hw⟩ ↦ Or.inr ⟨he, _, hw⟩,
            (hd .up).elim Or.inl fun ⟨he, hw⟩ ↦ Or.inr ⟨he, _, hw⟩⟩
    · rintro (h | ⟨ho, hr, hu⟩)
      · exact ⟨0, h⟩
      · obtain ⟨nR, hnR⟩ : ∃ nR, E v .right = some .L ∨
            (E v .right = none ∧ latticeWinBy I E (MoveDir.moveFrom v .right) nR) :=
          hr.elim (fun h' ↦ ⟨0, Or.inl h'⟩) fun ⟨he, n, h'⟩ ↦ ⟨n, Or.inr ⟨he, h'⟩⟩
        obtain ⟨nU, hnU⟩ : ∃ nU, E v .up = some .L ∨
            (E v .up = none ∧ latticeWinBy I E (MoveDir.moveFrom v .up) nU) :=
          hu.elim (fun h' ↦ ⟨0, Or.inl h'⟩) fun ⟨he, n, h'⟩ ↦ ⟨n, Or.inr ⟨he, h'⟩⟩
        refine ⟨max nR nU + 1, Or.inr ⟨ho, fun d ↦ ?_⟩⟩
        cases d
        · exact hnR.elim Or.inl fun ⟨he, hw⟩ ↦ Or.inr ⟨he, gWinBy_mono (le_max_left _ _) hw⟩
        · exact hnU.elim Or.inl fun ⟨he, hw⟩ ↦ Or.inr ⟨he, gWinBy_mono (le_max_right _ _) hw⟩
  cases h1 : gOutcome I E v <;>
    (cases h2 : rule v (gOutcome I E (v.1 + 1, v.2)) (gOutcome I E (v.1, v.2 + 1)) <;> simp_all)

private lemma gWinLose_dependsOn_upper {I₁ I₂ : ℤ × ℤ → Option EnvelopeState}
    {E₁ E₂ : ℤ × ℤ → MoveDir → Option EnvelopeState} (v : ℤ × ℤ)
    (hI : ∀ u, v.1 ≤ u.1 → v.2 ≤ u.2 → I₁ u = I₂ u)
    (hE : ∀ u d, v.1 ≤ u.1 → v.2 ≤ u.2 → E₁ u d = E₂ u d) (n : ℕ) :
    (latticeWinBy I₁ E₁ v n ↔ latticeWinBy I₂ E₂ v n) ∧
      (latticeLoseBy I₁ E₁ v n ↔ latticeLoseBy I₂ E₂ v n) := by
  induction n generalizing v with
  | zero => exact ⟨by simp [latticeWinBy, hI v le_rfl le_rfl],
      by simp [latticeLoseBy, hI v le_rfl le_rfl]⟩
  | succ n ih =>
    have hR := ih (MoveDir.moveFrom v .right)
      (fun u a b ↦ hI u (by simp at a; omega) (by simpa using b))
      (fun u d a b ↦ hE u d (by simp at a; omega) (by simp at b; omega))
    have hU := ih (MoveDir.moveFrom v .up)
      (fun u a b ↦ hI u (by simpa using a) (by simp at b; omega))
      (fun u d a b ↦ hE u d (by simpa using a) (by simp at b; omega))
    have hdir : ∀ d : MoveDir, (E₁ v d = E₂ v d) ∧
        (latticeLoseBy I₁ E₁ (MoveDir.moveFrom v d) n ↔
          latticeLoseBy I₂ E₂ (MoveDir.moveFrom v d) n) ∧
        (latticeWinBy I₁ E₁ (MoveDir.moveFrom v d) n ↔
          latticeWinBy I₂ E₂ (MoveDir.moveFrom v d) n) := fun d ↦ match d with
      | .right => ⟨hE v .right le_rfl le_rfl, hR.2, hR.1⟩
      | .up => ⟨hE v .up le_rfl le_rfl, hU.2, hU.1⟩
    refine ⟨?_, ?_⟩
    · change I₁ v = some .W ∨ _ ↔ I₂ v = some .W ∨ _
      rw [hI v le_rfl le_rfl]
      exact or_congr Iff.rfl (and_congr Iff.rfl
        (exists_congr fun d ↦ by rw [(hdir d).1, (hdir d).2.1]))
    · change I₁ v = some .L ∨ _ ↔ I₂ v = some .L ∨ _
      rw [hI v le_rfl le_rfl]
      exact or_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun d ↦ by rw [(hdir d).1, (hdir d).2.2]))

lemma gOutcome_dependsOn_upper {I₁ I₂ : ℤ × ℤ → Option EnvelopeState}
    {E₁ E₂ : ℤ × ℤ → MoveDir → Option EnvelopeState} (v : ℤ × ℤ)
    (hI : ∀ u, v.1 ≤ u.1 → v.2 ≤ u.2 → I₁ u = I₂ u)
    (hE : ∀ u d, v.1 ≤ u.1 → v.2 ≤ u.2 → E₁ u d = E₂ u d) :
    gOutcome I₁ E₁ v = gOutcome I₂ E₂ v := by
  classical
  dsimp [gOutcome]
  simp only [exists_congr fun n ↦ (gWinLose_dependsOn_upper v hI hE n).1,
    exists_congr fun n ↦ (gWinLose_dependsOn_upper v hI hE n).2]

private lemma measurableSet_gWinLoseBy {B : Type*} [MeasurableSpace B]
    (I : B → ℤ × ℤ → Option EnvelopeState) (E : B → ℤ × ℤ → MoveDir → Option EnvelopeState)
    (hmI : ∀ v a, MeasurableSet {ω | I ω v = a})
    (hmE : ∀ v d a, MeasurableSet {ω | E ω v d = a}) (n : ℕ) :
    (∀ v, MeasurableSet {ω | latticeWinBy (I ω) (E ω) v n}) ∧
      (∀ v, MeasurableSet {ω | latticeLoseBy (I ω) (E ω) v n}) := by
  induction n with
  | zero => exact ⟨fun v ↦ hmI v (some .W), fun v ↦ hmI v (some .L)⟩
  | succ n ih =>
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [show {ω | latticeWinBy (I ω) (E ω) v (n + 1)} = {ω | I ω v = some .W} ∪
          ({ω | I ω v = none} ∩ ⋃ d : MoveDir, {ω | E ω v d = some .W} ∪
            ({ω | E ω v d = none} ∩ {ω | latticeLoseBy (I ω) (E ω) (MoveDir.moveFrom v d) n})) by
        ext ω; simp [latticeWinBy]]
      exact (hmI v (some .W)).union ((hmI v none).inter (MeasurableSet.iUnion fun d ↦
        (hmE v d (some .W)).union ((hmE v d none).inter (ih.2 _))))
    · rw [show {ω | latticeLoseBy (I ω) (E ω) v (n + 1)} = {ω | I ω v = some .L} ∪
          ({ω | I ω v = none} ∩ ⋂ d : MoveDir, {ω | E ω v d = some .L} ∪
            ({ω | E ω v d = none} ∩ {ω | latticeWinBy (I ω) (E ω) (MoveDir.moveFrom v d) n})) by
        ext ω; simp [latticeLoseBy]]
      exact (hmI v (some .L)).union ((hmI v none).inter (MeasurableSet.iInter fun d ↦
        (hmE v d (some .L)).union ((hmE v d none).inter (ih.1 _))))

lemma measurable_gOutcome {B : Type*} [MeasurableSpace B]
    (I : B → ℤ × ℤ → Option EnvelopeState) (E : B → ℤ × ℤ → MoveDir → Option EnvelopeState)
    (hcompat : ∀ ω v d, E ω v d = none → I ω (MoveDir.moveFrom v d) = none)
    (hmI : ∀ v a, MeasurableSet {ω | I ω v = a})
    (hmE : ∀ v d a, MeasurableSet {ω | E ω v d = a}) (v : ℤ × ℤ) :
    Measurable (fun ω ↦ gOutcome (I ω) (E ω) v) := by
  refine measurable_to_countable' fun a ↦ ?_
  have h1 : MeasurableSet {ω | ∃ n, latticeWinBy (I ω) (E ω) v n} := by
    rw [show {ω | ∃ n, latticeWinBy (I ω) (E ω) v n} = ⋃ n, {ω | latticeWinBy (I ω) (E ω) v n} by
      ext; simp]
    exact MeasurableSet.iUnion fun n ↦ (measurableSet_gWinLoseBy I E hmI hmE n).1 v
  have h2 : MeasurableSet {ω | ∃ n, latticeLoseBy (I ω) (E ω) v n} := by
    rw [show {ω | ∃ n, latticeLoseBy (I ω) (E ω) v n} = ⋃ n, {ω | latticeLoseBy (I ω) (E ω) v n} by
      ext; simp]
    exact MeasurableSet.iUnion fun n ↦ (measurableSet_gWinLoseBy I E hmI hmE n).2 v
  cases a
  · rw [show (fun ω ↦ gOutcome (I ω) (E ω) v) ⁻¹' {.L} = {ω | ∃ n, latticeLoseBy (I ω) (E ω) v n} by
      ext ω; simp [gOutcome_eq_L_iff (hcompat ω)]]
    exact h2
  · rw [show (fun ω ↦ gOutcome (I ω) (E ω) v) ⁻¹' {.D} =
        {ω | ∃ n, latticeWinBy (I ω) (E ω) v n}ᶜ ∩ {ω | ∃ n, latticeLoseBy (I ω) (E ω) v n}ᶜ by
      ext ω
      have hw := (gOutcome_eq_W_iff (I ω) (E ω) v).not
      have hl := (gOutcome_eq_L_iff (hcompat ω) v).not
      cases h : gOutcome (I ω) (E ω) v <;> simp_all]
    exact h1.compl.inter h2.compl
  · rw [show (fun ω ↦ gOutcome (I ω) (E ω) v) ⁻¹' {.W} = {ω | ∃ n, latticeWinBy (I ω) (E ω) v n} by
      ext ω; simp [gOutcome_eq_W_iff]]
    exact h1



@[simp] lemma swapEnv_def (a : EnvelopeState) :
    swapEnv a = match a with | .W => .L | .L => .W | .D => .D := rfl
@[simp] lemma evalPayoff_def (p : ℕ → Option EnvelopeState) :
    evalPayoff p = by
      classical
      exact if ∃ t, p t = some .W then .W else if ∃ t, p t = some .L then .L else .D := rfl
@[simp] lemma gPlayAt_zero (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir) :
    gPlayAt I E v₀ σ₁ σ₂ 0 = I v₀ := rfl
@[simp] lemma gPlayAt_succ (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v₀ : ℤ × ℤ) (σ₁ σ₂ : List MoveDir → MoveDir)
    (t : ℕ) :
    gPlayAt I E v₀ σ₁ σ₂ (t + 1) = match gPlayAt I E v₀ σ₁ σ₂ t with
      | some s => some s
      | none => (E (playPath v₀ σ₁ σ₂ t) (playMove σ₁ σ₂ t)).map
          (if Even t then id else swapEnv) := rfl
@[simp] lemma latticeWinBy_zero (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) :
    latticeWinBy I E v 0 ↔ I v = some .W := Iff.rfl
@[simp] lemma latticeWinBy_succ (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) (n : ℕ) :
    latticeWinBy I E v (n + 1) ↔ I v = some .W ∨ (I v = none ∧ ∃ d : MoveDir,
      E v d = some .W ∨ (E v d = none ∧ latticeLoseBy I E (MoveDir.moveFrom v d) n)) := Iff.rfl
@[simp] lemma latticeLoseBy_zero (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) :
    latticeLoseBy I E v 0 ↔ I v = some .L := Iff.rfl
@[simp] lemma latticeLoseBy_succ (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) (n : ℕ) :
    latticeLoseBy I E v (n + 1) ↔ I v = some .L ∨ (I v = none ∧ ∀ d : MoveDir,
      E v d = some .L ∨ (E v d = none ∧ latticeWinBy I E (MoveDir.moveFrom v d) n)) := Iff.rfl

lemma gOutcome_def (I : ℤ × ℤ → Option EnvelopeState)
    (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) :
    gOutcome I E v = by
      classical
      exact if ∃ n, latticeWinBy I E v n then .W
        else if ∃ n, latticeLoseBy I E v n then .L else .D := rfl

end Papers.arxiv_2405_12199
