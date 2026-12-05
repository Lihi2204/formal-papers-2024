module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard J. Nowakowski, Ethan J. Saunders,
   "Mis\`ere Cricket Pitch", arXiv:2411.17518, https://arxiv.org/abs/2411.17518. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17518.OneSideAndOddTails
public import Papers.arxiv_2411_17518.DisjunctiveSum

/-!
# Hereditary Closure, Introductory Examples, and Counterexamples

This module establishes the hereditarily closed property of Cricket Pitch together with the
remaining introductory blocking-universe examples and counterexamples for `arXiv:2411.17518`,
proved under standard Lean axioms:

1. **Hereditary closure**: rolling twice in the same direction equals a single combined roll
   (`CricketPitch.rollLeft_rollLeft`, `CricketPitch.rollRight_rollRight`), so every second-order
   same-player option of `G.toPGame` is already a first-order option
   (`CricketPitch.toPGame_moveLeft_moveLeft`, `CricketPitch.toPGame_moveRight_moveRight`).
2. **Even-bump examples**: `⊙ 2n ≡ 0` (`even_right_equiv_zero`), `2n ⊙ 2n ≢ 0`
   (`even_both_not_equiv_zero`), and `2n ⊙ 2n + 2n ⊙ 2n ≢ 0`
   (`even_both_double_not_equiv_zero`) in `SetTheory.PGame.blockingUniverse`.
3. **Refutation of `2,1 ⊙ + ⊙ 1,2 ≢ 0` and converse `1,2 ⊙ + ⊙ 2,1 ≢ 0`**: proves
   `two_one_left_add_one_two_right_equiv_zero` (`2,1 ⊙ + ⊙ 1,2 ≡ 0` in `blockingUniverse`)
   and `one_two_left_add_two_one_right_not_equiv_zero` (`1,2 ⊙ + ⊙ 2,1 ≢ 0`).
4. **Universal refutations of unguarded odd-tail removal**: `not_forall_odd_tail_removable`
   and `not_forall_odd_tail_removable_nonempty_left`.
-/

public section

namespace Papers.arxiv_2411_17518

open SetTheory

/-! ### 1. Hereditarily closed property -/

private theorem cleanList_append_cleanList (a b : List ℕ) :
    cleanList (a ++ (cleanList b).map (·.val)) = cleanList (a ++ b) := by
  induction a with
  | nil => simp
  | cons x t ih =>
    cases x with
    | zero => simp
    | succ n => simp [ih]

/-- Rolling left over `k₁` bumps and then over `k₂` more bumps produces the same board as a
single left roll over `k₁ + k₂` bumps. -/
theorem CricketPitch.rollLeft_rollLeft (G : CricketPitch) (k₁ k₂ : ℕ) :
    (G.rollLeft k₁).rollLeft k₂ = G.rollLeft (k₁ + k₂) := by
  apply CricketPitch.ext
  · simp [List.drop_drop]
  · simp only [CricketPitch.rollLeft_right, CricketPitch.rollLeft_left]
    rw [cleanList_append_cleanList, ← List.append_assoc, ← List.map_append,
      ← List.reverse_append, ← List.take_add]

/-- Rolling right over `k₁` bumps and then over `k₂` more bumps produces the same board as a
single right roll over `k₁ + k₂` bumps. -/
theorem CricketPitch.rollRight_rollRight (G : CricketPitch) (k₁ k₂ : ℕ) :
    (G.rollRight k₁).rollRight k₂ = G.rollRight (k₁ + k₂) := by
  rw [CricketPitch.rollRight_def, CricketPitch.rollRight_def, CricketPitch.swap_swap,
    CricketPitch.rollLeft_rollLeft, ← CricketPitch.rollRight_def]

/-- Every second-order Left option of `G.toPGame` is already a first-order Left option
(`G^{LL} ⊆ G^L`). -/
theorem CricketPitch.toPGame_moveLeft_moveLeft (G : CricketPitch) (i₁ : G.toPGame.LeftMoves)
    (i₂ : (G.toPGame.moveLeft i₁).LeftMoves) :
    ∃ i : G.toPGame.LeftMoves, (G.toPGame.moveLeft i₁).moveLeft i₂ = G.toPGame.moveLeft i := by
  let m₁ : Fin G.left.length := Equiv.cast (CricketPitch.leftMoves_toPGame G) i₁
  have h₁ : G.toPGame.moveLeft i₁ = (G.rollLeft (m₁.1 + 1)).toPGame :=
    CricketPitch.moveLeft_toPGame G i₁
  revert i₂
  rw [h₁]
  intro i₂
  let m₂ : Fin (G.rollLeft (m₁.1 + 1)).left.length :=
    Equiv.cast (CricketPitch.leftMoves_toPGame (G.rollLeft (m₁.1 + 1))) i₂
  have hlt : m₁.1 + 1 + m₂.1 < G.left.length := by
    have hm₂ : m₂.1 < (G.left.drop (m₁.1 + 1)).length := by
      simpa [CricketPitch.rollLeft_left] using m₂.isLt
    rw [List.length_drop] at hm₂
    omega
  refine ⟨(Equiv.cast (CricketPitch.leftMoves_toPGame G)).symm ⟨m₁.1 + 1 + m₂.1, hlt⟩, ?_⟩
  rw [CricketPitch.moveLeft_toPGame, CricketPitch.moveLeft_toPGame, Equiv.apply_symm_apply]
  change ((G.rollLeft (m₁.1 + 1)).rollLeft (m₂.1 + 1)).toPGame =
    (G.rollLeft (m₁.1 + 1 + m₂.1 + 1)).toPGame
  rw [CricketPitch.rollLeft_rollLeft]
  congr 2

/-- Every second-order Right option of `G.toPGame` is already a first-order Right option
(`G^{RR} ⊆ G^R`). -/
theorem CricketPitch.toPGame_moveRight_moveRight (G : CricketPitch) (j₁ : G.toPGame.RightMoves)
    (j₂ : (G.toPGame.moveRight j₁).RightMoves) :
    ∃ j : G.toPGame.RightMoves, (G.toPGame.moveRight j₁).moveRight j₂ = G.toPGame.moveRight j := by
  let m₁ : Fin G.right.length := Equiv.cast (CricketPitch.rightMoves_toPGame G) j₁
  have h₁ : G.toPGame.moveRight j₁ = (G.rollRight (m₁.1 + 1)).toPGame :=
    CricketPitch.moveRight_toPGame G j₁
  revert j₂
  rw [h₁]
  intro j₂
  let m₂ : Fin (G.rollRight (m₁.1 + 1)).right.length :=
    Equiv.cast (CricketPitch.rightMoves_toPGame (G.rollRight (m₁.1 + 1))) j₂
  have hlt : m₁.1 + 1 + m₂.1 < G.right.length := by
    have hm₂ : m₂.1 < (G.right.drop (m₁.1 + 1)).length := by
      simpa [CricketPitch.rollRight_right] using m₂.isLt
    rw [List.length_drop] at hm₂
    omega
  refine ⟨(Equiv.cast (CricketPitch.rightMoves_toPGame G)).symm ⟨m₁.1 + 1 + m₂.1, hlt⟩, ?_⟩
  rw [CricketPitch.moveRight_toPGame, CricketPitch.moveRight_toPGame, Equiv.apply_symm_apply]
  change ((G.rollRight (m₁.1 + 1)).rollRight (m₂.1 + 1)).toPGame =
    (G.rollRight (m₁.1 + 1 + m₂.1 + 1)).toPGame
  rw [CricketPitch.rollRight_rollRight]
  congr 2

/-! ### 2. Even-bump examples in the blocking universe -/

/-- In `blockingUniverse`, every even right one-bump board `⊙ 2n` is misère-equivalent to `0`. -/
theorem even_right_equiv_zero (n : ℕ+) :
    PGame.MisereEquivOn PGame.blockingUniverse
      (rightBump ⟨2 * n.val, Nat.mul_pos (by decide) n.pos⟩).toPGame 0 := by
  rw [← rightBumpNat_pnat ⟨2 * n.val, Nat.mul_pos (by decide) n.pos⟩]
  exact even_rightBump_misereEquiv_zero (even_two_mul n.val)

private def twoMulPNat (a : ℕ+) : ℕ+ := ⟨2 * a.val, Nat.mul_pos (by decide) a.pos⟩

private def twoMulSubOnePNat (a : ℕ+) : ℕ+ := ⟨2 * a.val - 1, by have := a.pos; omega⟩

private theorem rollLeft_even_both (a b : ℕ+) :
    (⟨[twoMulPNat a], [twoMulPNat b]⟩ : CricketPitch).rollLeft 1 =
      ⟨[], [twoMulSubOnePNat a, twoMulPNat b]⟩ := by
  apply CricketPitch.ext
  · simp
  · have hpos : 0 < (twoMulPNat a).val - 1 := by
      change 0 < 2 * a.val - 1
      have := a.pos; omega
    simp only [CricketPitch.rollLeft_right, List.take_succ_cons, List.take_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append]
    rw [cleanList_pos_cons hpos, cleanList_pos_cons (twoMulPNat b).pos, cleanList_nil]
    rfl

private theorem rollRight_one_after_rollLeft_one_eq_one (b : ℕ+) :
    (⟨[], [twoMulSubOnePNat 1, twoMulPNat b]⟩ : CricketPitch).rollRight 1 =
      rightBumpNat (2 * b.val) := by
  apply CricketPitch.ext
  · have h0 : (twoMulSubOnePNat 1).val - 1 = 0 := rfl
    simp only [CricketPitch.rollRight_left, List.take_succ_cons, List.take_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, rightBumpNat_left]
    rw [h0, cleanList_zero_cons]
  · change ((⟨[], [twoMulSubOnePNat 1, twoMulPNat b]⟩ : CricketPitch).rollRight 1).right =
      (rightBumpNat (twoMulPNat b).val).right
    rw [rightBumpNat_pnat]
    simp

private theorem rollRight_two_after_rollLeft_one_eq_one (b : ℕ+) :
    (⟨[], [twoMulSubOnePNat 1, twoMulPNat b]⟩ : CricketPitch).rollRight 2 =
      ⟨[twoMulSubOnePNat b], []⟩ := by
  apply CricketPitch.ext
  · have hpos : 0 < (twoMulPNat b).val - 1 := by
      change 0 < 2 * b.val - 1
      have := b.pos; omega
    have h0 : (twoMulSubOnePNat 1).val - 1 = 0 := rfl
    simp only [CricketPitch.rollRight_left, List.take_succ_cons, List.take_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.append_nil]
    rw [cleanList_pos_cons hpos, h0, cleanList_zero_cons]
    rfl
  · simp

private theorem rollRight_one_after_rollLeft_gt_one {a : ℕ+} (ha : 2 ≤ a.val) (b : ℕ+) :
    (⟨[], [twoMulSubOnePNat a, twoMulPNat b]⟩ : CricketPitch).rollRight 1 =
      ⟨[twoMulPNat ⟨a.val - 1, by omega⟩], [twoMulPNat b]⟩ := by
  apply CricketPitch.ext
  · have hpos : 0 < (twoMulSubOnePNat a).val - 1 := by
      change 0 < (2 * a.val - 1) - 1
      omega
    simp only [CricketPitch.rollRight_left, List.take_succ_cons, List.take_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append]
    rw [cleanList_pos_cons hpos, cleanList_nil]
    congr 1
    apply Subtype.ext
    change (2 * a.val - 1) - 1 = 2 * (a.val - 1)
    omega
  · simp

private theorem even_both_winsLeftFirst_false (a b : ℕ+) :
    (⟨[twoMulPNat a], [twoMulPNat b]⟩ : CricketPitch).winsLeftFirst = false := by
  induction hn : a.val using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    rw [CricketPitch.winsLeftFirst_eq_false_iff]
    refine ⟨by simp, fun i ↦ ?_⟩
    have hi : i.1 = 0 := Nat.lt_one_iff.mp i.isLt
    rw [hi, Nat.zero_add, rollLeft_even_both, CricketPitch.winsRightFirst_eq_true_iff]
    by_cases ha1 : a = 1
    · subst ha1
      refine Or.inr ⟨⟨1, by simp⟩, ?_⟩
      change ((⟨[], [twoMulSubOnePNat 1, twoMulPNat b]⟩ : CricketPitch).rollRight 2).winsLeftFirst
        = false
      rw [rollRight_two_after_rollLeft_one_eq_one]
      refine winsLeftFirst_eq_false_of_all_odd (by simp) (fun x hx ↦ ?_)
      simp only [List.mem_singleton] at hx
      rw [hx]
      exact ⟨b.val - 1, by have := b.pos; change 2 * b.val - 1 = 2 * (b.val - 1) + 1; omega⟩
    · have ha2 : 2 ≤ a.val := by
        have := a.pos
        have hne : a.val ≠ 1 := fun h ↦ ha1 (Subtype.ext h)
        omega
      refine Or.inr ⟨⟨0, by simp⟩, ?_⟩
      change ((⟨[], [twoMulSubOnePNat a, twoMulPNat b]⟩ : CricketPitch).rollRight 1).winsLeftFirst
        = false
      rw [rollRight_one_after_rollLeft_gt_one ha2 b]
      exact ih (a.val - 1) (by omega) ⟨a.val - 1, by omega⟩ rfl

/-- Any two-sided single-bump even position `2a ⊙ 2b` has misère outcome `P`. -/
theorem even_both_outcome (a b : ℕ+) :
    (⟨[⟨2 * a.val, Nat.mul_pos (by decide) a.pos⟩],
      [⟨2 * b.val, Nat.mul_pos (by decide) b.pos⟩]⟩ : CricketPitch).outcome = .P := by
  rw [CricketPitch.outcome_eq_P_iff]
  refine ⟨even_both_winsLeftFirst_false a b, ?_⟩
  rw [CricketPitch.winsRightFirst_def, CricketPitch.swap_mk]
  exact even_both_winsLeftFirst_false b a

/-- In `blockingUniverse`, the symmetric even board `2n ⊙ 2n` is not misère-equivalent to `0`. -/
theorem even_both_not_equiv_zero (n : ℕ+) :
    ¬ PGame.MisereEquivOn PGame.blockingUniverse
      (⟨[⟨2 * n.val, Nat.mul_pos (by decide) n.pos⟩],
        [⟨2 * n.val, Nat.mul_pos (by decide) n.pos⟩]⟩ : CricketPitch).toPGame 0 := by
  intro heq
  have ho := heq.blockingUniverse_misereOutcome_eq
  rw [← CricketPitch.outcome_eq_pgame, even_both_outcome n n, PGame.misereOutcome_zero] at ho
  simp at ho

private theorem even_both_add_not_misereWinsLeftFirst :
    ∀ m : ℕ, ∀ a b c d : ℕ+, a.val + c.val = m →
      ¬ ((⟨[twoMulPNat a], [twoMulPNat b]⟩ : CricketPitch).toPGame +
        (⟨[twoMulPNat c], [twoMulPNat d]⟩ : CricketPitch).toPGame).MisereWinsLeftFirst := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b c d hsum hwin
    let G₁ : CricketPitch := ⟨[twoMulPNat a], [twoMulPNat b]⟩
    let G₂ : CricketPitch := ⟨[twoMulPNat c], [twoMulPNat d]⟩
    have hne : ¬ IsEmpty (G₁.toPGame + G₂.toPGame).LeftMoves := by
      let i0 : G₁.toPGame.LeftMoves :=
        (Equiv.cast (CricketPitch.leftMoves_toPGame G₁)).symm ⟨0, by simp [G₁]⟩
      exact not_isEmpty_iff.mpr ⟨PGame.toLeftMovesAdd.symm (Sum.inl i0)⟩
    have hstep : ∀ (x y u v : ℕ+), x.val + u.val = m →
        ¬ (((⟨[twoMulPNat x], [twoMulPNat y]⟩ : CricketPitch).rollLeft 1).toPGame +
          (⟨[twoMulPNat u], [twoMulPNat v]⟩ : CricketPitch).toPGame).MisereWinsRightFirst →
        False := by
      intro x y u v hxu hnotR
      apply hnotR
      let H₁ : CricketPitch := (⟨[twoMulPNat x], [twoMulPNat y]⟩ : CricketPitch).rollLeft 1
      let H₂ : CricketPitch := ⟨[twoMulPNat u], [twoMulPNat v]⟩
      have hH₁ : H₁ = ⟨[], [twoMulSubOnePNat x, twoMulPNat y]⟩ := rollLeft_even_both x y
      have hlen : 0 < H₁.right.length := by rw [hH₁]; simp
      let j0 : H₁.toPGame.RightMoves :=
        (Equiv.cast (CricketPitch.rightMoves_toPGame H₁)).symm ⟨0, hlen⟩
      rw [PGame.misereWinsRightFirst_iff]
      refine Or.inr ⟨PGame.toRightMovesAdd.symm (Sum.inl j0), ?_⟩
      change ¬ ((H₁.toPGame + H₂.toPGame).moveRight
        (PGame.toRightMovesAdd.symm (Sum.inl j0))).MisereWinsLeftFirst
      rw [PGame.add_moveRight_inl, CricketPitch.moveRight_toPGame, Equiv.apply_symm_apply]
      change ¬ ((H₁.rollRight 1).toPGame + H₂.toPGame).MisereWinsLeftFirst
      by_cases hx1 : x = 1
      · subst hx1
        rw [hH₁, rollRight_one_after_rollLeft_one_eq_one y]
        have heq := PGame.misereEquivOn_iff.mp
          (even_rightBump_misereEquiv_zero (even_two_mul y.val))
          H₂.toPGame H₂.toPGame_mem_blockingUniverse
        rw [(PGame.Relabelling.zeroAdd H₂.toPGame).misereOutcome_eq,
          ← CricketPitch.outcome_eq_pgame] at heq
        have ho : H₂.outcome = .P := even_both_outcome u v
        rw [ho] at heq
        exact (PGame.misereOutcome_eq_P_iff.mp heq).1
      · have hx2 : 2 ≤ x.val := by
          have := x.pos
          have hne' : x.val ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
          omega
        rw [hH₁, rollRight_one_after_rollLeft_gt_one hx2 y]
        exact ih ((x.val - 1) + u.val) (by omega) ⟨x.val - 1, by omega⟩ y u v rfl
    rw [PGame.misereWinsLeftFirst_iff] at hwin
    rcases hwin with hem | hmv
    · exact hne hem
    · rw [PGame.exists_leftMoves_add] at hmv
      rcases hmv with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [PGame.add_moveLeft_inl, CricketPitch.moveLeft_toPGame] at hi
        have hi0 : (Equiv.cast (CricketPitch.leftMoves_toPGame G₁) i).1 = 0 :=
          Nat.lt_one_iff.mp (Equiv.cast (CricketPitch.leftMoves_toPGame G₁) i).isLt
        rw [hi0, Nat.zero_add] at hi
        exact hstep a b c d hsum hi
      · rw [PGame.add_moveLeft_inr, CricketPitch.moveLeft_toPGame] at hi
        have hi0 : (Equiv.cast (CricketPitch.leftMoves_toPGame G₂) i).1 = 0 :=
          Nat.lt_one_iff.mp (Equiv.cast (CricketPitch.leftMoves_toPGame G₂) i).isLt
        rw [hi0, Nat.zero_add] at hi
        rw [(PGame.Relabelling.addComm _ _).misereWinsRightFirst_iff] at hi
        exact hstep c d a b (by omega) hi

/-- In `blockingUniverse`, the disjunctive sum `2n ⊙ 2n + 2n ⊙ 2n` is not misère-equivalent
to `0`. -/
theorem even_both_double_not_equiv_zero (n : ℕ+) :
    let e : ℕ+ := ⟨2 * n.val, Nat.mul_pos (by decide) n.pos⟩
    let G : PGame.{0} := (⟨[e], [e]⟩ : CricketPitch).toPGame
    ¬ PGame.MisereEquivOn PGame.blockingUniverse (G + G) 0 := by
  dsimp only
  intro heq
  have ho := heq.blockingUniverse_misereOutcome_eq
  rw [PGame.misereOutcome_zero] at ho
  have hL : ((⟨[twoMulPNat n], [twoMulPNat n]⟩ : CricketPitch).toPGame +
      (⟨[twoMulPNat n], [twoMulPNat n]⟩ : CricketPitch).toPGame).MisereWinsLeftFirst :=
    (PGame.misereOutcome_eq_N_iff.mp ho).1
  exact even_both_add_not_misereWinsLeftFirst (n.val + n.val) n n n n rfl hL

/-! ### 3. Refutation of `2,1 ⊙ + ⊙ 1,2 ≢ 0` and converse `1,2 ⊙ + ⊙ 2,1 ≢ 0` -/

private noncomputable def twoOneProxy : PGame.{0} :=
  PGame.mk (Fin 2) PEmpty (fun i ↦ if i = 0 then 0 else -1) PEmpty.elim

private theorem isEmpty_rightMoves_twoOneProxy : IsEmpty twoOneProxy.RightMoves :=
  ⟨fun j ↦ PEmpty.elim j⟩

private theorem isBlocking_twoOneProxy : twoOneProxy.IsBlocking := by
  rw [twoOneProxy, PGame.isBlocking_mk_iff]
  refine ⟨fun hem ↦ (hem.false 0).elim, fun _ i ↦ ?_, fun i ↦ ?_, fun j ↦ PEmpty.elim j⟩
  · rcases i with ⟨_ | _ | n, hi⟩
    · left
      change IsEmpty (0 : PGame.{0}).RightMoves
      infer_instance
    · right
      change ∃ j : (-1 : PGame.{0}).RightMoves, IsEmpty ((-1 : PGame.{0}).moveRight j).RightMoves
      refine ⟨PGame.toRightMovesNeg.symm (default : (1 : PGame.{0}).LeftMoves), ?_⟩
      rw [PGame.moveRight_neg', PGame.one_moveLeft, PGame.neg_zero]
      infer_instance
    · omega
  · rcases i with ⟨_ | _ | n, hi⟩
    · exact PGame.isBlocking_zero
    · exact PGame.isBlocking_neg_one
    · omega

private theorem neg_twoOneProxy_eq :
    -twoOneProxy = PGame.mk PEmpty (Fin 2) PEmpty.elim (fun i ↦ if i = 0 then 0 else 1) := by
  rw [twoOneProxy, PGame.neg_mk]
  congr 1
  · funext x
    exact PEmpty.elim x
  · funext i
    split_ifs <;> simp [PGame.neg_zero]

private theorem neg_twoOneProxy_rightMoves : (-twoOneProxy).RightMoves = Fin 2 := by
  rw [neg_twoOneProxy_eq, PGame.rightMoves_mk]

private theorem neg_twoOneProxy_moveRight (j : (-twoOneProxy).RightMoves) :
    (-twoOneProxy).moveRight j =
      if Equiv.cast neg_twoOneProxy_rightMoves j = 0 then 0 else 1 :=
  PGame.moveRight_of_eq_mk neg_twoOneProxy_eq neg_twoOneProxy_rightMoves j

private theorem isEmpty_leftMoves_neg_twoOneProxy : IsEmpty (-twoOneProxy).LeftMoves := by
  rw [neg_twoOneProxy_eq]
  exact ⟨fun i ↦ PEmpty.elim i⟩

private theorem neg_one_add_one_misereEquiv_zero :
    PGame.MisereEquivOn PGame.blockingUniverse (-1 + 1 : PGame.{0}) 0 := by
  have rel : PGame.Relabelling (-1 + 1 : PGame.{0})
      ((rightBump 1).toPGame + (leftBump 1).toPGame) := by
    rw [rightBump_def, leftBump_def]
    exact CricketPitch.toPGame_rightBump_one_relabelling.symm.addCongr
      CricketPitch.toPGame_leftBump_one_relabelling.symm
  exact rel.misereEquivOn.trans one_rightBump_add_one_leftBump_misereEquiv_zero

private theorem not_neg_one_add_neg_twoOneProxy_add_misereWinsRightFirst
    {X : PGame.{0}} (hX : X.IsBlocking) (hem : IsEmpty X.LeftMoves) :
    ¬ (((-1 : PGame.{0}) + -twoOneProxy) + X).MisereWinsRightFirst := by
  revert hX hem
  refine PGame.Subsequent.induction X fun X ih hX hem hR ↦ ?_
  have hne : ¬ IsEmpty (((-1 : PGame.{0}) + -twoOneProxy) + X).RightMoves := by
    let j0 : (-1 : PGame.{0}).RightMoves :=
      PGame.toRightMovesNeg.symm (default : (1 : PGame.{0}).LeftMoves)
    exact not_isEmpty_iff.mpr
      ⟨PGame.toRightMovesAdd.symm (Sum.inl (PGame.toRightMovesAdd.symm (Sum.inl j0)))⟩
  have hL_neg1 : IsEmpty (-1 : PGame.{0}).LeftMoves := PGame.toLeftMovesNeg.isEmpty
  have hL_negT : IsEmpty (-twoOneProxy).LeftMoves := isEmpty_leftMoves_neg_twoOneProxy
  rw [PGame.misereWinsRightFirst_iff] at hR
  rcases hR with hemR | hmv
  · exact hne hemR
  · rw [PGame.exists_rightMoves_add] at hmv
    rcases hmv with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [PGame.add_moveRight_inl] at hj
      have hj' : ∃ k : ((-1 : PGame.{0}) + -twoOneProxy).RightMoves,
          ¬ (((-1 : PGame.{0}) + -twoOneProxy).moveRight k + X).MisereWinsLeftFirst := ⟨j, hj⟩
      rw [PGame.exists_rightMoves_add] at hj'
      rcases hj' with ⟨j1, hj1⟩ | ⟨j2, hj2⟩
      · rw [PGame.add_moveRight_inl, PGame.moveRight_neg', PGame.one_moveLeft,
          PGame.neg_zero] at hj1
        have hL0 : IsEmpty (0 : PGame.{0}).LeftMoves := inferInstance
        have hLsum1 : IsEmpty ((0 : PGame.{0}) + -twoOneProxy).LeftMoves := by
          have : IsEmpty ((0 : PGame.{0}).LeftMoves ⊕ (-twoOneProxy).LeftMoves) := instIsEmptySum
          exact PGame.toLeftMovesAdd.isEmpty
        have hLsum : IsEmpty (((0 : PGame.{0}) + -twoOneProxy) + X).LeftMoves := by
          have : IsEmpty (((0 : PGame.{0}) + -twoOneProxy).LeftMoves ⊕ X.LeftMoves) :=
            instIsEmptySum
          exact PGame.toLeftMovesAdd.isEmpty
        exact hj1 (PGame.misereWinsLeftFirst_of_isEmpty _)
      · rw [PGame.add_moveRight_inr, neg_twoOneProxy_moveRight] at hj2
        rcases h : Equiv.cast neg_twoOneProxy_rightMoves j2 with ⟨_ | _ | n, hn⟩
        · rw [h] at hj2
          change ¬ (((-1 : PGame.{0}) + 0) + X).MisereWinsLeftFirst at hj2
          have hL0 : IsEmpty (0 : PGame.{0}).LeftMoves := inferInstance
          have hLsum1 : IsEmpty ((-1 : PGame.{0}) + 0).LeftMoves := by
            have : IsEmpty ((-1 : PGame.{0}).LeftMoves ⊕ (0 : PGame.{0}).LeftMoves) :=
              instIsEmptySum
            exact PGame.toLeftMovesAdd.isEmpty
          have hLsum : IsEmpty (((-1 : PGame.{0}) + 0) + X).LeftMoves := by
            have : IsEmpty (((-1 : PGame.{0}) + 0).LeftMoves ⊕ X.LeftMoves) := instIsEmptySum
            exact PGame.toLeftMovesAdd.isEmpty
          exact hj2 (PGame.misereWinsLeftFirst_of_isEmpty _)
        · rw [h] at hj2
          change ¬ (((-1 : PGame.{0}) + 1) + X).MisereWinsLeftFirst at hj2
          have heq := PGame.misereEquivOn_iff.mp neg_one_add_one_misereEquiv_zero X
            (PGame.mem_blockingUniverse_iff.mpr hX)
          rw [(PGame.Relabelling.zeroAdd X).misereOutcome_eq, PGame.misereOutcome_eq_iff] at heq
          exact hj2 (heq.1.mpr (PGame.misereWinsLeftFirst_of_isEmpty X))
        · omega
    · rw [PGame.add_moveRight_inr] at hj
      rcases hX.leftCondition hem j with hemR | ⟨i, hi⟩
      · have hLsum1 : IsEmpty ((-1 : PGame.{0}) + -twoOneProxy).LeftMoves := by
          have : IsEmpty ((-1 : PGame.{0}).LeftMoves ⊕ (-twoOneProxy).LeftMoves) := instIsEmptySum
          exact PGame.toLeftMovesAdd.isEmpty
        have hLsum : IsEmpty (((-1 : PGame.{0}) + -twoOneProxy) + X.moveRight j).LeftMoves := by
          have : IsEmpty (((-1 : PGame.{0}) + -twoOneProxy).LeftMoves ⊕
            (X.moveRight j).LeftMoves) := instIsEmptySum
          exact PGame.toLeftMovesAdd.isEmpty
        exact hj (PGame.misereWinsLeftFirst_of_isEmpty _)
      · have hsub : PGame.Subsequent ((X.moveRight j).moveLeft i) X :=
          (PGame.Subsequent.moveLeft _ i).trans (PGame.Subsequent.moveRight _ j)
        have hnr := ih _ hsub ((hX.moveRight j).moveLeft i) hi
        apply hj
        rw [PGame.misereWinsLeftFirst_iff]
        refine Or.inr ⟨PGame.toLeftMovesAdd.symm (Sum.inr i), ?_⟩
        rw [PGame.add_moveLeft_inr]
        exact hnr

private theorem zero_misereLEOn_twoOneProxy_add_neg :
    PGame.MisereLEOn PGame.blockingUniverse (0 : PGame.{0}) (twoOneProxy + -twoOneProxy) := by
  rw [PGame.misereLEOn_iff]
  intro X hX
  rw [PGame.mem_blockingUniverse_iff] at hX
  rw [(PGame.Relabelling.zeroAdd X).misereOutcome_eq, PGame.misereOutcome_le_iff]
  revert hX
  refine PGame.Subsequent.induction X fun X ih hX ↦ ?_
  have h1 : X.MisereWinsLeftFirst → ((twoOneProxy + -twoOneProxy) + X).MisereWinsLeftFirst := by
    intro hXL
    rw [PGame.misereWinsLeftFirst_iff] at hXL ⊢
    rcases hXL with hem | ⟨i, hi⟩
    · let i1 : twoOneProxy.LeftMoves := (1 : Fin 2)
      refine Or.inr ⟨PGame.toLeftMovesAdd.symm (Sum.inl (PGame.toLeftMovesAdd.symm (Sum.inl i1))),
        ?_⟩
      rw [PGame.add_moveLeft_inl, PGame.add_moveLeft_inl]
      change ¬ (((-1 : PGame.{0}) + -twoOneProxy) + X).MisereWinsRightFirst
      exact not_neg_one_add_neg_twoOneProxy_add_misereWinsRightFirst hX hem
    · refine Or.inr ⟨PGame.toLeftMovesAdd.symm (Sum.inr i), ?_⟩
      rw [PGame.add_moveLeft_inr]
      exact mt (ih _ (PGame.Subsequent.moveLeft X i) (hX.moveLeft i)).2 hi
  have h2 : ((twoOneProxy + -twoOneProxy) + X).MisereWinsRightFirst → X.MisereWinsRightFirst := by
    intro hRX
    have hne : ¬ IsEmpty ((twoOneProxy + -twoOneProxy) + X).RightMoves := by
      let j0 : (-twoOneProxy).RightMoves := (Equiv.cast neg_twoOneProxy_rightMoves).symm 0
      exact not_isEmpty_iff.mpr
        ⟨PGame.toRightMovesAdd.symm (Sum.inl (PGame.toRightMovesAdd.symm (Sum.inr j0)))⟩
    rw [PGame.misereWinsRightFirst_iff] at hRX
    rcases hRX with hem | hmv
    · exact (hne hem).elim
    · rw [PGame.exists_rightMoves_add] at hmv
      rcases hmv with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [PGame.add_moveRight_inl] at hj
        have hj' : ∃ k : (twoOneProxy + -twoOneProxy).RightMoves,
            ¬ ((twoOneProxy + -twoOneProxy).moveRight k + X).MisereWinsLeftFirst := ⟨j, hj⟩
        rw [PGame.exists_rightMoves_add] at hj'
        rcases hj' with ⟨j1, _⟩ | ⟨j2, hj2⟩
        · exact (isEmpty_rightMoves_twoOneProxy.false j1).elim
        · rw [PGame.add_moveRight_inr, neg_twoOneProxy_moveRight] at hj2
          by_contra hXR
          rcases h : Equiv.cast neg_twoOneProxy_rightMoves j2 with ⟨_ | _ | n, hn⟩
          · rw [h] at hj2
            change ¬ ((twoOneProxy + 0) + X).MisereWinsLeftFirst at hj2
            apply hj2
            rw [PGame.misereWinsLeftFirst_iff]
            let i0 : twoOneProxy.LeftMoves := (0 : Fin 2)
            refine Or.inr ⟨PGame.toLeftMovesAdd.symm
              (Sum.inl (PGame.toLeftMovesAdd.symm (Sum.inl i0))), ?_⟩
            rw [PGame.add_moveLeft_inl, PGame.add_moveLeft_inl]
            change ¬ (((0 : PGame.{0}) + 0) + X).MisereWinsRightFirst
            have rel : PGame.Relabelling (((0 : PGame.{0}) + 0) + X) X :=
              ((PGame.Relabelling.zeroAdd 0).addCongr (PGame.Relabelling.refl X)).trans
                (PGame.Relabelling.zeroAdd X)
            rw [rel.misereWinsRightFirst_iff]
            exact hXR
          · rw [h] at hj2
            change ¬ ((twoOneProxy + 1) + X).MisereWinsLeftFirst at hj2
            apply hj2
            rw [PGame.misereWinsLeftFirst_iff]
            let i1 : twoOneProxy.LeftMoves := (1 : Fin 2)
            refine Or.inr ⟨PGame.toLeftMovesAdd.symm
              (Sum.inl (PGame.toLeftMovesAdd.symm (Sum.inl i1))), ?_⟩
            rw [PGame.add_moveLeft_inl, PGame.add_moveLeft_inl]
            change ¬ (((-1 : PGame.{0}) + 1) + X).MisereWinsRightFirst
            have heq := PGame.misereEquivOn_iff.mp neg_one_add_one_misereEquiv_zero X
              (PGame.mem_blockingUniverse_iff.mpr hX)
            rw [(PGame.Relabelling.zeroAdd X).misereOutcome_eq, PGame.misereOutcome_eq_iff] at heq
            rw [heq.2]
            exact hXR
          · omega
      · rw [PGame.add_moveRight_inr] at hj
        rw [PGame.misereWinsRightFirst_iff]
        exact Or.inr ⟨j, mt (ih _ (PGame.Subsequent.moveRight X j) (hX.moveRight j)).1 hj⟩
  exact ⟨h1, h2⟩

private theorem twoOneProxy_add_neg_misereEquiv_zero :
    PGame.MisereEquivOn PGame.blockingUniverse (twoOneProxy + -twoOneProxy) 0 := by
  have hle0 := zero_misereLEOn_twoOneProxy_add_neg
  have hneg := hle0.neg PGame.isMisereUniverse_blockingUniverse.neg_mem
  have rel_neg : PGame.Relabelling (-(twoOneProxy + -twoOneProxy)) (twoOneProxy + -twoOneProxy) :=
    by
      rw [PGame.neg_add, neg_neg]
      exact PGame.Relabelling.addComm (-twoOneProxy) twoOneProxy
  have hle1 : PGame.MisereLEOn PGame.blockingUniverse (twoOneProxy + -twoOneProxy) 0 := by
    have h0 : (-0 : PGame.{0}) = 0 := PGame.neg_zero
    rw [h0] at hneg
    exact rel_neg.symm.misereLEOn.trans hneg
  exact PGame.misereEquivOn_iff_le_and_ge.mpr ⟨hle1, hle0⟩

private theorem twoOne_misereEquiv_twoOneProxy :
    PGame.MisereEquivOn PGame.blockingUniverse
      (⟨[1, 2], []⟩ : CricketPitch).toPGame twoOneProxy := by
  let g : CricketPitch := ⟨[1, 2], []⟩
  rw [CricketPitch.toPGame_eq_mk g, twoOneProxy]
  refine PGame.MisereEquivOn.blockingUniverse_mk_congr (Equiv.refl (Fin 2))
    (Equiv.equivOfIsEmpty (Fin 0) PEmpty) (fun i ↦ ?_) (fun j ↦ Fin.elim0 j)
  rcases i with ⟨_ | _ | n, hi⟩
  · change PGame.MisereEquivOn PGame.blockingUniverse (g.rollLeft 1).toPGame 0
    have hroll : g.rollLeft 1 = leftBumpNat 2 := by
      apply CricketPitch.ext
      · simp [g, leftBumpNat_succ]
        rfl
      · simp only [g, CricketPitch.rollLeft_right, leftBumpNat_right, List.take_succ_cons,
          List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
          List.map_nil, List.append_nil]
        change cleanList [0] = []
        rw [cleanList_zero_cons]
    rw [hroll]
    exact even_leftBump_misereEquiv_zero (by decide)
  · change PGame.MisereEquivOn PGame.blockingUniverse (g.rollLeft 2).toPGame (-1)
    have hroll : g.rollLeft 2 = ⟨[], [1]⟩ := by
      apply CricketPitch.ext
      · simp [g]
      · simp only [g, CricketPitch.rollLeft_right, List.take_succ_cons, List.take_zero,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
          List.cons_append, List.append_nil]
        change cleanList [1, 0] = [1]
        rw [cleanList_succ_cons, cleanList_zero_cons]
        rfl
    rw [hroll]
    exact CricketPitch.toPGame_rightBump_one_relabelling.misereEquivOn
  · omega

private theorem oneTwo_misereEquiv_neg_twoOneProxy :
    PGame.MisereEquivOn PGame.blockingUniverse
      (⟨[], [1, 2]⟩ : CricketPitch).toPGame (-twoOneProxy) := by
  have hneg := PGame.MisereEquivOn.blockingUniverse_neg_iff.mpr twoOne_misereEquiv_twoOneProxy
  have rel : PGame.Relabelling (⟨[], [1, 2]⟩ : CricketPitch).toPGame
      (-(⟨[1, 2], []⟩ : CricketPitch).toPGame) := by
    have r := (CricketPitch.neg_toPGame_relabelling ⟨[1, 2], []⟩).symm
    simpa using r
  exact rel.misereEquivOn.trans hneg

/-- In `blockingUniverse`, `2,1 ⊙ + ⊙ 1,2` is misère-equivalent to `0` (refuting the claim
`2,1 ⊙ + ⊙ 1,2 ≢ 0`). -/
theorem two_one_left_add_one_two_right_equiv_zero :
    PGame.MisereEquivOn PGame.blockingUniverse
      ((⟨[1, 2], []⟩ : CricketPitch).toPGame + (⟨[], [1, 2]⟩ : CricketPitch).toPGame) 0 := by
  have hadd := twoOne_misereEquiv_twoOneProxy.blockingUniverse_add
    oneTwo_misereEquiv_neg_twoOneProxy
    (CricketPitch.isBlocking_toPGame ⟨[], [1, 2]⟩)
    isBlocking_twoOneProxy
  exact hadd.trans twoOneProxy_add_neg_misereEquiv_zero

/-- In `blockingUniverse`, the reversed sum `1,2 ⊙ + ⊙ 2,1` is not misère-equivalent to `0`. -/
theorem one_two_left_add_two_one_right_not_equiv_zero :
    ¬ PGame.MisereEquivOn PGame.blockingUniverse
      ((⟨[2, 1], []⟩ : CricketPitch).toPGame + (⟨[], [2, 1]⟩ : CricketPitch).toPGame) 0 := by
  let gL : CricketPitch := ⟨[2, 1], []⟩
  let gR : CricketPitch := ⟨[], [2, 1]⟩
  have hnotL : ¬ (gL.toPGame + gR.toPGame).MisereWinsLeftFirst := by
    intro hwin
    have hne : ¬ IsEmpty (gL.toPGame + gR.toPGame).LeftMoves := by
      let i0 : gL.toPGame.LeftMoves :=
        (Equiv.cast (CricketPitch.leftMoves_toPGame gL)).symm ⟨0, by decide⟩
      exact not_isEmpty_iff.mpr ⟨PGame.toLeftMovesAdd.symm (Sum.inl i0)⟩
    have h11 : ¬ (⟨[1], [1]⟩ : CricketPitch).toPGame.MisereWinsLeftFirst := by
      have ho := odd_tail_removable_empty_left_nonempty_counterexample.1
      rw [CricketPitch.outcome_eq_pgame] at ho
      exact (PGame.misereOutcome_eq_P_iff.mp ho).1
    rw [PGame.misereWinsLeftFirst_iff] at hwin
    rcases hwin with hem | hmv
    · exact hne hem
    · rw [PGame.exists_leftMoves_add] at hmv
      rcases hmv with ⟨i, hi⟩ | ⟨i, _⟩
      · rw [PGame.add_moveLeft_inl, CricketPitch.moveLeft_toPGame] at hi
        rcases hm : Equiv.cast (CricketPitch.leftMoves_toPGame gL) i with ⟨_ | _ | n, hn⟩
        · rw [hm] at hi
          have hrollL : gL.rollLeft 1 = ⟨[1], [1]⟩ := by
            apply CricketPitch.ext
            · simp [gL]
            · simp only [gL, CricketPitch.rollLeft_right, List.take_succ_cons, List.take_zero,
                List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
                List.append_nil]
              change cleanList [1] = [1]
              rw [cleanList_succ_cons, cleanList_nil]
              rfl
          change ¬ ((gL.rollLeft 1).toPGame + gR.toPGame).MisereWinsRightFirst at hi
          rw [hrollL] at hi
          apply hi
          rw [PGame.misereWinsRightFirst_iff]
          let j1 : gR.toPGame.RightMoves :=
            (Equiv.cast (CricketPitch.rightMoves_toPGame gR)).symm ⟨1, by decide⟩
          refine Or.inr ⟨PGame.toRightMovesAdd.symm (Sum.inr j1), ?_⟩
          rw [PGame.add_moveRight_inr, CricketPitch.moveRight_toPGame, Equiv.apply_symm_apply]
          have hrollR : gR.rollRight 2 = 0 := by
            apply CricketPitch.ext
            · simp only [gR, CricketPitch.rollRight_left, CricketPitch.zero_left,
                List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
                List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.append_nil]
              change cleanList [0, 1] = []
              rw [cleanList_zero_cons]
            · simp [gR]
          change ¬ ((⟨[1], [1]⟩ : CricketPitch).toPGame +
            (gR.rollRight 2).toPGame).MisereWinsLeftFirst
          rw [hrollR]
          have rel : PGame.Relabelling
              ((⟨[1], [1]⟩ : CricketPitch).toPGame + (0 : CricketPitch).toPGame)
              (⟨[1], [1]⟩ : CricketPitch).toPGame :=
            ((PGame.Relabelling.refl _).addCongr CricketPitch.toPGame_zero_relabelling).trans
              (PGame.Relabelling.addZero _)
          rw [rel.misereWinsLeftFirst_iff]
          exact h11
        · rw [hm] at hi
          have hrollL : gL.rollLeft 2 = 0 := by
            apply CricketPitch.ext
            · simp [gL]
            · simp only [gL, CricketPitch.rollLeft_right, CricketPitch.zero_right,
                List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
                List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.append_nil]
              change cleanList [0, 1] = []
              rw [cleanList_zero_cons]
          change ¬ ((gL.rollLeft 2).toPGame + gR.toPGame).MisereWinsRightFirst at hi
          rw [hrollL] at hi
          apply hi
          rw [PGame.misereWinsRightFirst_iff]
          let j0 : gR.toPGame.RightMoves :=
            (Equiv.cast (CricketPitch.rightMoves_toPGame gR)).symm ⟨0, by decide⟩
          refine Or.inr ⟨PGame.toRightMovesAdd.symm (Sum.inr j0), ?_⟩
          rw [PGame.add_moveRight_inr, CricketPitch.moveRight_toPGame, Equiv.apply_symm_apply]
          have hrollR : gR.rollRight 1 = ⟨[1], [1]⟩ := by
            apply CricketPitch.ext
            · simp only [gR, CricketPitch.rollRight_left, List.take_succ_cons, List.take_zero,
                List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
                List.append_nil]
              change cleanList [1] = [1]
              rw [cleanList_succ_cons, cleanList_nil]
              rfl
            · simp [gR]
          change ¬ ((0 : CricketPitch).toPGame + (gR.rollRight 1).toPGame).MisereWinsLeftFirst
          rw [hrollR]
          have rel : PGame.Relabelling
              ((0 : CricketPitch).toPGame + (⟨[1], [1]⟩ : CricketPitch).toPGame)
              (⟨[1], [1]⟩ : CricketPitch).toPGame :=
            (CricketPitch.toPGame_zero_relabelling.addCongr (PGame.Relabelling.refl _)).trans
              (PGame.Relabelling.zeroAdd _)
          rw [rel.misereWinsLeftFirst_iff]
          exact h11
        · simp only [gL, List.length_cons, List.length_nil] at hn
          omega
      · exact Fin.elim0 (Equiv.cast (CricketPitch.leftMoves_toPGame gR) i)
  intro heq
  have ho := heq.blockingUniverse_misereOutcome_eq
  rw [PGame.misereOutcome_zero] at ho
  exact hnotL (PGame.misereOutcome_eq_N_iff.mp ho).1

/-! ### 4. Universal refutations of unguarded odd-tail removal -/

/-- Removing an all-odd tail from the right side does not preserve misère outcome when the
remaining right prefix `β` is allowed to be empty. -/
theorem not_forall_odd_tail_removable :
    ¬ (∀ α β γ : List ℕ+, (∀ x ∈ γ, Odd x.val) →
      (⟨α, β ++ γ⟩ : CricketPitch).outcome = (⟨α, β⟩ : CricketPitch).outcome) := by
  intro hall
  have h := hall [] [] [1] (fun x hx ↦ by
    simp only [List.mem_singleton] at hx
    rw [hx]
    decide)
  exact odd_tail_removable_empty_counterexample.2.2 h

/-- Even when the left side `α` is required to be nonempty, removing an all-odd right tail does
not preserve misère outcome if the remaining right prefix `β` is empty. -/
theorem not_forall_odd_tail_removable_nonempty_left :
    ¬ (∀ α β γ : List ℕ+, α ≠ [] → (∀ x ∈ γ, Odd x.val) →
      (⟨α, β ++ γ⟩ : CricketPitch).outcome = (⟨α, β⟩ : CricketPitch).outcome) := by
  intro hall
  have h := hall [1] [] [1] (by simp) (fun x hx ↦ by
    simp only [List.mem_singleton] at hx
    rw [hx]
    decide)
  exact odd_tail_removable_empty_left_nonempty_counterexample.2.2 h

end Papers.arxiv_2411_17518
