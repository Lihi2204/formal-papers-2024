module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01131.ElementaryGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multi-Control Unitaries (Appendix A and Barenco Lemma 7.2)

Explicit elementary-gate implementations of multi-controlled NOT and multi-controlled
unitary operators `C_U^b` (`main.tex:156-160`, `318-336`):

- `andLadderClean`, `multiControlNotClean`: clean-ancilla `m`-controlled NOT (`2m - 3`
  generalized Toffolis, `m - 2` strict pure ancillas; Fig. 2(c)).
- `multiControlOp_appendixA_circuit`: Appendix A `C_U^b` using `1` call to `C_U^1`,
  `16n - 16` single-qubit gates, `12n - 12` CNOTs, and `n - 1` strict pure ancillas.
- `dirtyToggleBlock`, `multiControlNotDirty`: Barenco Lemma 7.2 dirty-ancilla `k`-controlled
  NOT (`4k - 8` generalized Toffolis, `0` clean ancillas, `k - 2` dirty ancillas).
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Matrix Finset Complex

/-! ### Appendix A: Clean-ancilla `C_X^b` and `C_U^b` (`main.tex:158`, `318-336`) -/

private def finCastSuccEmb {N m : ℕ} (f : Fin (m + 1) ↪ Fin N) : Fin m ↪ Fin N where
  toFun i := f i.castSucc
  inj' _ _ h := Fin.castSucc_injective _ (f.injective h)

@[simp]
private theorem finCastSuccEmb_apply {N m : ℕ} (f : Fin (m + 1) ↪ Fin N) (i : Fin m) :
    finCastSuccEmb f i = f i.castSucc := rfl

private def finTakeEmb {N a b : ℕ} (hab : a ≤ b) (f : Fin b ↪ Fin N) : Fin a ↪ Fin N where
  toFun i := f ⟨i.1, lt_of_lt_of_le i.2 hab⟩
  inj' _ _ h := Fin.ext (by simpa using congrArg Fin.val (f.injective h))

@[simp]
private theorem finTakeEmb_apply {N a b : ℕ} (hab : a ≤ b) (f : Fin b ↪ Fin N) (i : Fin a) :
    finTakeEmb hab f i = f ⟨i.1, lt_of_lt_of_le i.2 hab⟩ := rfl

private def finShiftEmb {N k : ℕ} (offset : ℕ) (hbound : offset + k ≤ N) : Fin k ↪ Fin N where
  toFun i := ⟨offset + i.1, by omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

@[simp]
private theorem finShiftEmb_apply {N k : ℕ} (offset : ℕ) (hbound : offset + k ≤ N) (i : Fin k) :
    finShiftEmb offset hbound i = ⟨offset + i.1, by omega⟩ := rfl

private theorem disj_castSucc_take {N m k k' : ℕ} (hk : k' ≤ k)
    {ctrls : Fin (m + 1) ↪ Fin N} {ancs : Fin k ↪ Fin N}
    (hdisj : ∀ i j, ctrls i ≠ ancs j) :
    ∀ i j, finCastSuccEmb ctrls i ≠ finTakeEmb hk ancs j :=
  fun i j ↦ hdisj i.castSucc ⟨j.1, lt_of_lt_of_le j.2 hk⟩

private theorem disj_castSucc {N m k : ℕ}
    {ctrls : Fin (m + 1) ↪ Fin N} {ancs : Fin k ↪ Fin N}
    (hdisj : ∀ i j, ctrls i ≠ ancs j) :
    ∀ i j, finCastSuccEmb ctrls i ≠ ancs j :=
  fun i j ↦ hdisj i.castSucc j

/-- Forward Toffoli ladder computing prefix conjunctions of `m` controls (`m ≥ 2`) matching
pattern `b` into `m - 1` clean ancillas `ancs` (so `ancs (m - 2)` holds `∀ i, x (ctrls i) == b i`).
Uses `m - 1` generalized Toffolis (`8m - 8` single-qubit gates, `6m - 6` CNOTs). -/
noncomputable def andLadderClean {N : ℕ} :
    ∀ {m : ℕ}, 2 ≤ m → (Fin m → Bool) →
      (ctrls : Fin m ↪ Fin N) → (ancs : Fin (m - 1) ↪ Fin N) →
      (∀ i j, ctrls i ≠ ancs j) → Circuit N
  | 0, hm, _, _, _, _ => absurd hm (by omega)
  | 1, hm, _, _, _, _ => absurd hm (by omega)
  | 2, _, b, ctrls, ancs, hdisj =>
      genToffoliCircuit (b 0) (b 1) false (ctrls 0) (ctrls 1) (ancs ⟨0, by omega⟩)
        (fun h ↦ by have := ctrls.injective h; simp at this)
        (hdisj 0 ⟨0, by omega⟩) (hdisj 1 ⟨0, by omega⟩)
  | m + 3, _, b, ctrls, ancs, hdisj =>
      andLadderClean (by omega) (fun i ↦ b i.castSucc) (finCastSuccEmb ctrls)
          (finTakeEmb (by omega) ancs) (disj_castSucc_take (by omega) hdisj) ++
        genToffoliCircuit true (b (Fin.last (m + 2))) false
          (ancs ⟨m, by omega⟩) (ctrls (Fin.last (m + 2))) (ancs ⟨m + 1, by omega⟩)
          (hdisj (Fin.last (m + 2)) ⟨m, by omega⟩).symm
          (fun h ↦ by have := ancs.injective h; simp at this)
          (hdisj (Fin.last (m + 2)) ⟨m + 1, by omega⟩)

theorem isOver_elementary_andLadderClean {N : ℕ} {m : ℕ} (hm : 2 ≤ m) (b : Fin m → Bool)
    (ctrls : Fin m ↪ Fin N) (ancs : Fin (m - 1) ↪ Fin N)
    (hdisj : ∀ i j, ctrls i ≠ ancs j) :
    (andLadderClean hm b ctrls ancs hdisj).IsOver elementaryGateSet := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        exact isOver_elementary_genToffoliCircuit _ _ _ _ _ _ _ _ _
      | succ m =>
        unfold andLadderClean
        exact isOver_append (ih (by omega) _ _ _ _)
          (isOver_elementary_genToffoliCircuit _ _ _ _ _ _ _ _ _)

theorem oneQubitCount_andLadderClean {N : ℕ} {m : ℕ} (hm : 2 ≤ m) (b : Fin m → Bool)
    (ctrls : Fin m ↪ Fin N) (ancs : Fin (m - 1) ↪ Fin N)
    (hdisj : ∀ i j, ctrls i ≠ ancs j) :
    oneQubitCount (andLadderClean hm b ctrls ancs hdisj) = 8 * (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        exact oneQubitCount_genToffoliCircuit _ _ _ _ _ _ _ _ _
      | succ m =>
        unfold andLadderClean
        rw [oneQubitCount_append, ih (by omega), oneQubitCount_genToffoliCircuit]
        omega

theorem cnotCount_andLadderClean {N : ℕ} {m : ℕ} (hm : 2 ≤ m) (b : Fin m → Bool)
    (ctrls : Fin m ↪ Fin N) (ancs : Fin (m - 1) ↪ Fin N)
    (hdisj : ∀ i j, ctrls i ≠ ancs j) :
    cnotCount (andLadderClean hm b ctrls ancs hdisj) = 6 * (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        exact cnotCount_genToffoliCircuit _ _ _ _ _ _ _ _ _
      | succ m =>
        unfold andLadderClean
        rw [cnotCount_append, ih (by omega), cnotCount_genToffoliCircuit]
        omega

/-- Prefix match predicate: all controls `0 .. r` satisfy `x (ctrls i) = b i`. -/
def prefixMatch {N m : ℕ} (b : Fin m → Bool) (ctrls : Fin m ↪ Fin N) (r : ℕ)
    (x : Fin N → Bool) : Bool :=
  decide (∀ i : Fin m, i.1 ≤ r → x (ctrls i) = b i)

theorem prefixMatch_eq_true_iff {N m : ℕ} (b : Fin m → Bool) (ctrls : Fin m ↪ Fin N) (r : ℕ)
    (x : Fin N → Bool) :
    prefixMatch b ctrls r x = true ↔ ∀ i : Fin m, i.1 ≤ r → x (ctrls i) = b i := by
  simp [prefixMatch]

theorem prefixMatch_update_outside {N m : ℕ} (b : Fin m → Bool) (ctrls : Fin m ↪ Fin N) (r : ℕ)
    (w : Fin N) (hw : ∀ i, ctrls i ≠ w) (x : Fin N → Bool) (v : Bool) :
    prefixMatch b ctrls r (Function.update x w v) = prefixMatch b ctrls r x := by
  simp only [prefixMatch]
  refine decide_eq_decide.mpr (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
  rw [Function.update_of_ne (hw i)]

theorem eval_andLadderClean_ket {N : ℕ} {m : ℕ} (hm : 2 ≤ m) (b : Fin m → Bool)
    (ctrls : Fin m ↪ Fin N) (ancs : Fin (m - 1) ↪ Fin N)
    (hdisj : ∀ i j, ctrls i ≠ ancs j) (x : Fin N → Bool)
    (hanc : ∀ j : Fin (m - 1), x (ancs j) = false) :
    Circuit.eval (andLadderClean hm b ctrls ancs hdisj) (ket x) =
      ket (fun w ↦
        if h : ∃ j : Fin (m - 1), ancs j = w then
          prefixMatch b ctrls (h.choose.1 + 1) x
        else x w) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        unfold andLadderClean
        rw [eval_genToffoliCircuit_ket]
        congr 1; funext w
        by_cases hw : w = ancs ⟨0, by omega⟩
        · subst hw
          have hex : ∃ j, ancs j = ancs ⟨0, by omega⟩ := ⟨⟨0, by omega⟩, rfl⟩
          rw [dite_eq_left hex, Function.update_self, hanc ⟨0, by omega⟩]
          have hch : hex.choose = ⟨0, by omega⟩ := ancs.injective hex.choose_spec
          rw [hch]
          simp only [Bool.false_xor, Bool.xor_false, prefixMatch]
          cases h0 : x (ctrls 0) <;> cases h1 : x (ctrls 1) <;>
            cases hb0 : b 0 <;> cases hb1 : b 1 <;>
            simp [Fin.forall_fin_two, h0, h1, hb0, hb1]
        · rw [Function.update_of_ne hw, dite_eq_right]
          rintro ⟨j, rfl⟩
          exact hw (congrArg ancs (Fin.ext (by have := j.2; omega)))
      | succ m =>
        unfold andLadderClean
        rw [Circuit.eval_append, ih (by omega) _ _ _ _ (fun j ↦ hanc ⟨j.1, by omega⟩),
          eval_genToffoliCircuit_ket]
        congr 1; funext w
        set ancs' : Fin (m + 1 + 1 - 1) ↪ Fin N := finTakeEmb (by omega) ancs
        set ctrls' : Fin (m + 2) ↪ Fin N := finCastSuccEmb ctrls
        set aLast : Fin N := ancs ⟨m + 1, by omega⟩
        set aPrev : Fin N := ancs ⟨m, by omega⟩
        set cLast : Fin N := ctrls (Fin.last (m + 2))
        by_cases hw : w = aLast
        · subst hw
          have hex : ∃ j, ancs j = aLast := ⟨⟨m + 1, by omega⟩, rfl⟩
          rw [dite_eq_left hex, Function.update_self]
          have hch : hex.choose = ⟨m + 1, by omega⟩ := ancs.injective hex.choose_spec
          rw [hch]
          have hnot_last : ¬∃ j, ancs' j = aLast := by
            rintro ⟨j, hj⟩
            have := congrArg Fin.val (ancs.injective hj)
            dsimp at this; omega
          have hex_prev : ∃ j, ancs' j = aPrev :=
            ⟨⟨m, by omega⟩, rfl⟩
          have hch_prev : hex_prev.choose = ⟨m, by omega⟩ := by
            ext
            simpa [ancs', finTakeEmb] using
              congrArg Fin.val (ancs.injective hex_prev.choose_spec)
          have hnot_cLast : ¬∃ j, ancs' j = cLast := by
            rintro ⟨j, hj⟩; exact hdisj (Fin.last (m + 2)) ⟨j.1, by omega⟩ hj.symm
          rw [dite_eq_right hnot_last, dite_eq_left hex_prev, dite_eq_right hnot_cLast, hch_prev,
            hanc ⟨m + 1, by omega⟩]
          simp only [Bool.false_xor, Bool.xor_false, beq_true, prefixMatch]
          by_cases hall : ∀ i : Fin (m + 3), i.1 ≤ m + 1 + 1 → x (ctrls i) = b i
          · rw [decide_eq_true hall]
            have h1 : ∀ i : Fin (m + 2), i.1 ≤ m + 1 → x (ctrls' i) = b i.castSucc :=
              fun i hi ↦ hall i.castSucc (by simp only [Fin.val_castSucc]; omega)
            have h2 : x cLast = b (Fin.last (m + 2)) := hall (Fin.last (m + 2)) (by simp)
            rw [decide_eq_true h1, h2, beq_self_eq_true]; rfl
          · rw [decide_eq_false hall]
            by_cases h1 : ∀ i : Fin (m + 2), i.1 ≤ m + 1 → x (ctrls' i) = b i.castSucc
            · have h2 : x cLast ≠ b (Fin.last (m + 2)) := by
                intro h2; apply hall; intro i _
                refine Fin.lastCases h2 (fun j ↦ h1 j (by omega)) i
              rw [decide_eq_true h1, beq_false_of_ne h2]; rfl
            · rw [decide_eq_false h1]; rfl
        · rw [Function.update_of_ne hw]
          by_cases hex : ∃ j, ancs j = w
          · rw [dite_eq_left hex]
            have hlt : hex.choose.1 < m + 1 := by
              by_contra hge
              have hbound := hex.choose.2
              have heq : hex.choose = ⟨m + 1, by omega⟩ :=
                Fin.ext (show hex.choose.1 = m + 1 by omega)
              exact hw (hex.choose_spec.symm.trans (congrArg ancs heq))
            have hex' : ∃ j, ancs' j = w :=
              ⟨⟨hex.choose.1, hlt⟩, hex.choose_spec⟩
            rw [dite_eq_left hex']
            have hch' : hex'.choose.1 = hex.choose.1 := by
              have := ancs.injective (hex'.choose_spec.trans hex.choose_spec.symm)
              simpa [ancs', finTakeEmb] using congrArg Fin.val this
            rw [hch']
            simp only [prefixMatch]
            exact decide_eq_decide.mpr
              ⟨fun h i hi ↦ h ⟨i.1, by omega⟩ hi, fun h i hi ↦ h i.castSucc hi⟩
          · rw [dite_eq_right hex, dite_eq_right]
            rintro ⟨j, rfl⟩
            exact hex ⟨⟨j.1, by omega⟩, rfl⟩

/-- Clean-ancilla `m`-controlled NOT `C_X^b` (`m ≥ 2`) targeting `t` using `m - 2` pure ancillas,
`2m - 3` generalized Toffolis (`16m - 24` single-qubit gates, `12m - 18` CNOTs; Fig. 2(c),
`main.tex:330`). -/
noncomputable def multiControlNotClean {N : ℕ} {m : ℕ} (hm : 2 ≤ m) (b : Fin m → Bool)
    (ctrls : Fin m ↪ Fin N) (t : Fin N) (ancs : Fin (m - 2) ↪ Fin N)
    (ht : ∀ i, ctrls i ≠ t) (hdisj : ∀ i j, ctrls i ≠ ancs j)
    (hta : ∀ j, ancs j ≠ t) : Circuit N :=
  match m, hm, b, ctrls, ancs, ht, hdisj, hta with
  | 2, _, b, ctrls, _, ht, _, _ =>
      genToffoliCircuit (b 0) (b 1) false (ctrls 0) (ctrls 1) t
        (fun h ↦ by have := ctrls.injective h; simp at this) (ht 0) (ht 1)
  | m + 3, _, b, ctrls, ancs, ht, hdisj, hta =>
      let fwd := andLadderClean (by omega) (fun i ↦ b i.castSucc)
        (finCastSuccEmb ctrls) ancs (disj_castSucc hdisj)
      let mid := genToffoliCircuit true (b (Fin.last (m + 2))) false
        (ancs ⟨m, by omega⟩) (ctrls (Fin.last (m + 2))) t
        (hdisj (Fin.last (m + 2)) ⟨m, by omega⟩).symm (hta ⟨m, by omega⟩) (ht (Fin.last (m + 2)))
      fwd ++ mid ++ adjointCircuit fwd

theorem isOver_elementary_multiControlNotClean {N m : ℕ} (hm : 2 ≤ m) (b : Fin m → Bool)
    (ctrls : Fin m ↪ Fin N) (t : Fin N) (ancs : Fin (m - 2) ↪ Fin N)
    (ht : ∀ i, ctrls i ≠ t) (hdisj : ∀ i j, ctrls i ≠ ancs j) (hta : ∀ j, ancs j ≠ t) :
    (multiControlNotClean hm b ctrls t ancs ht hdisj hta).IsOver elementaryGateSet := by
  match m, hm with
  | 2, _ => exact isOver_elementary_genToffoliCircuit _ _ _ _ _ _ _ _ _
  | m + 3, _ =>
    unfold multiControlNotClean
    have hfwd := isOver_elementary_andLadderClean (by omega : 2 ≤ m + 2)
      (fun i ↦ b i.castSucc) (finCastSuccEmb ctrls) ancs (disj_castSucc hdisj)
    exact isOver_append (isOver_append hfwd (isOver_elementary_genToffoliCircuit _ _ _ _ _ _ _ _ _))
      (isOver_elementary_adjointCircuit hfwd)

theorem oneQubitCount_multiControlNotClean {N m : ℕ} (hm : 2 ≤ m) (b : Fin m → Bool)
    (ctrls : Fin m ↪ Fin N) (t : Fin N) (ancs : Fin (m - 2) ↪ Fin N)
    (ht : ∀ i, ctrls i ≠ t) (hdisj : ∀ i j, ctrls i ≠ ancs j) (hta : ∀ j, ancs j ≠ t) :
    oneQubitCount (multiControlNotClean hm b ctrls t ancs ht hdisj hta) = 16 * m - 24 := by
  match m, hm with
  | 2, _ => exact oneQubitCount_genToffoliCircuit _ _ _ _ _ _ _ _ _
  | m + 3, _ =>
    unfold multiControlNotClean
    rw [oneQubitCount_append, oneQubitCount_append, oneQubitCount_adjointCircuit,
      oneQubitCount_andLadderClean, oneQubitCount_genToffoliCircuit]
    omega

theorem cnotCount_multiControlNotClean {N m : ℕ} (hm : 2 ≤ m) (b : Fin m → Bool)
    (ctrls : Fin m ↪ Fin N) (t : Fin N) (ancs : Fin (m - 2) ↪ Fin N)
    (ht : ∀ i, ctrls i ≠ t) (hdisj : ∀ i j, ctrls i ≠ ancs j) (hta : ∀ j, ancs j ≠ t) :
    cnotCount (multiControlNotClean hm b ctrls t ancs ht hdisj hta) = 12 * m - 18 := by
  match m, hm with
  | 2, _ => exact cnotCount_genToffoliCircuit _ _ _ _ _ _ _ _ _
  | m + 3, _ =>
    unfold multiControlNotClean
    rw [cnotCount_append, cnotCount_append, cnotCount_adjointCircuit,
      cnotCount_andLadderClean, cnotCount_genToffoliCircuit]
    omega

theorem eval_multiControlNotClean_ket {N m : ℕ} (hm : 2 ≤ m) (b : Fin m → Bool)
    (ctrls : Fin m ↪ Fin N) (t : Fin N) (ancs : Fin (m - 2) ↪ Fin N)
    (ht : ∀ i, ctrls i ≠ t) (hdisj : ∀ i j, ctrls i ≠ ancs j) (hta : ∀ j, ancs j ≠ t)
    (x : Fin N → Bool) (hanc : ∀ j : Fin (m - 2), x (ancs j) = false) :
    Circuit.eval (multiControlNotClean hm b ctrls t ancs ht hdisj hta) (ket x) =
      ket (Function.update x t (x t ^^ decide (∀ i : Fin m, x (ctrls i) = b i))) := by
  match m, hm with
  | 2, _ =>
    unfold multiControlNotClean
    rw [eval_genToffoliCircuit_ket]
    congr 1; funext w
    by_cases hw : w = t
    · subst hw; simp only [Function.update_self, Bool.xor_false]
      cases h0 : x (ctrls 0) <;> cases h1 : x (ctrls 1) <;>
        cases hb0 : b 0 <;> cases hb1 : b 1 <;>
        simp [Fin.forall_fin_two, h0, h1, hb0, hb1]
    · simp [Function.update_of_ne hw]
  | m + 3, _ =>
    unfold multiControlNotClean
    set ctrls' : Fin (m + 2) ↪ Fin N := finCastSuccEmb ctrls
    set hdisj' : ∀ i j, ctrls' i ≠ ancs j := disj_castSucc hdisj
    set fwd := andLadderClean (by omega) (fun i ↦ b i.castSucc) ctrls' ancs hdisj'
    rw [Circuit.eval_append, Circuit.eval_append,
      eval_andLadderClean_ket (by omega) _ ctrls' ancs hdisj' x hanc,
      eval_genToffoliCircuit_ket]
    -- Show the updated state equals `fwd.eval (ket x')` where `x' = update x t (...)`!
    set x' : Fin N → Bool :=
      Function.update x t (x t ^^ decide (∀ i : Fin (m + 3), x (ctrls i) = b i))
    have hanc' : ∀ j : Fin (m + 1), x' (ancs j) = false := fun j ↦ by
      dsimp [x']; rw [Function.update_of_ne (hta j)]; exact hanc j
    have heq_mid :
        (Function.update
          (fun w ↦ if h : ∃ j, ancs j = w then
            prefixMatch (fun i ↦ b i.castSucc) ctrls' (h.choose.1 + 1) x else x w)
          t
          ((if h : ∃ j, ancs j = t then
              prefixMatch (fun i ↦ b i.castSucc) ctrls' (h.choose.1 + 1) x else x t) ^^
            (((if h : ∃ j, ancs j = ancs ⟨m, by omega⟩ then
                prefixMatch (fun i ↦ b i.castSucc) ctrls' (h.choose.1 + 1) x
                else x (ancs ⟨m, by omega⟩)) == true) &&
              ((if h : ∃ j, ancs j = ctrls (Fin.last (m + 2)) then
                prefixMatch (fun i ↦ b i.castSucc) ctrls' (h.choose.1 + 1) x
                else x (ctrls (Fin.last (m + 2)))) == b (Fin.last (m + 2)))) ^^ false)) =
        (fun w ↦ if h : ∃ j, ancs j = w then
          prefixMatch (fun i ↦ b i.castSucc) ctrls' (h.choose.1 + 1) x' else x' w) := by
      have hnot_t : ¬∃ j, ancs j = t := fun ⟨j, hj⟩ ↦ hta j hj
      have hex_m : ∃ j, ancs j = ancs ⟨m, by omega⟩ := ⟨⟨m, by omega⟩, rfl⟩
      have hch_m : hex_m.choose = ⟨m, by omega⟩ := ancs.injective hex_m.choose_spec
      have hnot_c : ¬∃ j, ancs j = ctrls (Fin.last (m + 2)) :=
        fun ⟨j, hj⟩ ↦ hdisj (Fin.last (m + 2)) j hj.symm
      have hpm : ∀ r, prefixMatch (fun i ↦ b i.castSucc) ctrls' r x' =
          prefixMatch (fun i ↦ b i.castSucc) ctrls' r x := fun r ↦ by
        simp only [prefixMatch]
        refine decide_eq_decide.mpr (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
        have hxi : x' (ctrls' i) = x (ctrls' i) := Function.update_of_ne (ht i.castSucc) _ x
        rw [hxi]
      funext w
      by_cases hwt : w = t
      · subst hwt
        rw [Function.update_self, dite_eq_right hnot_t, dite_eq_right hnot_t,
          dite_eq_left hex_m, dite_eq_right hnot_c, hch_m]
        simp only [x', Function.update_self, Bool.xor_false, beq_true, prefixMatch]
        congr 1
        by_cases hall : ∀ i : Fin (m + 3), x (ctrls i) = b i
        · rw [decide_eq_true hall]
          have h1 : ∀ i : Fin (m + 2), i.1 ≤ m + 1 → x (ctrls' i) = b i.castSucc :=
            fun i _ ↦ hall i.castSucc
          have h2 : x (ctrls (Fin.last (m + 2))) = b (Fin.last (m + 2)) := hall _
          rw [decide_eq_true h1, h2, beq_self_eq_true]; rfl
        · rw [decide_eq_false hall]
          by_cases h1 : ∀ i : Fin (m + 2), i.1 ≤ m + 1 → x (ctrls' i) = b i.castSucc
          · have h2 : x (ctrls (Fin.last (m + 2))) ≠ b (Fin.last (m + 2)) := by
              intro h2; apply hall; intro i
              exact Fin.lastCases h2 (fun j ↦ h1 j (by omega)) i
            rw [decide_eq_true h1, beq_false_of_ne h2]; rfl
          · rw [decide_eq_false h1]; rfl
      · rw [Function.update_of_ne hwt]
        by_cases hex : ∃ j, ancs j = w
        · rw [dite_eq_left hex, dite_eq_left hex, hpm]
        · rw [dite_eq_right hex, dite_eq_right hex]; dsimp [x']; rw [Function.update_of_ne hwt]
    have hstep := eval_andLadderClean_ket (by omega) (fun i ↦ b i.castSucc) ctrls' ancs hdisj'
      x' hanc'
    exact (congrArg (fun f ↦ (adjointCircuit fwd).eval (ket f)) heq_mid).trans
      ((congrArg (adjointCircuit fwd).eval hstep.symm).trans
        (eval_adjointCircuit_eval fwd (ket x')))

private def ctrl1WiresEmb {n m : ℕ} (hn : 2 ≤ n) :
    Fin (1 + m) ↪ Fin ((n - 1) + (n + m)) where
  toFun k := if h0 : k.1 = 0 then ⟨n - 2, by omega⟩
    else ⟨(n - 1) + n + (k.1 - 1), by have := k.2; omega⟩
  inj' i j hij := by
    have hi2 := i.2; have hj2 := j.2
    dsimp only at hij
    split_ifs at hij with hi hj
    · exact Fin.ext (by omega)
    · have hv := congrArg Fin.val hij; dsimp only at hv; omega
    · have hv := congrArg Fin.val hij; dsimp only at hv; omega
    · have hv := congrArg Fin.val hij; dsimp only at hv; exact Fin.ext (by omega)

@[simp]
private theorem ctrl1WiresEmb_apply {n m : ℕ} (hn : 2 ≤ n) (k : Fin (1 + m)) :
    ctrl1WiresEmb hn k = if h0 : k.1 = 0 then ⟨n - 2, by omega⟩
      else ⟨(n - 1) + n + (k.1 - 1), by have := k.2; omega⟩ := rfl

/-- Appendix A (`main.tex:158`, `318-336`): exact implementation of the multi-control operator
`C_U^b` (Definition 1) for `n ≥ 2` controls and any `m`-qubit unitary `U` using `1` call to
`C_U^1`, `16n - 16` single-qubit gates, `12n - 12` CNOTs, and `n - 1` strict pure ancillas. -/
theorem multiControlOp_appendixA_circuit {n m : ℕ} (hn : 2 ≤ n) (b : Fin n → Bool) (U : Gate m) :
    let N := (n - 1) + (n + m)
    let ctrl1U : Gate (1 + m) := multiControlOp (fun _ : Fin 1 ↦ true) U
    ∃ (pre post : Circuit N) (w : Fin (1 + m) ↪ Fin N),
      pre.IsOver elementaryGateSet ∧
      post.IsOver elementaryGateSet ∧
      oneQubitCount pre + oneQubitCount post = 16 * n - 16 ∧
      cnotCount pre + cnotCount post = 12 * n - 12 ∧
      let C : Circuit N := pre ++ [⟨1 + m, ctrl1U, w⟩] ++ post
      HasPureAncilla (n - 1) (n + m) (Circuit.matrix C) ∧
      ∀ ψ : Qubits (n + m),
        Circuit.eval C (tensorState (ketZero (n - 1)) ψ) =
          tensorState (ketZero (n - 1)) (unitaryEquiv (multiControlOp b U) ψ) := by
  intro N ctrl1U
  let ancs : Fin (n - 1) ↪ Fin N := finShiftEmb 0 (by omega)
  let ctrls : Fin n ↪ Fin N := finShiftEmb (n - 1) (by omega)
  let hdisj : ∀ i j, ctrls i ≠ ancs j := fun i j h ↦ by
    have hv := congrArg Fin.val h; have := i.2; have := j.2
    dsimp only [ctrls, ancs] at hv
    rw [finShiftEmb_apply, finShiftEmb_apply] at hv; dsimp only at hv; omega
  let fwd : Circuit N := andLadderClean hn b ctrls ancs hdisj
  let flagWire : Fin N := ancs ⟨n - 2, by omega⟩
  let ctrl1Wires : Fin (1 + m) ↪ Fin N := ctrl1WiresEmb hn
  have hcw_apply (k : Fin (1 + m)) :
      ctrl1Wires k = if h0 : k.1 = 0 then flagWire
        else ⟨(n - 1) + n + (k.1 - 1), by have := k.2; omega⟩ := by
    dsimp only [ctrl1Wires, flagWire, ancs]
    rw [ctrl1WiresEmb_apply, finShiftEmb_apply]
    by_cases h0 : k.1 = 0
    · rw [dite_eq_left h0, dite_eq_left h0]; exact Fin.ext (by simp)
    · rw [dite_eq_right h0, dite_eq_right h0]
  let mid : PlacedGate N := ⟨1 + m, ctrl1U, ctrl1Wires⟩
  refine ⟨fwd, adjointCircuit fwd, ctrl1Wires, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOver_elementary_andLadderClean hn b ctrls ancs hdisj
  · exact isOver_elementary_adjointCircuit (isOver_elementary_andLadderClean hn b ctrls ancs hdisj)
  · rw [oneQubitCount_adjointCircuit, oneQubitCount_andLadderClean]; omega
  · rw [cnotCount_adjointCircuit, cnotCount_andLadderClean]; omega
  · dsimp only
    have hact_ket : ∀ (x : Fin n → Bool) (y : Fin m → Bool),
        Circuit.eval (fwd ++ [mid] ++ adjointCircuit fwd)
          (tensorState (ketZero (n - 1)) (tensorState (ket x) (ket y))) =
        tensorState (ketZero (n - 1))
          (unitaryEquiv (multiControlOp b U) (tensorState (ket x) (ket y))) := by
      intro x y
      rw [ketZero_eq, tensorState_ket, tensorState_ket, Circuit.eval_append,
        Circuit.eval_append]
      set z0 : Fin N → Bool := joinBits (zeroBits (n - 1)) (joinBits x y)
      have hz0_anc : ∀ j : Fin (n - 1), z0 (ancs j) = false := fun j ↦ by
        have hidx : ancs j = Fin.castAdd (n + m) j := Fin.ext (by
          simp [ancs])
        rw [hidx]
        simp only [z0, joinBits_castAdd, zeroBits_apply]
      have hz0_ctrl : ∀ i : Fin n, z0 (ctrls i) = x i := fun i ↦ by
        have hidx : ctrls i = Fin.natAdd (n - 1) (Fin.castAdd m i) := Fin.ext (by
          simp [ctrls])
        rw [hidx]
        simp only [z0, joinBits_natAdd, joinBits_castAdd]
      have hz0_tgt : ∀ j : Fin m, z0 ⟨(n - 1) + n + j.1, by omega⟩ = y j := fun j ↦ by
        have hidx : (⟨(n - 1) + n + j.1, by omega⟩ : Fin N) =
            Fin.natAdd (n - 1) (Fin.natAdd n j) := Fin.ext (by simp; omega)
        rw [hidx]
        simp only [z0, joinBits_natAdd]
      have hfwd_ket := eval_andLadderClean_ket hn b ctrls ancs hdisj z0 hz0_anc
      rw [hfwd_ket]
      set z1 : Fin N → Bool := fun w ↦
        if h : ∃ j : Fin (n - 1), ancs j = w then
          prefixMatch b ctrls (h.choose.1 + 1) z0
        else z0 w
      have hflag : z1 flagWire = decide (x = b) := by
        have hex : ∃ j : Fin (n - 1), ancs j = flagWire := ⟨⟨n - 2, by omega⟩, rfl⟩
        simp only [z1, dite_eq_left hex]
        have hch : hex.choose = ⟨n - 2, by omega⟩ := ancs.injective hex.choose_spec
        rw [hch, prefixMatch]
        refine decide_eq_decide.mpr ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ ?_⟩
        · rw [← hz0_ctrl i]; exact h i (by have := i.2; dsimp only; omega)
        · rw [hz0_ctrl i, h]
      have hz1_comp : z1 ∘ ctrl1Wires = joinBits (fun _ : Fin 1 ↦ decide (x = b)) y := by
        funext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · have hi : (Fin.castAdd m i).1 = 0 := by simp [Fin.eq_zero i]
          simp only [Function.comp_apply, hcw_apply, hi, ↓reduceDIte, hflag, joinBits_castAdd]
        · have hj : ¬(Fin.natAdd 1 j).1 = 0 := by simp
          simp only [Function.comp_apply, hcw_apply, hj, ↓reduceDIte, joinBits_natAdd]
          have hnot_anc : ¬∃ a : Fin (n - 1), ancs a = ⟨(n - 1) + n + j.1, by omega⟩ := by
            rintro ⟨a, ha⟩; have hv := congrArg Fin.val ha; have := a.2
            dsimp only [ancs] at hv; rw [finShiftEmb_apply] at hv; dsimp only at hv; omega
          have heq_idx : (⟨(n - 1) + n + ((Fin.natAdd 1 j).1 - 1), by omega⟩ : Fin N) =
              ⟨(n - 1) + n + j.1, by omega⟩ := Fin.ext (by simp)
          rw [heq_idx]
          simp only [z1, dite_eq_right hnot_anc, hz0_tgt]
      -- Compute `mid.eval (ket z1)`.
      have hmid_eval :
          Circuit.eval [mid] (ket z1) =
            if x = b then
              ∑ y' : Fin m → Bool, (U : Matrix _ _ ℂ) y' y •
                ket (fun w ↦
                  if h : ∃ j : Fin (n - 1), ancs j = w then
                    prefixMatch b ctrls (h.choose.1 + 1)
                      (joinBits (zeroBits (n - 1)) (joinBits x y'))
                  else joinBits (zeroBits (n - 1)) (joinBits x y') w)
            else ket z1 := by
        simp only [Circuit.eval_cons, Circuit.eval_nil]
        ext w
        rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
        simp only [mid, hz1_comp]
        have hpm_indep : ∀ (y' : Fin m → Bool) (r : ℕ),
            prefixMatch b ctrls r (joinBits (zeroBits (n - 1)) (joinBits x y')) =
              prefixMatch b ctrls r z0 := fun y' r ↦ by
          simp only [prefixMatch]
          refine decide_eq_decide.mpr (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
          have h1 : (joinBits (zeroBits (n - 1)) (joinBits x y')) (ctrls i) = x i := by
            have hidx : ctrls i = Fin.natAdd (n - 1) (Fin.castAdd m i) := Fin.ext (by
              simp [ctrls])
            rw [hidx]
            simp only [joinBits_natAdd, joinBits_castAdd]
          rw [h1, hz0_ctrl i]
        by_cases hxb : x = b
        · rw [ite_eq_left hxb]
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
          have hw_y : ∀ y' : Fin m → Bool,
              (w = fun u ↦ if h : ∃ j : Fin (n - 1), ancs j = u then
                prefixMatch b ctrls (h.choose.1 + 1)
                  (joinBits (zeroBits (n - 1)) (joinBits x y'))
              else joinBits (zeroBits (n - 1)) (joinBits x y') u) ↔
              (∀ j, (¬∃ i, ctrl1Wires i = j) → w j = z1 j) ∧
                w flagWire = true ∧
                (fun j : Fin m ↦ w ⟨(n - 1) + n + j.1, by omega⟩) = y' := by
            intro y'
            constructor
            · intro hw
              refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
              · rw [hw]
                by_cases ha : ∃ a : Fin (n - 1), ancs a = j
                · simp only [dite_eq_left ha, z1, hpm_indep]
                · simp only [dite_eq_right ha, z1]
                  have hlt : j.1 < (n - 1) + n := by
                    by_contra hge
                    apply hj
                    refine ⟨⟨j.1 - ((n - 1) + n) + 1, by omega⟩, ?_⟩
                    rw [hcw_apply]
                    ext; simp only [show ¬(j.1 - ((n - 1) + n) + 1 = 0) by omega, ↓reduceDIte]
                    omega
                  have hge : n - 1 ≤ j.1 := by
                    by_contra hlt2
                    exact ha ⟨⟨j.1, by omega⟩, Fin.ext (by simp [ancs])⟩
                  have hidx : j = Fin.natAdd (n - 1) (Fin.castAdd m ⟨j.1 - (n - 1), by omega⟩) :=
                    Fin.ext (by simp; omega)
                  dsimp only [z0]
                  rw [hidx, joinBits_natAdd, joinBits_castAdd, joinBits_natAdd, joinBits_castAdd]
              · rw [hw]; dsimp only
                have hex : ∃ a : Fin (n - 1), ancs a = flagWire := ⟨⟨n - 2, by omega⟩, rfl⟩
                rw [dite_eq_left hex, hpm_indep]
                simpa [z1, dite_eq_left hex, hxb] using hflag
              · funext j
                rw [hw]; dsimp only
                have hnot_anc : ¬∃ a : Fin (n - 1), ancs a = ⟨(n - 1) + n + j.1, by omega⟩ := by
                  rintro ⟨a, ha⟩; have hv := congrArg Fin.val ha; have := a.2
                  dsimp only [ancs] at hv; rw [finShiftEmb_apply] at hv; dsimp only at hv; omega
                rw [dite_eq_right hnot_anc]
                have hidx : (⟨(n - 1) + n + j.1, by omega⟩ : Fin N) =
                    Fin.natAdd (n - 1) (Fin.natAdd n j) := Fin.ext (by simp; omega)
                rw [hidx, joinBits_natAdd, joinBits_natAdd]
            · rintro ⟨hoff, hwf, hwt⟩
              funext u
              by_cases hu_flag : u = flagWire
              · subst hu_flag
                have hex : ∃ a : Fin (n - 1), ancs a = flagWire := ⟨⟨n - 2, by omega⟩, rfl⟩
                rw [dite_eq_left hex, hpm_indep, hwf]
                simpa [z1, dite_eq_left hex, hxb] using hflag.symm
              · by_cases hu_tgt : (n - 1) + n ≤ u.1
                · have hnot_anc : ¬∃ a : Fin (n - 1), ancs a = u := by
                    rintro ⟨a, ha⟩; have hv := congrArg Fin.val ha; have := a.2
                    dsimp only [ancs] at hv; rw [finShiftEmb_apply] at hv; dsimp only at hv; omega
                  rw [dite_eq_right hnot_anc]
                  have hidx : u = Fin.natAdd (n - 1) (Fin.natAdd n
                      ⟨u.1 - ((n - 1) + n), by omega⟩) := Fin.ext (by simp; omega)
                  have hwt' := congrFun hwt ⟨u.1 - ((n - 1) + n), by omega⟩
                  have heq_u : (⟨(n - 1) + n + (u.1 - ((n - 1) + n)), by omega⟩ : Fin N) = u :=
                    Fin.ext (by simp; omega)
                  rw [heq_u] at hwt'
                  conv_rhs => rw [hidx]
                  rw [joinBits_natAdd, joinBits_natAdd, ← hwt']
                · have hnot_cw : ¬∃ i, ctrl1Wires i = u := by
                    rintro ⟨i, hi⟩
                    rw [hcw_apply] at hi
                    split_ifs at hi with h0
                    · exact hu_flag hi.symm
                    · have hv := congrArg Fin.val hi; dsimp only at hv; omega
                  rw [hoff u hnot_cw]
                  by_cases ha : ∃ a : Fin (n - 1), ancs a = u
                  · simp only [z1, dite_eq_left ha, hpm_indep]
                  · simp only [z1, dite_eq_right ha]
                    have hge : n - 1 ≤ u.1 := by
                      by_contra hlt2
                      exact ha ⟨⟨u.1, by omega⟩, Fin.ext (by simp [ancs])⟩
                    have hidx : u = Fin.natAdd (n - 1) (Fin.castAdd m ⟨u.1 - (n - 1), by omega⟩) :=
                      Fin.ext (by simp; omega)
                    dsimp only [z0]
                    rw [hidx, joinBits_natAdd, joinBits_castAdd, joinBits_natAdd, joinBits_castAdd]
          by_cases hoff : ∀ j, (¬∃ i, ctrl1Wires i = j) → w j = z1 j
          · rw [ite_eq_left hoff]
            dsimp only [ctrl1U]
            rw [multiControlOp_apply]
            have hwf_iff : (splitBits (w ∘ ctrl1Wires)).1 = (fun _ : Fin 1 ↦ true) ↔
                w flagWire = true := by
              constructor
              · intro h; simpa [hcw_apply] using congrFun h 0
              · intro h; funext i; rw [Fin.eq_zero i]; simpa [hcw_apply] using h
            simp only [splitBits_joinBits, decide_eq_true hxb, hwf_iff]
            by_cases hwf : w flagWire = true
            · simp only [hwf, ↓reduceIte]
              set y0 : Fin m → Bool := fun j ↦ w ⟨(n - 1) + n + j.1, by omega⟩
              rw [Finset.sum_eq_single y0]
              · have hwy0 : w = _ := (hw_y y0).mpr ⟨hoff, hwf, rfl⟩
                rw [ite_eq_left hwy0, mul_one]
                have hsb : (splitBits (w ∘ ctrl1Wires)).2 = y0 := by
                  funext j
                  simp only [splitBits_snd, Function.comp_apply, hcw_apply, y0]
                  have hj : ¬(Fin.natAdd 1 j).1 = 0 := by simp
                  simp only [hj, ↓reduceDIte]
                  congr 1; ext; simp
                rw [hsb]
              · intro y' _ hy'
                have hne : w ≠ _ := fun h ↦ hy' ((hw_y y').mp h).2.2.symm
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [hwf, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun y' _ ↦ ?_
              have hne : w ≠ _ := fun h ↦ hwf ((hw_y y').mp h).2.1
              simp [hne]
          · rw [ite_eq_right hoff]
            symm
            refine Finset.sum_eq_zero fun y' _ ↦ ?_
            have hne : w ≠ _ := fun h ↦ hoff ((hw_y y').mp h).1
            simp [hne]
        · rw [ite_eq_right hxb, ket_apply]
          by_cases hoff : ∀ j, (¬∃ i, ctrl1Wires i = j) → w j = z1 j
          · rw [ite_eq_left hoff]
            dsimp only [ctrl1U]
            rw [multiControlOp_apply]
            simp only [splitBits_joinBits, decide_eq_false hxb]
            have hne_t : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
              simpa using congrFun h 0
            rw [ite_eq_right hne_t]
            have heq_w : (w = z1) ↔
                (splitBits (w ∘ ctrl1Wires)).1 = (fun _ : Fin 1 ↦ false) ∧
                  (splitBits (w ∘ ctrl1Wires)).2 = y := by
              constructor
              · rintro rfl; simp [hz1_comp, decide_eq_false hxb]
              · rintro ⟨h1, h2⟩
                funext u
                by_cases hu : ∃ i, ctrl1Wires i = u
                · obtain ⟨i, rfl⟩ := hu
                  refine Fin.addCases (fun i0 ↦ ?_) (fun j ↦ ?_) i
                  · have h10 := congrFun h1 i0
                    have hi : (Fin.castAdd m i0).1 = 0 := by simp [Fin.eq_zero i0]
                    simp only [splitBits_fst, Function.comp_apply, hcw_apply, hi,
                      ↓reduceDIte] at h10 ⊢
                    rw [h10, hflag, decide_eq_false hxb]
                  · have h2j := congrFun h2 j
                    have hj : ¬(Fin.natAdd 1 j).1 = 0 := by simp
                    simp only [splitBits_snd, Function.comp_apply, hcw_apply, hj,
                      ↓reduceDIte] at h2j ⊢
                    have hnot_anc : ¬∃ a : Fin (n - 1),
                        ancs a = ⟨(n - 1) + n + j.1, by omega⟩ := by
                      rintro ⟨a, ha⟩; have hv := congrArg Fin.val ha; have := a.2
                      dsimp only [ancs] at hv; rw [finShiftEmb_apply] at hv
                      dsimp only at hv; omega
                    have heq_idx : (⟨(n - 1) + n + ((Fin.natAdd 1 j).1 - 1), by omega⟩ : Fin N) =
                        ⟨(n - 1) + n + j.1, by omega⟩ := Fin.ext (by simp)
                    rw [heq_idx] at h2j ⊢
                    rw [h2j]
                    simp only [z1, dite_eq_right hnot_anc, hz0_tgt]
                · exact hoff u hu
            by_cases h1 : (splitBits (w ∘ ctrl1Wires)).1 = (fun _ : Fin 1 ↦ false)
            · simp only [h1, ↓reduceIte]
              by_cases h2 : (splitBits (w ∘ ctrl1Wires)).2 = y
              · rw [ite_eq_left h2, ite_eq_left (heq_w.mpr ⟨h1, h2⟩)]
              · have hne : w ≠ z1 := fun h ↦ h2 (heq_w.mp h).2
                simp [h2, hne]
            · have hne : w ≠ z1 := fun h ↦ h1 (heq_w.mp h).1
              simp [h1, hne]
          · rw [ite_eq_right hoff]
            have hne : w ≠ z1 := fun h ↦ hoff fun j _ ↦ by rw [h]
            simp [hne]
      rw [hmid_eval, ← tensorState_ket x y, unitaryEquiv_multiControlOp_tensor]
      by_cases hxb : x = b
      · rw [ite_eq_left hxb, ite_eq_left hxb, map_sum]
        have hres :
            ∑ y' : Fin m → Bool,
              Circuit.eval (adjointCircuit fwd)
                ((U : Matrix _ _ ℂ) y' y •
                  ket (fun w ↦
                    if h : ∃ j : Fin (n - 1), ancs j = w then
                      prefixMatch b ctrls (h.choose.1 + 1)
                        (joinBits (zeroBits (n - 1)) (joinBits x y'))
                    else joinBits (zeroBits (n - 1)) (joinBits x y') w)) =
            ∑ y' : Fin m → Bool,
              (U : Matrix _ _ ℂ) y' y •
                ket (joinBits (zeroBits (n - 1)) (joinBits x y')) := by
          refine Finset.sum_congr rfl fun y' _ ↦ ?_
          rw [map_smul]
          congr 1
          have hanc_y' : ∀ j : Fin (n - 1),
              (joinBits (zeroBits (n - 1)) (joinBits x y')) (ancs j) = false := fun j ↦ by
            have hidx : ancs j = Fin.castAdd (n + m) j := Fin.ext (by simp [ancs])
            rw [hidx]
            simp only [joinBits_castAdd, zeroBits_apply]
          rw [← eval_andLadderClean_ket hn b ctrls ancs hdisj _ hanc_y',
            eval_adjointCircuit_eval]
        rw [hres]
        ext z
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, tensorState_apply,
          unitaryEquiv_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (splitBits (splitBits z).2).2]
        · have heq_z :
              (z = joinBits (zeroBits (n - 1)) (joinBits x (splitBits (splitBits z).2).2)) ↔
                (splitBits z).1 = zeroBits (n - 1) ∧ (splitBits (splitBits z).2).1 = x := by
            constructor
            · intro hz; rw [hz]; simp
            · rintro ⟨h1, h2⟩
              conv_lhs => rw [← joinBits_splitBits z, h1, ← joinBits_splitBits (splitBits z).2, h2]
          by_cases hz : (splitBits z).1 = zeroBits (n - 1) ∧ (splitBits (splitBits z).2).1 = x
          · rw [ite_eq_left (heq_z.mpr hz), mul_one, ite_eq_left hz.1, ite_eq_left hz.2, one_mul,
              one_mul]
            rw [Finset.sum_eq_single y]
            · simp
            · intro w _ hw; simp [hw]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right (fun h ↦ hz (heq_z.mp h)), mul_zero]
            rw [not_and_or] at hz
            rcases hz with h1 | h2
            · simp [h1]
            · simp [h2]
        · intro y' _ hy'
          have hne : z ≠ joinBits (zeroBits (n - 1)) (joinBits x y') := by
            intro hz; apply hy'; rw [hz]; simp
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hxb, ite_eq_right hxb, ← hfwd_ket, eval_adjointCircuit_eval,
          ← tensorState_ket, ← tensorState_ket, ← ketZero_eq]
    have hact : ∀ ψ : Qubits (n + m),
        Circuit.eval (fwd ++ [mid] ++ adjointCircuit fwd) (tensorState (ketZero (n - 1)) ψ) =
          tensorState (ketZero (n - 1)) (unitaryEquiv (multiControlOp b U) ψ) := by
      intro ψ
      rw [← sum_smul_ket ψ, tensorState_sum_right, map_sum, map_sum, tensorState_sum_right]
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      rw [tensorState_smul_right, map_smul, map_smul, tensorState_smul_right]
      congr 1
      have hket : ket xy = tensorState (ket (splitBits xy).1) (ket (splitBits xy).2) := by
        rw [tensorState_ket, joinBits_splitBits]
      rw [hket, hact_ket]
    exact ⟨(hasPureAncilla_iff _ _ _).mpr fun ψ ↦ ⟨unitaryEquiv (multiControlOp b U) ψ, hact ψ⟩,
      hact⟩

/-! ### Barenco Lemma 7.2 dirty-ancilla `C_X^b` (`0` clean ancillas, `4k - 8` Toffolis) -/

/-- Down-and-up involution block on `k ≥ 3` controls `ctrls` and `k - 2` dirty ancillas `dirty`:
applies the staircase `down` (from `dirty (k-3)` down to `dirty 0`), `base` on `dirty 0`, and
`up` (from `dirty 1` up to `dirty (k-3)`), using `2k - 5` generalized Toffolis (`16k - 40`
single-qubit gates, `12k - 30` CNOTs). Maps every dirty bit `dirty j` to
`dirty j ^^ prefixMatch b ctrls (j + 1) x` while leaving all other qubits untouched! -/
noncomputable def dirtyToggleBlock {N : ℕ} :
    ∀ {k : ℕ}, 3 ≤ k → (Fin k → Bool) →
      (ctrls : Fin k ↪ Fin N) → (dirty : Fin (k - 2) ↪ Fin N) →
      (∀ i j, ctrls i ≠ dirty j) → Circuit N
  | 0, hk, _, _, _, _ => absurd hk (by omega)
  | 1, hk, _, _, _, _ => absurd hk (by omega)
  | 2, hk, _, _, _, _ => absurd hk (by omega)
  | 3, _, b, ctrls, dirty, hcd =>
      genToffoliCircuit (b 0) (b 1) false (ctrls 0) (ctrls 1) (dirty ⟨0, by omega⟩)
        (fun h ↦ by have := ctrls.injective h; simp at this)
        (hcd 0 ⟨0, by omega⟩) (hcd 1 ⟨0, by omega⟩)
  | k + 4, _, b, ctrls, dirty, hcd =>
      let step : Circuit N :=
        genToffoliCircuit (b ⟨k + 2, by omega⟩) true false
          (ctrls ⟨k + 2, by omega⟩) (dirty ⟨k, by omega⟩) (dirty ⟨k + 1, by omega⟩)
          (hcd ⟨k + 2, by omega⟩ ⟨k, by omega⟩)
          (hcd ⟨k + 2, by omega⟩ ⟨k + 1, by omega⟩)
          (fun h ↦ by have := dirty.injective h; simp at this)
      let sub : Circuit N :=
        dirtyToggleBlock (by omega) (fun i ↦ b i.castSucc) (finCastSuccEmb ctrls)
          (finTakeEmb (by omega) dirty) (disj_castSucc_take (by omega) hcd)
      step ++ sub ++ step

private theorem dirtyToggleBlock_resources {N k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool)
    (ctrls : Fin k ↪ Fin N) (dirty : Fin (k - 2) ↪ Fin N)
    (hcd : ∀ i j, ctrls i ≠ dirty j) :
    (dirtyToggleBlock hk b ctrls dirty hcd).IsOver elementaryGateSet ∧
    oneQubitCount (dirtyToggleBlock hk b ctrls dirty hcd) = 16 * k - 40 ∧
    cnotCount (dirtyToggleBlock hk b ctrls dirty hcd) = 12 * k - 30 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          exact ⟨isOver_elementary_genToffoliCircuit _ _ _ _ _ _ _ _ _,
            oneQubitCount_genToffoliCircuit _ _ _ _ _ _ _ _ _,
            cnotCount_genToffoliCircuit _ _ _ _ _ _ _ _ _⟩
        | succ k =>
          obtain ⟨hO, h1, hC⟩ := ih (by omega) (fun i ↦ b i.castSucc) (finCastSuccEmb ctrls)
            (finTakeEmb (by omega) dirty) (disj_castSucc_take (by omega) hcd)
          unfold dirtyToggleBlock
          refine ⟨isOver_append
              (isOver_append (isOver_elementary_genToffoliCircuit _ _ _ _ _ _ _ _ _) hO)
              (isOver_elementary_genToffoliCircuit _ _ _ _ _ _ _ _ _), ?_, ?_⟩
          · rw [oneQubitCount_append, oneQubitCount_append, oneQubitCount_genToffoliCircuit, h1]
            omega
          · rw [cnotCount_append, cnotCount_append, cnotCount_genToffoliCircuit, hC]
            omega

theorem isOver_elementary_dirtyToggleBlock {N k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool)
    (ctrls : Fin k ↪ Fin N) (dirty : Fin (k - 2) ↪ Fin N)
    (hcd : ∀ i j, ctrls i ≠ dirty j) :
    (dirtyToggleBlock hk b ctrls dirty hcd).IsOver elementaryGateSet :=
  (dirtyToggleBlock_resources hk b ctrls dirty hcd).1

theorem oneQubitCount_dirtyToggleBlock {N k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool)
    (ctrls : Fin k ↪ Fin N) (dirty : Fin (k - 2) ↪ Fin N)
    (hcd : ∀ i j, ctrls i ≠ dirty j) :
    oneQubitCount (dirtyToggleBlock hk b ctrls dirty hcd) = 16 * k - 40 :=
  (dirtyToggleBlock_resources hk b ctrls dirty hcd).2.1

theorem cnotCount_dirtyToggleBlock {N k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool)
    (ctrls : Fin k ↪ Fin N) (dirty : Fin (k - 2) ↪ Fin N)
    (hcd : ∀ i j, ctrls i ≠ dirty j) :
    cnotCount (dirtyToggleBlock hk b ctrls dirty hcd) = 12 * k - 30 :=
  (dirtyToggleBlock_resources hk b ctrls dirty hcd).2.2

theorem eval_dirtyToggleBlock_ket {N k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool)
    (ctrls : Fin k ↪ Fin N) (dirty : Fin (k - 2) ↪ Fin N)
    (hcd : ∀ i j, ctrls i ≠ dirty j) (x : Fin N → Bool) :
    Circuit.eval (dirtyToggleBlock hk b ctrls dirty hcd) (ket x) =
      ket (fun w ↦
        if h : ∃ j : Fin (k - 2), dirty j = w then
          x w ^^ prefixMatch b ctrls (h.choose.1 + 1) x
        else x w) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          unfold dirtyToggleBlock
          rw [eval_genToffoliCircuit_ket]
          congr 1; funext w
          by_cases hw : w = dirty ⟨0, by omega⟩
          · subst hw
            have hex : ∃ j, dirty j = dirty ⟨0, by omega⟩ := ⟨⟨0, by omega⟩, rfl⟩
            rw [dite_eq_left hex, Function.update_self]
            have hch : hex.choose = ⟨0, by omega⟩ := dirty.injective hex.choose_spec
            rw [hch, Bool.xor_false, prefixMatch]
            congr 1
            have hiff : (∀ i : Fin 3, i.1 ≤ 1 → x (ctrls i) = b i) ↔
                (x (ctrls 0) = b 0 ∧ x (ctrls 1) = b 1) :=
              ⟨fun h ↦ ⟨h 0 (by omega), h 1 (by omega)⟩,
                fun ⟨h0, h1⟩ i hi ↦ by
                  have h01 : i = 0 ∨ i = 1 := by
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with hv | hv
                    · exact Or.inl (Fin.ext hv)
                    · exact Or.inr (Fin.ext hv)
                  rcases h01 with rfl | rfl <;> assumption⟩
            rw [decide_eq_decide.mpr hiff]
            exact (by decide : ∀ a b c d : Bool, (a == b && c == d) = decide (a = b ∧ c = d))
              _ _ _ _
          · rw [Function.update_of_ne hw, dite_eq_right]
            rintro ⟨j, rfl⟩
            exact hw (congrArg dirty (Fin.ext (by have := j.2; omega)))
        | succ k =>
          unfold dirtyToggleBlock
          set ctrls' : Fin (k + 3) ↪ Fin N := finCastSuccEmb ctrls
          set dirty' : Fin (k + 1) ↪ Fin N := finTakeEmb (by omega) dirty
          set dTop : Fin N := dirty ⟨k + 1, by omega⟩
          set dPrev : Fin N := dirty ⟨k, by omega⟩
          set cTop : Fin N := ctrls ⟨k + 2, by omega⟩
          rw [Circuit.eval_append, Circuit.eval_append, eval_genToffoliCircuit_ket,
            ih (by omega) _ ctrls' dirty' (disj_castSucc_take (by omega) hcd),
            eval_genToffoliCircuit_ket]
          congr 1; funext w
          have hpm_upd (r : ℕ) (hr : r ≤ k + 2) (v : Bool) :
              prefixMatch (fun i ↦ b i.castSucc) ctrls' r (Function.update x dTop v) =
                prefixMatch b ctrls r x := by
            simp only [prefixMatch]
            refine decide_eq_decide.mpr ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
            · have hi' : i.1 < k + 3 := by omega
              have hval := h ⟨i.1, hi'⟩ hi
              have hne : ctrls' ⟨i.1, hi'⟩ ≠ dTop := hcd ⟨i.1, by omega⟩ ⟨k + 1, by omega⟩
              rw [Function.update_of_ne hne] at hval
              exact hval
            · have hne : ctrls' i ≠ dTop := hcd i.castSucc ⟨k + 1, by omega⟩
              rw [Function.update_of_ne hne]
              exact h i.castSucc hi
          by_cases hw : w = dTop
          · subst hw
            have hex : ∃ j, dirty j = dTop := ⟨⟨k + 1, by omega⟩, rfl⟩
            rw [dite_eq_left hex, Function.update_self]
            have hch : hex.choose = ⟨k + 1, by omega⟩ := dirty.injective hex.choose_spec
            rw [hch]
            have hnot_top : ¬∃ j : Fin (k + 1), dirty' j = dTop := by
              rintro ⟨j, hj⟩
              have := congrArg Fin.val (dirty.injective hj)
              dsimp [dirty', finTakeEmb] at this; omega
            have hnot_ctop : ¬∃ j : Fin (k + 1), dirty' j = cTop := by
              rintro ⟨j, hj⟩; exact hcd ⟨k + 2, by omega⟩ ⟨j.1, by omega⟩ hj.symm
            have hex_prev : ∃ j : Fin (k + 1), dirty' j = dPrev := ⟨⟨k, by omega⟩, rfl⟩
            have hch_prev : hex_prev.choose = ⟨k, by omega⟩ := by
              ext
              simpa [dirty', finTakeEmb] using
                congrArg Fin.val (dirty.injective hex_prev.choose_spec)
            change ((if h : ∃ j : Fin (k + 1), dirty' j = dTop then _ else _) ^^
              (((if h : ∃ j : Fin (k + 1), dirty' j = cTop then _ else _) == b ⟨k + 2, by omega⟩) &&
               ((if h : ∃ j : Fin (k + 1), dirty' j = dPrev then _ else _) == true)) ^^ false) = _
            rw [dite_eq_right hnot_top, dite_eq_right hnot_ctop, dite_eq_left hex_prev, hch_prev]
            change ((Function.update x dTop _ dTop) ^^
              (((Function.update x dTop _ cTop) == b ⟨k + 2, by omega⟩) &&
               (((Function.update x dTop _ dPrev) ^^
                 prefixMatch (fun i ↦ b i.castSucc) ctrls' (k + 1) (Function.update x dTop _)) ==
                 true)) ^^ false) = _
            rw [Function.update_self,
              Function.update_of_ne (hcd ⟨k + 2, by omega⟩ ⟨k + 1, by omega⟩),
              Function.update_of_ne (fun h ↦ by have := dirty.injective h; simp at this),
              hpm_upd (k + 1) (by omega)]
            have hpm_step :
                ((x cTop == b ⟨k + 2, by omega⟩) && prefixMatch b ctrls (k + 1) x) =
                  prefixMatch b ctrls (k + 2) x := by
              simp only [prefixMatch]
              by_cases hall : ∀ i : Fin (k + 4), i.1 ≤ k + 2 → x (ctrls i) = b i
              · rw [decide_eq_true hall]
                have h1 : ∀ i : Fin (k + 4), i.1 ≤ k + 1 → x (ctrls i) = b i :=
                  fun i hi ↦ hall i (by omega)
                have h2 : x cTop = b ⟨k + 2, by omega⟩ :=
                  hall ⟨k + 2, by omega⟩ (show (⟨k + 2, by omega⟩ : Fin (k + 4)).1 ≤ k + 2 from
                    le_rfl)
                rw [decide_eq_true h1, h2, beq_self_eq_true]; rfl
              · rw [decide_eq_false hall]
                by_cases h1 : ∀ i : Fin (k + 4), i.1 ≤ k + 1 → x (ctrls i) = b i
                · have h2 : x cTop ≠ b ⟨k + 2, by omega⟩ := by
                    intro h2; apply hall; intro i hi
                    by_cases hle : i.1 ≤ k + 1
                    · exact h1 i hle
                    · have hi_eq : i = ⟨k + 2, by omega⟩ :=
                        Fin.ext (show i.1 = k + 2 by omega)
                      rw [hi_eq]; exact h2
                  rw [decide_eq_true h1, beq_false_of_ne h2]; rfl
                · rw [decide_eq_false h1]; simp
            simp only [Bool.xor_false, beq_true]
            rw [show (x dTop ^^ ((x cTop == b ⟨k + 2, by omega⟩) && x dPrev) ^^
                ((x cTop == b ⟨k + 2, by omega⟩) &&
                  (x dPrev ^^ prefixMatch b ctrls (k + 1) x))) =
                (x dTop ^^ ((x cTop == b ⟨k + 2, by omega⟩) && prefixMatch b ctrls (k + 1) x)) by
              cases x dTop <;> cases (x cTop == b ⟨k + 2, by omega⟩) <;>
                cases x dPrev <;> cases prefixMatch b ctrls (k + 1) x <;> rfl]
            rw [hpm_step]
          · rw [Function.update_of_ne hw]
            by_cases hex : ∃ j, dirty j = w
            · rw [dite_eq_left hex]
              have hlt : hex.choose.1 < k + 1 := by
                by_contra hge
                have hbound := hex.choose.2
                have heq : hex.choose = ⟨k + 1, by omega⟩ :=
                  Fin.ext (show hex.choose.1 = k + 1 by omega)
                exact hw (hex.choose_spec.symm.trans (congrArg dirty heq))
              have hex' : ∃ j : Fin (k + 1), dirty' j = w := ⟨⟨hex.choose.1, hlt⟩, hex.choose_spec⟩
              change (if h : ∃ j : Fin (k + 1), dirty' j = w then _ else _) = _
              rw [dite_eq_left hex']
              change (Function.update x dTop _ w ^^
                prefixMatch (fun i ↦ b i.castSucc) ctrls' (hex'.choose.1 + 1)
                  (Function.update x dTop _)) = _
              rw [Function.update_of_ne hw]
              have hch' : hex'.choose.1 = hex.choose.1 := by
                have := dirty.injective (hex'.choose_spec.trans hex.choose_spec.symm)
                simpa [dirty', finTakeEmb] using congrArg Fin.val this
              rw [hch', hpm_upd (hex.choose.1 + 1) (by omega)]
            · rw [dite_eq_right hex]
              have hnot_w : ¬∃ j : Fin (k + 1), dirty' j = w := by
                rintro ⟨j, rfl⟩; exact hex ⟨⟨j.1, by omega⟩, rfl⟩
              change (if h : ∃ j : Fin (k + 1), dirty' j = w then _ else _) = _
              rw [dite_eq_right hnot_w]
              change Function.update x dTop _ w = x w; rw [Function.update_of_ne hw]

/-- Barenco Lemma 7.2 dirty-ancilla `k`-controlled NOT `C_X^b` (`k ≥ 3`) targeting `t` using
`k - 2` dirty ancillas (in ANY state, restored identically), `0` clean ancillas,
`4k - 8` generalized Toffolis (`32k - 64` single-qubit gates, `24k - 48` CNOTs). -/
noncomputable def multiControlNotDirty {N k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool)
    (ctrls : Fin k ↪ Fin N) (t : Fin N) (dirty : Fin (k - 2) ↪ Fin N)
    (ht : ∀ i, ctrls i ≠ t) (hcd : ∀ i j, ctrls i ≠ dirty j) (htd : ∀ j, dirty j ≠ t) :
    Circuit N :=
  let top := genToffoliCircuit (b ⟨k - 1, by omega⟩) true false
    (ctrls ⟨k - 1, by omega⟩) (dirty ⟨k - 3, by omega⟩) t
    (hcd ⟨k - 1, by omega⟩ ⟨k - 3, by omega⟩) (ht ⟨k - 1, by omega⟩) (htd ⟨k - 3, by omega⟩)
  let tog := dirtyToggleBlock hk b ctrls dirty hcd
  top ++ tog ++ top ++ tog

theorem isOver_elementary_multiControlNotDirty {N k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool)
    (ctrls : Fin k ↪ Fin N) (t : Fin N) (dirty : Fin (k - 2) ↪ Fin N)
    (ht : ∀ i, ctrls i ≠ t) (hcd : ∀ i j, ctrls i ≠ dirty j) (htd : ∀ j, dirty j ≠ t) :
    (multiControlNotDirty hk b ctrls t dirty ht hcd htd).IsOver elementaryGateSet := by
  unfold multiControlNotDirty
  have htop := isOver_elementary_genToffoliCircuit (b ⟨k - 1, by omega⟩) true false
    (ctrls ⟨k - 1, by omega⟩) (dirty ⟨k - 3, by omega⟩) t
    (hcd ⟨k - 1, by omega⟩ ⟨k - 3, by omega⟩) (ht ⟨k - 1, by omega⟩) (htd ⟨k - 3, by omega⟩)
  have htog := isOver_elementary_dirtyToggleBlock hk b ctrls dirty hcd
  exact isOver_append (isOver_append (isOver_append htop htog) htop) htog

theorem oneQubitCount_multiControlNotDirty {N k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool)
    (ctrls : Fin k ↪ Fin N) (t : Fin N) (dirty : Fin (k - 2) ↪ Fin N)
    (ht : ∀ i, ctrls i ≠ t) (hcd : ∀ i j, ctrls i ≠ dirty j) (htd : ∀ j, dirty j ≠ t) :
    oneQubitCount (multiControlNotDirty hk b ctrls t dirty ht hcd htd) = 32 * k - 64 := by
  unfold multiControlNotDirty
  simp only [oneQubitCount_append, oneQubitCount_genToffoliCircuit, oneQubitCount_dirtyToggleBlock]
  omega

theorem cnotCount_multiControlNotDirty {N k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool)
    (ctrls : Fin k ↪ Fin N) (t : Fin N) (dirty : Fin (k - 2) ↪ Fin N)
    (ht : ∀ i, ctrls i ≠ t) (hcd : ∀ i j, ctrls i ≠ dirty j) (htd : ∀ j, dirty j ≠ t) :
    cnotCount (multiControlNotDirty hk b ctrls t dirty ht hcd htd) = 24 * k - 48 := by
  unfold multiControlNotDirty
  simp only [cnotCount_append, cnotCount_genToffoliCircuit, cnotCount_dirtyToggleBlock]
  omega

theorem eval_multiControlNotDirty_ket {N k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool)
    (ctrls : Fin k ↪ Fin N) (t : Fin N) (dirty : Fin (k - 2) ↪ Fin N)
    (ht : ∀ i, ctrls i ≠ t) (hcd : ∀ i j, ctrls i ≠ dirty j) (htd : ∀ j, dirty j ≠ t)
    (x : Fin N → Bool) :
    Circuit.eval (multiControlNotDirty hk b ctrls t dirty ht hcd htd) (ket x) =
      ket (Function.update x t (x t ^^ decide (∀ i : Fin k, x (ctrls i) = b i))) := by
  unfold multiControlNotDirty
  rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    eval_genToffoliCircuit_ket, eval_dirtyToggleBlock_ket,
    eval_genToffoliCircuit_ket, eval_dirtyToggleBlock_ket]
  congr 1; funext w
  have hpm_upd (y : Fin N → Bool) (v : Bool) (r : ℕ) :
      prefixMatch b ctrls r (Function.update y t v) = prefixMatch b ctrls r y := by
    simp only [prefixMatch]
    refine decide_eq_decide.mpr (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
    rw [Function.update_of_ne (ht i)]
  have hpm_dirty (y : Fin N → Bool) (r : ℕ) :
      prefixMatch b ctrls r (fun u ↦
        if h : ∃ j : Fin (k - 2), dirty j = u then y u ^^ prefixMatch b ctrls (h.choose.1 + 1) y
        else y u) = prefixMatch b ctrls r y := by
    simp only [prefixMatch]
    refine decide_eq_decide.mpr (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
    have hnd : ¬∃ j : Fin (k - 2), dirty j = ctrls i := fun ⟨j, hj⟩ ↦ hcd i j hj.symm
    rw [dite_eq_right hnd]
  have hnot_t : ¬∃ j : Fin (k - 2), dirty j = t := fun ⟨j, hj⟩ ↦ htd j hj
  have hnot_c : ¬∃ j : Fin (k - 2), dirty j = ctrls ⟨k - 1, by omega⟩ :=
    fun ⟨j, hj⟩ ↦ hcd ⟨k - 1, by omega⟩ j hj.symm
  have hex_d : ∃ j : Fin (k - 2), dirty j = dirty ⟨k - 3, by omega⟩ := ⟨⟨k - 3, by omega⟩, rfl⟩
  have hch_d : hex_d.choose = ⟨k - 3, by omega⟩ := dirty.injective hex_d.choose_spec
  by_cases hwt : w = t
  · subst hwt
    rw [dite_eq_right hnot_t, Function.update_self, dite_eq_right hnot_t, dite_eq_right hnot_c,
      dite_eq_left hex_d, hch_d, Function.update_self,
      Function.update_of_ne (ht ⟨k - 1, by omega⟩),
      Function.update_of_ne (htd ⟨k - 3, by omega⟩), hpm_upd, Function.update_self]
    simp only [Bool.xor_false, beq_true]
    rw [show (x w ^^ ((x (ctrls ⟨k - 1, by omega⟩) == b ⟨k - 1, by omega⟩) &&
          x (dirty ⟨k - 3, by omega⟩)) ^^
        ((x (ctrls ⟨k - 1, by omega⟩) == b ⟨k - 1, by omega⟩) &&
          (x (dirty ⟨k - 3, by omega⟩) ^^ prefixMatch b ctrls (k - 3 + 1) x))) =
        (x w ^^ ((x (ctrls ⟨k - 1, by omega⟩) == b ⟨k - 1, by omega⟩) &&
          prefixMatch b ctrls (k - 3 + 1) x)) by
      cases x w <;> cases (x (ctrls ⟨k - 1, by omega⟩) == b ⟨k - 1, by omega⟩) <;>
        cases x (dirty ⟨k - 3, by omega⟩) <;> cases prefixMatch b ctrls (k - 3 + 1) x <;> rfl]
    congr 1
    simp only [prefixMatch]
    by_cases hall : ∀ i : Fin k, x (ctrls i) = b i
    · rw [decide_eq_true hall]
      have h1 : ∀ i : Fin k, i.1 ≤ k - 3 + 1 → x (ctrls i) = b i := fun i _ ↦ hall i
      have h2 : x (ctrls ⟨k - 1, by omega⟩) = b ⟨k - 1, by omega⟩ := hall _
      rw [decide_eq_true h1, h2, beq_self_eq_true]; rfl
    · rw [decide_eq_false hall]
      by_cases h1 : ∀ i : Fin k, i.1 ≤ k - 3 + 1 → x (ctrls i) = b i
      · have h2 : x (ctrls ⟨k - 1, by omega⟩) ≠ b ⟨k - 1, by omega⟩ := by
          intro h2; apply hall; intro i
          by_cases hi : i.1 ≤ k - 3 + 1
          · exact h1 i hi
          · have hi_eq : i = ⟨k - 1, by omega⟩ :=
              Fin.ext (show i.1 = k - 1 by have := i.2; omega)
            rw [hi_eq]; exact h2
        rw [decide_eq_true h1, beq_false_of_ne h2]; rfl
      · rw [decide_eq_false h1]; simp
  · rw [Function.update_of_ne hwt]
    by_cases hex : ∃ j : Fin (k - 2), dirty j = w
    · rw [dite_eq_left hex, Function.update_of_ne hwt, dite_eq_left hex,
        Function.update_of_ne hwt, hpm_upd, hpm_upd, hpm_dirty, hpm_upd,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [dite_eq_right hex, Function.update_of_ne hwt, dite_eq_right hex,
        Function.update_of_ne hwt]


end Papers.arxiv_2411_01131
