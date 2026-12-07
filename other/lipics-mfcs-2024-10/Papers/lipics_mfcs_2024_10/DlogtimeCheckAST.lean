module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.DlogtimeLeafTM

import Mathlib.Tactic.Linarith

/-!
# Structured Boolean Check AST (`DlogCheck`) and `O(binLen n + 1)` Compiler

Provides a composable boolean AST `TMBlock.DlogCheck` over leaf slot comparisons, leaf arithmetic
predicates, tag/layer checks, and length-bounds, together with its verified `O(binLen n + 1)`-step
compiler `DlogCheck.compile` executing from `LeafHeaderState`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

namespace TMBlock

/-! ### Structured Boolean Check AST (`DlogCheck`) and `O(binLen n + 1)` Compiler -/

/-- Composable Dlogtime check AST evaluated against parsed header state `(n, B, tag, e', a', b')`.
-/
inductive DlogCheck : Type
  | const (b : Bool)
  | tagEq (c : ℕ)
  | eEq (eVal : ℕ)
  | ltTwoPow (useB : Bool) (mult : ℕ)
  | slotOp (op : LeafSlotOp)
  | leafOp {arity : ℕ} (loc : Fin arity → Bool × ℕ) (op : DlogLeafOp arity)
  | not (c : DlogCheck)
  | all (cs : List DlogCheck)
  | any (cs : List DlogCheck)

namespace DlogCheck

/-- Semantic evaluation of a `DlogCheck` on `(n, B, tagCode, e', a', b')`. -/
@[expose] def eval (n B tagCode e' a' b' : ℕ) : DlogCheck → Bool
  | .const b => b
  | .tagEq c => decide (tagCode = c)
  | .eEq eVal => decide (e' = eVal)
  | .ltTwoPow useB mult => decide ((if useB then b' else a') < 2 ^ (mult * (binLen n + 2)))
  | .slotOp op => op.eval n B a' b'
  | .leafOp loc op =>
      op.eval n (fun i ↦ binChunk (if (loc i).1 then b' else a') B (loc i).2)
  | .not c => !(c.eval n B tagCode e' a' b')
  | .all cs => cs.all (fun c ↦ c.eval n B tagCode e' a' b')
  | .any cs => cs.any (fun c ↦ c.eval n B tagCode e' a' b')

/-- Compile a `DlogCheck` into a `TMBlock leafK` operating on `LeafHeaderState`. -/
@[expose] def compile : DlogCheck → TMBlock leafK
  | .const true => noop leafK
  | .const false => workWrite lfOutF .one .stay
  | .tagEq c => checkBinConstEq lfTag c
  | .eEq eVal => checkBinConstEq lfE eVal
  | .ltTwoPow useB mult => checkLtTwoPowTape (if useB then lfB else lfA) mult
  | .slotOp op => decideLeafSlotOp op
  | .leafOp loc op => decideDlogLeafOp loc op
  | .not c => notOutF c.compile
  | .all cs => allCheckList (cs.map compile)
  | .any cs => anyCheckList (cs.map compile)

mutual
/-- Uniform linear constant factor (in `binLen n + 1`) for `DlogCheck.compile`. -/
@[expose] def constBound (wE wA0 wA1 fm : ℕ) : DlogCheck → ℕ
  | .const true => 0
  | .const false => 1
  | .tagEq c => 2 * max 3 (max 1 (binLen c)) + 6 + 9 * max 1 (binLen c) + 22
  | .eEq eVal => 2 * max wE (max 1 (binLen eVal)) + 2 * wE + 9 * max 1 (binLen eVal) + 22
  | .ltTwoPow _ mult => 32 * (mult + 1) ^ 2 + 4 * (wA0 + wA1) + 30
  | .slotOp op => 200 * (wA0 + wA1) + 400 * fm + leafSlotOpConst 0 0 fm op + 5500
  | .leafOp loc op =>
      200 * (wA0 + wA1) + 400 * fm + leafSlotOpConst 0 0 fm (op.toLeafSlotOp loc) + 5500
  | .not c => c.constBound wE wA0 wA1 fm + 1
  | .all cs => cs.length * (listConstBound wE wA0 wA1 fm cs + 2)
  | .any cs => cs.length * (listConstBound wE wA0 wA1 fm cs + 3) + 1

/-- Maximum `constBound` over a list of `DlogCheck` nodes. -/
@[expose] def listConstBound (wE wA0 wA1 fm : ℕ) : List DlogCheck → ℕ
  | [] => 0
  | c :: cs => max (c.constBound wE wA0 wA1 fm) (listConstBound wE wA0 wA1 fm cs)
end

private theorem constBound_le_listConstBound (wE wA0 wA1 fm : ℕ) :
    ∀ {cs : List DlogCheck} {c : DlogCheck}, c ∈ cs →
      c.constBound wE wA0 wA1 fm ≤ listConstBound wE wA0 wA1 fm cs
  | [], _, hc => by cases hc
  | c' :: rest, c, hc => by
    simp only [List.mem_cons] at hc
    dsimp only [listConstBound]
    rcases hc with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (constBound_le_listConstBound wE wA0 wA1 fm hmem) (le_max_right _ _)

private lemma haltsWith_workWrite_one_lfOutF (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes leafK)
    (hout : IsBlankTape (ts.workTapes lfOutF)) (hohd : ts.workHeads lfOutF = 0) :
    (workWrite lfOutF .one .stay).HaltsWith inp t₀ ts 1
      (setWorkTape ts lfOutF (flagSym false) 0) := by
  refine ⟨1, le_rfl, ?_⟩
  have ha := haltsAt_workAct lfOutF (fun _ _ ↦ (.one, .stay)) inp t₀ ts
  dsimp only [workWrite]
  have hfun : Function.update (ts.workTapes lfOutF) (ts.workHeads lfOutF) .one =
      flagSym false := by
    funext z
    rw [hohd]
    by_cases hz : z = 0
    · subst hz; simp [flagSym]
    · simp [Function.update, hz, hout z, flagSym]
  have hhd : ts.workHeads lfOutF + TapeMove.stay.delta = 0 := by simp [hohd, TapeMove.delta]
  simpa [hfun, hhd] using ha

private lemma mul_binLen_add_one_ge_const (C n : ℕ) : C ≤ C * (binLen n + 1) :=
  Nat.le_mul_of_pos_right C (Nat.succ_pos _)

private lemma binLen_add_two_le_two_mul (n : ℕ) : binLen n + 2 ≤ 2 * (binLen n + 1) := by omega

private lemma wA_le_mul (wA0 wA1 n : ℕ) :
    wA0 + wA1 * binLen n ≤ (wA0 + wA1) * (binLen n + 1) := by
  nlinarith

mutual
theorem haltsWith_compile (wE wA0 wA1 fm : ℕ) (hfm : 1 ≤ fm) (n : ℕ)
    (tag : DCLTag) (e' a' b' : ℕ) (inp : ℕ → RATMSym) (ts : RATMTapes leafK)
    (hinv : LeafHeaderState n fm tag e' a' b' (wA0 + wA1 * binLen n) wE ts) :
    ∀ (c : DlogCheck) (t₀ : ℕ),
      c.compile.HaltsWith inp t₀ ts (c.constBound wE wA0 wA1 fm * (binLen n + 1))
        (setWorkTape ts lfOutF
          (flagSym (c.eval n (fm * (binLen n + 2)) tag.code e' a' b')) 0)
  | .const true, t₀ => by
    have hout := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtOutF).1
    have hohd := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtOutF).2
    have h0 := haltsWith_noop inp t₀ ts
    simp only [compile, eval, constBound]
    rw [setWorkTape_lfOutF_true ts hout hohd]
    simpa using h0
  | .const false, t₀ => by
    have hout := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtOutF).1
    have hohd := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtOutF).2
    have h1 := haltsWith_workWrite_one_lfOutF inp t₀ ts hout hohd
    simpa [compile, eval, constBound] using haltsWith_mono h1 (by omega)
  | .tagEq c, t₀ => by
    have hTag := hinv.2.2.2.2.2.2.1
    have hTagHd := hinv.2.2.2.2.2.2.2.1
    have hT1 := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCmp := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtCmpF
    have hOut := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtOutF
    have hc := haltsWith_checkBinConstEq (by decide : lfTag ≠ lfTmp1)
      (by decide : lfTag ≠ lfCmpF) (by decide : lfTag ≠ lfOutF) c inp t₀ 3 tag.code ts
      hTag hTagHd hT1.1 hT1.2 hCmp.1 hCmp.2 hOut.1 hOut.2
    have hbd : 2 * max 3 (max 1 (binLen c)) + 2 * 3 + 9 * max 1 (binLen c) + 22 ≤
        (constBound wE wA0 wA1 fm (.tagEq c)) * (binLen n + 1) := by
      dsimp only [constBound]
      have := mul_binLen_add_one_ge_const
        (2 * max 3 (max 1 (binLen c)) + 6 + 9 * max 1 (binLen c) + 22) n
      omega
    simp only [compile, eval]
    exact haltsWith_mono hc hbd
  | .eEq eVal, t₀ => by
    have hE := hinv.2.2.2.2.2.2.2.2.1
    have hEHd := hinv.2.2.2.2.2.2.2.2.2.1
    have hT1 := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCmp := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtCmpF
    have hOut := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtOutF
    have hc := haltsWith_checkBinConstEq (by decide : lfE ≠ lfTmp1)
      (by decide : lfE ≠ lfCmpF) (by decide : lfE ≠ lfOutF) eVal inp t₀ wE e' ts
      hE hEHd hT1.1 hT1.2 hCmp.1 hCmp.2 hOut.1 hOut.2
    have hbd : 2 * max wE (max 1 (binLen eVal)) + 2 * wE + 9 * max 1 (binLen eVal) + 22 ≤
        (constBound wE wA0 wA1 fm (.eEq eVal)) * (binLen n + 1) := by
      dsimp only [constBound]
      exact mul_binLen_add_one_ge_const
        (2 * max wE (max 1 (binLen eVal)) + 2 * wE + 9 * max 1 (binLen eVal) + 22) n
    simp only [compile, eval]
    exact haltsWith_mono hc hbd
  | .ltTwoPow useB mult, t₀ => by
    have hUL := hinv.2.2.1
    have hULHd := hinv.2.2.2.1
    have hT1 := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hOut := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtOutF
    have hwA := wA_le_mul wA0 wA1 n
    have hb2 := binLen_add_two_le_two_mul n
    cases useB
    · have hA := hinv.2.2.2.2.2.2.2.2.2.2.1
      have hAHd := hinv.2.2.2.2.2.2.2.2.2.2.2.1
      have hc := haltsWith_checkLtTwoPowTape (by decide : lfA ≠ lfULen)
        (by decide : lfA ≠ lfTmp1) (by decide : lfA ≠ lfOutF) mult inp t₀
        (wA0 + wA1 * binLen n) a' n ts hA hAHd hUL hULHd hT1.1 hT1.2 hOut.1 hOut.2
      have hbd : 16 * (mult + 1) ^ 2 * (binLen n + 2) + 4 * (wA0 + wA1 * binLen n) + 30 ≤
          (constBound wE wA0 wA1 fm (.ltTwoPow false mult)) * (binLen n + 1) := by
        dsimp only [constBound]
        nlinarith [mul_binLen_add_one_ge_const 30 n]
      simp only [compile, eval]
      exact haltsWith_mono hc hbd
    · have hB := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hBHd := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hc := haltsWith_checkLtTwoPowTape (by decide : lfB ≠ lfULen)
        (by decide : lfB ≠ lfTmp1) (by decide : lfB ≠ lfOutF) mult inp t₀
        (wA0 + wA1 * binLen n) b' n ts hB hBHd hUL hULHd hT1.1 hT1.2 hOut.1 hOut.2
      have hbd : 16 * (mult + 1) ^ 2 * (binLen n + 2) + 4 * (wA0 + wA1 * binLen n) + 30 ≤
          (constBound wE wA0 wA1 fm (.ltTwoPow true mult)) * (binLen n + 1) := by
        dsimp only [constBound]
        nlinarith [mul_binLen_add_one_ge_const 30 n]
      simp only [compile, eval]
      exact haltsWith_mono hc hbd
  | .slotOp op, t₀ => by
    have hc := haltsWith_decideLeafSlotOp op inp t₀ n fm tag e' a' b'
      (wA0 + wA1 * binLen n) wE hfm ts hinv
    have hwA := wA_le_mul wA0 wA1 n
    have hb2 := binLen_add_two_le_two_mul n
    have hbd : 200 * (wA0 + wA1 * binLen n) + 200 * (fm * (binLen n + 2)) +
        leafSlotOpConst 0 0 fm op * (binLen n + 1) + 5500 ≤
        (constBound wE wA0 wA1 fm (.slotOp op)) * (binLen n + 1) := by
      dsimp only [constBound]
      nlinarith [mul_binLen_add_one_ge_const 5500 n]
    simp only [compile, eval]
    exact haltsWith_mono hc hbd
  | .leafOp loc op, t₀ => by
    have hc := haltsWith_decideDlogLeafOp loc op inp t₀ n fm tag e' a' b'
      (wA0 + wA1 * binLen n) wE hfm ts hinv
    have hwA := wA_le_mul wA0 wA1 n
    have hb2 := binLen_add_two_le_two_mul n
    have hbd : 200 * (wA0 + wA1 * binLen n) + 200 * (fm * (binLen n + 2)) +
        leafSlotOpConst 0 0 fm (op.toLeafSlotOp loc) * (binLen n + 1) + 5500 ≤
        (constBound wE wA0 wA1 fm (.leafOp loc op)) * (binLen n + 1) := by
      dsimp only [constBound]
      nlinarith [mul_binLen_add_one_ge_const 5500 n]
    simp only [compile, eval]
    exact haltsWith_mono hc hbd
  | .not c, t₀ => by
    have ih := haltsWith_compile wE wA0 wA1 fm hfm n tag e' a' b' inp ts hinv c t₀
    have hc := haltsWith_notOutF ih
    have hbd : constBound wE wA0 wA1 fm c * (binLen n + 1) + 1 ≤
        (constBound wE wA0 wA1 fm (.not c)) * (binLen n + 1) := by
      dsimp only [constBound]
      nlinarith
    simp only [compile, eval]
    exact haltsWith_mono hc hbd
  | .all cs, t₀ => by
    have hout := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtOutF).1
    have hohd := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtOutF).2
    have hitems := haltsWith_compile_list wE wA0 wA1 fm hfm n tag e' a' b' inp ts hinv cs
    let m := listConstBound wE wA0 wA1 fm cs
    let items : List (TMBlock leafK × Bool) :=
      cs.map (fun c ↦ (c.compile, c.eval n (fm * (binLen n + 2)) tag.code e' a' b'))
    have hmap : items.map Prod.fst = cs.map compile := by simp [items]
    have hall : items.all Prod.snd =
        cs.all (fun c ↦ c.eval n (fm * (binLen n + 2)) tag.code e' a' b') := by
      simp [items, Function.comp_def]
    have hmem : ∀ p ∈ items, ∀ t,
        p.1.HaltsWith inp t ts (m * (binLen n + 1))
          (setWorkTape ts lfOutF (flagSym p.2) 0) := by
      intro p hp t
      simp only [items, List.mem_map] at hp
      rcases hp with ⟨c, hc, rfl⟩
      have hle : c.constBound wE wA0 wA1 fm ≤ m :=
        constBound_le_listConstBound wE wA0 wA1 fm hc
      exact haltsWith_mono (hitems c hc t) (Nat.mul_le_mul_right _ hle)
    have hc := haltsWith_allCheckList inp ts hout hohd items (m * (binLen n + 1)) t₀ hmem
    rw [hmap, hall] at hc
    have hlen : items.length = cs.length := by simp [items]
    rw [hlen] at hc
    have hbd : cs.length * (m * (binLen n + 1) + 2) ≤
        constBound wE wA0 wA1 fm (.all cs) * (binLen n + 1) := by
      dsimp only [constBound]
      change cs.length * (m * (binLen n + 1) + 2) ≤ cs.length * (m + 2) * (binLen n + 1)
      nlinarith
    simp only [compile, eval]
    exact haltsWith_mono hc hbd
  | .any cs, t₀ => by
    have hout := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtOutF).1
    have hohd := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mtOutF).2
    have hitems := haltsWith_compile_list wE wA0 wA1 fm hfm n tag e' a' b' inp ts hinv cs
    let m := listConstBound wE wA0 wA1 fm cs
    let items : List (TMBlock leafK × Bool) :=
      cs.map (fun c ↦ (c.compile, c.eval n (fm * (binLen n + 2)) tag.code e' a' b'))
    have hmap : items.map Prod.fst = cs.map compile := by simp [items]
    have hany : items.any Prod.snd =
        cs.any (fun c ↦ c.eval n (fm * (binLen n + 2)) tag.code e' a' b') := by
      simp [items, Function.comp_def]
    have hmem : ∀ p ∈ items, ∀ t,
        p.1.HaltsWith inp t ts (m * (binLen n + 1))
          (setWorkTape ts lfOutF (flagSym p.2) 0) := by
      intro p hp t
      simp only [items, List.mem_map] at hp
      rcases hp with ⟨c, hc, rfl⟩
      have hle : c.constBound wE wA0 wA1 fm ≤ m :=
        constBound_le_listConstBound wE wA0 wA1 fm hc
      exact haltsWith_mono (hitems c hc t) (Nat.mul_le_mul_right _ hle)
    have hc := haltsWith_anyCheckList inp ts hout hohd items (m * (binLen n + 1)) t₀ hmem
    rw [hmap, hany] at hc
    have hlen : items.length = cs.length := by simp [items]
    rw [hlen] at hc
    have hbd : cs.length * (m * (binLen n + 1) + 3) + 1 ≤
        constBound wE wA0 wA1 fm (.any cs) * (binLen n + 1) := by
      dsimp only [constBound]
      change cs.length * (m * (binLen n + 1) + 3) + 1 ≤
        (cs.length * (m + 3) + 1) * (binLen n + 1)
      nlinarith
    simp only [compile, eval]
    exact haltsWith_mono hc hbd

theorem haltsWith_compile_list (wE wA0 wA1 fm : ℕ) (hfm : 1 ≤ fm) (n : ℕ)
    (tag : DCLTag) (e' a' b' : ℕ) (inp : ℕ → RATMSym) (ts : RATMTapes leafK)
    (hinv : LeafHeaderState n fm tag e' a' b' (wA0 + wA1 * binLen n) wE ts) :
    ∀ (cs : List DlogCheck), ∀ c ∈ cs, ∀ t₀,
      c.compile.HaltsWith inp t₀ ts (c.constBound wE wA0 wA1 fm * (binLen n + 1))
        (setWorkTape ts lfOutF
          (flagSym (c.eval n (fm * (binLen n + 2)) tag.code e' a' b')) 0) :=
  fun cs ↦ match cs with
  | [] => fun _ hc _ ↦ False.elim (by cases hc)
  | c :: rest => fun c' hc t₀ ↦ by
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · exact haltsWith_compile wE wA0 wA1 fm hfm n tag e' a' b' inp ts hinv c' t₀
    · exact haltsWith_compile_list wE wA0 wA1 fm hfm n tag e' a' b' inp ts hinv rest c' hmem t₀
end

end DlogCheck

end TMBlock

end Papers.lipics_mfcs_2024_10
