module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi,
   "Algorithmically Expressive, Always-Terminating Model for Reversible Computation",
   arXiv:2402.19012, https://arxiv.org/abs/2402.19012. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19012.MSRL

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Garbage Reversible `M-SRL` Gadgets (`arXiv:2402.19012`, Supporting Corollary 1)

This module constructs the elementary zero-garbage reversible `M-SRL` building blocks used to
prove unconditional $\mathsf{PRF}$-completeness of Matos' `M-SRL` and `For_est` under standard
Lean axioms:

- General register-update commutativity (`evalMSRL_update_of_notMem_dom`), additive/subtractive
  `for` loops (`evalMSRL_forLoop_inc`, `evalMSRL_forLoop_dec`), and Bennett uncomputation
  (`evalMSRL_bennett`).
- Reversible move (`msrlMove`), 90-degree rotation (`msrlRot90`), simultaneous negation
  (`msrlNeg2`), bit-flip involution (`msrlFlip`), Euclidean division by 2 (`msrlDiv2`), lossless
  bit-shift (`msrlShift`), trailing-zero counter (`msrlCountTZFwd`), and injective natural-number
  stack push `(stack, v) ↦ ((2 * stack + 1) * 2 ^ v, 0)` (`msrlPushStack`).
-/

namespace Papers.arxiv_2402_19012

public section

/-! ## General `M-SRL` Composition and Bennett Uncomputation Helpers -/

/-- Updating a register outside `P.dom` commutes with `evalMSRL P`. -/
theorem evalMSRL_update_of_notMem_dom {P : MSRLTerm ℕ} {y : ℕ} (hy : y ∉ P.dom)
    (σ : State ℕ) (v : ℤ) :
    evalMSRL P (Function.update σ y v) = Function.update (evalMSRL P σ) y v := by
  ext x
  by_cases hxy : x = y
  · subst hxy
    have hyw : x ∉ P.wdom := fun hw => hy (P.wdom_subset_dom hw)
    rw [msrl_read_only_preservation P _ hyw, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hxy]
    by_cases hxP : x ∈ P.dom
    · refine evalMSRL_congr P (fun z hz => ?_) x hxP
      have hzy : z ≠ y := fun hEq => hy (hEq ▸ hz)
      exact Function.update_of_ne hzy v σ
    · have hxw : x ∉ P.wdom := fun hw => hxP (P.wdom_subset_dom hw)
      rw [msrl_read_only_preservation P _ hxw, msrl_read_only_preservation P _ hxw,
        Function.update_of_ne hxy]

/-- `for r { INC x }` adds `σ r` to `x` for every integer value of `σ r`. -/
theorem evalMSRL_forLoop_inc {r x : ℕ} (hne : r ≠ x) (σ : State ℕ) :
    evalMSRL (.forLoop r (.inc x)) σ = Function.update σ x (σ x + σ r) := by
  have hinc : ∀ (k : ℕ) (s : State ℕ),
      (evalMSRL (.inc x))^[k] s = Function.update s x (s x + k) := by
    intro k
    induction k with
    | zero =>
        intro s
        ext y
        by_cases hy : y = x
        · subst hy; simp
        · simp [Function.update_of_ne hy]
    | succ k ih =>
        intro s
        rw [Function.iterate_succ_apply', ih]
        ext y
        by_cases hy : y = x
        · subst hy
          simp only [evalMSRL_inc, Function.update_self, Nat.cast_add, Nat.cast_one]
          omega
        · simp [evalMSRL_inc, Function.update_of_ne hy]
  have hdec : ∀ (k : ℕ) (s : State ℕ),
      (evalMSRL (.dec x))^[k] s = Function.update s x (s x - k) := by
    intro k
    induction k with
    | zero =>
        intro s
        ext y
        by_cases hy : y = x
        · subst hy; simp
        · simp [Function.update_of_ne hy]
    | succ k ih =>
        intro s
        rw [Function.iterate_succ_apply', ih]
        ext y
        by_cases hy : y = x
        · subst hy
          simp only [evalMSRL_dec, Function.update_self, Nat.cast_add, Nat.cast_one]
          omega
        · simp [evalMSRL_dec, Function.update_of_ne hy]
  by_cases h : 0 ≤ σ r
  · rw [evalMSRL_forLoop_nonneg h, hinc]
    have hEq : ((σ r).toNat : ℤ) = σ r := by omega
    rw [hEq]
  · have hlt : σ r < 0 := by omega
    rw [evalMSRL_forLoop_neg hlt, MSRLTerm.inv_inc, hdec]
    have hEq : σ x - ((-σ r).toNat : ℤ) = σ x + σ r := by omega
    rw [hEq]

/-- `for r { DEC x }` subtracts `σ r` from `x` for every integer value of `σ r`. -/
theorem evalMSRL_forLoop_dec {r x : ℕ} (hne : r ≠ x) (σ : State ℕ) :
    evalMSRL (.forLoop r (.dec x)) σ = Function.update σ x (σ x - σ r) := by
  have hwf : (MSRLTerm.forLoop r (.dec x)).IsWF := .forLoop (.dec x) (by simp [hne])
  refine (msrl_reversibility hwf σ (Function.update σ x (σ x - σ r))).mpr ?_
  rw [MSRLTerm.inv_forLoop, MSRLTerm.inv_dec, evalMSRL_forLoop_inc hne]
  ext y
  by_cases hy : y = x
  · subst hy
    rw [Function.update_self, Function.update_self, Function.update_of_ne hne]
    ring
  · rw [Function.update_of_ne hy, Function.update_of_ne hy]

/-- Bennett uncomputation: running `P`, copying `acc` additively into `out ∉ P.dom`, and running
`P.inv` leaves every register except `out` completely unchanged. -/
theorem evalMSRL_bennett {P : MSRLTerm ℕ} (hP : P.IsWF) {acc out : ℕ}
    (hout : out ∉ P.dom) (hne : acc ≠ out) (σ : State ℕ) :
    evalMSRL (.seq P (.seq (.forLoop acc (.inc out)) P.inv)) σ =
      Function.update σ out (σ out + evalMSRL P σ acc) := by
  simp only [evalMSRL_seq, evalMSRL_forLoop_inc hne]
  have hout_w : out ∉ P.wdom := fun hw => hout (P.wdom_subset_dom hw)
  rw [msrl_read_only_preservation P σ hout_w, ← evalMSRL_update_of_notMem_dom hout]
  exact msrl_inv_left hP _

/-- Reversible move `src → dst` when `dst = 0`: `for src { INC dst }; for dst { DEC src }`. -/
def msrlMove (src dst : ℕ) : MSRLTerm ℕ :=
  .seq (.forLoop src (.inc dst)) (.forLoop dst (.dec src))

/-- Well-formedness of `msrlMove`. -/
theorem msrlMove_isWF {src dst : ℕ} (hne : src ≠ dst) : (msrlMove src dst).IsWF :=
  .seq (.forLoop (.inc dst) (by simp [hne])) (.forLoop (.dec src) (by simp [hne.symm]))

/-- Domain of `msrlMove`. -/
theorem msrlMove_dom {src dst : ℕ} :
    ∀ x ∈ (msrlMove src dst).dom, x = src ∨ x = dst := by
  intro x hx
  simp only [msrlMove, MSRLTerm.dom_seq, MSRLTerm.dom_forLoop, MSRLTerm.dom_inc, MSRLTerm.dom_dec,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  tauto

/-- Write domain of `msrlMove`. -/
theorem msrlMove_wdom {src dst : ℕ} :
    ∀ x ∈ (msrlMove src dst).wdom, x = src ∨ x = dst := by
  intro x hx
  simp only [msrlMove, MSRLTerm.wdom_seq, MSRLTerm.wdom_forLoop, MSRLTerm.wdom_inc,
    MSRLTerm.wdom_dec, Finset.mem_union, Finset.mem_singleton] at hx
  tauto

/-- Specification of `msrlMove` when `dst` is initially `0`. -/
theorem msrlMove_eval {src dst : ℕ} (hne : src ≠ dst) {σ : State ℕ} (hdst : σ dst = 0) :
    evalMSRL (msrlMove src dst) σ = Function.update (Function.update σ dst (σ src)) src 0 := by
  simp only [msrlMove, evalMSRL_seq, evalMSRL_forLoop_inc hne, evalMSRL_forLoop_dec hne.symm]
  ext y
  by_cases hys : y = src
  · subst hys
    rw [Function.update_self, Function.update_self, Function.update_of_ne hne,
      Function.update_self, hdst]
    ring
  · by_cases hyd : y = dst
    · subst hyd
      rw [Function.update_of_ne hne.symm, Function.update_of_ne hne.symm, Function.update_self,
        Function.update_self, hdst, zero_add]
    · rw [Function.update_of_ne hys, Function.update_of_ne hyd, Function.update_of_ne hys,
        Function.update_of_ne hyd]

/-! ## Reversible Arithmetic Gadgets: `ROT90`, `NEG2`, `FLIP`, `DIV2`, `SHIFT`, `PushStack` -/

/-- Quarter-turn `(a, b) ↦ (b, -a)` in `M-SRL`. -/
def msrlRot90 (a b : ℕ) : MSRLTerm ℕ :=
  .seq (.forLoop a (.dec b)) (.seq (.forLoop b (.inc a)) (.forLoop a (.dec b)))

private theorem msrlRot90_isWF {a b : ℕ} (hne : a ≠ b) : (msrlRot90 a b).IsWF :=
  .seq (.forLoop (.dec b) (by simp [hne]))
    (.seq (.forLoop (.inc a) (by simp [hne.symm])) (.forLoop (.dec b) (by simp [hne])))

private theorem msrlRot90_eval {a b : ℕ} (hne : a ≠ b) (σ : State ℕ) :
    evalMSRL (msrlRot90 a b) σ = Function.update (Function.update σ a (σ b)) b (-σ a) := by
  simp only [msrlRot90, evalMSRL_seq, evalMSRL_forLoop_dec hne, evalMSRL_forLoop_inc hne.symm]
  ext y
  by_cases hyb : y = b
  · subst hyb
    rw [Function.update_self, Function.update_self, Function.update_of_ne hne.symm,
      Function.update_self, Function.update_self, Function.update_of_ne hne, Function.update_self]
    ring
  · by_cases hya : y = a
    · subst hya
      rw [Function.update_of_ne hne, Function.update_self, Function.update_of_ne hne,
        Function.update_self, Function.update_of_ne hne, Function.update_self]
      ring
    · rw [Function.update_of_ne hyb, Function.update_of_ne hya, Function.update_of_ne hyb,
        Function.update_of_ne hyb, Function.update_of_ne hya]

/-- Simultaneous negation `(a, b) ↦ (-a, -b)` in `M-SRL`. -/
def msrlNeg2 (a b : ℕ) : MSRLTerm ℕ :=
  .seq (msrlRot90 a b) (msrlRot90 a b)

private theorem msrlNeg2_isWF {a b : ℕ} (hne : a ≠ b) : (msrlNeg2 a b).IsWF :=
  .seq (msrlRot90_isWF hne) (msrlRot90_isWF hne)

private theorem msrlNeg2_eval {a b : ℕ} (hne : a ≠ b) (σ : State ℕ) :
    evalMSRL (msrlNeg2 a b) σ = Function.update (Function.update σ a (-σ a)) b (-σ b) := by
  simp only [msrlNeg2, evalMSRL_seq, msrlRot90_eval hne]
  ext y
  by_cases hyb : y = b
  · subst hyb
    rw [Function.update_self, Function.update_self, Function.update_of_ne hne, Function.update_self]
  · by_cases hya : y = a
    · subst hya
      rw [Function.update_of_ne hne, Function.update_self, Function.update_self,
        Function.update_of_ne hne, Function.update_self]
    · rw [Function.update_of_ne hyb, Function.update_of_ne hya, Function.update_of_ne hyb,
        Function.update_of_ne hya, Function.update_of_ne hyb, Function.update_of_ne hya]

/-- Involution `(a, b) ↦ (1 - a, -b)` in `M-SRL` (bit-flip on `a` when `b = 0`). -/
def msrlFlip (a b : ℕ) : MSRLTerm ℕ :=
  .seq (msrlNeg2 a b) (.inc a)

private theorem msrlFlip_isWF {a b : ℕ} (hne : a ≠ b) : (msrlFlip a b).IsWF :=
  .seq (msrlNeg2_isWF hne) (.inc a)

private theorem msrlFlip_eval {a b : ℕ} (hne : a ≠ b) (σ : State ℕ) :
    evalMSRL (msrlFlip a b) σ = Function.update (Function.update σ a (1 - σ a)) b (-σ b) := by
  simp only [msrlFlip, evalMSRL_seq, msrlNeg2_eval hne, evalMSRL_inc]
  ext y
  by_cases hyb : y = b
  · subst hyb
    rw [Function.update_of_ne hne.symm, Function.update_self, Function.update_self]
  · by_cases hya : y = a
    · subst hya
      rw [Function.update_self, Function.update_of_ne hne, Function.update_self,
        Function.update_of_ne hne, Function.update_self]
      ring
    · rw [Function.update_of_ne hya, Function.update_of_ne hyb, Function.update_of_ne hya,
        Function.update_of_ne hyb, Function.update_of_ne hya]

private theorem msrlFlip_iter {a b : ℕ} (hne : a ≠ b) (k : ℕ) {σ : State ℕ} (hb : σ b = 0) :
    (evalMSRL (msrlFlip a b))^[k] σ =
      Function.update σ a (if k % 2 = 0 then σ a else 1 - σ a) := by
  induction k with
  | zero =>
      ext y
      by_cases hy : y = a
      · subst hy; simp
      · simp [Function.update_of_ne hy]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, msrlFlip_eval hne]
      ext y
      by_cases hyb : y = b
      · subst hyb
        rw [Function.update_self, Function.update_of_ne hne.symm, Function.update_of_ne hne.symm,
          hb, neg_zero]
      · by_cases hya : y = a
        · subst hya
          rw [Function.update_of_ne hne, Function.update_self, Function.update_self,
            Function.update_self]
          split_ifs with h1 h2 <;> omega
        · rw [Function.update_of_ne hyb, Function.update_of_ne hya, Function.update_of_ne hya,
            Function.update_of_ne hya]

/-- Euclidean division by 2 in `M-SRL`: maps `(u = m, p = 0, q = 0, t = 0)` to
`(u = m, p = m % 2, q = m / 2, t = 0)`. -/
def msrlDiv2 (u p q t : ℕ) : MSRLTerm ℕ :=
  .forLoop u (.seq (.forLoop p (.inc q)) (msrlFlip p t))

private theorem msrlDiv2_isWF {u p q t : ℕ}
    (hup : u ≠ p) (huq : u ≠ q) (hut : u ≠ t) (hpq : p ≠ q) (hpt : p ≠ t) :
    (msrlDiv2 u p q t).IsWF := by
  refine .forLoop (.seq (.forLoop (.inc q) (by simp [hpq])) (msrlFlip_isWF hpt)) ?_
  simp [msrlFlip, msrlNeg2, msrlRot90, hup, huq, hut]

private theorem msrlDiv2_eval {u p q t : ℕ}
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    {σ : State ℕ} {m : ℕ} (hu : σ u = m) (hp : σ p = 0) (hq : σ q = 0) (ht : σ t = 0) :
    evalMSRL (msrlDiv2 u p q t) σ =
      Function.update (Function.update σ p ((m % 2 : ℕ) : ℤ)) q ((m / 2 : ℕ) : ℤ) := by
  rw [msrlDiv2, evalMSRL_forLoop_nonneg (by omega)]
  have htoNat : (σ u).toNat = m := by omega
  rw [htoNat]
  clear hu htoNat
  induction m with
  | zero =>
      ext y
      by_cases hyq : y = q
      · subst hyq; simp [hq]
      · by_cases hyp : y = p
        · subst hyp; rw [Function.update_of_ne hyq, Function.update_self]; simp [hp]
        · rw [Function.update_of_ne hyq, Function.update_of_ne hyp]
          rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [evalMSRL_seq, evalMSRL_forLoop_inc hpq, msrlFlip_eval hpt]
      ext y
      by_cases hyt : y = t
      · subst hyt
        rw [Function.update_self, Function.update_of_ne hqt.symm, Function.update_of_ne hqt.symm,
          Function.update_of_ne hpt.symm, Function.update_of_ne hqt.symm,
          Function.update_of_ne hpt.symm, ht, neg_zero]
      · by_cases hyq : y = q
        · subst hyq
          rw [Function.update_of_ne hqt, Function.update_of_ne hpq.symm, Function.update_self,
            Function.update_self, Function.update_of_ne hpq, Function.update_self,
            Function.update_self]
          have hdiv : ((m + 1) / 2 : ℕ) = m / 2 + m % 2 := by omega
          rw [hdiv]
          push_cast
          rfl
        · by_cases hyp : y = p
          · subst hyp
            rw [Function.update_of_ne hpt, Function.update_self, Function.update_of_ne hpq,
              Function.update_of_ne hpq, Function.update_self, Function.update_of_ne hpq,
              Function.update_self]
            omega
          · rw [Function.update_of_ne hyt, Function.update_of_ne hyp, Function.update_of_ne hyq,
              Function.update_of_ne hyq, Function.update_of_ne hyp, Function.update_of_ne hyq,
              Function.update_of_ne hyp]

/-- Lossless bit-shift `(u, h) ↦ (u / 2, 2 * h + u % 2)` in `M-SRL` using 3 zero-initialized
ancillas `(p, q, t)`. -/
def msrlShift (u h p q t : ℕ) : MSRLTerm ℕ :=
  .seq (msrlDiv2 u p q t)
    (.seq (.forLoop q (.seq (.dec u) (.dec u)))
      (.seq (.forLoop p (.dec u))
        (.seq (msrlMove q u)
          (.seq (.forLoop h (.seq (.inc q) (.inc q)))
            (.seq (.forLoop p (.inc q))
              (.seq (msrlDiv2 q p h t).inv
                (msrlMove q h)))))))

private theorem evalMSRL_forLoop_double_dec {r x : ℕ} {σ : State ℕ} {k : ℕ}
    (hr : σ r = k) :
    evalMSRL (.forLoop r (.seq (.dec x) (.dec x))) σ =
      Function.update σ x (σ x - 2 * (k : ℤ)) := by
  rw [evalMSRL_forLoop_nonneg (by omega)]
  have htoNat : (σ r).toNat = k := by omega
  rw [htoNat]
  clear hr htoNat
  induction k with
  | zero =>
      ext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [Function.update_of_ne hy]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext y
      by_cases hy : y = x
      · subst hy
        simp only [evalMSRL_seq, evalMSRL_dec, Function.update_self, Nat.cast_add, Nat.cast_one]
        omega
      · simp [evalMSRL_seq, evalMSRL_dec, Function.update_of_ne hy]

private theorem evalMSRL_forLoop_double_inc {r x : ℕ} {σ : State ℕ} {k : ℕ}
    (hr : σ r = k) :
    evalMSRL (.forLoop r (.seq (.inc x) (.inc x))) σ =
      Function.update σ x (σ x + 2 * (k : ℤ)) := by
  rw [evalMSRL_forLoop_nonneg (by omega)]
  have htoNat : (σ r).toNat = k := by omega
  rw [htoNat]
  clear hr htoNat
  induction k with
  | zero =>
      ext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [Function.update_of_ne hy]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext y
      by_cases hy : y = x
      · subst hy
        simp only [evalMSRL_seq, evalMSRL_inc, Function.update_self, Nat.cast_add, Nat.cast_one]
        omega
      · simp [evalMSRL_seq, evalMSRL_inc, Function.update_of_ne hy]

private theorem msrlShift_isWF {u h p q t : ℕ}
    (hup : u ≠ p) (huq : u ≠ q) (hut : u ≠ t)
    (hhp : h ≠ p) (hhq : h ≠ q)
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) :
    (msrlShift u h p q t).IsWF := by
  refine .seq (msrlDiv2_isWF hup huq hut hpq hpt)
    (.seq (.forLoop (.seq (.dec u) (.dec u)) (by simp [huq.symm]))
      (.seq (.forLoop (.dec u) (by simp [hup.symm]))
        (.seq (msrlMove_isWF huq.symm)
          (.seq (.forLoop (.seq (.inc q) (.inc q)) (by simp [hhq]))
            (.seq (.forLoop (.inc q) (by simp [hpq]))
              (.seq (msrlDiv2_isWF hpq.symm hhq.symm hqt hhp.symm hpt).inv
                (msrlMove_isWF hhq.symm)))))))

private theorem msrlShift_dom_subset {u h p q t : ℕ} :
    ∀ x ∈ (msrlShift u h p q t).dom, x = u ∨ x = h ∨ x = p ∨ x = q ∨ x = t := by
  intro x hx
  simp only [msrlShift, msrlDiv2, msrlMove, msrlFlip, msrlNeg2, msrlRot90,
    MSRLTerm.dom_seq, MSRLTerm.dom_forLoop, MSRLTerm.dom_inc, MSRLTerm.dom_dec, MSRLTerm.dom_inv,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  tauto

private theorem msrlShift_eval {u h p q t : ℕ}
    (huh : u ≠ h) (hup : u ≠ p) (huq : u ≠ q) (hut : u ≠ t)
    (hhp : h ≠ p) (hhq : h ≠ q) (hht : h ≠ t)
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    {σ : State ℕ} {a b : ℕ}
    (hu : σ u = a) (hh : σ h = b) (hp : σ p = 0) (hq : σ q = 0) (ht : σ t = 0) :
    evalMSRL (msrlShift u h p q t) σ =
      Function.update (Function.update σ u ((a / 2 : ℕ) : ℤ)) h ((2 * b + a % 2 : ℕ) : ℤ) := by
  simp only [msrlShift, evalMSRL_seq]
  rw [msrlDiv2_eval hpq hpt hqt hu hp hq ht]
  set σ₁ : State ℕ := Function.update (Function.update σ p ((a % 2 : ℕ) : ℤ)) q ((a / 2 : ℕ) : ℤ)
  have hσ₁q : σ₁ q = ((a / 2 : ℕ) : ℤ) := Function.update_self q _ _
  rw [evalMSRL_forLoop_double_dec hσ₁q, evalMSRL_forLoop_dec hup.symm]
  have hσ₂ : Function.update (Function.update σ₁ u (σ₁ u - 2 * ((a / 2 : ℕ) : ℤ))) u
      (Function.update σ₁ u (σ₁ u - 2 * ((a / 2 : ℕ) : ℤ)) u -
        Function.update σ₁ u (σ₁ u - 2 * ((a / 2 : ℕ) : ℤ)) p) =
      Function.update σ₁ u 0 := by
    ext y
    by_cases hy : y = u
    · subst hy
      rw [Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne hup.symm]
      simp only [σ₁]
      rw [Function.update_of_ne huq, Function.update_of_ne hup, hu,
        Function.update_of_ne hpq, Function.update_self]
      omega
    · rw [Function.update_of_ne hy, Function.update_of_ne hy, Function.update_of_ne hy]
  rw [hσ₂, msrlMove_eval huq.symm (Function.update_self u 0 σ₁)]
  set σ₄ : State ℕ :=
    Function.update (Function.update (Function.update σ₁ u 0) u (Function.update σ₁ u 0 q)) q 0
  have hσ₄h : σ₄ h = b := by
    simp only [σ₄, σ₁]
    rw [Function.update_of_ne hhq, Function.update_of_ne huh.symm, Function.update_of_ne huh.symm,
      Function.update_of_ne hhq, Function.update_of_ne hhp, hh]
  have hσ₄q : σ₄ q = 0 := Function.update_self q 0 _
  have hσ₄p : σ₄ p = ((a % 2 : ℕ) : ℤ) := by
    simp only [σ₄, σ₁]
    rw [Function.update_of_ne hpq, Function.update_of_ne hup.symm, Function.update_of_ne hup.symm,
      Function.update_of_ne hpq, Function.update_self]
  have hσ₄u : σ₄ u = ((a / 2 : ℕ) : ℤ) := by
    simp only [σ₄, σ₁]
    rw [Function.update_of_ne huq, Function.update_self, Function.update_of_ne huq.symm,
      Function.update_self]
  rw [evalMSRL_forLoop_double_inc hσ₄h, evalMSRL_forLoop_inc hpq]
  set σ₆ : State ℕ :=
    Function.update (Function.update σ₄ q (σ₄ q + 2 * (b : ℤ))) q
      (Function.update σ₄ q (σ₄ q + 2 * (b : ℤ)) q +
        Function.update σ₄ q (σ₄ q + 2 * (b : ℤ)) p)
  set σ₇ : State ℕ :=
    Function.update (Function.update (Function.update σ u ((a / 2 : ℕ) : ℤ)) h 0)
      q ((2 * b + a % 2 : ℕ) : ℤ)
  have hdiv2_back : evalMSRL (msrlDiv2 q p h t) σ₇ = σ₆ := by
    have hq7 : σ₇ q = ((2 * b + a % 2 : ℕ) : ℤ) := Function.update_self q _ _
    have hp7 : σ₇ p = 0 := by
      simp only [σ₇]
      rw [Function.update_of_ne hpq, Function.update_of_ne hhp.symm,
        Function.update_of_ne hup.symm, hp]
    have hh7 : σ₇ h = 0 := by
      simp only [σ₇]
      rw [Function.update_of_ne hhq, Function.update_self]
    have ht7 : σ₇ t = 0 := by
      simp only [σ₇]
      rw [Function.update_of_ne hqt.symm, Function.update_of_ne hht.symm,
        Function.update_of_ne hut.symm, ht]
    rw [msrlDiv2_eval hhp.symm hpt hht hq7 hp7 hh7 ht7]
    ext y
    by_cases hyh : y = h
    · subst hyh
      rw [Function.update_self]
      have hdiv : (2 * b + a % 2) / 2 = b := by omega
      rw [hdiv]
      simp only [σ₆]
      rw [Function.update_of_ne hhq, Function.update_of_ne hhq, hσ₄h]
    · by_cases hyp : y = p
      · subst hyp
        rw [Function.update_of_ne hyh, Function.update_self]
        have hmod : (2 * b + a % 2) % 2 = a % 2 := by omega
        rw [hmod]
        simp only [σ₆]
        rw [Function.update_of_ne hpq, Function.update_of_ne hpq, hσ₄p]
      · by_cases hyq : y = q
        · subst hyq
          rw [Function.update_of_ne hyh, Function.update_of_ne hyp, hq7]
          simp only [σ₆]
          rw [Function.update_self, Function.update_self, Function.update_of_ne hpq, hσ₄q, hσ₄p]
          push_cast
          ring
        · by_cases hyu : y = u
          · subst hyu
            rw [Function.update_of_ne hyh, Function.update_of_ne hyp]
            simp only [σ₇, σ₆]
            rw [Function.update_of_ne hyq, Function.update_of_ne hyh, Function.update_self,
              Function.update_of_ne hyq, Function.update_of_ne hyq, hσ₄u]
          · rw [Function.update_of_ne hyh, Function.update_of_ne hyp]
            simp only [σ₇, σ₆, σ₄, σ₁]
            rw [Function.update_of_ne hyq, Function.update_of_ne hyh, Function.update_of_ne hyu,
              Function.update_of_ne hyq, Function.update_of_ne hyq, Function.update_of_ne hyq,
              Function.update_of_ne hyu, Function.update_of_ne hyu, Function.update_of_ne hyq,
              Function.update_of_ne hyp]
  have hdiv2_wf : (msrlDiv2 q p h t).IsWF :=
    msrlDiv2_isWF hpq.symm hhq.symm hqt hhp.symm hpt
  rw [(msrl_reversibility hdiv2_wf σ₇ σ₆).mp hdiv2_back]
  have hh7 : σ₇ h = 0 := by simp only [σ₇]; rw [Function.update_of_ne hhq, Function.update_self]
  rw [msrlMove_eval hhq.symm hh7]
  ext y
  by_cases hyq : y = q
  · subst hyq
    rw [Function.update_self, Function.update_of_ne hhq.symm, Function.update_of_ne huq.symm, hq]
  · by_cases hyh : y = h
    · subst hyh
      rw [Function.update_of_ne hhq, Function.update_self, Function.update_self]
      simp [σ₇]
    · by_cases hyu : y = u
      · subst hyu
        rw [Function.update_of_ne hyq, Function.update_of_ne hyh, Function.update_of_ne hyh,
          Function.update_self]
        simp only [σ₇]
        rw [Function.update_of_ne hyq, Function.update_of_ne hyh, Function.update_self]
      · rw [Function.update_of_ne hyq, Function.update_of_ne hyh, Function.update_of_ne hyh,
          Function.update_of_ne hyu]
        simp only [σ₇]
        rw [Function.update_of_ne hyq, Function.update_of_ne hyh, Function.update_of_ne hyu]

/-- Body of the trailing-zero counter loop. -/
def msrlCountTZBody (cnt w h sz dummy b p q t : ℕ) : MSRLTerm ℕ :=
  .seq (.forLoop w (msrlFlip b t))
    (.seq (.forLoop b (msrlShift sz dummy p q t))
      (.seq (.forLoop sz (.inc cnt))
        (.seq (.forLoop w (msrlFlip b t))
          (msrlShift w h p q t))))

/-- Forward phase computing the 2-adic valuation of `s > 0` into `cnt`. -/
def msrlCountTZFwd (s cnt w h sz dummy b p q t : ℕ) : MSRLTerm ℕ :=
  .seq (.forLoop s (.inc w))
    (.seq (.inc sz)
      (.forLoop s (msrlCountTZBody cnt w h sz dummy b p q t)))

/-- Reversible natural-number stack push `(stack, v) ↦ ((2 * stack + 1) * 2 ^ v, 0)` using 10
zero-initialized ancilla registers `[base, base + 10)`. -/
def msrlPushStack (stack v base : ℕ) : MSRLTerm ℕ :=
  let z := base
  let cnt := base + 1
  let w := base + 2
  let h := base + 3
  let sz := base + 4
  let dummy := base + 5
  let b := base + 6
  let p := base + 7
  let q := base + 8
  let t := base + 9
  let tz := msrlCountTZFwd stack cnt w h sz dummy b p q t
  .seq (.inc z)
    (.seq (msrlShift z stack p q t)
      (.seq (.forLoop v (msrlShift z stack p q t))
        (.seq tz
          (.seq (.forLoop cnt (.dec v))
            tz.inv))))

private theorem msrlCountTZFwd_isWF {s cnt w h sz dummy b p q t : ℕ}
    (hs : s < cnt) (h1 : cnt < w) (h2 : w < h) (h3 : h < sz) (h4 : sz < dummy)
    (h5 : dummy < b) (h6 : b < p) (h7 : p < q) (h8 : q < t) :
    (msrlCountTZFwd s cnt w h sz dummy b p q t).IsWF := by
  have hbody_wf : (msrlCountTZBody cnt w h sz dummy b p q t).IsWF := by
    refine .seq (.forLoop (msrlFlip_isWF (by omega)) ?_)
      (.seq (.forLoop (msrlShift_isWF (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)) ?_)
        (.seq (.forLoop (.inc cnt) (by simp; omega))
          (.seq (.forLoop (msrlFlip_isWF (by omega)) ?_)
            (msrlShift_isWF (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega)))))
    · simp only [msrlFlip, msrlNeg2, msrlRot90, MSRLTerm.wdom_seq, MSRLTerm.wdom_forLoop,
        MSRLTerm.wdom_inc, MSRLTerm.wdom_dec, Finset.mem_union, Finset.mem_singleton]
      omega
    · intro hmem
      have hdom := msrlShift_dom_subset b (MSRLTerm.wdom_subset_dom _ hmem)
      omega
    · simp only [msrlFlip, msrlNeg2, msrlRot90, MSRLTerm.wdom_seq, MSRLTerm.wdom_forLoop,
        MSRLTerm.wdom_inc, MSRLTerm.wdom_dec, Finset.mem_union, Finset.mem_singleton]
      omega
  refine .seq (.forLoop (.inc w) (by simp; omega))
    (.seq (.inc sz) (.forLoop hbody_wf ?_))
  intro hmem
  have hdom : s ∈ (msrlCountTZBody cnt w h sz dummy b p q t).dom :=
    MSRLTerm.wdom_subset_dom _ hmem
  simp only [msrlCountTZBody, msrlFlip, msrlNeg2, msrlRot90, MSRLTerm.dom_seq,
    MSRLTerm.dom_forLoop, MSRLTerm.dom_inc, MSRLTerm.dom_dec, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at hdom
  rcases hdom with (hEq | hEq | hEq) | (hEq | hsh1) | (hEq | hEq) | (hEq | hEq | hEq) | hsh2
  all_goals try omega
  · have := msrlShift_dom_subset s hsh1; omega
  · have := msrlShift_dom_subset s hsh2; omega

private theorem msrlCountTZBody_step {cnt w h sz dummy b p q t : ℕ}
    (h1 : cnt < w) (h2 : w < h) (h3 : h < sz) (h4 : sz < dummy)
    (h5 : dummy < b) (h6 : b < p) (h7 : p < q) (h8 : q < t)
    {σ : State ℕ} {wVal hVal szVal dVal : ℕ}
    (hw : σ w = wVal) (hh : σ h = hVal) (hsz : σ sz = szVal) (hd : σ dummy = dVal)
    (hb : σ b = 0) (hp : σ p = 0) (hq : σ q = 0) (ht : σ t = 0) :
    let sz' : ℕ := if wVal % 2 = 0 then szVal else szVal / 2
    let d' : ℕ := if wVal % 2 = 0 then dVal else 2 * dVal + szVal % 2
    evalMSRL (msrlCountTZBody cnt w h sz dummy b p q t) σ =
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update σ sz sz') dummy d')
            cnt (σ cnt + sz'))
          w ((wVal / 2 : ℕ) : ℤ))
        h ((2 * hVal + wVal % 2 : ℕ) : ℤ) := by
  intro sz' d'
  simp only [msrlCountTZBody, evalMSRL_seq]
  set bit : ℕ := wVal % 2
  have hs1 : evalMSRL (.forLoop w (msrlFlip b t)) σ = Function.update σ b (bit : ℤ) := by
    rw [evalMSRL_forLoop_nonneg (by omega)]
    have hwNat : (σ w).toNat = wVal := by omega
    rw [hwNat, msrlFlip_iter (by omega) wVal ht]
    congr 1
    simp only [bit, hb]
    split_ifs <;> omega
  rw [hs1]
  set σ₁ : State ℕ := Function.update σ b (bit : ℤ)
  have hs2 : evalMSRL (.forLoop b (msrlShift sz dummy p q t)) σ₁ =
      Function.update (Function.update σ₁ sz sz') dummy d' := by
    rw [evalMSRL_forLoop_nonneg (by simp [σ₁])]
    have hbNat : (σ₁ b).toNat = bit := by simp [σ₁]
    rw [hbNat]
    have hbit01 : bit = 0 ∨ bit = 1 := by omega
    rcases hbit01 with h0 | h1'
    · have h0' : wVal % 2 = 0 := h0
      simp only [h0, Function.iterate_zero, id_eq, sz', d', h0', ↓reduceIte]
      ext y
      by_cases hyd : y = dummy
      · subst hyd
        simp only [σ₁]
        rw [Function.update_self, Function.update_of_ne (by omega), hd]
      · by_cases hysz : y = sz
        · subst hysz
          simp only [σ₁]
          rw [Function.update_of_ne hyd, Function.update_self, Function.update_of_ne (by omega),
            hsz]
        · rw [Function.update_of_ne hyd, Function.update_of_ne hysz]
    · have hne0 : wVal % 2 ≠ 0 := by omega
      simp only [h1', Function.iterate_one, sz', d', hne0, ↓reduceIte]
      exact msrlShift_eval (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by simp only [σ₁]; rw [Function.update_of_ne (by omega), hsz])
        (by simp only [σ₁]; rw [Function.update_of_ne (by omega), hd])
        (by simp only [σ₁]; rw [Function.update_of_ne (by omega), hp])
        (by simp only [σ₁]; rw [Function.update_of_ne (by omega), hq])
        (by simp only [σ₁]; rw [Function.update_of_ne (by omega), ht])
  rw [hs2]
  set σ₂ : State ℕ := Function.update (Function.update σ₁ sz sz') dummy d'
  rw [evalMSRL_forLoop_inc (by omega)]
  set σ₃ : State ℕ := Function.update σ₂ cnt (σ₂ cnt + σ₂ sz)
  have hσ₃w : σ₃ w = wVal := by
    simp only [σ₃, σ₂, σ₁]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), hw]
  have hσ₃t : σ₃ t = 0 := by
    simp only [σ₃, σ₂, σ₁]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), ht]
  have hs4 : evalMSRL (.forLoop w (msrlFlip b t)) σ₃ = Function.update σ₃ b 0 := by
    rw [evalMSRL_forLoop_nonneg (by omega)]
    have hwNat3 : (σ₃ w).toNat = wVal := by omega
    rw [hwNat3, msrlFlip_iter (by omega) wVal hσ₃t]
    congr 1
    have hσ₃b : σ₃ b = (bit : ℤ) := by
      simp only [σ₃, σ₂, σ₁]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    rw [hσ₃b]
    simp only [bit]
    split_ifs <;> omega
  rw [hs4]
  set σ₄ : State ℕ := Function.update σ₃ b 0
  have hσ₄w : σ₄ w = wVal := by simp only [σ₄]; rw [Function.update_of_ne (by omega), hσ₃w]
  have hσ₄h : σ₄ h = hVal := by
    simp only [σ₄, σ₃, σ₂, σ₁]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hh]
  have hσ₄p : σ₄ p = 0 := by
    simp only [σ₄, σ₃, σ₂, σ₁]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hp]
  have hσ₄q : σ₄ q = 0 := by
    simp only [σ₄, σ₃, σ₂, σ₁]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hq]
  have hσ₄t : σ₄ t = 0 := by simp only [σ₄]; rw [Function.update_of_ne (by omega), hσ₃t]
  rw [msrlShift_eval (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hσ₄w hσ₄h hσ₄p hσ₄q hσ₄t]
  ext y
  by_cases hyh : y = h
  · subst hyh; rw [Function.update_self, Function.update_self]
  · by_cases hyw : y = w
    · subst hyw
      rw [Function.update_of_ne hyh, Function.update_self, Function.update_of_ne hyh,
        Function.update_self]
    · by_cases hyc : y = cnt
      · subst hyc
        rw [Function.update_of_ne hyh, Function.update_of_ne hyw, Function.update_of_ne hyh,
          Function.update_of_ne hyw, Function.update_self]
        simp only [σ₄, σ₃, σ₂, σ₁]
        rw [Function.update_of_ne (by omega), Function.update_self,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · by_cases hyd : y = dummy
        · subst hyd
          rw [Function.update_of_ne hyh, Function.update_of_ne hyw, Function.update_of_ne hyh,
            Function.update_of_ne hyw, Function.update_of_ne hyc, Function.update_self]
          simp only [σ₄, σ₃, σ₂]
          rw [Function.update_of_ne (by omega), Function.update_of_ne hyc, Function.update_self]
        · by_cases hysz : y = sz
          · subst hysz
            rw [Function.update_of_ne hyh, Function.update_of_ne hyw, Function.update_of_ne hyh,
              Function.update_of_ne hyw, Function.update_of_ne hyc, Function.update_of_ne hyd,
              Function.update_self]
            simp only [σ₄, σ₃, σ₂]
            rw [Function.update_of_ne (by omega), Function.update_of_ne hyc,
              Function.update_of_ne hyd, Function.update_self]
          · by_cases hyb : y = b
            · subst hyb
              rw [Function.update_of_ne hyh, Function.update_of_ne hyw, Function.update_of_ne hyh,
                Function.update_of_ne hyw, Function.update_of_ne hyc, Function.update_of_ne hyd,
                Function.update_of_ne hysz]
              simp only [σ₄]
              rw [Function.update_self, hb]
            · rw [Function.update_of_ne hyh, Function.update_of_ne hyw, Function.update_of_ne hyh,
                Function.update_of_ne hyw, Function.update_of_ne hyc, Function.update_of_ne hyd,
                Function.update_of_ne hysz]
              simp only [σ₄, σ₃, σ₂, σ₁]
              rw [Function.update_of_ne hyb, Function.update_of_ne hyc, Function.update_of_ne hyd,
                Function.update_of_ne hysz, Function.update_of_ne hyb]

private theorem msrlCountTZBody_iter_phase1 {cnt w h sz dummy b p q t : ℕ}
    (h1 : cnt < w) (h2 : w < h) (h3 : h < sz) (h4 : sz < dummy)
    (h5 : dummy < b) (h6 : b < p) (h7 : p < q) (h8 : q < t)
    {sVal v : ℕ} :
    ∀ k : ℕ, k ≤ v → ∀ σ : State ℕ,
      σ cnt = 0 → σ w = (((2 * sVal + 1) * 2 ^ v : ℕ) : ℤ) → σ h = 0 →
      σ sz = 1 → σ dummy = 0 → σ b = 0 → σ p = 0 → σ q = 0 → σ t = 0 →
      let σk := (evalMSRL (msrlCountTZBody cnt w h sz dummy b p q t))^[k] σ
      σk cnt = (k : ℤ) ∧ σk w = (((2 * sVal + 1) * 2 ^ (v - k) : ℕ) : ℤ) ∧
      σk h = 0 ∧ σk sz = 1 ∧ σk dummy = 0 ∧
      σk b = 0 ∧ σk p = 0 ∧ σk q = 0 ∧ σk t = 0 := by
  intro k
  induction k with
  | zero =>
      intro _ σ hc hw hh hsz hd hb hp hq ht
      simpa using ⟨hc, hw, hh, hsz, hd, hb, hp, hq, ht⟩
  | succ k ih =>
      intro hkv σ hc hw hh hsz hd hb hp hq ht
      rcases ih (by omega) σ hc hw hh hsz hd hb hp hq ht with
        ⟨hc', hw', hh', hsz', hd', hb', hp', hq', ht'⟩
      rw [Function.iterate_succ_apply']
      set σk := (evalMSRL (msrlCountTZBody cnt w h sz dummy b p q t))^[k] σ
      have hstep := msrlCountTZBody_step h1 h2 h3 h4 h5 h6 h7 h8 hw' hh' hsz' hd' hb' hp' hq' ht'
      have hpow : v - k = (v - (k + 1)) + 1 := by omega
      have hmul : (2 * sVal + 1) * 2 ^ (v - k) = ((2 * sVal + 1) * 2 ^ (v - (k + 1))) * 2 := by
        rw [hpow, pow_succ, mul_assoc]
      have heven : ((2 * sVal + 1) * 2 ^ (v - k)) % 2 = 0 := by
        rw [hmul]; exact Nat.mul_mod_left _ 2
      have hdiv : ((2 * sVal + 1) * 2 ^ (v - k)) / 2 = (2 * sVal + 1) * 2 ^ (v - (k + 1)) := by
        rw [hmul]; exact Nat.mul_div_left _ (by omega)
      rw [hstep]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, hc']
        simp only [heven, ↓reduceIte, Nat.cast_one, Nat.cast_add]
      · rw [Function.update_of_ne (by omega), Function.update_self, hdiv]
      · rw [Function.update_self, heven]; simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
        simp [heven]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
        simp [heven]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hb']
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hp']
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hq']
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), ht']

private theorem msrlCountTZBody_iter_phase2 {cnt w h sz dummy b p q t : ℕ}
    (h1 : cnt < w) (h2 : w < h) (h3 : h < sz) (h4 : sz < dummy)
    (h5 : dummy < b) (h6 : b < p) (h7 : p < q) (h8 : q < t) :
    ∀ k : ℕ, ∀ σ : State ℕ,
      (∃ wVal : ℕ, σ w = wVal) → (∃ hVal : ℕ, σ h = hVal) →
      σ sz = 0 → (∃ dVal : ℕ, σ dummy = dVal) →
      σ b = 0 → σ p = 0 → σ q = 0 → σ t = 0 →
      let σk := (evalMSRL (msrlCountTZBody cnt w h sz dummy b p q t))^[k] σ
      σk cnt = σ cnt ∧
      (∃ wVal : ℕ, σk w = wVal) ∧ (∃ hVal : ℕ, σk h = hVal) ∧
      σk sz = 0 ∧ (∃ dVal : ℕ, σk dummy = dVal) ∧
      σk b = 0 ∧ σk p = 0 ∧ σk q = 0 ∧ σk t = 0 := by
  intro k
  induction k with
  | zero =>
      intro σ hw hh hsz hd hb hp hq ht
      exact ⟨rfl, hw, hh, hsz, hd, hb, hp, hq, ht⟩
  | succ k ih =>
      intro σ hw hh hsz hd hb hp hq ht
      rcases ih σ hw hh hsz hd hb hp hq ht with
        ⟨hc', ⟨wVal, hw'⟩, ⟨hVal, hh'⟩, hsz', ⟨dVal, hd'⟩, hb', hp', hq', ht'⟩
      rw [Function.iterate_succ_apply']
      have hstep := msrlCountTZBody_step h1 h2 h3 h4 h5 h6 h7 h8 hw' hh' hsz' hd' hb' hp' hq' ht'
      rw [hstep]
      have hsz0 : (if wVal % 2 = 0 then (0 : ℕ) else 0 / 2) = 0 := by split_ifs <;> rfl
      refine ⟨?_, ⟨wVal / 2, ?_⟩, ⟨2 * hVal + wVal % 2, ?_⟩, ?_,
        ⟨if wVal % 2 = 0 then dVal else 2 * dVal + 0 % 2, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, hsz0, Nat.cast_zero, add_zero, hc']
      · rw [Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, hsz0, Nat.cast_zero]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hb']
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hp']
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hq']
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), ht']

private theorem msrlCountTZFwd_cnt {s cnt w h sz dummy b p q t : ℕ}
    (hs : s < cnt) (h1 : cnt < w) (h2 : w < h) (h3 : h < sz) (h4 : sz < dummy)
    (h5 : dummy < b) (h6 : b < p) (h7 : p < q) (h8 : q < t)
    {σ : State ℕ} {sVal v : ℕ}
    (hss : σ s = (((2 * sVal + 1) * 2 ^ v : ℕ) : ℤ))
    (hc : σ cnt = 0) (hw : σ w = 0) (hh : σ h = 0) (hsz : σ sz = 0) (hd : σ dummy = 0)
    (hb : σ b = 0) (hp : σ p = 0) (hq : σ q = 0) (ht : σ t = 0) :
    evalMSRL (msrlCountTZFwd s cnt w h sz dummy b p q t) σ cnt = (v : ℤ) := by
  rw [msrlCountTZFwd, evalMSRL_seq, evalMSRL_seq, evalMSRL_forLoop_inc (by omega), evalMSRL_inc]
  set σ₀ : State ℕ :=
    Function.update (Function.update σ w (σ w + σ s)) sz (Function.update σ w (σ w + σ s) sz + 1)
  have hσ₀s : σ₀ s = (((2 * sVal + 1) * 2 ^ v : ℕ) : ℤ) := by
    simp only [σ₀]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hss]
  rw [evalMSRL_forLoop_nonneg (by omega)]
  have hS : (σ₀ s).toNat = (2 * sVal + 1) * 2 ^ v := by omega
  rw [hS]
  have hlt : v < (2 * sVal + 1) * 2 ^ v := by
    have h1' : v < 2 ^ v := Nat.lt_two_pow_self
    have h2' : 2 ^ v ≤ (2 * sVal + 1) * 2 ^ v := Nat.le_mul_of_pos_left _ (by omega)
    omega
  set rem : ℕ := (2 * sVal + 1) * 2 ^ v - (v + 1)
  have hsplit : (2 * sVal + 1) * 2 ^ v = rem + (v + 1) := by omega
  rw [hsplit, Function.iterate_add_apply, Function.iterate_succ_apply']
  have hph1 := msrlCountTZBody_iter_phase1 h1 h2 h3 h4 h5 h6 h7 h8 v le_rfl σ₀
    (by simp only [σ₀]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hc])
    (by
      simp only [σ₀]
      rw [Function.update_of_ne (by omega), Function.update_self, hw, zero_add, hss])
    (by simp only [σ₀]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hh])
    (by simp only [σ₀]; rw [Function.update_self, Function.update_of_ne (by omega), hsz, zero_add])
    (by simp only [σ₀]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hd])
    (by simp only [σ₀]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hb])
    (by simp only [σ₀]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hp])
    (by simp only [σ₀]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hq])
    (by simp only [σ₀]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), ht])
  rcases hph1 with ⟨hc1, hw1, hh1, hsz1, hd1, hb1, hp1, hq1, ht1⟩
  have hw1' : (evalMSRL (msrlCountTZBody cnt w h sz dummy b p q t))^[v] σ₀ w =
      ((2 * sVal + 1 : ℕ) : ℤ) := by
    simpa [Nat.sub_self] using hw1
  set σv := (evalMSRL (msrlCountTZBody cnt w h sz dummy b p q t))^[v] σ₀
  have hstep := msrlCountTZBody_step h1 h2 h3 h4 h5 h6 h7 h8 hw1' hh1 hsz1 hd1 hb1 hp1 hq1 ht1
  have hph2 := msrlCountTZBody_iter_phase2 h1 h2 h3 h4 h5 h6 h7 h8 rem
    (evalMSRL (msrlCountTZBody cnt w h sz dummy b p q t) σv)
    ⟨(2 * sVal + 1) / 2, by rw [hstep, Function.update_of_ne (by omega), Function.update_self]⟩
    ⟨2 * 0 + (2 * sVal + 1) % 2, by rw [hstep, Function.update_self]⟩
    (by
      rw [hstep, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      simp)
    ⟨2 * 0 + 1 % 2, by
      rw [hstep, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
      simp⟩
    (by
      rw [hstep, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hb1])
    (by
      rw [hstep, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hp1])
    (by
      rw [hstep, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hq1])
    (by
      rw [hstep, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), ht1])
  rw [hph2.1, hstep, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_self, hc1]
  simp

/-- Well-formedness of `msrlPushStack`. -/
theorem msrlPushStack_isWF {stack v base : ℕ}
    (hs : stack < base) (hv : v < base) (hsv : stack ≠ v) :
    (msrlPushStack stack v base).IsWF := by
  have hsh : (msrlShift base stack (base + 7) (base + 8) (base + 9)).IsWF :=
    msrlShift_isWF (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have htz : (msrlCountTZFwd stack (base + 1) (base + 2) (base + 3) (base + 4) (base + 5)
      (base + 6) (base + 7) (base + 8) (base + 9)).IsWF :=
    msrlCountTZFwd_isWF (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  refine .seq (.inc base) (.seq hsh (.seq (.forLoop hsh ?_) (.seq htz
    (.seq (.forLoop (.dec v) (by simp; omega)) htz.inv))))
  intro hmem
  have := msrlShift_dom_subset v (MSRLTerm.wdom_subset_dom _ hmem)
  omega

/-- Domain bound for `msrlPushStack`. -/
theorem msrlPushStack_dom {stack v base : ℕ} :
    ∀ x ∈ (msrlPushStack stack v base).dom,
      x = stack ∨ x = v ∨ (base ≤ x ∧ x < base + 10) := by
  intro x hx
  simp only [msrlPushStack, msrlCountTZFwd, msrlCountTZBody, msrlFlip, msrlNeg2, msrlRot90,
    MSRLTerm.dom_seq, MSRLTerm.dom_forLoop, MSRLTerm.dom_inc, MSRLTerm.dom_dec, MSRLTerm.dom_inv,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | hsh1 | (h | hsh2) |
    ((h | h) | h | (h | ((h | h | h) | (h | hsh3) | (h | h) | (h | h | h) | hsh4))) |
    (h | h) |
    ((h | h) | h | (h | ((h | h | h) | (h | hsh5) | (h | h) | (h | h | h) | hsh6)))
  all_goals try omega
  · have := msrlShift_dom_subset x hsh1; omega
  · have := msrlShift_dom_subset x hsh2; omega
  · have := msrlShift_dom_subset x hsh3; omega
  · have := msrlShift_dom_subset x hsh4; omega
  · have := msrlShift_dom_subset x hsh5; omega
  · have := msrlShift_dom_subset x hsh6; omega

/-- Exact specification of `msrlPushStack`: pushes `vVal` onto `stack = sVal`, clears `v` to `0`,
and restores all 10 ancilla registers `[base, base + 10)` back to `0`. -/
theorem msrlPushStack_eval {stack v base : ℕ}
    (hs : stack < base) (hv : v < base) (hsv : stack ≠ v)
    {σ : State ℕ} {sVal vVal : ℕ}
    (hss : σ stack = sVal) (hvv : σ v = vVal)
    (hanc : ∀ a, base ≤ a → a < base + 10 → σ a = 0) :
    evalMSRL (msrlPushStack stack v base) σ =
      Function.update (Function.update σ stack (((2 * sVal + 1) * 2 ^ vVal : ℕ) : ℤ)) v 0 := by
  simp only [msrlPushStack, evalMSRL_seq, evalMSRL_inc]
  have h1 : evalMSRL (msrlShift base stack (base + 7) (base + 8) (base + 9))
      (Function.update σ base (σ base + 1)) =
      Function.update σ stack ((2 * sVal + 1 : ℕ) : ℤ) := by
    have h0 := msrlShift_eval (u := base) (h := stack) (p := base + 7) (q := base + 8)
      (t := base + 9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (σ := Function.update σ base (σ base + 1)) (a := 1) (b := sVal)
      (by rw [Function.update_self, hanc base le_rfl (by omega)]; simp)
      (by rw [Function.update_of_ne (by omega), hss])
      (by rw [Function.update_of_ne (by omega), hanc (base + 7) (by omega) (by omega)])
      (by rw [Function.update_of_ne (by omega), hanc (base + 8) (by omega) (by omega)])
      (by rw [Function.update_of_ne (by omega), hanc (base + 9) (by omega) (by omega)])
    rw [h0]
    ext y
    by_cases hys : y = stack
    · subst hys; rw [Function.update_self, Function.update_self]
    · by_cases hyb : y = base
      · subst hyb
        rw [Function.update_of_ne hys, Function.update_self, Function.update_of_ne hys,
          hanc y le_rfl (by omega)]
        rfl
      · rw [Function.update_of_ne hys, Function.update_of_ne hyb, Function.update_of_ne hyb,
          Function.update_of_ne hys]
  rw [h1]
  set σ₁ : State ℕ := Function.update σ stack ((2 * sVal + 1 : ℕ) : ℤ)
  have hσ₁v : σ₁ v = vVal := by simp only [σ₁]; rw [Function.update_of_ne hsv.symm, hvv]
  have hpow_iter : ∀ k : ℕ,
      (evalMSRL (msrlShift base stack (base + 7) (base + 8) (base + 9)))^[k] σ₁ =
        Function.update σ stack (((2 * sVal + 1) * 2 ^ k : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => simp [σ₁]
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        have hstep := msrlShift_eval (u := base) (h := stack) (p := base + 7) (q := base + 8)
          (t := base + 9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          (σ := Function.update σ stack (((2 * sVal + 1) * 2 ^ k : ℕ) : ℤ))
          (a := 0) (b := (2 * sVal + 1) * 2 ^ k)
          (by rw [Function.update_of_ne (by omega), hanc base le_rfl (by omega)]; rfl)
          (by rw [Function.update_self])
          (by rw [Function.update_of_ne (by omega), hanc (base + 7) (by omega) (by omega)])
          (by rw [Function.update_of_ne (by omega), hanc (base + 8) (by omega) (by omega)])
          (by rw [Function.update_of_ne (by omega), hanc (base + 9) (by omega) (by omega)])
        rw [hstep]
        ext y
        by_cases hys : y = stack
        · subst hys
          rw [Function.update_self, Function.update_self]
          simp only [Nat.zero_mod, add_zero, pow_succ]
          push_cast
          ring
        · by_cases hyb : y = base
          · subst hyb
            rw [Function.update_of_ne hys, Function.update_self, Function.update_of_ne hys,
              hanc y le_rfl (by omega)]
            rfl
          · rw [Function.update_of_ne hys, Function.update_of_ne hyb, Function.update_of_ne hys,
              Function.update_of_ne hys]
  have h2 : evalMSRL (.forLoop v (msrlShift base stack (base + 7) (base + 8) (base + 9))) σ₁ =
      Function.update σ stack (((2 * sVal + 1) * 2 ^ vVal : ℕ) : ℤ) := by
    rw [evalMSRL_forLoop_nonneg (by omega)]
    have hvNat : (σ₁ v).toNat = vVal := by omega
    rw [hvNat]
    exact hpow_iter vVal
  rw [h2]
  set σ₂ : State ℕ := Function.update σ stack (((2 * sVal + 1) * 2 ^ vVal : ℕ) : ℤ)
  set tz := msrlCountTZFwd stack (base + 1) (base + 2) (base + 3) (base + 4) (base + 5)
    (base + 6) (base + 7) (base + 8) (base + 9)
  have htz_wf : tz.IsWF :=
    msrlCountTZFwd_isWF (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hv_not_tz : v ∉ tz.dom := by
    intro hmem
    simp only [tz, msrlCountTZFwd, msrlCountTZBody, msrlFlip, msrlNeg2, msrlRot90,
      MSRLTerm.dom_seq, MSRLTerm.dom_forLoop, MSRLTerm.dom_inc, MSRLTerm.dom_dec,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (h | h) | h | (h | ((h | h | h) | (h | hsh1) | (h | h) | (h | h | h) | hsh2))
    all_goals try omega
    · have := msrlShift_dom_subset v hsh1; omega
    · have := msrlShift_dom_subset v hsh2; omega
  have hσ₂a : ∀ k : ℕ, 1 ≤ k → k < 10 → σ₂ (base + k) = 0 := fun k hk1 hk2 => by
    simp only [σ₂]
    rw [Function.update_of_ne (by omega), hanc (base + k) (by omega) (by omega)]
  have hcnt : evalMSRL tz σ₂ (base + 1) = (vVal : ℤ) :=
    msrlCountTZFwd_cnt (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (sVal := sVal) (v := vVal)
      (Function.update_self stack _ _)
      (hσ₂a 1 (by omega) (by omega)) (hσ₂a 2 (by omega) (by omega))
      (hσ₂a 3 (by omega) (by omega)) (hσ₂a 4 (by omega) (by omega))
      (hσ₂a 5 (by omega) (by omega)) (hσ₂a 6 (by omega) (by omega))
      (hσ₂a 7 (by omega) (by omega)) (hσ₂a 8 (by omega) (by omega))
      (hσ₂a 9 (by omega) (by omega))
  rw [evalMSRL_forLoop_dec (by omega), hcnt]
  have hv_w : v ∉ tz.wdom := fun hw => hv_not_tz (tz.wdom_subset_dom hw)
  rw [msrl_read_only_preservation tz σ₂ hv_w]
  have hσ₂v : σ₂ v = vVal := by simp only [σ₂]; rw [Function.update_of_ne hsv.symm, hvv]
  rw [hσ₂v, sub_self, ← evalMSRL_update_of_notMem_dom hv_not_tz]
  exact msrl_inv_left htz_wf _

end

end Papers.arxiv_2402_19012
