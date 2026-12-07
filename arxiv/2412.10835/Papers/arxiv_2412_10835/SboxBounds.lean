module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Ozgur Cildiroglu, Oguz Yayla, "Qubit
   Optimized Quantum Implementation of SLIM", arXiv:2412.10835,
   https://arxiv.org/abs/2412.10835, DOI: https://doi.org/10.1088/1402-4896/ae1336. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10835.ClassicalSLIM
public import Papers.arxiv_2412_10835.QuantumGates
import Mathlib.Tactic.FinCases
import Papers.arxiv_2412_10835.SboxCert
import Papers.arxiv_2412_10835.SboxNL

/-!
# Tight `CNOT` Lower Bound for 4-Toffoli `PRESENT` `S⁻¹` Circuits

Internal verification module proving that no `RevCircuit 4` computing `presentSboxInv` with
`4` `CCNOT` gates can have `cnotCount ≤ 2`.
-/

public section

namespace Papers.arxiv_2412_10835

open Cslib
open Cslib.BitString

private theorem zeroBS4_apply (i : Fin 4) : zeroBS4 i = false := rfl

private theorem unitBS4_apply (i j : Fin 4) : unitBS4 i j = decide (i = j) := rfl

private theorem linVec_apply (f : BitString 4 → Bool) (v : Fin 4) :
    linVec f v = (f (unitBS4 v) ^^ f zeroBS4) := rfl

private theorem linEval_eq (ℓ x : BitString 4) :
    linEval ℓ x = ((ℓ 0 && x 0) ^^ (ℓ 1 && x 1) ^^ (ℓ 2 && x 2) ^^ (ℓ 3 && x 3)) := rfl

private theorem nl_eq (f : BitString 4 → Bool) (x : BitString 4) :
    nl f x = (f x ^^ f zeroBS4 ^^ linEval (linVec f) x) := rfl

private theorem zipXor_nil_left (ys : List Bool) : zipXor [] ys = [] := rfl

private theorem zipXor_nil_right (xs : List Bool) : zipXor xs [] = [] := by
  cases xs <;> rfl

private theorem zipXor_cons (x y : Bool) (xs ys : List Bool) :
    zipXor (x :: xs) (y :: ys) = (x ^^ y) :: zipXor xs ys := rfl

private theorem listXorFn_nil_left (fs : List (BitString 4 → Bool)) (x : BitString 4) :
    listXorFn [] fs x = false := rfl

private theorem listXorFn_cons_true (cs : List Bool) (f : BitString 4 → Bool)
    (fs : List (BitString 4 → Bool)) (x : BitString 4) :
    listXorFn (true :: cs) (f :: fs) x = (f x ^^ listXorFn cs fs x) := rfl

private theorem listXorFn_cons_false (cs : List Bool) (f : BitString 4 → Bool)
    (fs : List (BitString 4 → Bool)) (x : BitString 4) :
    listXorFn (false :: cs) (f :: fs) x = listXorFn cs fs x := rfl

private theorem toTT16_eq (f : BitString 4 → Bool) :
    toTT16 f =
      ⟨f (bs4 0), f (bs4 1), f (bs4 2), f (bs4 3),
       f (bs4 4), f (bs4 5), f (bs4 6), f (bs4 7),
       f (bs4 8), f (bs4 9), f (bs4 10), f (bs4 11),
       f (bs4 12), f (bs4 13), f (bs4 14), f (bs4 15)⟩ := rfl

private theorem bs4ToNat_zero_eq : bs4ToNat zeroBS4 = 0 := by decide

private theorem xor7N_eq (a b : ℕ) :
    xor7N a b = xor4N (a % 16) (b % 16) + 16 * xor4N (a / 16) (b / 16) := rfl

private theorem sortPair_eq (a b : ℕ) :
    sortPair a b = cond (Nat.ble a b) (a, b) (b, a) := rfl

private theorem sort4_eq (a b c d : ℕ) :
    sort4 a b c d =
      let p1 := sortPair a b
      let p2 := sortPair c d
      let p3 := sortPair p1.1 p2.1
      let p4 := sortPair p1.2 p2.2
      let p5 := sortPair p4.1 p3.2
      (p3.1, p5.1, p5.2, p4.2) := rfl

private theorem packRaw_eq (cx s0 s1 s2 s3 m0 m1 m2 : ℕ) :
    packRaw cx s0 s1 s2 s3 m0 m1 m2 =
      cx + 4 * (s0 + 128 * (s1 + 128 * (s2 + 128 *
        (s3 + 128 * (m0 + 16 * (m1 + 16 * m2)))))) := rfl

private theorem packState_eq (cx w0 w1 w2 w3 m0 m1 m2 : ℕ) :
    packState cx w0 w1 w2 w3 m0 m1 m2 =
      let s := sort4 w0 w1 w2 w3
      packRaw cx s.1 s.2.1 s.2.2.1 s.2.2.2 m0 m1 m2 := rfl

private theorem packPair_eq (wa wb m0 m1 m2 : ℕ) :
    packPair wa wb m0 m1 m2 =
      let p := sortPair wa wb
      p.1 + 128 * (p.2 + 128 * (m0 + 16 * (m1 + 16 * m2))) := rfl

private theorem inSpan3_eq (m0 m1 m2 cand : ℕ) :
    inSpan3 m0 m1 m2 cand =
      (Nat.beq cand 0 || Nat.beq cand m0 || Nat.beq cand m1 ||
        Nat.beq cand (xor4N m0 m1) || Nat.beq cand m2 ||
        Nat.beq cand (xor4N m0 m2) || Nat.beq cand (xor4N m1 m2) ||
        Nat.beq cand (xor4N (xor4N m0 m1) m2)) := rfl

private theorem findRules_nil_eq (x : ℕ) : findRules x [] = [] := rfl

private theorem checkSorted_eq (s : ℕ) :
    checkSorted s =
      let r0 := s / 4; let w0 := r0 % 128
      let r1 := r0 / 128; let w1 := r1 % 128
      let r2 := r1 / 128; let w2 := r2 % 128
      let r3 := r2 / 128; let w3 := r3 % 128
      (Nat.ble w0 w1 && Nat.ble w1 w2 && Nat.ble w2 w3) := rfl

private theorem checkStatePairs_eq (tp : NatTree) (s : ℕ) :
    checkStatePairs tp s =
      let w0 := s / 4 % 128; let w1 := s / 4 / 128 % 128
      let w2 := s / 4 / 128 / 128 % 128; let w3 := s / 4 / 128 / 128 / 128 % 128
      let m0 := s / 4 / 128 / 128 / 128 / 128 % 16
      let m1 := s / 4 / 128 / 128 / 128 / 128 / 16 % 16
      let m2 := s / 4 / 128 / 128 / 128 / 128 / 256 % 16
      (tp.mem (packPair w0 w1 m0 m1 m2) &&
        tp.mem (packPair w0 w2 m0 m1 m2) &&
        tp.mem (packPair w0 w3 m0 m1 m2) &&
        tp.mem (packPair w1 w2 m0 m1 m2) &&
        tp.mem (packPair w1 w3 m0 m1 m2) &&
        tp.mem (packPair w2 w3 m0 m1 m2)) := rfl

private theorem checkStateCx_eq (k : ℕ) (tw : NatTree) (s : ℕ) :
    checkStateCx k tw s =
      let cx := s % 4
      let w0 := s / 4 % 128; let w1 := s / 4 / 128 % 128
      let w2 := s / 4 / 128 / 128 % 128; let w3 := s / 4 / 128 / 128 / 128 % 128
      let m0 := s / 4 / 128 / 128 / 128 / 128 % 16
      let m1 := s / 4 / 128 / 128 / 128 / 128 / 16 % 16
      let m2 := s / 4 / 128 / 128 / 128 / 128 / 256 % 16
      let maxCx := cond (Nat.beq k 0) 1 2
      cond (Nat.ble maxCx cx) true (
        let cx1 := cx + 1
        let ok (u0 u1 u2 u3 : ℕ) := tw.mem (packState cx1 u0 u1 u2 u3 m0 m1 m2)
        ok (xor7N w0 w1) w1 w2 w3 && ok (xor7N w0 w2) w1 w2 w3 &&
        ok (xor7N w0 w3) w1 w2 w3 && ok w0 (xor7N w1 w0) w2 w3 &&
        ok w0 (xor7N w1 w2) w2 w3 && ok w0 (xor7N w1 w3) w2 w3 &&
        ok w0 w1 (xor7N w2 w0) w3 && ok w0 w1 (xor7N w2 w1) w3 &&
        ok w0 w1 (xor7N w2 w3) w3 && ok w0 w1 w2 (xor7N w3 w0) &&
        ok w0 w1 w2 (xor7N w3 w1) && ok w0 w1 w2 (xor7N w3 w2)) := rfl

private theorem checkStateCcx_eq (k : ℕ) (rs : List (ℕ × List (Bool × Bool × ℕ)))
    (twNext : NatTree) (s : ℕ) :
    checkStateCcx k rs twNext s =
      let cx := s % 4
      let r0 := s / 4; let w0 := r0 % 128
      let r1 := r0 / 128; let w1 := r1 % 128
      let r2 := r1 / 128; let w2 := r2 % 128
      let r3 := r2 / 128; let w3 := r3 % 128
      let ms := r3 / 128
      let m0 := ms % 16; let m1 := (ms / 16) % 16; let m2 := (ms / 256) % 16
      let bitk := cond (Nat.beq k 0) 1 (cond (Nat.beq k 1) 2 4)
      let doPair (wa wb wc wd : ℕ) : Bool :=
        let p := packPair wa wb m0 m1 m2
        let rs' := findRules p rs
        let la := wa % 16; let lb := wb % 16
        rs'.all fun (b1, b2, mk) ↦
          let dlin := xor4N (cond b2 la 0) (xor4N (cond b1 lb 0) (and4N la lb))
          let m0' := cond (Nat.beq k 0) mk m0
          let m1' := cond (Nat.beq k 1) mk m1
          let m2' := cond (Nat.beq k 2) mk m2
          let wc' := 16 * xor4N (wc / 16) bitk + xor4N (wc % 16) dlin
          let wd' := 16 * xor4N (wd / 16) bitk + xor4N (wd % 16) dlin
          twNext.mem (packState cx wa wb wc' wd m0' m1' m2') &&
          twNext.mem (packState cx wa wb wc wd' m0' m1' m2')
      doPair w0 w1 w2 w3 && doPair w0 w2 w1 w3 && doPair w0 w3 w1 w2 &&
      doPair w1 w2 w0 w3 && doPair w1 w3 w0 w2 && doPair w2 w3 w0 w1 := rfl

private theorem checkPairRule_eq (k : ℕ) (rs : List (ℕ × List (Bool × Bool × ℕ))) (p : ℕ) :
    checkPairRule k rs p =
      let wa := p % 128
      let wb := (p / 128) % 128
      let ms := p / 16384
      let m0 := ms % 16
      let m1 := (ms / 16) % 16
      let m2 := (ms / 256) % 16
      let ma := wa / 16
      let la := wa % 16
      let mb := wb / 16
      let lb := wb % 16
      let ta0 := cond (Nat.beq (ma % 2) 1) (yNLTT m0) ttZero
      let ta1 := cond (Nat.beq ((ma / 2) % 2) 1) (xorTT ta0 (yNLTT m1)) ta0
      let ta := cond (Nat.beq ((ma / 4) % 2) 1) (xorTT ta1 (yNLTT m2)) ta1
      let tb0 := cond (Nat.beq (mb % 2) 1) (yNLTT m0) ttZero
      let tb1 := cond (Nat.beq ((mb / 2) % 2) 1) (xorTT tb0 (yNLTT m1)) tb0
      let tb := cond (Nat.beq ((mb / 4) % 2) 1) (xorTT tb1 (yNLTT m2)) tb1
      let x1 := xorTT (linTT la) ta
      let x2 := xorTT (linTT lb) tb
      let rules := findRules p rs
      let k0 := Nat.beq k 0
      let checkTT (b1 b2 : Bool) (t : TT16) : Bool :=
        match matchYNL t with
        | none => true
        | some mk =>
          (k0 && !Nat.beq mk 1) || inSpan3 m0 m1 m2 mk || rules.contains (b1, b2, mk)
      let base := nlTT (andTT x1 x2)
      checkTT false false base && checkTT false true (xorTT ta base) &&
      checkTT true false (xorTT tb base) &&
      checkTT true true (xorTT (xorTT ta tb) base) := rfl

private theorem stepNLData_x_eq (st : NLState) (t : Fin 4) :
    stepNLData st (NctSwapGate.x t) =
      (fun x ↦ (NctSwapGate.x t).evalBit (st.1 x), st.2.1, st.2.2.1, st.2.2.2) := rfl

private theorem stepNLData_swap_eq (st : NLState) (a b : Fin 4) (hab : a ≠ b) :
    stepNLData st (NctSwapGate.swap a b hab) =
      (fun x ↦ (NctSwapGate.swap a b hab).evalBit (st.1 x), st.2.1,
       fun i ↦ st.2.2.1 (Equiv.swap a b i), fun i ↦ st.2.2.2 (Equiv.swap a b i)) := rfl

private theorem stepNLData_cx_eq (st : NLState) (c t : Fin 4) (hct : c ≠ t) :
    stepNLData st (NctSwapGate.cx c t hct) =
      (fun x ↦ (NctSwapGate.cx c t hct).evalBit (st.1 x), st.2.1,
       fun i ↦ if i = t then zipXor (st.2.2.1 t) (st.2.2.1 c) else st.2.2.1 i,
       fun i ↦ if i = t then (fun v ↦ st.2.2.2 t v ^^ st.2.2.2 c v) else st.2.2.2 i) := rfl

private theorem stepNLData_ccx_eq (st : NLState) (c₁ c₂ t : Fin 4)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    stepNLData st (NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂) =
      (fun x ↦ (NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂).evalBit (st.1 x),
       st.2.1 ++ [nl (fun x ↦ st.1 x c₁ && st.1 x c₂)],
       fun i ↦ st.2.2.1 i ++ [decide (i = t)],
       fun i ↦ if i = t then
         (fun v ↦ st.2.2.2 t v ^^ (st.1 zeroBS4 c₂ && st.2.2.2 c₁ v) ^^
           (st.1 zeroBS4 c₁ && st.2.2.2 c₂ v) ^^ (st.2.2.2 c₁ v && st.2.2.2 c₂ v))
         else st.2.2.2 i) := rfl

private theorem circuitNL_nil_eq :
    circuitNL [] = (id, [], fun _ ↦ [], unitBS4) := rfl

private theorem mSlot_lt (p : Prop) [Decidable p] (v : BitString 4) :
    (if p then bs4ToNat v else 0) < 16 := by
  split_ifs <;> [exact bs4ToNat_lt _; omega]

private theorem nl_nl (f : BitString 4 → Bool) : nl (nl f) = nl f := by
  have hz : nl f zeroBS4 = false := by
    simp [nl_eq, linEval_eq, zeroBS4_apply]
  have hu : ∀ v : Fin 4, nl f (unitBS4 v) = false := by
    intro v
    fin_cases v <;> simp [nl_eq, linVec_apply, linEval_eq, unitBS4_apply]
  have hlv : linVec (nl f) = zeroBS4 := by
    funext v; simp [linVec_apply, hz, hu v, zeroBS4_apply]
  funext x
  simp [nl_eq, hlv, linEval_eq, zeroBS4_apply]

private def nlMask3 (xs : List Bool) : ℕ :=
  (if xs.getD 0 false then 1 else 0) + (if xs.getD 1 false then 2 else 0) +
  (if xs.getD 2 false then 4 else 0)

private theorem nlMask3_lt (xs : List Bool) : nlMask3 xs < 8 := by
  dsimp only [nlMask3]
  cases h0 : xs.getD 0 false <;> cases h1 : xs.getD 1 false <;>
    cases h2 : xs.getD 2 false <;> simp

private def wireCode (M : Fin 4 → List Bool) (L : Fin 4 → BitString 4) (i : Fin 4) : ℕ :=
  16 * nlMask3 (M i) + bs4ToNat (L i)

private theorem wireCode_lt (M : Fin 4 → List Bool) (L : Fin 4 → BitString 4) (i : Fin 4) :
    wireCode M L i < 128 := by
  have h1 := nlMask3_lt (M i); have h2 := bs4ToNat_lt (L i); dsimp [wireCode]; omega

private theorem getD_zipXor (xs ys : List Bool) (h : xs.length = ys.length) (j : ℕ) :
    (zipXor xs ys).getD j false = (xs.getD j false ^^ ys.getD j false) := by
  induction xs generalizing ys j with
  | nil =>
    cases ys with
    | nil => simp [zipXor_nil_left]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      cases j with
      | zero => simp [zipXor_cons]
      | succ k =>
        rw [zipXor_cons, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
        exact ih ys (by simpa using h) k

private theorem nlMask3_zipXor (xs ys : List Bool) (h : xs.length = ys.length) :
    nlMask3 (zipXor xs ys) = xor4N (nlMask3 xs) (nlMask3 ys) := by
  simp only [nlMask3, getD_zipXor _ _ h]
  cases xs.getD 0 false <;> cases ys.getD 0 false <;>
    cases xs.getD 1 false <;> cases ys.getD 1 false <;>
    cases xs.getD 2 false <;> cases ys.getD 2 false <;> decide

private theorem wireCode_zipXor (M : Fin 4 → List Bool) (L : Fin 4 → BitString 4)
    (c t : Fin 4) (hlen : (M t).length = (M c).length) :
    16 * nlMask3 (zipXor (M t) (M c)) + bs4ToNat (fun v ↦ L t v ^^ L c v) =
      xor7N (wireCode M L t) (wireCode M L c) := by
  rw [nlMask3_zipXor _ _ hlen, bs4ToNat_xor, xor7N_eq]
  dsimp only [wireCode]
  have hlt1 := bs4ToNat_lt (L t); have hlt2 := bs4ToNat_lt (L c)
  have htmod : (16 * nlMask3 (M t) + bs4ToNat (L t)) % 16 = bs4ToNat (L t) := by omega
  have htdiv : (16 * nlMask3 (M t) + bs4ToNat (L t)) / 16 = nlMask3 (M t) := by omega
  have hcmod : (16 * nlMask3 (M c) + bs4ToNat (L c)) % 16 = bs4ToNat (L c) := by omega
  have hcdiv : (16 * nlMask3 (M c) + bs4ToNat (L c)) / 16 = nlMask3 (M c) := by omega
  rw [htmod, htdiv, hcmod, hcdiv]; omega

private theorem nlMask3_append_decide (xs : List Bool) (b : Bool) (k : ℕ)
    (hx : xs.length = k) (hk : k ≤ 2) :
    nlMask3 (xs ++ [b]) =
      if b then xor4N (nlMask3 xs) (cond (Nat.beq k 0) 1 (cond (Nat.beq k 1) 2 4))
      else nlMask3 xs := by
  interval_cases k
  · have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; cases b <;> decide
  · rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hx
    cases x0 <;> cases b <;> decide
  · rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hx
    cases x0 <;> cases x1 <;> cases b <;> decide

private def tuple4ToList (t : ℕ × ℕ × ℕ × ℕ) : List ℕ := [t.1, t.2.1, t.2.2.1, t.2.2.2]

private theorem sortPair_perm (a b : ℕ) : [(sortPair a b).1, (sortPair a b).2].Perm [a, b] := by
  rw [sortPair_eq]
  cases h : Nat.ble a b
  · rw [Bool.cond_false]; exact List.Perm.swap a b []
  · rw [Bool.cond_true]

private theorem sortPair_le (a b : ℕ) : (sortPair a b).1 ≤ (sortPair a b).2 := by
  rw [sortPair_eq]
  cases h : Nat.ble a b
  · rw [Bool.cond_false]
    dsimp only
    by_contra hlt
    have hle : a ≤ b := by omega
    rw [Nat.ble_eq.mpr hle] at h
    exact absurd h (by decide)
  · rw [Bool.cond_true]; exact Nat.le_of_ble_eq_true h

private theorem sort4_perm (a b c d : ℕ) :
    (tuple4ToList (sort4 a b c d)).Perm [a, b, c, d] := by
  rw [sort4_eq]
  dsimp only [tuple4ToList]
  have h1 := sortPair_perm a b
  have h2 := sortPair_perm c d
  have h3 := sortPair_perm (sortPair a b).1 (sortPair c d).1
  have h4 := sortPair_perm (sortPair a b).2 (sortPair c d).2
  have h5 := sortPair_perm (sortPair (sortPair a b).2 (sortPair c d).2).1
    (sortPair (sortPair a b).1 (sortPair c d).1).2
  have hp12 : [(sortPair a b).1, (sortPair a b).2, (sortPair c d).1, (sortPair c d).2].Perm
      [a, b, c, d] := h1.append h2
  have hp_swap : [(sortPair a b).1, (sortPair c d).1, (sortPair a b).2, (sortPair c d).2].Perm
      [(sortPair a b).1, (sortPair a b).2, (sortPair c d).1, (sortPair c d).2] := by
    apply List.Perm.cons; apply List.Perm.swap
  have hp34 : [(sortPair (sortPair a b).1 (sortPair c d).1).1,
      (sortPair (sortPair a b).1 (sortPair c d).1).2,
      (sortPair (sortPair a b).2 (sortPair c d).2).1,
      (sortPair (sortPair a b).2 (sortPair c d).2).2].Perm
      [(sortPair a b).1, (sortPair c d).1, (sortPair a b).2, (sortPair c d).2] := h3.append h4
  have hp_mid : [(sortPair (sortPair a b).1 (sortPair c d).1).1,
      (sortPair (sortPair a b).2 (sortPair c d).2).1,
      (sortPair (sortPair a b).1 (sortPair c d).1).2,
      (sortPair (sortPair a b).2 (sortPair c d).2).2].Perm
      [(sortPair (sortPair a b).1 (sortPair c d).1).1,
      (sortPair (sortPair a b).1 (sortPair c d).1).2,
      (sortPair (sortPair a b).2 (sortPair c d).2).1,
      (sortPair (sortPair a b).2 (sortPair c d).2).2] := by
    apply List.Perm.cons; apply List.Perm.swap
  have hp5 : [(sortPair (sortPair a b).1 (sortPair c d).1).1,
      (sortPair (sortPair (sortPair a b).2 (sortPair c d).2).1
        (sortPair (sortPair a b).1 (sortPair c d).1).2).1,
      (sortPair (sortPair (sortPair a b).2 (sortPair c d).2).1
        (sortPair (sortPair a b).1 (sortPair c d).1).2).2,
      (sortPair (sortPair a b).2 (sortPair c d).2).2].Perm
      [(sortPair (sortPair a b).1 (sortPair c d).1).1,
      (sortPair (sortPair a b).2 (sortPair c d).2).1,
      (sortPair (sortPair a b).1 (sortPair c d).1).2,
      (sortPair (sortPair a b).2 (sortPair c d).2).2] := by
    apply List.Perm.cons
    simpa [List.cons_append] using h5.append (List.Perm.refl
      [(sortPair (sortPair a b).2 (sortPair c d).2).2])
  exact hp5.trans (hp_mid.trans (hp34.trans (hp_swap.trans hp12)))

private theorem sort4_sorted (a b c d : ℕ) :
    let s := sort4 a b c d
    s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2.1 ∧ s.2.2.1 ≤ s.2.2.2 := by
  have hs : ∀ x y : ℕ, ((sortPair x y).1 ≤ (sortPair x y).2) ∧
      (((sortPair x y).1 = x ∧ (sortPair x y).2 = y) ∨
       ((sortPair x y).1 = y ∧ (sortPair x y).2 = x)) := by
    intro x y; rw [sortPair_eq]; by_cases h : x ≤ y
    · simp [Nat.ble_eq.mpr h, h]
    · have hf : Nat.ble x y = false := by
        cases hb : Nat.ble x y
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hb) h
      simp [hf]; omega
  rw [sort4_eq]
  dsimp only
  rcases hs a b with ⟨h1, ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩⟩ <;>
    rcases hs c d with ⟨h2, ⟨hc2, hd2⟩ | ⟨hc2, hd2⟩⟩ <;>
    rcases hs (sortPair a b).1 (sortPair c d).1 with ⟨h3, ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩⟩ <;>
    rcases hs (sortPair a b).2 (sortPair c d).2 with ⟨h4, ⟨h4a, h4b⟩ | ⟨h4a, h4b⟩⟩ <;>
    rcases hs (sortPair (sortPair a b).2 (sortPair c d).2).1
      (sortPair (sortPair a b).1 (sortPair c d).1).2 with ⟨h5, ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩⟩ <;>
    omega

private theorem sorted4_eq_of_perm {x0 x1 x2 x3 y0 y1 y2 y3 : ℕ}
    (hx0 : x0 ≤ x1) (hx1 : x1 ≤ x2) (hx2 : x2 ≤ x3)
    (hy0 : y0 ≤ y1) (hy1 : y1 ≤ y2) (hy2 : y2 ≤ y3)
    (hp : [x0, x1, x2, x3].Perm [y0, y1, y2, y3]) :
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 := by
  have step3 : ∀ {a0 a1 a2 b0 b1 b2 : ℕ},
      a0 ≤ a1 → a1 ≤ a2 → b0 ≤ b1 → b1 ≤ b2 →
      [a0, a1, a2].Perm [b0, b1, b2] → a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
    intro a0 a1 a2 b0 b1 b2 ha0 ha1 hb0 hb1 h
    have ha : a0 ∈ [b0, b1, b2] := h.subset (by simp)
    have hb : b0 ∈ [a0, a1, a2] := h.symm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have h0 : a0 = b0 := by
      rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 <;> omega
    subst h0
    have h' : [a1, a2].Perm [b1, b2] := (List.perm_cons a0).mp h
    have ha' : a1 ∈ [b1, b2] := h'.subset (by simp)
    have hb' : b1 ∈ [a1, a2] := h'.symm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
    have h1 : a1 = b1 := by
      rcases ha' with h2 | h2 <;> rcases hb' with h3 | h3 <;> omega
    subst h1
    have h'' : [a2].Perm [b2] := (List.perm_cons a1).mp h'
    have ha'' : a2 ∈ [b2] := h''.subset (by simp)
    simp only [List.mem_singleton] at ha''
    exact ⟨rfl, rfl, ha''⟩
  have ha : x0 ∈ [y0, y1, y2, y3] := hp.subset (by simp)
  have hb : y0 ∈ [x0, x1, x2, x3] := hp.symm.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  have h0 : x0 = y0 := by
    rcases ha with h1 | h1 | h1 | h1 <;>
      rcases hb with h2 | h2 | h2 | h2 <;> omega
  subst h0
  exact ⟨rfl, step3 hx1 hx2 hy1 hy2 ((List.perm_cons x0).mp hp)⟩

private theorem packState_eq_of_perm (cx a b c d a' b' c' d' m0 m1 m2 : ℕ)
    (hp : [a, b, c, d].Perm [a', b', c', d']) :
    packState cx a b c d m0 m1 m2 = packState cx a' b' c' d' m0 m1 m2 := by
  have hs1 := sort4_sorted a b c d
  have hs2 := sort4_sorted a' b' c' d'
  have hperm : tuple4ToList (sort4 a b c d) |>.Perm (tuple4ToList (sort4 a' b' c' d')) :=
    (sort4_perm a b c d).trans (hp.trans (sort4_perm a' b' c' d').symm)
  obtain ⟨h1, h2, h3, h4⟩ := sorted4_eq_of_perm hs1.1 hs1.2.1 hs1.2.2
    hs2.1 hs2.2.1 hs2.2.2 hperm
  rw [packState_eq, packState_eq]; dsimp only; rw [h1, h2, h3, h4]

private theorem sort4_perm_equiv (u : Fin 4 → ℕ) :
    let s := sort4 (u 0) (u 1) (u 2) (u 3)
    ∃ σ : Equiv.Perm (Fin 4), ∀ i : Fin 4, ![s.1, s.2.1, s.2.2.1, s.2.2.2] i = u (σ i) := by
  have step : ∀ (i j : Fin 4) (_ : i ≠ j) (f : Fin 4 → ℕ),
      ∃ τ : Equiv.Perm (Fin 4),
        (Function.update (Function.update f i (sortPair (f i) (f j)).1)
          j (sortPair (f i) (f j)).2) = f ∘ τ := by
    intro i j hij f
    rw [sortPair_eq]
    cases Nat.ble (f i) (f j)
    · refine ⟨Equiv.swap i j, ?_⟩
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [Function.update]
      · by_cases hki : k = i
        · subst hki; simp [Function.update, hkj]
        · simp [Function.update, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
    · refine ⟨1, ?_⟩
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [Function.update]
      · by_cases hki : k = i
        · subst hki; simp [Function.update, hkj]
        · simp [Function.update, hki, hkj]
  let f1 := Function.update (Function.update u 0 (sortPair (u 0) (u 1)).1)
    1 (sortPair (u 0) (u 1)).2
  let f2 := Function.update (Function.update f1 2 (sortPair (f1 2) (f1 3)).1)
    3 (sortPair (f1 2) (f1 3)).2
  let f3 := Function.update (Function.update f2 0 (sortPair (f2 0) (f2 2)).1)
    2 (sortPair (f2 0) (f2 2)).2
  let f4 := Function.update (Function.update f3 1 (sortPair (f3 1) (f3 3)).1)
    3 (sortPair (f3 1) (f3 3)).2
  let f5 := Function.update (Function.update f4 1 (sortPair (f4 1) (f4 2)).1)
    2 (sortPair (f4 1) (f4 2)).2
  obtain ⟨τ1, hτ1⟩ := step 0 1 (by decide) u
  obtain ⟨τ2, hτ2⟩ := step 2 3 (by decide) f1
  obtain ⟨τ3, hτ3⟩ := step 0 2 (by decide) f2
  obtain ⟨τ4, hτ4⟩ := step 1 3 (by decide) f3
  obtain ⟨τ5, hτ5⟩ := step 1 2 (by decide) f4
  refine ⟨τ1 * τ2 * τ3 * τ4 * τ5, fun i ↦ ?_⟩
  have hf : f5 i = u ((τ1 * τ2 * τ3 * τ4 * τ5) i) := by
    simp only [Equiv.Perm.mul_apply]
    dsimp only [f5]; rw [congrFun hτ5 _, Function.comp_apply]
    dsimp only [f4]; rw [congrFun hτ4 _, Function.comp_apply]
    dsimp only [f3]; rw [congrFun hτ3 _, Function.comp_apply]
    dsimp only [f2]; rw [congrFun hτ2 _, Function.comp_apply]
    dsimp only [f1]; rw [congrFun hτ1 _, Function.comp_apply]
  rw [← hf]
  fin_cases i <;> simp [f5, f4, f3, f2, f1, sort4_eq, Function.update]

private theorem list4_perm_comp (u : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    [u (σ 0), u (σ 1), u (σ 2), u (σ 3)].Perm [u 0, u 1, u 2, u 3] := by
  rw [List.perm_iff_count]
  intro a
  have hc : ∀ f : Fin 4 → ℕ,
      [f 0, f 1, f 2, f 3].count a =
        ∑ i : Fin 4, if f i = a then 1 else 0 := by
    intro f
    rw [List.count_cons, List.count_cons, List.count_cons, List.count_cons,
      List.count_nil, Fin.sum_univ_four]
    simp only [beq_iff_eq]
    omega
  have hc1 := hc (fun i ↦ u (σ i))
  have hc2 := hc u
  rw [hc1, hc2]
  exact Equiv.sum_comp σ (fun i ↦ if u i = a then 1 else 0)

private theorem unpack_packRaw (cx s0 s1 s2 s3 m0 m1 m2 : ℕ)
    (hcx : cx < 4) (hs0 : s0 < 128) (hs1 : s1 < 128) (hs2 : s2 < 128) (hs3 : s3 < 128)
    (hm0 : m0 < 16) (hm1 : m1 < 16) (hm2 : m2 < 16) :
    let n := packRaw cx s0 s1 s2 s3 m0 m1 m2
    let r0 := n / 4; let w0 := r0 % 128
    let r1 := r0 / 128; let w1 := r1 % 128
    let r2 := r1 / 128; let w2 := r2 % 128
    let r3 := r2 / 128; let w3 := r3 % 128
    let ms := r3 / 128
    n % 4 = cx ∧ w0 = s0 ∧ w1 = s1 ∧ w2 = s2 ∧ w3 = s3 ∧
    ms % 16 = m0 ∧ (ms / 16) % 16 = m1 ∧ (ms / 256) % 16 = m2 := by
  rw [packRaw_eq]
  omega

private theorem unpack_packPair (wa wb m0 m1 m2 : ℕ)
    (hwa : wa < 128) (hwb : wb < 128) (hm0 : m0 < 16) (hm1 : m1 < 16) (hm2 : m2 < 16)
    (hle : wa ≤ wb) :
    let p := packPair wa wb m0 m1 m2
    let ms := p / 16384
    p % 128 = wa ∧ (p / 128) % 128 = wb ∧
    ms % 16 = m0 ∧ (ms / 16) % 16 = m1 ∧ (ms / 256) % 16 = m2 := by
  rw [packPair_eq, sortPair_eq]
  have hble : Nat.ble wa wb = true := Nat.ble_eq.mpr hle
  rw [hble, Bool.cond_true]
  dsimp only
  omega

private def treeWAt : ℕ → NatTree
  | 0 => treeW0
  | 1 => treeW1
  | 2 => treeW2
  | _ => treeW3

private def treePAt : ℕ → NatTree
  | 0 => treeP0
  | 1 => treeP1
  | 2 => treeP2
  | _ => treeP3

private def rulesAt : ℕ → List (ℕ × List (Bool × Bool × ℕ))
  | 0 => rules0
  | 1 => rules1
  | 2 => rules2
  | _ => []

private theorem checkWAt_cx_ok (k : ℕ) (hk : k ≤ 3) :
    (treeWAt k).all (checkStateCx k (treeWAt k)) = true := by
  interval_cases k
  · exact checkW0_cx_ok
  · exact checkW1_cx_ok
  · exact checkW2_cx_ok
  · exact checkW3_cx_ok

private theorem checkWAt_pairs_ok (k : ℕ) (hk : k ≤ 3) :
    (treeWAt k).all (checkStatePairs (treePAt k)) = true := by
  interval_cases k
  · exact checkW0_pairs_ok
  · exact checkW1_pairs_ok
  · exact checkW2_pairs_ok
  · exact checkW3_pairs_ok

private theorem checkWAt_sorted (k : ℕ) (hk : k ≤ 3) :
    (treeWAt k).all checkSorted = true := by
  interval_cases k
  · exact checkW0_sorted
  · exact checkW1_sorted
  · exact checkW2_sorted
  · exact checkW3_sorted

private theorem checkWAt_ccx_ok (k : ℕ) (hk : k ≤ 2) :
    (treeWAt k).all (checkStateCcx k (rulesAt k) (treeWAt (k + 1))) = true := by
  interval_cases k
  · exact checkW0_ccx_ok
  · exact checkW1_ccx_ok
  · exact checkW2_ccx_ok

private theorem checkPAt_ok (k : ℕ) (hk : k ≤ 3) :
    (treePAt k).all (checkPairRule (if k = 0 then 1 else k) (rulesAt k)) = true := by
  interval_cases k
  · exact checkP0_strict_ok
  · exact checkP1_ok
  · exact checkP2_ok
  · exact checkP3_ok

private theorem listXorFn_toTT16 (xs : List Bool) (B : List (BitString 4 → Bool))
    (mNat : Fin 4 → ℕ) (k : ℕ) (hk : k ≤ 3) (hxs : xs.length = k) (hB : B.length = k)
    (hTT : ∀ j : Fin 4, j.val < k → toTT16 (B.getD j.val (fun _ ↦ false)) = yNLTT (mNat j)) :
    let ma := nlMask3 xs
    let m0 := if 1 ≤ k then mNat 0 else 0
    let m1 := if 2 ≤ k then mNat 1 else 0
    let m2 := if 3 ≤ k then mNat 2 else 0
    let ta0 := cond (Nat.beq (ma % 2) 1) (yNLTT m0) ttZero
    let ta1 := cond (Nat.beq ((ma / 2) % 2) 1) (xorTT ta0 (yNLTT m1)) ta0
    toTT16 (listXorFn xs B) = cond (Nat.beq ((ma / 4) % 2) 1) (xorTT ta1 (yNLTT m2)) ta1 := by
  interval_cases k
  · have h1 := List.eq_nil_of_length_eq_zero hxs
    have h2 := List.eq_nil_of_length_eq_zero hB
    subst h1; subst h2; rfl
  · rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hxs
    rcases B with _ | ⟨d0, _ | _⟩ <;> simp at hB
    have hd0 : toTT16 d0 = yNLTT (mNat 0) := hTT 0 (by decide)
    cases x0
    · have hf : listXorFn [false] [d0] = fun _ ↦ false := by
        funext x; simp [listXorFn_cons_false, listXorFn_nil_left]
      simp [nlMask3, hf]; rfl
    · have hf : listXorFn [true] [d0] = d0 := by
        funext x; simp [listXorFn_cons_true, listXorFn_nil_left]
      simp [nlMask3, hf, hd0]
  · rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hxs
    rcases B with _ | ⟨d0, _ | ⟨d1, _ | _⟩⟩ <;> simp at hB
    have hd0 : toTT16 d0 = yNLTT (mNat 0) := hTT 0 (by decide)
    have hd1 : toTT16 d1 = yNLTT (mNat 1) := hTT 1 (by decide)
    cases x0 <;> cases x1
    · have hf : listXorFn [false, false] [d0, d1] = fun _ ↦ false := by
        funext x; simp [listXorFn_cons_false, listXorFn_nil_left]
      simp [nlMask3, hf]; rfl
    · have hf : listXorFn [false, true] [d0, d1] = d1 := by
        funext x; simp [listXorFn_cons_false, listXorFn_cons_true, listXorFn_nil_left]
      simp [nlMask3, hf, hd1, xorTT_zero_left]
    · have hf : listXorFn [true, false] [d0, d1] = d0 := by
        funext x; simp [listXorFn_cons_true, listXorFn_cons_false, listXorFn_nil_left]
      simp [nlMask3, hf, hd0]
    · have hf : listXorFn [true, true] [d0, d1] = fun x ↦ d0 x ^^ d1 x := by
        funext x; simp [listXorFn_cons_true, listXorFn_nil_left]
      simp [nlMask3, hf, toTT16_xor, hd0, hd1]
  · rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hxs
    rcases B with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at hB
    have hd0 : toTT16 d0 = yNLTT (mNat 0) := hTT 0 (by decide)
    have hd1 : toTT16 d1 = yNLTT (mNat 1) := hTT 1 (by decide)
    have hd2 : toTT16 d2 = yNLTT (mNat 2) := hTT 2 (by decide)
    cases x0 <;> cases x1 <;> cases x2
    · have hf : listXorFn [false, false, false] [d0, d1, d2] = fun _ ↦ false := by
        funext x; simp [listXorFn_cons_false, listXorFn_nil_left]
      simp [nlMask3, hf]; rfl
    · have hf : listXorFn [false, false, true] [d0, d1, d2] = d2 := by
        funext x; simp [listXorFn_cons_false, listXorFn_cons_true, listXorFn_nil_left]
      simp [nlMask3, hf, hd2, xorTT_zero_left]
    · have hf : listXorFn [false, true, false] [d0, d1, d2] = d1 := by
        funext x; simp [listXorFn_cons_false, listXorFn_cons_true, listXorFn_nil_left]
      simp [nlMask3, hf, hd1, xorTT_zero_left]
    · have hf : listXorFn [false, true, true] [d0, d1, d2] = fun x ↦ d1 x ^^ d2 x := by
        funext x; simp [listXorFn_cons_false, listXorFn_cons_true, listXorFn_nil_left]
      simp [nlMask3, hf, toTT16_xor, hd1, hd2, xorTT_zero_left]
    · have hf : listXorFn [true, false, false] [d0, d1, d2] = d0 := by
        funext x; simp [listXorFn_cons_true, listXorFn_cons_false, listXorFn_nil_left]
      simp [nlMask3, hf, hd0]
    · have hf : listXorFn [true, false, true] [d0, d1, d2] = fun x ↦ d0 x ^^ d2 x := by
        funext x; simp [listXorFn_cons_true, listXorFn_cons_false, listXorFn_nil_left]
      simp [nlMask3, hf, toTT16_xor, hd0, hd2]
    · have hf : listXorFn [true, true, false] [d0, d1, d2] = fun x ↦ d0 x ^^ d1 x := by
        funext x; simp [listXorFn_cons_true, listXorFn_cons_false, listXorFn_nil_left]
      simp [nlMask3, hf, toTT16_xor, hd0, hd1]
    · have hf : listXorFn [true, true, true] [d0, d1, d2] = fun x ↦ d0 x ^^ (d1 x ^^ d2 x) := by
        funext x; simp [listXorFn_cons_true, listXorFn_nil_left]
      simp [nlMask3, hf, toTT16_xor, hd0, hd1, hd2, xorTT_assoc]

private def simState (D : RevCircuit 4) (mNat : Fin 4 → ℕ) : ℕ :=
  let k := RevCircuit.ccnotCount D
  let M := (circuitNL D).2.2.1
  let L := (circuitNL D).2.2.2
  let m0 := if 1 ≤ k then mNat 0 else 0
  let m1 := if 2 ≤ k then mNat 1 else 0
  let m2 := if 3 ≤ k then mNat 2 else 0
  packState (RevCircuit.cnotCount D)
    (wireCode M L 0) (wireCode M L 1) (wireCode M L 2) (wireCode M L 3) m0 m1 m2

private theorem simState_nil_eq (mNat : Fin 4 → ℕ) : simState [] mNat = 67372036 := by
  dsimp only [simState]
  rw [RevCircuit.ccnotCount_nil, RevCircuit.cnotCount_nil, circuitNL_nil_eq]
  simp [wireCode, nlMask3, bs4ToNat_unit, packState_eq, sort4_eq, sortPair_eq, packRaw_eq]

private theorem inSpan3_elim (mVec : Fin 4 → BitString 4) (k : ℕ) (hk : k ≤ 3)
    (hmInd : ∀ j : Fin 4, ∀ a b c : Bool,
      mVec j = (fun i ↦ (a && mVec 0 i) ^^ (b && mVec 1 i) ^^ (c && mVec 2 i)) →
      (j.val = 0 → a = false) → (j.val ≤ 1 → b = false) → (j.val ≤ 2 → c = false) → False) :
    let m0 := if 1 ≤ k then bs4ToNat (mVec 0) else 0
    let m1 := if 2 ≤ k then bs4ToNat (mVec 1) else 0
    let m2 := if 3 ≤ k then bs4ToNat (mVec 2) else 0
    inSpan3 m0 m1 m2 (bs4ToNat (mVec ⟨k, by omega⟩)) = false := by
  by_contra h
  have ht : inSpan3 (if 1 ≤ k then bs4ToNat (mVec 0) else 0)
      (if 2 ≤ k then bs4ToNat (mVec 1) else 0)
      (if 3 ≤ k then bs4ToNat (mVec 2) else 0)
      (bs4ToNat (mVec ⟨k, by omega⟩)) = true := by
    cases hb : inSpan3 _ _ _ _ <;> simp_all
  have hmem : ∀ a b c : Bool,
      bs4ToNat (mVec ⟨k, by omega⟩) =
        xor4N (xor4N (if a then bs4ToNat (mVec 0) else 0)
          (if b then bs4ToNat (mVec 1) else 0))
          (if c then bs4ToNat (mVec 2) else 0) →
      mVec ⟨k, by omega⟩ = (fun i ↦ (a && mVec 0 i) ^^ (b && mVec 1 i) ^^ (c && mVec 2 i)) := by
    intro a b c heq
    have h1 := congrArg bs4 heq
    rw [bs4_bs4ToNat] at h1
    rw [h1]
    have hx : ∀ u v : BitString 4, xor4N (bs4ToNat u) (bs4ToNat v) =
        bs4ToNat (fun i ↦ u i ^^ v i) := fun u v ↦ (bs4ToNat_xor u v).symm
    have h0 : (0 : ℕ) = bs4ToNat zeroBS4 := by decide
    cases a <;> cases b <;> cases c <;>
      simp [h0, hx, bs4_bs4ToNat, zeroBS4_apply]
  have hx0r : ∀ u : ℕ, u < 16 → xor4N u 0 = u := by
    intro u hu; interval_cases u <;> decide
  have hx0l : ∀ u : ℕ, u < 16 → xor4N 0 u = u := by
    intro u hu; interval_cases u <;> decide
  have hlt0 := bs4ToNat_lt (mVec 0)
  have hlt1 := bs4ToNat_lt (mVec 1)
  have hlt2 := bs4ToNat_lt (mVec 2)
  have hltk := bs4ToNat_lt (mVec ⟨k, by omega⟩)
  rw [inSpan3_eq] at ht
  simp only [Bool.or_eq_true, Nat.beq_eq] at ht
  have hx01 : xor4N (bs4ToNat (mVec 0)) (bs4ToNat (mVec 1)) < 16 := by
    rw [← bs4ToNat_xor]; exact bs4ToNat_lt _
  interval_cases k
  · simp only [Nat.not_le_of_lt (by decide : 0 < 1), Nat.not_le_of_lt (by decide : 0 < 2),
      Nat.not_le_of_lt (by decide : 0 < 3), ite_false, hx0r 0 (by omega)] at ht
    rcases ht with (((((((heq | heq) | heq) | heq) | heq) | heq) | heq) | heq) <;>
      exact hmInd ⟨0, by omega⟩ false false false
        (hmem false false false (by simpa [hx0r 0 (by omega)] using heq))
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · simp only [le_refl, ite_true, Nat.not_le_of_lt (by decide : 1 < 2),
      Nat.not_le_of_lt (by decide : 1 < 3), ite_false] at ht
    rcases ht with (((((((heq | heq) | heq) | heq) | heq) | heq) | heq) | heq) <;>
    · first
      | exact hmInd ⟨1, by omega⟩ false false false
          (hmem false false false (by simpa [hx0r 0 (by omega)] using heq))
          (by simp) (fun _ ↦ rfl) (fun _ ↦ rfl)
      | exact hmInd ⟨1, by omega⟩ true false false
          (hmem true false false (by simpa [hx0r _ hlt0] using heq))
          (by simp) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · simp only [show 1 ≤ 2 by decide, le_refl, ite_true,
      Nat.not_le_of_lt (by decide : 2 < 3), ite_false] at ht
    rcases ht with (((((((heq | heq) | heq) | heq) | heq) | heq) | heq) | heq) <;>
    · first
      | exact hmInd ⟨2, by omega⟩ false false false
          (hmem false false false (by simpa [hx0r 0 (by omega)] using heq))
          (by simp) (by simp) (fun _ ↦ rfl)
      | exact hmInd ⟨2, by omega⟩ true false false
          (hmem true false false (by simpa [hx0r _ hlt0] using heq))
          (by simp) (by simp) (fun _ ↦ rfl)
      | exact hmInd ⟨2, by omega⟩ false true false
          (hmem false true false (by simpa [hx0l _ hlt1, hx0r _ hlt1] using heq))
          (by simp) (by simp) (fun _ ↦ rfl)
      | exact hmInd ⟨2, by omega⟩ true true false
          (hmem true true false (by simpa [hx0r _ hx01] using heq))
          (by simp) (by simp) (fun _ ↦ rfl)
  · simp only [show 1 ≤ 3 by decide, show 2 ≤ 3 by decide, le_refl, ite_true] at ht
    let go := fun a b c h ↦
      hmInd ⟨3, by omega⟩ a b c (hmem a b c h) (by simp) (by simp) (by simp)
    rcases ht with (((((((heq | heq) | heq) | heq) | heq) | heq) | heq) | heq)
    · exact go false false false (by simpa [hx0r 0 (by omega)] using heq)
    · exact go true false false (by simpa [hx0r _ hlt0] using heq)
    · exact go false true false (by simpa [hx0l _ hlt1, hx0r _ hlt1] using heq)
    · exact go true true false (by simpa [hx0r _ hx01] using heq)
    · exact go false false true (by simpa [hx0l 0 (by omega), hx0l _ hlt2] using heq)
    · exact go true false true (by simpa [hx0r _ hlt0] using heq)
    · exact go false true true (by simpa [hx0l _ hlt1] using heq)
    · exact go true true true heq

private theorem checkPairRule_extract (C D E : RevCircuit 4) (c₁ c₂ t : Fin 4)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (hC_eq : C = D ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂] ++ E)
    (mVec : Fin 4 → BitString 4)
    (hmTT : ∀ j : Fin 4, toTT16 ((circuitNL C).2.1.getD j.val (fun _ ↦ false)) =
      yNLTT (bs4ToNat (mVec j)))
    (hmBound : ∀ j : Fin 4, 1 ≤ bs4ToNat (mVec j) ∧ bs4ToNat (mVec j) < 16)
    (hmInd : ∀ j : Fin 4, ∀ a b c : Bool,
      mVec j = (fun i ↦ (a && mVec 0 i) ^^ (b && mVec 1 i) ^^ (c && mVec 2 i)) →
      (j.val = 0 → a = false) → (j.val ≤ 1 → b = false) → (j.val ≤ 2 → c = false) → False)
    (ca cb : Fin 4) (hpair_cab : (ca = c₁ ∧ cb = c₂) ∨ (ca = c₂ ∧ cb = c₁))
    (hk : RevCircuit.ccnotCount D ≤ 3)
    (hp_mem : (treePAt (RevCircuit.ccnotCount D)).mem
      (packPair (wireCode (circuitNL D).2.2.1 (circuitNL D).2.2.2 ca)
        (wireCode (circuitNL D).2.2.1 (circuitNL D).2.2.2 cb)
        (if 1 ≤ RevCircuit.ccnotCount D then bs4ToNat (mVec 0) else 0)
        (if 2 ≤ RevCircuit.ccnotCount D then bs4ToNat (mVec 1) else 0)
        (if 3 ≤ RevCircuit.ccnotCount D then bs4ToNat (mVec 2) else 0)) = true)
    (hle : wireCode (circuitNL D).2.2.1 (circuitNL D).2.2.2 ca ≤
      wireCode (circuitNL D).2.2.1 (circuitNL D).2.2.2 cb) :
    let k := RevCircuit.ccnotCount D
    let M := (circuitNL D).2.2.1
    let L := (circuitNL D).2.2.2
    let m0 := if 1 ≤ k then bs4ToNat (mVec 0) else 0
    let m1 := if 2 ≤ k then bs4ToNat (mVec 1) else 0
    let m2 := if 3 ≤ k then bs4ToNat (mVec 2) else 0
    let p := packPair (wireCode M L ca) (wireCode M L cb) m0 m1 m2
    (findRules p (rulesAt k)).contains
      (RevCircuit.evalBit D zeroBS4 ca, RevCircuit.evalBit D zeroBS4 cb,
        bs4ToNat (mVec ⟨k, by omega⟩)) = true := by
  intro k M L m0 m1 m2 p
  have hspec := circuitNL_spec D
  have hpr : checkPairRule (if k = 0 then 1 else k) (rulesAt k) p = true :=
    NatTree.all_mem _ _ (checkPAt_ok k hk) p hp_mem
  have hunp := unpack_packPair (wireCode M L ca) (wireCode M L cb) m0 m1 m2
    (wireCode_lt M L ca) (wireCode_lt M L cb) (mSlot_lt _ _) (mSlot_lt _ _) (mSlot_lt _ _) hle
  obtain ⟨hwa, hwb, hm0u, hm1u, hm2u⟩ := hunp
  have hB_pre : ∀ j : Fin 4, j.val < k →
      toTT16 ((circuitNL D).2.1.getD j.val (fun _ ↦ false)) = yNLTT (bs4ToNat (mVec j)) := by
    intro j hj
    obtain ⟨tail, htail⟩ := circuitNL_B_prefix D ([NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂] ++ E)
    have hC_B : (circuitNL C).2.1 = (circuitNL D).2.1 ++ tail := by
      rw [hC_eq]; simpa [List.append_assoc] using htail
    have hlen : (circuitNL D).2.1.length = k := hspec.2.1
    rw [← hmTT j, hC_B]
    congr 1
    simp only [List.getD, List.getElem?_append_left (by omega : j.val < (circuitNL D).2.1.length)]
  have hwa_mod : wireCode M L ca % 16 = bs4ToNat (L ca) := by
    dsimp [wireCode]; have := bs4ToNat_lt (L ca); omega
  have hwa_div : wireCode M L ca / 16 = nlMask3 (M ca) := by
    dsimp [wireCode]; have := bs4ToNat_lt (L ca); omega
  have hwb_mod : wireCode M L cb % 16 = bs4ToNat (L cb) := by
    dsimp [wireCode]; have := bs4ToNat_lt (L cb); omega
  have hwb_div : wireCode M L cb / 16 = nlMask3 (M cb) := by
    dsimp [wireCode]; have := bs4ToNat_lt (L cb); omega
  have hta : toTT16 (listXorFn (M ca) (circuitNL D).2.1) =
      let ma := p % 128 / 16
      let ta0 := cond (Nat.beq (ma % 2) 1) (yNLTT m0) ttZero
      let ta1 := cond (Nat.beq ((ma / 2) % 2) 1) (xorTT ta0 (yNLTT m1)) ta0
      cond (Nat.beq ((ma / 4) % 2) 1) (xorTT ta1 (yNLTT m2)) ta1 := by
    have := listXorFn_toTT16 (M ca) (circuitNL D).2.1 (fun j ↦ bs4ToNat (mVec j)) k hk
      (hspec.2.2.1 ca) hspec.2.1 hB_pre
    simpa [p, hwa, hwa_div, m0, m1, m2] using this
  have htb : toTT16 (listXorFn (M cb) (circuitNL D).2.1) =
      let mb := (p / 128) % 128 / 16
      let tb0 := cond (Nat.beq (mb % 2) 1) (yNLTT m0) ttZero
      let tb1 := cond (Nat.beq ((mb / 2) % 2) 1) (xorTT tb0 (yNLTT m1)) tb0
      cond (Nat.beq ((mb / 4) % 2) 1) (xorTT tb1 (yNLTT m2)) tb1 := by
    have := listXorFn_toTT16 (M cb) (circuitNL D).2.1 (fun j ↦ bs4ToNat (mVec j)) k hk
      (hspec.2.2.1 cb) hspec.2.1 hB_pre
    simpa [p, hwb, hwb_div, m0, m1, m2] using this
  have hnl_eq : (circuitNL C).2.1.getD k (fun _ ↦ false) =
      nl (fun x ↦ RevCircuit.evalBit D x ca && RevCircuit.evalBit D x cb) := by
    have hfun : (fun x ↦ RevCircuit.evalBit D x ca && RevCircuit.evalBit D x cb) =
        (fun x ↦ RevCircuit.evalBit D x c₁ && RevCircuit.evalBit D x c₂) := by
      rcases hpair_cab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · funext x; exact Bool.and_comm _ _
    rw [hfun, hC_eq]
    exact circuitNL_B_append_ccx D E c₁ c₂ t h₁₂ h₁ h₂
  let b1 := RevCircuit.evalBit D zeroBS4 ca
  let b2 := RevCircuit.evalBit D zeroBS4 cb
  let g1 : BitString 4 → Bool := fun x ↦ linEval (L ca) x ^^ listXorFn (M ca) (circuitNL D).2.1 x
  let g2 : BitString 4 → Bool := fun x ↦ linEval (L cb) x ^^ listXorFn (M cb) (circuitNL D).2.1 x
  have hnl_g1 : nl g1 = listXorFn (M ca) (circuitNL D).2.1 := by
    have h1 : listXorFn (M ca) (circuitNL D).2.1 = nl (fun x ↦ RevCircuit.evalBit D x ca) := by
      funext x; exact (hspec.2.2.2.2 ca x).symm
    funext x; dsimp [g1]; rw [nl_xor, nl_linEval]; dsimp only; rw [Bool.false_xor, h1, nl_nl]
  have hnl_g2 : nl g2 = listXorFn (M cb) (circuitNL D).2.1 := by
    have h2 : listXorFn (M cb) (circuitNL D).2.1 = nl (fun x ↦ RevCircuit.evalBit D x cb) := by
      funext x; exact (hspec.2.2.2.2 cb x).symm
    funext x; dsimp [g2]; rw [nl_xor, nl_linEval]; dsimp only; rw [Bool.false_xor, h2, nl_nl]
  have hev_a : ∀ x, RevCircuit.evalBit D x ca = (b1 ^^ g1 x) := by
    intro x
    conv_lhs => rw [eval_eq_lin_nl (fun y ↦ RevCircuit.evalBit D y ca) x, hspec.2.2.2.1 ca,
      hspec.2.2.2.2 ca x, Bool.xor_assoc]
  have hev_b : ∀ x, RevCircuit.evalBit D x cb = (b2 ^^ g2 x) := by
    intro x
    conv_lhs => rw [eval_eq_lin_nl (fun y ↦ RevCircuit.evalBit D y cb) x, hspec.2.2.2.1 cb,
      hspec.2.2.2.2 cb x, Bool.xor_assoc]
  have hnl_and : nl (fun x ↦ RevCircuit.evalBit D x ca && RevCircuit.evalBit D x cb) =
      fun x ↦ (b1 && listXorFn (M cb) (circuitNL D).2.1 x) ^^
        ((b2 && listXorFn (M ca) (circuitNL D).2.1 x) ^^ nl (fun y ↦ g1 y && g2 y) x) := by
    have hfn : (fun x ↦ RevCircuit.evalBit D x ca && RevCircuit.evalBit D x cb) =
        fun x ↦ ((b1 && b2) ^^ (b1 && g2 x)) ^^ ((b2 && g1 x) ^^ (g1 x && g2 x)) := by
      funext x; rw [hev_a x, hev_b x]
      cases b1 <;> cases b2 <;> cases g1 x <;> cases g2 x <;> rfl
    funext x
    rw [hfn, nl_xor, nl_xor, nl_xor, nl_const]; dsimp only
    rw [Bool.false_xor, nl_and_const, nl_and_const, hnl_g1, hnl_g2]
  have hbase : toTT16 (nl (fun y ↦ g1 y && g2 y)) =
      nlTT (andTT (xorTT (linTT (p % 128 % 16)) (toTT16 (listXorFn (M ca) (circuitNL D).2.1)))
        (xorTT (linTT ((p / 128) % 128 % 16)) (toTT16 (listXorFn (M cb) (circuitNL D).2.1)))) := by
    have hg1 : toTT16 g1 = xorTT (linTT (p % 128 % 16))
        (toTT16 (listXorFn (M ca) (circuitNL D).2.1)) := by
      dsimp [g1]; rw [toTT16_xor, toTT16_linEval, hwa, hwa_mod]
    have hg2 : toTT16 g2 = xorTT (linTT ((p / 128) % 128 % 16))
        (toTT16 (listXorFn (M cb) (circuitNL D).2.1)) := by
      dsimp [g2]; rw [toTT16_xor, toTT16_linEval, hwb, hwb_mod]
    rw [toTT16_nl, toTT16_and, hg1, hg2]
  have hTTk : yNLTT (bs4ToNat (mVec ⟨k, by omega⟩)) =
      xorTT (if b1 then toTT16 (listXorFn (M cb) (circuitNL D).2.1) else ttZero)
        (xorTT (if b2 then toTT16 (listXorFn (M ca) (circuitNL D).2.1) else ttZero)
          (toTT16 (nl (fun y ↦ g1 y && g2 y)))) := by
    rw [← hmTT ⟨k, by omega⟩, hnl_eq, hnl_and]
    simp only [toTT16_xor]
    congr 1
    · cases b1 <;> rfl
    · congr 1; cases b2 <;> rfl
  have hm0u' : p / 16384 % 16 = m0 := hm0u
  have hm1u' : p / 16384 / 16 % 16 = m1 := hm1u
  have hm2u' : p / 16384 / 256 % 16 = m2 := hm2u
  rw [checkPairRule_eq] at hpr
  dsimp only at hpr hta htb hbase
  rw [hm0u', hm1u', hm2u'] at hpr
  simp only [Bool.and_eq_true] at hpr
  have hk0F : Nat.beq (if k = 0 then 1 else k) 0 = false := by
    cases hb : Nat.beq (if k = 0 then 1 else k) 0
    · rfl
    · have := Nat.eq_of_beq_eq_true hb; split_ifs at this; omega
  have hinF : inSpan3 m0 m1 m2 (bs4ToNat (mVec ⟨k, by omega⟩)) = false :=
    inSpan3_elim mVec k hk hmInd
  have hmk_match := matchYNL_yNLTT (bs4ToNat (mVec ⟨k, by omega⟩))
    (hmBound ⟨k, by omega⟩).1 (hmBound ⟨k, by omega⟩).2
  cases hb1 : b1 <;> cases hb2 : b2
  · have hcheck' : ((if k = 0 then 1 else k).beq 0 && !(bs4ToNat (mVec ⟨k, by omega⟩)).beq 1 ||
        inSpan3 m0 m1 m2 (bs4ToNat (mVec ⟨k, by omega⟩)) ||
        (findRules p (rulesAt k)).contains (false, false, bs4ToNat (mVec ⟨k, by omega⟩))) =
        true := by
      have hc := hpr.1.1.1
      rw [hb1, hb2] at hTTk
      simp only [Bool.false_eq_true, ↓reduceIte, xorTT_zero_left] at hTTk
      rw [← hta, ← htb, ← hbase, ← hTTk, hmk_match] at hc
      exact hc
    rw [hk0F, hinF] at hcheck'
    simpa [b1, b2, hb1, hb2] using hcheck'
  · have hcheck' : ((if k = 0 then 1 else k).beq 0 && !(bs4ToNat (mVec ⟨k, by omega⟩)).beq 1 ||
        inSpan3 m0 m1 m2 (bs4ToNat (mVec ⟨k, by omega⟩)) ||
        (findRules p (rulesAt k)).contains (false, true, bs4ToNat (mVec ⟨k, by omega⟩))) =
        true := by
      have hc := hpr.1.1.2
      rw [hb1, hb2] at hTTk
      simp only [Bool.false_eq_true, ↓reduceIte, xorTT_zero_left] at hTTk
      rw [← hta, ← htb, ← hbase, ← hTTk, hmk_match] at hc
      exact hc
    rw [hk0F, hinF] at hcheck'
    simpa [b1, b2, hb1, hb2] using hcheck'
  · have hcheck' : ((if k = 0 then 1 else k).beq 0 && !(bs4ToNat (mVec ⟨k, by omega⟩)).beq 1 ||
        inSpan3 m0 m1 m2 (bs4ToNat (mVec ⟨k, by omega⟩)) ||
        (findRules p (rulesAt k)).contains (true, false, bs4ToNat (mVec ⟨k, by omega⟩))) =
        true := by
      have hc := hpr.1.2
      rw [hb1, hb2] at hTTk
      simp only [Bool.false_eq_true, ↓reduceIte, xorTT_zero_left] at hTTk
      rw [← hta, ← htb, ← hbase, ← hTTk, hmk_match] at hc
      exact hc
    rw [hk0F, hinF] at hcheck'
    simpa [b1, b2, hb1, hb2] using hcheck'
  · have hcheck' : ((if k = 0 then 1 else k).beq 0 && !(bs4ToNat (mVec ⟨k, by omega⟩)).beq 1 ||
        inSpan3 m0 m1 m2 (bs4ToNat (mVec ⟨k, by omega⟩)) ||
        (findRules p (rulesAt k)).contains (true, true, bs4ToNat (mVec ⟨k, by omega⟩))) =
        true := by
      have hc := hpr.2
      rw [hb1, hb2] at hTTk
      simp only [ite_true] at hTTk
      rw [← xorTT_assoc, xorTT_comm (toTT16 (listXorFn (M cb) _))] at hTTk
      rw [← hta, ← htb, ← hbase, ← hTTk, hmk_match] at hc
      exact hc
    rw [hk0F, hinF] at hcheck'
    simpa [b1, b2, hb1, hb2] using hcheck'

private theorem perm4_02 (a b c d : ℕ) : [a, b, c, d].Perm [a, c, b, d] :=
  List.Perm.cons a (List.Perm.swap c b [d])
private theorem perm4_03 (a b c d : ℕ) : [a, b, c, d].Perm [a, d, b, c] :=
  (List.Perm.cons a (.cons b (.swap d c []))).trans (.cons a (.swap d b [c]))
private theorem perm4_12 (a b c d : ℕ) : [a, b, c, d].Perm [b, c, a, d] :=
  (List.Perm.swap b a [c, d]).trans (.cons b (.swap c a [d]))
private theorem perm4_13 (a b c d : ℕ) : [a, b, c, d].Perm [b, d, a, c] :=
  (List.Perm.swap b a [c, d]).trans
    ((List.Perm.cons b (.cons a (.swap d c []))).trans (.cons b (.swap d a [c])))
private theorem perm4_23 (a b c d : ℕ) : [a, b, c, d].Perm [c, d, a, b] :=
  (List.Perm.cons a (.swap c b [d])).trans ((List.Perm.swap c a [b, d]).trans
    ((List.Perm.cons c (.cons a (.swap d b []))).trans (.cons c (.swap d a [b]))))

private theorem packState_update_fin4 (c : ℕ) (w : Fin 4 → ℕ) (t : Fin 4)
    (wt m0 m1 m2 : ℕ) :
    let w' := Function.update w t wt
    packState c (w' 0) (w' 1) (w' 2) (w' 3) m0 m1 m2 =
      match t with
      | 0 => packState c wt (w 1) (w 2) (w 3) m0 m1 m2
      | 1 => packState c (w 0) wt (w 2) (w 3) m0 m1 m2
      | 2 => packState c (w 0) (w 1) wt (w 3) m0 m1 m2
      | 3 => packState c (w 0) (w 1) (w 2) wt m0 m1 m2 := by
  match t with
  | 0 | 1 | 2 | 3 => simp

private theorem sim_step_ccx (C D E : RevCircuit 4) (c₁ c₂ t : Fin 4)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (hC_eq : C = D ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂] ++ E)
    (mVec : Fin 4 → BitString 4)
    (hmTT : ∀ j : Fin 4, toTT16 ((circuitNL C).2.1.getD j.val (fun _ ↦ false)) =
      yNLTT (bs4ToNat (mVec j)))
    (hmBound : ∀ j : Fin 4, 1 ≤ bs4ToNat (mVec j) ∧ bs4ToNat (mVec j) < 16)
    (hmInd : ∀ j : Fin 4, ∀ a b c : Bool,
      mVec j = (fun i ↦ (a && mVec 0 i) ^^ (b && mVec 1 i) ^^ (c && mVec 2 i)) →
      (j.val = 0 → a = false) → (j.val ≤ 1 → b = false) → (j.val ≤ 2 → c = false) → False)
    (hk : RevCircuit.ccnotCount D ≤ 3) (hcx : RevCircuit.cnotCount D ≤ 2)
    (hmem : (treeWAt (RevCircuit.ccnotCount D)).mem
      (simState D (fun j ↦ bs4ToNat (mVec j))) = true) :
    RevCircuit.ccnotCount D ≤ 2 ∧
      (treeWAt (RevCircuit.ccnotCount D + 1)).mem
        (simState (D ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂])
          (fun j ↦ bs4ToNat (mVec j))) = true := by
  let k := RevCircuit.ccnotCount D; let cx := RevCircuit.cnotCount D
  let M := (circuitNL D).2.2.1; let L := (circuitNL D).2.2.2
  let m0 := if 1 ≤ k then bs4ToNat (mVec 0) else 0
  let m1 := if 2 ≤ k then bs4ToNat (mVec 1) else 0
  let m2 := if 3 ≤ k then bs4ToNat (mVec 2) else 0
  let u : Fin 4 → ℕ := wireCode M L
  let s4 := sort4 (u 0) (u 1) (u 2) (u 3)
  let w : Fin 4 → ℕ := ![s4.1, s4.2.1, s4.2.2.1, s4.2.2.2]
  let s := simState D (fun j ↦ bs4ToNat (mVec j))
  obtain ⟨σ, hσ⟩ := sort4_perm_equiv u
  have hw_lt : ∀ i : Fin 4, w i < 128 := fun i ↦ by
    dsimp only [w, s4]; rw [hσ i]; exact wireCode_lt M L (σ i)
  have hunp := unpack_packRaw cx (w 0) (w 1) (w 2) (w 3) m0 m1 m2
    (by omega) (hw_lt 0) (hw_lt 1) (hw_lt 2) (hw_lt 3)
    (mSlot_lt _ _) (mSlot_lt _ _) (mSlot_lt _ _)
  change s % 4 = cx ∧ s / 4 % 128 = w 0 ∧ s / 4 / 128 % 128 = w 1 ∧
    s / 4 / 128 / 128 % 128 = w 2 ∧ s / 4 / 128 / 128 / 128 % 128 = w 3 ∧
    s / 4 / 128 / 128 / 128 / 128 % 16 = m0 ∧
    s / 4 / 128 / 128 / 128 / 128 / 16 % 16 = m1 ∧
    s / 4 / 128 / 128 / 128 / 128 / 256 % 16 = m2 at hunp
  have hsorted : checkSorted s = true := NatTree.all_mem _ _ (checkWAt_sorted k hk) s hmem
  rw [checkSorted_eq] at hsorted
  dsimp only at hsorted
  rw [hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1] at hsorted
  simp only [Bool.and_eq_true, Nat.ble_eq] at hsorted
  have hle_w : ∀ a b : Fin 4, a.val < b.val → w a ≤ w b := by
    intro a b hab
    match a, b with
    | 0, 1 => exact hsorted.1.1 | 1, 2 => exact hsorted.1.2 | 2, 3 => exact hsorted.2
    | 0, 2 => exact le_trans hsorted.1.1 hsorted.1.2
    | 1, 3 => exact le_trans hsorted.1.2 hsorted.2
    | 0, 3 => exact le_trans hsorted.1.1 (le_trans hsorted.1.2 hsorted.2)
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      exact absurd hab (by decide)
  have hpairs : checkStatePairs (treePAt k) s = true :=
    NatTree.all_mem _ _ (checkWAt_pairs_ok k hk) s hmem
  rw [checkStatePairs_eq] at hpairs
  dsimp only at hpairs
  rw [hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1,
    hunp.2.2.2.2.2.1, hunp.2.2.2.2.2.2.1, hunp.2.2.2.2.2.2.2] at hpairs
  simp only [Bool.and_eq_true] at hpairs
  let i1 := σ.symm c₁; let i2 := σ.symm c₂; let it := σ.symm t
  have hi12 : i1 ≠ i2 := fun h ↦ h₁₂ (by simpa [i1, i2] using congrArg σ h)
  have hi1t : i1 ≠ it := fun h ↦ h₁ (by simpa [i1, it] using congrArg σ h)
  have hi2t : i2 ≠ it := fun h ↦ h₂ (by simpa [i2, it] using congrArg σ h)
  let ia := if i1.val < i2.val then i1 else i2
  let ib := if i1.val < i2.val then i2 else i1
  let ca := if i1.val < i2.val then c₁ else c₂
  let cb := if i1.val < i2.val then c₂ else c₁
  have hia_lt_ib : ia.val < ib.val := by
    dsimp [ia, ib]; split_ifs with h
    · exact h
    · exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (Fin.val_ne_of_ne hi12.symm)
  have hca_eq : σ ia = ca := by dsimp [ia, ca]; split_ifs <;> simp [i1, i2]
  have hcb_eq : σ ib = cb := by dsimp [ib, cb]; split_ifs <;> simp [i1, i2]
  have hcab_pair : (ca = c₁ ∧ cb = c₂) ∨ (ca = c₂ ∧ cb = c₁) := by
    dsimp [ca, cb]; split_ifs <;> simp
  have hit_ne_a : it ≠ ia := by
    dsimp [ia]; split_ifs <;> [exact hi1t.symm; exact hi2t.symm]
  have hit_ne_b : it ≠ ib := by
    dsimp [ib]; split_ifs <;> [exact hi2t.symm; exact hi1t.symm]
  have hp_mem_fin : ∀ x y : Fin 4, x.val < y.val →
      (treePAt k).mem (packPair (w x) (w y) m0 m1 m2) = true := by
    intro x y hxy
    match x, y with
    | 0, 1 => exact hpairs.1.1.1.1.1 | 0, 2 => exact hpairs.1.1.1.1.2
    | 0, 3 => exact hpairs.1.1.1.2 | 1, 2 => exact hpairs.1.1.2
    | 1, 3 => exact hpairs.1.2 | 2, 3 => exact hpairs.2
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      exact absurd hxy (by decide)
  have hmem_pair : (treePAt k).mem (packPair (u ca) (u cb) m0 m1 m2) = true := by
    have hwa_u : w ia = u ca := by dsimp only [w, s4]; rw [hσ ia, hca_eq]
    have hwb_u : w ib = u cb := by dsimp only [w, s4]; rw [hσ ib, hcb_eq]
    rw [← hwa_u, ← hwb_u]
    exact hp_mem_fin ia ib hia_lt_ib
  have hle_u : u ca ≤ u cb := by
    rw [← hca_eq, ← hcb_eq]
    dsimp only [w, s4] at hle_w
    rw [← hσ ia, ← hσ ib]
    exact hle_w ia ib hia_lt_ib
  have hrule := checkPairRule_extract C D E c₁ c₂ t h₁₂ h₁ h₂ hC_eq mVec hmTT hmBound hmInd
    ca cb hcab_pair hk hmem_pair hle_u
  have hk_lt3 : k ≤ 2 := by
    by_contra hk3
    have hk_eq : RevCircuit.ccnotCount D = 3 := by omega
    simp [hk_eq, rulesAt, findRules_nil_eq] at hrule
  refine ⟨hk_lt3, ?_⟩
  have hccx_ok : checkStateCcx k (rulesAt k) (treeWAt (k + 1)) s = true :=
    NatTree.all_mem _ _ (checkWAt_ccx_ok k hk_lt3) s hmem
  rw [checkStateCcx_eq] at hccx_ok
  dsimp only at hccx_ok
  rw [hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1,
    hunp.2.2.2.2.2.1, hunp.2.2.2.2.2.2.1, hunp.2.2.2.2.2.2.2] at hccx_ok
  simp only [Bool.and_eq_true] at hccx_ok
  let mk := bs4ToNat (mVec ⟨k, by omega⟩)
  let b1 := RevCircuit.evalBit D zeroBS4 ca
  let b2 := RevCircuit.evalBit D zeroBS4 cb
  have hrule_mem : (b1, b2, mk) ∈ findRules (packPair (w ia) (w ib) m0 m1 m2) (rulesAt k) := by
    dsimp only [w, s4]
    rw [hσ ia, hσ ib, hca_eq, hcb_eq]
    simpa [List.contains_iff_mem] using hrule
  have hspecD := circuitNL_spec D
  have hNext_eq : simState (D ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂]) (fun j ↦ bs4ToNat (mVec j)) =
      let bitk := cond (Nat.beq k 0) 1 (cond (Nat.beq k 1) 2 4)
      let dlin := xor4N (cond b2 (w ia % 16) 0) (xor4N (cond b1 (w ib % 16) 0)
        (and4N (w ia % 16) (w ib % 16)))
      let m0' := cond (Nat.beq k 0) mk m0
      let m1' := cond (Nat.beq k 1) mk m1
      let m2' := cond (Nat.beq k 2) mk m2
      let wt' := 16 * xor4N (w it / 16) bitk + xor4N (w it % 16) dlin
      let w' := Function.update w it wt'
      packState cx (w' 0) (w' 1) (w' 2) (w' 3) m0' m1' m2' := by
    dsimp only [simState]
    rw [RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_ccx, RevCircuit.ccnotCount_nil,
      Nat.add_zero, RevCircuit.cnotCount_append, RevCircuit.cnotCount_cons_ccx,
      RevCircuit.cnotCount_nil, Nat.add_zero, circuitNL_append_singleton]
    have hm_upd : (if 1 ≤ k + 1 then bs4ToNat (mVec 0) else 0) =
          cond (Nat.beq k 0) mk m0 ∧
        (if 2 ≤ k + 1 then bs4ToNat (mVec 1) else 0) =
          cond (Nat.beq k 1) mk m1 ∧
        (if 3 ≤ k + 1 then bs4ToNat (mVec 2) else 0) =
          cond (Nat.beq k 2) mk m2 := by
      dsimp only [m0, m1, m2, mk]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with hkeq | hkeq | hkeq <;> simp [hkeq]
    let wt' := 16 * xor4N (w it / 16) (cond (Nat.beq k 0) 1 (cond (Nat.beq k 1) 2 4)) +
      xor4N (w it % 16) (xor4N (cond b2 (w ia % 16) 0)
        (xor4N (cond b1 (w ib % 16) 0) (and4N (w ia % 16) (w ib % 16))))
    let dS := stepNLData (circuitNL D) (NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂)
    have hu_step : ∀ i : Fin 4, wireCode dS.2.2.1 dS.2.2.2 i = Function.update u t wt' i := by
      intro i
      dsimp only [dS]
      rw [stepNLData_ccx_eq]
      by_cases hi : i = t
      · rw [hi]
        simp only [↓reduceIte, wireCode, Function.update_self, decide_true]
        rw [nlMask3_append_decide (M t) true k (hspecD.2.2.1 t) hk_lt3]
        simp only [ite_true]
        have hwt_div : w it / 16 = nlMask3 (M t) := by
          have := bs4ToNat_lt (L t)
          dsimp only [w, s4]; rw [hσ it]; simp [it, u, wireCode]; omega
        have hwt_mod : w it % 16 = bs4ToNat (L t) := by
          have := bs4ToNat_lt (L t)
          dsimp only [w, s4]; rw [hσ it]; simp [it, u, wireCode]; omega
        have hwa_mod : w ia % 16 = bs4ToNat (L ca) := by
          have := bs4ToNat_lt (L ca)
          dsimp only [w, s4]; rw [hσ ia, hca_eq]; simp [u, wireCode]; omega
        have hwb_mod : w ib % 16 = bs4ToNat (L cb) := by
          have := bs4ToNat_lt (L cb)
          dsimp only [w, s4]; rw [hσ ib, hcb_eq]; simp [u, wireCode]; omega
        dsimp only [wt']
        rw [hwt_div, hwt_mod, hwa_mod, hwb_mod]
        congr 1
        rw [hspecD.1]
        have hlin : (fun v ↦ (circuitNL D).2.2.2 t v ^^
            (RevCircuit.evalBit D zeroBS4 c₂ && (circuitNL D).2.2.2 c₁ v) ^^
            (RevCircuit.evalBit D zeroBS4 c₁ && (circuitNL D).2.2.2 c₂ v) ^^
            ((circuitNL D).2.2.2 c₁ v && (circuitNL D).2.2.2 c₂ v)) =
            fun v ↦ L t v ^^ ((b2 && L ca v) ^^ ((b1 && L cb v) ^^ (L ca v && L cb v))) := by
          dsimp only [L]
          funext v
          rcases hcab_pair with ⟨hca1, hcb2⟩ | ⟨hca2, hcb1⟩
          · simp [b1, b2, hca1, hcb2]
          · simp only [b1, b2, hca2, hcb1, Bool.and_comm ((circuitNL D).2.2.2 c₂ v)]
            cases (circuitNL D).2.2.2 t v <;> cases RevCircuit.evalBit D zeroBS4 c₁ <;>
              cases RevCircuit.evalBit D zeroBS4 c₂ <;>
              cases (circuitNL D).2.2.2 c₁ v <;> cases (circuitNL D).2.2.2 c₂ v <;> rfl
        have h0 : bs4ToNat (fun _ ↦ false) = 0 := by decide
        rw [hlin, bs4ToNat_xor, bs4ToNat_xor, bs4ToNat_xor]
        congr 1; congr 1
        · cases b2 <;>
            simp only [Bool.false_and, Bool.true_and, Bool.cond_false, Bool.cond_true, h0]
        · congr 1
          · cases b1 <;>
              simp only [Bool.false_and, Bool.true_and, Bool.cond_false, Bool.cond_true, h0]
          · exact bs4ToNat_and _ _
      · simp only [hi, ↓reduceIte, wireCode, Function.update_of_ne hi, decide_false]
        rw [nlMask3_append_decide (M i) false k (hspecD.2.2.1 i) hk_lt3]
        rfl
    have hperm : [Function.update w it wt' 0, Function.update w it wt' 1,
        Function.update w it wt' 2, Function.update w it wt' 3].Perm
        [wireCode dS.2.2.1 dS.2.2.2 0, wireCode dS.2.2.1 dS.2.2.2 1,
          wireCode dS.2.2.1 dS.2.2.2 2, wireCode dS.2.2.1 dS.2.2.2 3] := by
      rw [hu_step 0, hu_step 1, hu_step 2, hu_step 3]
      have hcomp : Function.update w it wt' = Function.update u t wt' ∘ σ := by
        funext i
        by_cases hi : i = it
        · subst hi; simp [Function.update, it]
        · have hne : σ i ≠ t := fun h ↦ hi (by simpa [it] using congrArg σ.symm h)
          simp only [Function.update_apply, hi, ↓reduceIte, hne, Function.comp_apply]
          dsimp only [w, s4]; rw [hσ i]
      have hl := list4_perm_comp (Function.update u t wt') σ
      simpa [hcomp] using hl
    rw [hm_upd.1, hm_upd.2.1, hm_upd.2.2]
    exact (packState_eq_of_perm cx _ _ _ _ _ _ _ _ _ _ _ hperm).symm
  rw [hNext_eq]
  have hstep_ok : ∀ (a b t' : Fin 4), a.val < b.val → t' ≠ a → t' ≠ b →
      ∀ (r : Bool × Bool × ℕ),
        r ∈ findRules (packPair (w a) (w b) m0 m1 m2) (rulesAt k) →
        (treeWAt (k + 1)).mem
          (let bitk := cond (Nat.beq k 0) 1 (cond (Nat.beq k 1) 2 4)
           let dlin := xor4N (cond r.2.1 (w a % 16) 0)
             (xor4N (cond r.1 (w b % 16) 0) (and4N (w a % 16) (w b % 16)))
           let m0' := cond (Nat.beq k 0) r.2.2 m0
           let m1' := cond (Nat.beq k 1) r.2.2 m1
           let m2' := cond (Nat.beq k 2) r.2.2 m2
           let wt' := 16 * xor4N (w t' / 16) bitk + xor4N (w t' % 16) dlin
           let w' := Function.update w t' wt'
           packState cx (w' 0) (w' 1) (w' 2) (w' 3) m0' m1' m2') = true := by
    intro a b t' hab hta htb r hr
    rw [packState_update_fin4]
    have sp : ∀ {u0 u1 u2 u3 v0 v1 v2 v3 : ℕ}, [u0, u1, u2, u3].Perm [v0, v1, v2, v3] →
        (treeWAt (k + 1)).mem (packState cx v0 v1 v2 v3 (cond (Nat.beq k 0) r.2.2 m0)
          (cond (Nat.beq k 1) r.2.2 m1) (cond (Nat.beq k 2) r.2.2 m2)) = true →
        (treeWAt (k + 1)).mem (packState cx u0 u1 u2 u3 (cond (Nat.beq k 0) r.2.2 m0)
          (cond (Nat.beq k 1) r.2.2 m1) (cond (Nat.beq k 2) r.2.2 m2)) = true :=
      fun hp hm ↦ by rwa [packState_eq_of_perm cx _ _ _ _ _ _ _ _ _ _ _ hp]
    let getR := fun {rs' : List (Bool × Bool × ℕ)} {f g : Bool × Bool × ℕ → Bool}
        (h : rs'.all (fun x ↦ f x && g x) = true) (hr' : r ∈ rs') ↦
      (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h r hr')
    match a, b with
    | 0, 1 =>
      have h := getR hccx_ok.1.1.1.1.1 hr
      match t' with
      | 0 => exact absurd rfl hta | 1 => exact absurd rfl htb
      | 2 => exact h.1 | 3 => exact h.2
    | 0, 2 =>
      have h := getR hccx_ok.1.1.1.1.2 hr
      match t' with
      | 0 => exact absurd rfl hta | 2 => exact absurd rfl htb
      | 1 => exact sp (perm4_02 _ _ _ _) h.1 | 3 => exact sp (perm4_02 _ _ _ _) h.2
    | 0, 3 =>
      have h := getR hccx_ok.1.1.1.2 hr
      match t' with
      | 0 => exact absurd rfl hta | 3 => exact absurd rfl htb
      | 1 => exact sp (perm4_03 _ _ _ _) h.1 | 2 => exact sp (perm4_03 _ _ _ _) h.2
    | 1, 2 =>
      have h := getR hccx_ok.1.1.2 hr
      match t' with
      | 1 => exact absurd rfl hta | 2 => exact absurd rfl htb
      | 0 => exact sp (perm4_12 _ _ _ _) h.1 | 3 => exact sp (perm4_12 _ _ _ _) h.2
    | 1, 3 =>
      have h := getR hccx_ok.1.2 hr
      match t' with
      | 1 => exact absurd rfl hta | 3 => exact absurd rfl htb
      | 0 => exact sp (perm4_13 _ _ _ _) h.1 | 2 => exact sp (perm4_13 _ _ _ _) h.2
    | 2, 3 =>
      have h := getR hccx_ok.2 hr
      match t' with
      | 2 => exact absurd rfl hta | 3 => exact absurd rfl htb
      | 0 => exact sp (perm4_23 _ _ _ _) h.1 | 1 => exact sp (perm4_23 _ _ _ _) h.2
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      exact absurd hab (by decide)
  exact hstep_ok ia ib it hia_lt_ib hit_ne_a hit_ne_b (b1, b2, mk) hrule_mem

private theorem cnotCount_prefix_le_of_first_ccx (C₀ C_rest A E : RevCircuit 4)
    (c₁ c₂ t : Fin 4) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (hEq : C₀ ++ NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂ :: C_rest = A ++ E)
    (hA0 : RevCircuit.ccnotCount A = 0) :
    RevCircuit.cnotCount A ≤ RevCircuit.cnotCount C₀ := by
  induction A generalizing C₀ with
  | nil => simp
  | cons a A ih =>
    cases C₀ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, _⟩
      simp at hA0
    | cons c₀ C₀ =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, htail⟩
      cases c₀ with
      | ccx _ _ _ _ _ _ => simp at hA0
      | x _ =>
        have := ih C₀ htail (by simpa using hA0); simp only [RevCircuit.cnotCount_cons_x]; omega
      | cx _ _ _ =>
        have := ih C₀ htail (by simpa using hA0); simp only [RevCircuit.cnotCount_cons_cx]; omega
      | swap _ _ _ =>
        have := ih C₀ htail (by simpa using hA0); simp only [RevCircuit.cnotCount_cons_swap]; omega

private theorem split_ccx_at (C : RevCircuit 4) (k : ℕ) (hk : k < RevCircuit.ccnotCount C) :
    ∃ (D : RevCircuit 4) (c₁ c₂ t : Fin 4) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
      (E : RevCircuit 4),
      C = D ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂] ++ E ∧ RevCircuit.ccnotCount D = k := by
  induction k generalizing C with
  | zero => exact split_first_ccx C (by omega)
  | succ k ih =>
    obtain ⟨C₀, c₁, c₂, t, h₁₂, h₁, h₂, C_rest, hEq, h0⟩ := split_first_ccx C (by omega)
    have hk_rest : k < RevCircuit.ccnotCount C_rest := by
      have hlen := congrArg RevCircuit.ccnotCount hEq
      simp [RevCircuit.ccnotCount_append, h0] at hlen
      omega
    obtain ⟨D', c₁', c₂', t', h₁₂', h₁', h₂', E', hEq', hD'⟩ := ih C_rest hk_rest
    refine ⟨C₀ ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂] ++ D', c₁', c₂', t', h₁₂', h₁', h₂', E',
      ?_, ?_⟩
    · rw [hEq, hEq']; simp [List.append_assoc]
    · simp [RevCircuit.ccnotCount_append, h0, hD']

/-- No 4-qubit reversible circuit over `{X, CNOT, CCNOT, SWAP}` computing `presentSboxInv`
with `4` Toffoli gates can have at most `2` `CNOT` gates. -/
theorem not_cnotCount_le_two_of_ccnotCount_eq_four_presentSboxInv
    (C : RevCircuit 4) (hC : ∀ x : BitString 4, RevCircuit.evalBit C x = presentSboxInv x)
    (hccx : RevCircuit.ccnotCount C = 4) (hcx : RevCircuit.cnotCount C ≤ 2) : False := by
  obtain ⟨C₀, c₁, c₂, t, h₁₂, h₁, h₂, C_rest, hEq, hC₀_ccx⟩ :=
    split_first_ccx C (by omega)
  have hcx_split :
      RevCircuit.cnotCount C = RevCircuit.cnotCount C₀ + RevCircuit.cnotCount C_rest := by
    rw [hEq]; simp [RevCircuit.cnotCount_append]
  by_cases hC₀_two : RevCircuit.cnotCount C₀ = 2
  · have hCrest_cx : RevCircuit.cnotCount C_rest = 0 := by omega
    exact cnotCount_C0_two_false C C₀ C_rest c₁ c₂ t h₁₂ h₁ h₂ hEq hC₀_ccx hCrest_cx hccx hC
  · have hC₀_le1 : RevCircuit.cnotCount C₀ ≤ 1 := by omega
    obtain ⟨mVec, hmTT, hmBound, _, hmInd⟩ := mVec_of_presentSboxInv C hccx hC
    have hprefix : ∀ (D E : RevCircuit 4), C = D ++ E → RevCircuit.ccnotCount D ≤ 3 →
        (treeWAt (RevCircuit.ccnotCount D)).mem
          (simState D (fun j ↦ bs4ToNat (mVec j))) = true := by
      intro D
      induction D using List.reverseRecOn with
      | nil =>
        intro _ _ _
        rw [RevCircuit.ccnotCount_nil, simState_nil_eq, treeWAt]
        exact init_mem_W0
      | append_singleton D g ih =>
        intro E hCE hk3
        have hDE : C = D ++ (g :: E) := by simpa [List.append_assoc] using hCE
        have hkD : RevCircuit.ccnotCount D ≤ 3 := by rw [RevCircuit.ccnotCount_append] at hk3; omega
        have hmemD := ih (g :: E) hDE hkD
        have hcD : RevCircuit.cnotCount D ≤ 2 := by
          have := congrArg RevCircuit.cnotCount hDE
          simp [RevCircuit.cnotCount_append] at this; omega
        cases g with
        | x u =>
          simpa [simState, circuitNL_append_singleton, stepNLData_x_eq,
            RevCircuit.ccnotCount_append, RevCircuit.cnotCount_append] using hmemD
        | swap a b hab =>
          let M := (circuitNL D).2.2.1; let L := (circuitNL D).2.2.2
          let u : Fin 4 → ℕ := wireCode M L
          have hp := list4_perm_comp u (Equiv.swap a b)
          have hStepEq : simState (D ++ [NctSwapGate.swap a b hab]) (fun j ↦ bs4ToNat (mVec j)) =
              simState D (fun j ↦ bs4ToNat (mVec j)) := by
            dsimp only [simState]
            rw [RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_swap,
              RevCircuit.ccnotCount_nil, Nat.add_zero,
              RevCircuit.cnotCount_append, RevCircuit.cnotCount_cons_swap,
              RevCircuit.cnotCount_nil, Nat.add_zero, circuitNL_append_singleton]
            simpa [stepNLData_swap_eq, u, wireCode] using
              packState_eq_of_perm (RevCircuit.cnotCount D) _ _ _ _ _ _ _ _ _ _ _ hp
          simpa [RevCircuit.ccnotCount_append, hStepEq] using hmemD
        | cx c u hcu =>
          let k := RevCircuit.ccnotCount D; let cx := RevCircuit.cnotCount D
          have hcx_lt : cx < cond (Nat.beq k 0) 1 2 := by
            by_cases hk0 : k = 0
            · have hk0' : RevCircuit.ccnotCount D = 0 := hk0
              have hA0 : RevCircuit.ccnotCount (D ++ [NctSwapGate.cx c u hcu]) = 0 := by
                simp [RevCircuit.ccnotCount_append, hk0']
              have hmatch : C₀ ++ NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂ :: C_rest =
                  (D ++ [NctSwapGate.cx c u hcu]) ++ E := by
                calc C₀ ++ NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂ :: C_rest = C := by
                       simpa [List.append_assoc] using hEq.symm
                  _ = (D ++ [NctSwapGate.cx c u hcu]) ++ E := by
                       simpa [List.append_assoc] using hCE
              have hle := cnotCount_prefix_le_of_first_ccx C₀ C_rest
                (D ++ [NctSwapGate.cx c u hcu]) E c₁ c₂ t h₁₂ h₁ h₂ hmatch hA0
              have : cx + 1 ≤ 1 := by
                simpa [cx, RevCircuit.cnotCount_append] using le_trans hle hC₀_le1
              simp [hk0]; omega
            · have hcC : RevCircuit.cnotCount (D ++ [NctSwapGate.cx c u hcu]) ≤ 2 := by
                have := congrArg RevCircuit.cnotCount hCE
                simp only [RevCircuit.cnotCount_append] at this ⊢; omega
              have hne : Nat.beq k 0 = false := by
                cases hb : Nat.beq k 0 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hk0]
              rw [hne, Bool.cond_false]
              simp only [RevCircuit.cnotCount_append, RevCircuit.cnotCount_cons_cx,
                RevCircuit.cnotCount_nil] at hcC
              omega
          have hcx_ok :
              checkStateCx k (treeWAt k) (simState D (fun j ↦ bs4ToNat (mVec j))) = true :=
            NatTree.all_mem _ _ (checkWAt_cx_ok k hkD) _ hmemD
          let M := (circuitNL D).2.2.1; let L := (circuitNL D).2.2.2
          let m0 := if 1 ≤ k then bs4ToNat (mVec 0) else 0
          let m1 := if 2 ≤ k then bs4ToNat (mVec 1) else 0
          let m2 := if 3 ≤ k then bs4ToNat (mVec 2) else 0
          let v : Fin 4 → ℕ := wireCode M L
          let s4 := sort4 (v 0) (v 1) (v 2) (v 3)
          let w : Fin 4 → ℕ := ![s4.1, s4.2.1, s4.2.2.1, s4.2.2.2]
          let s := simState D (fun j ↦ bs4ToNat (mVec j))
          obtain ⟨σ, hσ⟩ := sort4_perm_equiv v
          have hw_lt : ∀ i : Fin 4, w i < 128 := fun i ↦ by
            dsimp only [w, s4]; rw [hσ i]; exact wireCode_lt M L (σ i)
          have hunp := unpack_packRaw cx (w 0) (w 1) (w 2) (w 3) m0 m1 m2
            (by omega) (hw_lt 0) (hw_lt 1) (hw_lt 2) (hw_lt 3)
            (mSlot_lt _ _) (mSlot_lt _ _) (mSlot_lt _ _)
          change s % 4 = cx ∧ s / 4 % 128 = w 0 ∧ s / 4 / 128 % 128 = w 1 ∧
            s / 4 / 128 / 128 % 128 = w 2 ∧ s / 4 / 128 / 128 / 128 % 128 = w 3 ∧
            s / 4 / 128 / 128 / 128 / 128 % 16 = m0 ∧
            s / 4 / 128 / 128 / 128 / 128 / 16 % 16 = m1 ∧
            s / 4 / 128 / 128 / 128 / 128 / 256 % 16 = m2 at hunp
          rw [checkStateCx_eq] at hcx_ok
          have hble : Nat.ble (cond (Nat.beq k 0) 1 2) cx = false := by
            cases hb : Nat.ble (cond (Nat.beq k 0) 1 2) cx
            · rfl
            · have := Nat.le_of_ble_eq_true hb; omega
          have hcx_body := hcx_ok
          dsimp only at hcx_body
          change (cond (Nat.ble (cond (Nat.beq k 0) 1 2) (s % 4)) true _) = true at hcx_body
          rw [hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1,
            hunp.2.2.2.2.2.1, hunp.2.2.2.2.2.2.1, hunp.2.2.2.2.2.2.2,
            hble, Bool.cond_false] at hcx_body
          simp only [Bool.and_eq_true] at hcx_body
          let it := σ.symm u; let ic := σ.symm c
          have hit_ne : it ≠ ic := fun h ↦ hcu (by simpa [it, ic] using (congrArg σ h).symm)
          have hspecD := circuitNL_spec D
          have hStepEq : simState (D ++ [NctSwapGate.cx c u hcu]) (fun j ↦ bs4ToNat (mVec j)) =
              let w' := Function.update w it (xor7N (w it) (w ic))
              packState (cx + 1) (w' 0) (w' 1) (w' 2) (w' 3) m0 m1 m2 := by
            dsimp only [simState]
            rw [RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_cx,
              RevCircuit.ccnotCount_nil, Nat.add_zero,
              RevCircuit.cnotCount_append, RevCircuit.cnotCount_cons_cx,
              RevCircuit.cnotCount_nil, circuitNL_append_singleton]
            have hv_step : ∀ i : Fin 4,
                wireCode (stepNLData (circuitNL D) (NctSwapGate.cx c u hcu)).2.2.1
                  (stepNLData (circuitNL D) (NctSwapGate.cx c u hcu)).2.2.2 i =
                Function.update v u (xor7N (v u) (v c)) i := by
              intro i
              rw [stepNLData_cx_eq]
              by_cases hi : i = u
              · rw [hi]
                simp only [↓reduceIte, wireCode, Function.update_self]
                exact wireCode_zipXor M L c u (by rw [hspecD.2.2.1 u, hspecD.2.2.1 c])
              · dsimp only [v, M, L]
                simp only [hi, ↓reduceIte, wireCode, Function.update_of_ne hi]
            have hcomp : Function.update w it (xor7N (w it) (w ic)) =
                Function.update v u (xor7N (v u) (v c)) ∘ σ := by
              funext i
              by_cases hi : i = it
              · subst hi
                simp only [Function.update_self, Function.comp_apply, it, ic]
                dsimp only [w, s4]; rw [hσ (σ.symm u), hσ (σ.symm c)]
                simp
              · have hne : σ i ≠ u := fun h ↦ hi (by simpa [it] using congrArg σ.symm h)
                simp only [Function.update_apply, hi, ↓reduceIte, hne, Function.comp_apply]
                dsimp only [w, s4]; rw [hσ i]
            have hperm := list4_perm_comp (Function.update v u (xor7N (v u) (v c))) σ
            rw [hv_step 0, hv_step 1, hv_step 2, hv_step 3]
            exact packState_eq_of_perm (cx + 1) _ _ _ _ _ _ _ _ m0 m1 m2
              (by simpa [hcomp] using hperm.symm)
          rw [RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_cx,
            RevCircuit.ccnotCount_nil, Nat.add_zero, hStepEq]
          have hcx_step : ∀ a b : Fin 4, a ≠ b →
              (treeWAt k).mem (let w' := Function.update w a (xor7N (w a) (w b));
                packState (cx + 1) (w' 0) (w' 1) (w' 2) (w' 3) m0 m1 m2) = true := by
            intro a b hab
            rw [packState_update_fin4]
            match a, b with
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hab
            | 0, 1 => exact hcx_body.1.1.1.1.1.1.1.1.1.1.1
            | 0, 2 => exact hcx_body.1.1.1.1.1.1.1.1.1.1.2
            | 0, 3 => exact hcx_body.1.1.1.1.1.1.1.1.1.2 | 1, 0 => exact hcx_body.1.1.1.1.1.1.1.1.2
            | 1, 2 => exact hcx_body.1.1.1.1.1.1.1.2 | 1, 3 => exact hcx_body.1.1.1.1.1.1.2
            | 2, 0 => exact hcx_body.1.1.1.1.1.2 | 2, 1 => exact hcx_body.1.1.1.1.2
            | 2, 3 => exact hcx_body.1.1.1.2 | 3, 0 => exact hcx_body.1.1.2
            | 3, 1 => exact hcx_body.1.2 | 3, 2 => exact hcx_body.2
          exact hcx_step it ic hit_ne
        | ccx a₁ a₂ u ha₁₂ ha₁ ha₂ =>
          have hStep := sim_step_ccx C D E a₁ a₂ u ha₁₂ ha₁ ha₂
            (by simpa [List.append_assoc] using hCE) mVec hmTT hmBound hmInd hkD hcD hmemD
          simpa [RevCircuit.ccnotCount_append] using hStep.2
    obtain ⟨D, d₁, d₂, dt, hd₁₂, hd₁, hd₂, E, hDE, hD3⟩ := split_ccx_at C 3 (by omega)
    have hmem3 := hprefix D ([NctSwapGate.ccx d₁ d₂ dt hd₁₂ hd₁ hd₂] ++ E)
      (by simpa [List.append_assoc] using hDE) (by omega)
    have hcD3 : RevCircuit.cnotCount D ≤ 2 := by
      have := congrArg RevCircuit.cnotCount hDE; simp [RevCircuit.cnotCount_append] at this; omega
    have hStep := sim_step_ccx C D E d₁ d₂ dt hd₁₂ hd₁ hd₂ hDE mVec hmTT hmBound hmInd
      (by omega) hcD3 hmem3
    omega

end Papers.arxiv_2412_10835
