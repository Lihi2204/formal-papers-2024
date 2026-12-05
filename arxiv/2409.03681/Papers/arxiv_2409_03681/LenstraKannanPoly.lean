module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.LenstraKannan
public import Papers.arxiv_2409_03681.LenstraKannanPrimitivesPoly
public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
import Papers.arxiv_2409_03681.EllipsoidLPPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `n ^ O(n)`-Time, Polynomial-Space Complexity Certificate for Lenstra–Kannan ILP (Theorem 4)

Compiles `lkScheme`, `lenstraFeas`, `lenstraOpt`, and `lenstraOptIneq` (`LenstraKannan.lean`) into
native multi-tape Turing-machine certificates via `StackRecursion.Scheme.certificate` and
`IndexFold.certificate`, proving **Theorem 4 (`thm:lenstra`, `main.tex:644-650`)**: inequality-form
integer linear programming `max { cᵀ x : A x ≤ b, x ∈ ℤ^n }` is solved in `n ^ O(n) * poly(I)` time
and polynomial space under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2409_03681.lkTimeFactor`: explicit `n ^ O(n)` time factor
  `(64 * (n + 1) ^ 4) ^ n * (16 * (n + 1)) ^ (2 * n + 2)`.
* `Papers.arxiv_2409_03681.lkLeafCertificate`, `Papers.arxiv_2409_03681.lenstraFeasCertificate`,
  `Papers.arxiv_2409_03681.lenstraOptCertificate`,
  `Papers.arxiv_2409_03681.lenstraOptIneqCertificate`.

## Main results

* `Papers.arxiv_2409_03681.lkTimeFactor_le_pow`: `lkTimeFactor n ≤ (n + 2) ^ (20 * (n + 1))`.
* `Papers.arxiv_2409_03681.lenstraFeasCertificate_factorTimePolySpace`:
  `n ^ O(n) * poly(I)` time and polynomial space for `lenstraFeas`.
* `Papers.arxiv_2409_03681.lenstraOptCertificate_factorTimePolySpace`:
  `n ^ O(n) * poly(I)` time and polynomial space for `lenstraOpt`.
* `Papers.arxiv_2409_03681.lenstraOptIneqCertificate_factorTimePolySpace`:
  `n ^ O(n) * poly(I)` time and polynomial space for `lenstraOptIneq`.
* `Papers.arxiv_2409_03681.thm_lenstra`: full statement of **Theorem 4 (`thm:lenstra`)**.
-/

public section

namespace Papers.arxiv_2409_03681

open Cslib.Algorithms.StackRecursion Cslib.GenericRAM Matrix Turing.MultiTapeTM ComputableInPolyTime

/-- Explicit `n ^ O(n)` time factor of Kannan's (1987) recursive integer-programming algorithm. -/
@[expose] def lkTimeFactor (n : ℕ) : ℕ :=
  (64 * (n + 1) ^ 4) ^ n * (16 * (n + 1)) ^ (2 * n + 2)

/-- `lkTimeFactor n` is always positive. -/
theorem one_le_lkTimeFactor (n : ℕ) : 1 ≤ lkTimeFactor n :=
  Nat.mul_pos (Nat.one_le_pow _ _ (by positivity)) (Nat.one_le_pow _ _ (by positivity))

/-- Monotonicity of `lkTimeFactor` in the number of variables `n`. -/
theorem lkTimeFactor_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : lkTimeFactor n₁ ≤ lkTimeFactor n₂ := by
  unfold lkTimeFactor
  have h1 : (64 * (n₁ + 1) ^ 4) ^ n₁ ≤ (64 * (n₂ + 1) ^ 4) ^ n₂ :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 4)) n₁).trans
      (Nat.pow_le_pow_right (by positivity) h)
  have h2 : (16 * (n₁ + 1)) ^ (2 * n₁ + 2) ≤ (16 * (n₂ + 1)) ^ (2 * n₂ + 2) :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 (by omega)) _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  exact Nat.mul_le_mul h1 h2

/-- Clean `n ^ O(n)` upper bound: `lkTimeFactor n ≤ (n + 2) ^ (20 * (n + 1))` for all `n : ℕ`. -/
theorem lkTimeFactor_le_pow (n : ℕ) :
    lkTimeFactor n ≤ (n + 2) ^ (20 * (n + 1)) := by
  unfold lkTimeFactor
  have h2le : 2 ≤ n + 2 := by omega
  have h64 : 64 * (n + 1) ^ 4 ≤ (n + 2) ^ 10 := by
    have ha : 64 ≤ (n + 2) ^ 6 := (by norm_num : 64 = 2 ^ 6) ▸ Nat.pow_le_pow_left h2le 6
    have hb : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    exact (Nat.mul_le_mul ha hb).trans_eq (by ring)
  have h16 : 16 * (n + 1) ≤ (n + 2) ^ 5 := by
    have ha : 16 ≤ (n + 2) ^ 4 := (by norm_num : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_left h2le 4
    have hb : n + 1 ≤ n + 2 := by omega
    exact (Nat.mul_le_mul ha hb).trans_eq (by ring)
  have hp1 : (64 * (n + 1) ^ 4) ^ n ≤ (n + 2) ^ (10 * n) :=
    (Nat.pow_le_pow_left h64 n).trans_eq (by rw [← pow_mul])
  have hp2 : (16 * (n + 1)) ^ (2 * n + 2) ≤ (n + 2) ^ (10 * n + 10) :=
    (Nat.pow_le_pow_left h16 (2 * n + 2)).trans_eq (by rw [← pow_mul]; congr 1; ring)
  calc (64 * (n + 1) ^ 4) ^ n * (16 * (n + 1)) ^ (2 * n + 2)
      ≤ (n + 2) ^ (10 * n) * (n + 2) ^ (10 * n + 10) := Nat.mul_le_mul hp1 hp2
    _ = (n + 2) ^ (20 * n + 10) := by rw [← pow_add]; congr 1; omega
    _ ≤ (n + 2) ^ (20 * (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)

section LKCertificates

private lemma length_encNat_eq_size_lk (x : ℕ) : (encNat x).length = x.size := by
  simp [encNat_apply, Nat.size_eq_bits_len]

private lemma numCols_le_enc_length (P : IntLPIneq) :
    P.numCols ≤ (IntLPIneq.enc P).length := by
  have h1 : (encUnary P.numCols).length = P.numCols := by simp [encUnary_apply]
  have h2 : (encUnary P.numCols).length ≤ (IntLPIneq.enc P).length := by
    simp only [IntLPIneq.enc, Function.Embedding.trans_apply, length_encPair]
    change (encUnary P.numCols).length ≤
      2 * (encUnary P.numRows).length + 1 +
        (2 * (encUnary P.numCols).length + 1 +
          (2 * (encList (encList encIntBin) P.rows).length + 1 +
            (encList encIntBin P.rhs).length))
    omega
  omega

private lemma length_encOption_none_lk :
    (encOption (encList encIntBin) none).length = 0 := by
  simp [encOption]

private lemma length_encLKVal_inr_none_lk :
    (encLKVal (Sum.inr none)).length = 1 := by
  change (encSum encIntMat (encOption encIntRow) (Sum.inr none)).length = 1
  simp [encSum, encOption]

attribute [local irreducible] encRat encIntBin encNat encUnary encBool
  IntLPIneq.enc IneqILPInput.enc LKNode.enc LKAcc.enc

private theorem lkLeaf_test1_poly :
    ComputableInPolyTime (fun x : LKNode ↦ decide (x.kind = 1)) LKNode.enc encBool :=
  (unary_beq (LKNode.enc_kind_polyTime (id' (encIn := LKNode.enc))) (const (1 : ℕ))).of_enc_eq
    fun x ↦ congrArg encBool (by by_cases h : x.kind = 1 <;> simp [h])

private theorem lkLeaf_hkzArg_poly :
    ComputableInPolyTime (fun x : LKNode ↦ (x.basis.length, x.basis.length, x.basis))
      LKNode.enc encHKZIn := by
  have hbas := LKNode.enc_basis_polyTime (id' (encIn := LKNode.enc))
  have hlen := (ComputableInPolyTime.length_list encIntRow).comp hbas
  exact hlen.prod (hlen.prod hbas)

private theorem lkLeaf_no1_poly :
    ComputableInPolyTime
      (fun x : LKNode ↦
        if decide (x.kind = 2) then Sum.inr (none : Option (List ℤ))
        else Sum.inr (if checkIntLPFeas x.prog x.origin then some x.origin else none))
      LKNode.enc encLKVal := by
  have hid := id' (encIn := LKNode.enc)
  have hkind := LKNode.enc_kind_polyTime hid
  have hprog := LKNode.enc_prog_polyTime hid
  have horig := LKNode.enc_origin_polyTime hid
  have htest2 : ComputableInPolyTime (fun x : LKNode ↦ decide (x.kind = 2)) LKNode.enc encBool :=
    (unary_beq hkind (const (2 : ℕ))).of_enc_eq fun x ↦ congrArg encBool (by
      by_cases h : x.kind = 2 <;> simp [h])
  have hchk := checkIntLPFeas_poly.comp (hprog.prod horig)
  have hopt := hchk.ite' ((optionSome encIntRow).comp horig) (const (none : Option (List ℤ)))
  have hbr2 := (sumInr encIntMat (encOption encIntRow)).comp hopt
  have hbr1 : ComputableInPolyTime
      (fun _ : LKNode ↦ (Sum.inr none : List (List ℤ) ⊕ Option (List ℤ))) LKNode.enc encLKVal :=
    const (Sum.inr none)
  exact htest2.ite' hbr1 hbr2

/-- Native multi-tape Turing-machine certificate for `lkScheme.leaf`. -/
noncomputable def lkLeafCertificate :
    NativeCertificate lkScheme.leaf LKNode.enc encLKVal :=
  let cYes1 :=
    (hkzReduceCertificate.comp (NativeCertificate.ofPolyTime lkLeaf_hkzArg_poly)).inl
      (encOption encIntRow)
  (NativeCertificate.branch (NativeCertificate.ofPolyTime lkLeaf_test1_poly)
    cYes1 (NativeCertificate.ofPolyTime lkLeaf_no1_poly)).congr fun _ ↦ rfl

private theorem lkLeafCertificate_bounds :
    ∃ C d : ℕ, ∀ x : LKNode,
      (x.kind = 1 → LinearIndependent ℝ (realRowsOfList x.basis.length x.basis.length x.basis)) →
      lkLeafCertificate.time x ≤
        C * (if x.kind = 1 then (16 * (x.basis.length + 1)) ^ (2 * x.basis.length + 2) else 1) *
          ((LKNode.enc x).length + 1) ^ d ∧
      lkLeafCertificate.space x ≤ C * ((LKNode.enc x).length + 1) ^ d := by
  obtain ⟨Ch, dh, hCh⟩ := hkzReduceCertificate_bounds
  obtain ⟨Ct, dt, hCt⟩ := (NativeCertificate.ofPolyTime_isPolynomial lkLeaf_test1_poly).1.exists_le
  obtain ⟨Cts, dts, hCts⟩ :=
    (NativeCertificate.ofPolyTime_isPolynomial lkLeaf_test1_poly).2.exists_le
  obtain ⟨Ca, da, hCa⟩ := (NativeCertificate.ofPolyTime_isPolynomial lkLeaf_hkzArg_poly).1.exists_le
  obtain ⟨Cas, das, hCas⟩ :=
    (NativeCertificate.ofPolyTime_isPolynomial lkLeaf_hkzArg_poly).2.exists_le
  obtain ⟨Cn, dn, hCn⟩ := (NativeCertificate.ofPolyTime_isPolynomial lkLeaf_no1_poly).1.exists_le
  obtain ⟨Cns, dns, hCns⟩ :=
    (NativeCertificate.ofPolyTime_isPolynomial lkLeaf_no1_poly).2.exists_le
  obtain ⟨Cl, dl, hCl⟩ := lkLeaf_hkzArg_poly.polyBounded_length.exists_le
  let d_all : ℕ :=
    max (max (max dt dts) (max da das)) (max (max dn dns) (dh * dl + dh)) + 1
  let C_all : ℕ := Ct + Cts + Ca + Cas + Cn + Cns + Ch * (Cl + 2) ^ dh + 4
  refine ⟨C_all, d_all, fun x hli ↦ ?_⟩
  set Lx := (LKNode.enc x).length
  have hLx1 : 1 ≤ Lx + 1 := by omega
  have hlift : ∀ {k : ℕ}, k ≤ d_all → (Lx + 1) ^ k ≤ (Lx + 1) ^ d_all :=
    fun hk ↦ Nat.pow_le_pow_right hLx1 hk
  have ht_t : (NativeCertificate.ofPolyTime lkLeaf_test1_poly).time x ≤ Ct * (Lx + 1) ^ d_all :=
    (hCt x).trans (Nat.mul_le_mul_left Ct (hlift (by dsimp only [d_all]; omega)))
  have hs_t : (NativeCertificate.ofPolyTime lkLeaf_test1_poly).space x ≤ Cts * (Lx + 1) ^ d_all :=
    (hCts x).trans (Nat.mul_le_mul_left Cts (hlift (by dsimp only [d_all]; omega)))
  have ht_a : (NativeCertificate.ofPolyTime lkLeaf_hkzArg_poly).time x ≤ Ca * (Lx + 1) ^ d_all :=
    (hCa x).trans (Nat.mul_le_mul_left Ca (hlift (by dsimp only [d_all]; omega)))
  have hs_a : (NativeCertificate.ofPolyTime lkLeaf_hkzArg_poly).space x ≤ Cas * (Lx + 1) ^ d_all :=
    (hCas x).trans (Nat.mul_le_mul_left Cas (hlift (by dsimp only [d_all]; omega)))
  have ht_n : (NativeCertificate.ofPolyTime lkLeaf_no1_poly).time x ≤ Cn * (Lx + 1) ^ d_all :=
    (hCn x).trans (Nat.mul_le_mul_left Cn (hlift (by dsimp only [d_all]; omega)))
  have hs_n : (NativeCertificate.ofPolyTime lkLeaf_no1_poly).space x ≤ Cns * (Lx + 1) ^ d_all :=
    (hCns x).trans (Nat.mul_le_mul_left Cns (hlift (by dsimp only [d_all]; omega)))
  have harg_pow : ((encHKZIn (x.basis.length, x.basis.length, x.basis)).length + 1) ^ dh ≤
      (Cl + 2) ^ dh * (Lx + 1) ^ d_all := by
    have h1 : (encHKZIn (x.basis.length, x.basis.length, x.basis)).length + 1 ≤
        (Cl + 2) * (Lx + 1) ^ dl := by
      have h0 := hCl x
      have hpow1 : 1 ≤ (Lx + 1) ^ dl := Nat.one_le_pow dl (Lx + 1) hLx1
      nlinarith
    calc ((encHKZIn (x.basis.length, x.basis.length, x.basis)).length + 1) ^ dh
        ≤ ((Cl + 2) * (Lx + 1) ^ dl) ^ dh := Nat.pow_le_pow_left h1 dh
      _ = (Cl + 2) ^ dh * (Lx + 1) ^ (dl * dh) := by rw [mul_pow, ← pow_mul]
      _ ≤ (Cl + 2) ^ dh * (Lx + 1) ^ d_all :=
          Nat.mul_le_mul_left _ (hlift (by dsimp only [d_all]; rw [mul_comm]; omega))
  change (NativeCertificate.ofPolyTime lkLeaf_test1_poly).time x +
      (if decide (x.kind = 1) then
        (NativeCertificate.ofPolyTime lkLeaf_hkzArg_poly).time x +
          hkzReduceCertificate.time (x.basis.length, x.basis.length, x.basis)
       else (NativeCertificate.ofPolyTime lkLeaf_no1_poly).time x) ≤ _ ∧
    (NativeCertificate.ofPolyTime lkLeaf_test1_poly).space x +
      (if decide (x.kind = 1) then
        (NativeCertificate.ofPolyTime lkLeaf_hkzArg_poly).space x +
          hkzReduceCertificate.space (x.basis.length, x.basis.length, x.basis)
       else (NativeCertificate.ofPolyTime lkLeaf_no1_poly).space x) ≤ _
  by_cases hk1 : x.kind = 1
  · simp only [hk1, decide_true, ↓reduceIte]
    obtain ⟨hhT, hhS⟩ := hCh x.basis.length x.basis.length x.basis (hli hk1)
    set Fk := (16 * (x.basis.length + 1)) ^ (2 * x.basis.length + 2)
    have hFk1 : 1 ≤ Fk := Nat.one_le_pow _ _ (by positivity)
    have hhT' : hkzReduceCertificate.time (x.basis.length, x.basis.length, x.basis) ≤
        Ch * (Cl + 2) ^ dh * Fk * (Lx + 1) ^ d_all :=
      hhT.trans ((Nat.mul_le_mul_left (Ch * Fk) harg_pow).trans_eq (by ring))
    have hhS' : hkzReduceCertificate.space (x.basis.length, x.basis.length, x.basis) ≤
        Ch * (Cl + 2) ^ dh * (Lx + 1) ^ d_all :=
      hhS.trans ((Nat.mul_le_mul_left Ch harg_pow).trans_eq (by ring))
    constructor
    · have h1 : (Ct + Ca) * (Lx + 1) ^ d_all ≤ (Ct + Ca) * Fk * (Lx + 1) ^ d_all := by
        calc (Ct + Ca) * (Lx + 1) ^ d_all = (Ct + Ca) * 1 * (Lx + 1) ^ d_all := by ring
          _ ≤ (Ct + Ca) * Fk * (Lx + 1) ^ d_all :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hFk1)
      have h2 : (Ct + Ca + Ch * (Cl + 2) ^ dh) * Fk * (Lx + 1) ^ d_all ≤
          C_all * Fk * (Lx + 1) ^ d_all :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_all]; omega))
      have hexp : (Ct + Ca + Ch * (Cl + 2) ^ dh) * Fk * (Lx + 1) ^ d_all =
          (Ct + Ca) * Fk * (Lx + 1) ^ d_all + Ch * (Cl + 2) ^ dh * Fk * (Lx + 1) ^ d_all := by
        ring
      have hsum : Ct * (Lx + 1) ^ d_all + Ca * (Lx + 1) ^ d_all =
          (Ct + Ca) * (Lx + 1) ^ d_all := by ring
      omega
    · have h2 : (Cts + Cas + Ch * (Cl + 2) ^ dh) * (Lx + 1) ^ d_all ≤
          C_all * (Lx + 1) ^ d_all :=
        Nat.mul_le_mul_right _ (by dsimp only [C_all]; omega)
      have hexp : (Cts + Cas + Ch * (Cl + 2) ^ dh) * (Lx + 1) ^ d_all =
          Cts * (Lx + 1) ^ d_all + Cas * (Lx + 1) ^ d_all +
            Ch * (Cl + 2) ^ dh * (Lx + 1) ^ d_all := by ring
      omega
  · simp only [hk1, decide_false, Bool.false_eq_true, ↓reduceIte, mul_one]
    constructor
    · have h2 : (Ct + Cn) * (Lx + 1) ^ d_all ≤ C_all * (Lx + 1) ^ d_all :=
        Nat.mul_le_mul_right _ (by dsimp only [C_all]; omega)
      have hexp : (Ct + Cn) * (Lx + 1) ^ d_all =
          Ct * (Lx + 1) ^ d_all + Cn * (Lx + 1) ^ d_all := by ring
      omega
    · have h2 : (Cts + Cns) * (Lx + 1) ^ d_all ≤ C_all * (Lx + 1) ^ d_all :=
        Nat.mul_le_mul_right _ (by dsimp only [C_all]; omega)
      have hexp : (Cts + Cns) * (Lx + 1) ^ d_all =
          Cts * (Lx + 1) ^ d_all + Cns * (Lx + 1) ^ d_all := by ring
      omega

private theorem lenstraFeas_post_poly :
    ComputableInPolyTime
      (fun o : Option (List (List ℤ) ⊕ Option (List ℤ)) ↦
        o.elim none (fun y ↦ y.elim (fun _ ↦ none) id))
      (encOption encLKVal) (encOption encIntRow) := by
  let encIn := encOption encLKVal
  have hsum := (sumElim (const (none : Option (List ℤ)))
    (id' (encIn := encOption encIntRow))).comp (snd encIn encLKVal)
  exact optionElimWithInput (id' (encIn := encIn)) (const none) hsum

/-- Native multi-tape Turing-machine certificate for `lenstraFeas`. -/
noncomputable def lenstraFeasCertificate :
    NativeCertificate lenstraFeas IntLPIneq.enc (encOption encIntRow) :=
  let cRun := lkScheme.certificate lkScheme_polyTime lkLeafCertificate
    (NativeCertificate.ofPolyTime
      (lkFuel_poly.comp (IntLPIneq.enc_numCols_polyTime (id' (encIn := IntLPIneq.enc)))))
    (NativeCertificate.ofPolyTime lkRoot_poly)
  ((NativeCertificate.ofPolyTime lenstraFeas_post_poly).comp cRun).congr fun _ ↦ rfl

private lemma length_encList_le_of_forall_lk {α : Type} (encA : α ↪ List Bool)
    (l : List α) (B : ℕ) (hB : ∀ x ∈ l, (encA x).length ≤ B) :
    (encList encA l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons hd tl ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have hhd := hB hd (List.mem_cons_self ..)
    have htl := ih fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)
    have : (tl.length + 1) * (2 * B + 1) = (2 * B + 1) + tl.length * (2 * B + 1) := by ring
    omega

private lemma length_encNat_le_of_lt_two_pow {x k : ℕ} (h : x < 2 ^ k) :
    (encNat x).length ≤ k := by
  have hsz : x.size ≤ k := Nat.size_le.mpr h
  have hlen : (encNat x).length = x.size := length_encNat_eq_size_lk x
  omega

private lemma length_encIntBin_le_of_abs_lt_two_pow {z : ℤ} {k : ℕ}
    (h : z.natAbs < 2 ^ k) : (encIntBin z).length ≤ k + 1 := by
  have hsz : z.natAbs.size ≤ k := Nat.size_le.mpr h
  have hlen := length_encIntBin z
  omega

private lemma lkHkzInputOf_length_le (P_orig : IntLPIneq) (xp : LKNode)
    (hxp : IsValidSolveNode P_orig xp) :
    (lkHkzInputOf xp).length ≤ P_orig.numCols := by
  rw [lkHkzInputOf_eq]
  set Py := restrictToSubLattice xp.prog xp.origin xp.basis
  rcases hah : affineHullReduce Py with _ | res
  · simp
  · rw [Option.elim_some, scaledColBasis_length]
    have hspec := (affineHullReduce_spec Py).1 res hah
    have hle1 : res.reduced.numCols ≤ Py.numCols := hspec.2.1
    have hPy_cols : Py.numCols = xp.basis.length := rfl
    have hxp_len : xp.basis.length ≤ P_orig.numCols := hxp.2.2.2.2.1
    omega

private lemma linearIndependent_realRowsOfList_congr {d₁ d₂ : ℕ} {B₁ B₂ : List (List ℤ)}
    (hB : B₁ = B₂) (hd : d₁ = d₂) (h : LinearIndependent ℝ (realRowsOfList d₂ d₂ B₂)) :
    LinearIndependent ℝ (realRowsOfList d₁ d₁ B₁) := by
  subst hB; subst hd; exact h

private lemma lkHkzInputOf_linearIndependent (P_orig : IntLPIneq) (x : LKNode)
    (hvalid : IsValidSolveNode P_orig x) :
    LinearIndependent ℝ
      (realRowsOfList (lkHkzInputOf x).length (lkHkzInputOf x).length (lkHkzInputOf x)) := by
  set B_box := boxBoundOfLP P_orig
  set n := P_orig.numCols
  have ⟨_, hprog, _, _, _, _, hBli, _, _⟩ := hvalid
  set Py := restrictToSubLattice x.prog x.origin x.basis
  rcases hah : affineHullReduce Py with _ | res
  · have hB : lkHkzInputOf x = [] := by rw [lkHkzInputOf_eq, hah]; rfl
    exact linearIndependent_realRowsOfList_congr (d₂ := 0) hB (by rw [hB]; rfl)
      linearIndependent_empty_type
  · set d' := res.reduced.numCols
    have hB : lkHkzInputOf x = scaledColBasis d' (simplexRound res.reduced).linMap := by
      rw [lkHkzInputOf_eq, hah]; rfl
    by_cases hd'0 : d' = 0
    · have hlen0 : (lkHkzInputOf x).length = 0 := by rw [hB, scaledColBasis_length, hd'0]
      exact linearIndependent_realRowsOfList_congr rfl hlen0 linearIndependent_empty_type
    · have hd'1 : 1 ≤ d' := by omega
      have hspec := (affineHullReduce_spec Py).1 res hah
      obtain ⟨_, hd'_le_Py, _, _, _, _, hK_inj, _, _, hbijR, hstrict⟩ := hspec
      have hPy_bdd : ∃ M : ℝ, ∀ y : Fin Py.numCols → ℝ,
          Py.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ (fun i ↦ (Py.toRhs i : ℝ)) →
          ∀ j : Fin Py.numCols, |y j| ≤ M := by
        obtain ⟨M, hM⟩ :=
          exists_bound_of_linearIndependent_box x.basis.length n B_box x.origin x.basis hBli
        refine ⟨M, fun y hy j ↦ hM y (fun k ↦ ?_) j⟩
        have hreal := (restrictToSubLattice_real_iff x.prog x.origin x.basis y).mp hy
        rw [hprog] at hreal
        exact ((addBoxBounds_real_iff P_orig B_box _).mp hreal).2 k
      have hred_bdd : ∃ M : ℝ, ∀ w : Fin d' → ℝ,
          res.reduced.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ w ≤ (fun i ↦ (res.reduced.toRhs i : ℝ)) →
          ∀ j : Fin d', |w j| ≤ M := by
        obtain ⟨M₁, hM₁⟩ := hPy_bdd
        set KR := (listToIntMat Py.numCols d' res.basis).map (Int.cast : ℤ → ℝ)
        have hker : LinearMap.ker (Matrix.mulVecLin KR) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro w hw
          exact hK_inj w (by simpa [KR, Matrix.mulVecLin_apply] using hw)
        obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin KR) hker
        set M₀ : ℝ := ∑ s : Fin Py.numCols, |(res.origin.getD s.val 0 : ℝ)|
        set Cg : ℝ := ∑ j : Fin d', ∑ s : Fin Py.numCols, |g (Pi.single s 1) j|
        refine ⟨Cg * (M₁ + M₀ + 1), fun w hw j ↦ ?_⟩
        set y : Fin Py.numCols → ℝ :=
          (fun s ↦ (res.origin.getD s.val 0 : ℝ)) + KR *ᵥ w
        have hy_feas : Py.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ (fun i ↦ (Py.toRhs i : ℝ)) :=
          (hbijR y).mpr ⟨w, rfl, hw⟩
        have hy_bd : ∀ s : Fin Py.numCols, |y s| ≤ M₁ := hM₁ y hy_feas
        have hKRw_bd : ∀ s : Fin Py.numCols, |(KR *ᵥ w) s| ≤ M₁ + M₀ := fun s ↦ by
          have h1 : (KR *ᵥ w) s = y s - (res.origin.getD s.val 0 : ℝ) := by simp [y]
          have h2 : |(res.origin.getD s.val 0 : ℝ)| ≤ M₀ :=
            Finset.single_le_sum (f := fun t : Fin Py.numCols ↦ |(res.origin.getD t.val 0 : ℝ)|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
          rw [h1]; exact (abs_sub _ _).trans (add_le_add (hy_bd s) h2)
        have hdecomp : KR *ᵥ w = ∑ s : Fin Py.numCols, (KR *ᵥ w) s • Pi.single s (1 : ℝ) := by
          ext s; simp [Finset.sum_apply, Pi.single_apply]
        have hgw : w = g (KR *ᵥ w) := by
          have h1 := LinearMap.congr_fun hg w
          simpa [LinearMap.comp_apply, Matrix.mulVecLin_apply] using h1.symm
        have hwj : w j = ∑ s : Fin Py.numCols, (KR *ᵥ w) s * g (Pi.single s 1) j := by
          conv_lhs => rw [hgw, hdecomp]
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
        have hPy_pos : 0 < Py.numCols := by omega
        have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (hy_bd ⟨0, hPy_pos⟩)
        have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hCg_row : ∑ s : Fin Py.numCols, |g (Pi.single s 1) j| ≤ Cg :=
          Finset.single_le_sum
            (f := fun j' : Fin d' ↦ ∑ s : Fin Py.numCols, |g (Pi.single s 1) j'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
        calc |w j|
            = |∑ s : Fin Py.numCols, (KR *ᵥ w) s * g (Pi.single s 1) j| := by rw [hwj]
          _ ≤ ∑ s : Fin Py.numCols, |(KR *ᵥ w) s * g (Pi.single s 1) j| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : Fin Py.numCols, (M₁ + M₀ + 1) * |g (Pi.single s 1) j| := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right ((hKRw_bd s).trans (by linarith)) (abs_nonneg _)
          _ = (∑ s : Fin Py.numCols, |g (Pi.single s 1) j|) * (M₁ + M₀ + 1) := by
                rw [← Finset.mul_sum, mul_comm]
          _ ≤ Cg * (M₁ + M₀ + 1) := mul_le_mul_of_nonneg_right hCg_row (by linarith)
      have hsr := simplexRound_spec res.reduced hd'1
        (fun j ↦ res.interior.getD j.val 0) hstrict hred_bdd
      obtain ⟨hLlen, _, _, _, hLli⟩ := scaledColBasis_spec d' (simplexRound res.reduced).linMap
        (simplexRound res.reduced).invLinMap hsr.1 hsr.2.1
      exact linearIndependent_realRowsOfList_congr hB (by rw [hB]; exact hLlen) hLli

private lemma isValidSolveNode_enc_le (P : IntLPIneq) (x : LKNode)
    (hx : IsValidSolveNode P x) :
    (LKNode.enc x).length ≤
      2 * (IntLPIneq.enc (addBoxBounds P (boxBoundOfLP P))).length +
        2 * boxBitsOfLP P +
        20 * ((IntLPIneq.enc P).length + 1) ^ 2 *
          (2 * (IntLPIneq.enc P).length + boxBitsOfLP P + 10) + 20 := by
  set L := (IntLPIneq.enc P).length
  set n := P.numCols
  set B_bits := boxBitsOfLP P
  set B_box := boxBoundOfLP P
  have hn_le : n ≤ L := numCols_le_enc_length P
  have hB_eq : B_box = 2 ^ B_bits := twoPowUnary_eq B_bits
  have hB_lt : B_box < 2 ^ (B_bits + 1) := by
    rw [hB_eq]; exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have hB_enc : (encNat B_box).length ≤ B_bits + 1 := length_encNat_le_of_lt_two_pow hB_lt
  obtain ⟨hk0, hprog, hbox, horig_len, hbas_len, hbas_rlen, _, horig_bd, hbas_bd⟩ := hx
  have horig_ent : ∀ z ∈ x.origin, (encIntBin z).length ≤ 2 * L + B_bits + 4 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hkn : k < n := by omega
    have hbd := horig_bd ⟨k, hkn⟩
    rw [List.getD_eq_getElem _ _ hk] at hbd
    have hnat : x.origin[k].natAbs ≤ 2 ^ n * (n * B_box + 1) := by
      have : (x.origin[k].natAbs : ℤ) ≤ ((2 ^ n * (n * B_box + 1) : ℕ) : ℤ) := by
        simpa [Int.natCast_natAbs] using hbd
      exact_mod_cast this
    have hlt : x.origin[k].natAbs < 2 ^ (2 * L + B_bits + 3) := by
      have h1 : n * B_box + 1 < 2 ^ (L + B_bits + 3) := by
        have hn2 : n + 1 ≤ 2 ^ (L + 1) := (by omega : n + 1 ≤ L + 1).trans
          (le_of_lt Nat.lt_two_pow_self)
        have hnb : n * B_box ≤ 2 ^ (L + 1) * 2 ^ B_bits :=
          Nat.mul_le_mul (by omega) (by rw [hB_eq])
        rw [← pow_add] at hnb
        have hp1 : 1 ≤ 2 ^ (L + 1 + B_bits) := Nat.one_le_two_pow
        have hp2 : 2 * 2 ^ (L + 1 + B_bits) < 2 ^ (L + B_bits + 3) := by
          have : 2 * 2 ^ (L + 1 + B_bits) = 2 ^ (L + B_bits + 2) := by
            rw [show L + B_bits + 2 = (L + 1 + B_bits) + 1 by omega, pow_succ]; ring
          rw [this]
          exact Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      calc x.origin[k].natAbs ≤ 2 ^ n * (n * B_box + 1) := hnat
        _ < 2 ^ n * 2 ^ (L + B_bits + 3) := Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos n)
        _ = 2 ^ (n + (L + B_bits + 3)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (2 * L + B_bits + 3) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact length_encIntBin_le_of_abs_lt_two_pow hlt
  have horig_enc : (encList encIntBin x.origin).length ≤
      (L + 1) * (2 * (2 * L + B_bits + 4) + 1) := by
    have h1 := length_encList_le_of_forall_lk encIntBin x.origin (2 * L + B_bits + 4) horig_ent
    rw [horig_len] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  have hbas_ent : ∀ r ∈ x.basis, ∀ z ∈ r, (encIntBin z).length ≤ 2 * L + B_bits + 8 := by
    intro r hr z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hkn : k < n := by have := hbas_rlen x.basis[i] (List.getElem_mem hi); omega
    have hbd := hbas_bd ⟨i, hi⟩ ⟨k, hkn⟩
    have hget : intRowsOfList x.basis.length n x.basis ⟨i, hi⟩ ⟨k, hkn⟩ = x.basis[i][k] := by
      rw [intRowsOfList_apply, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk]
    rw [hget] at hbd
    have hnat : x.basis[i][k].natAbs ≤ 2 ^ (n + 2) * (n + 1) * (B_box + 1) := by
      have : (x.basis[i][k].natAbs : ℤ) ≤
          ((2 ^ (n + 2) * (n + 1) * (B_box + 1) : ℕ) : ℤ) := by
        simpa [Int.natCast_natAbs] using hbd
      exact_mod_cast this
    have hlt : x.basis[i][k].natAbs < 2 ^ (2 * L + B_bits + 7) := by
      have hn2 : n + 1 ≤ 2 ^ (L + 1) := (by omega : n + 1 ≤ L + 1).trans
        (le_of_lt Nat.lt_two_pow_self)
      have hB2 : B_box + 1 < 2 ^ (B_bits + 2) := by
        have h1 : 1 ≤ 2 ^ B_bits := Nat.one_le_two_pow
        have h2 : 2 ^ (B_bits + 2) = 4 * 2 ^ B_bits := by rw [pow_add]; ring
        omega
      calc x.basis[i][k].natAbs ≤ 2 ^ (n + 2) * (n + 1) * (B_box + 1) := hnat
        _ < 2 ^ (n + 2) * (2 ^ (L + 1)) * 2 ^ (B_bits + 2) := by
            have ha := Nat.mul_le_mul_left (2 ^ (n + 2)) hn2
            have hb : 0 < 2 ^ (n + 2) * (n + 1) := by positivity
            exact (Nat.mul_lt_mul_of_pos_left hB2 hb).trans_le
              (Nat.mul_le_mul_right _ ha)
        _ = 2 ^ ((n + 2) + (L + 1) + (B_bits + 2)) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (2 * L + B_bits + 7) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact length_encIntBin_le_of_abs_lt_two_pow hlt
  have hbas_row_enc : ∀ r ∈ x.basis,
      (encList encIntBin r).length ≤ (L + 1) * (2 * (2 * L + B_bits + 8) + 1) := by
    intro r hr
    have h1 := length_encList_le_of_forall_lk encIntBin r (2 * L + B_bits + 8) (hbas_ent r hr)
    rw [hbas_rlen r hr] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  have hbas_enc : (encList (encList encIntBin) x.basis).length ≤
      (L + 1) * (2 * ((L + 1) * (2 * (2 * L + B_bits + 8) + 1)) + 1) := by
    have h1 := length_encList_le_of_forall_lk (encList encIntBin) x.basis
      ((L + 1) * (2 * (2 * L + B_bits + 8) + 1)) hbas_row_enc
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  rw [length_lkNode_enc, hk0, hprog, hbox]
  have h1 : (L + 1) ≤ (L + 1) ^ 2 := by nlinarith
  have h2 : 2 * ((L + 1) * (2 * (2 * L + B_bits + 4) + 1)) +
      (L + 1) * (2 * ((L + 1) * (2 * (2 * L + B_bits + 8) + 1)) + 1) ≤
      20 * (L + 1) ^ 2 * (2 * L + B_bits + 10) := by nlinarith
  dsimp only [B_box, B_bits, n, L] at hB_enc horig_enc hbas_enc h2 ⊢
  omega

/-- **Factored-time and polynomial-space certificate for `lenstraFeas`**:
runs in `O(lkTimeFactor P.numCols * poly(I))` time (`= n ^ O(n) * poly(I)`) and polynomial space. -/
theorem lenstraFeasCertificate_factorTimePolySpace :
    lenstraFeasCertificate.FactorTimePolySpace (fun P ↦ lkTimeFactor P.numCols) := by
  have hfuel_poly : ComputableInPolyTime (fun P : IntLPIneq ↦ lkFuel P.numCols)
      IntLPIneq.enc encNat :=
    lkFuel_poly.comp (IntLPIneq.enc_numCols_polyTime (id' (encIn := IntLPIneq.enc)))
  let cFuel := NativeCertificate.ofPolyTime hfuel_poly
  let cRoot := NativeCertificate.ofPolyTime lkRoot_poly
  let cRun := lkScheme.certificate lkScheme_polyTime lkLeafCertificate cFuel cRoot
  obtain ⟨K_sch, hK_sch⟩ := Scheme.certificate_le lkScheme_polyTime lkLeafCertificate
  obtain ⟨C_lf, d_lf, hC_lf⟩ := lkLeafCertificate_bounds
  obtain ⟨C_in, d_in, hC_in⟩ := lkHkzInputOf_poly.polyBounded_length.exists_le
  obtain ⟨C_hkz, d_hkz, hC_hkz⟩ := hkzReduceCertificate_bounds
  obtain ⟨C_out, hC_out⟩ := hkzReduceCertificate.computes.length_le
  -- Polynomial-size upper bounds on all `lkInvariant P` objects.
  have hPbox_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length)
      (fun P ↦ (IntLPIneq.enc (addBoxBounds P (boxBoundOfLP P))).length) :=
    (addBoxBounds_poly.comp ((id' (encIn :=
      IntLPIneq.enc)).prod boxBoundOfLP_poly)).polyBounded_length
  have hBbits_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length) boxBitsOfLP := by
    have h := boxBitsOfLP_poly.polyBounded_length
    exact h.mono fun P ↦ by simp [encUnary_apply]
  have hfuelLen_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length)
      (fun P ↦ (encNat (lkFuel P.numCols)).length) := hfuel_poly.polyBounded_length
  let F_solve : IntLPIneq → ℕ := fun P ↦
    2 * (IntLPIneq.enc (addBoxBounds P (boxBoundOfLP P))).length +
      2 * boxBitsOfLP P +
      20 * ((IntLPIneq.enc P).length + 1) ^ 2 *
        (2 * (IntLPIneq.enc P).length + boxBitsOfLP P + 10) + 20
  have hF_solve_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length) F_solve := by
    refine (((((PolyBounded.const 2).mul hPbox_poly).add
      ((PolyBounded.const 2).mul hBbits_poly)).add
      (((PolyBounded.const 20).mul ((PolyBounded.self.add (.const 1)).pow 2)).mul
        ((((PolyBounded.const 2).mul .self).add hBbits_poly).add (.const 10)))).add (.const 20))
  let F_in : IntLPIneq → ℕ := fun P ↦ C_in * (F_solve P + 1) ^ d_in
  have hF_in_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length) F_in :=
    (PolyBounded.const C_in).mul ((hF_solve_poly.add (.const 1)).pow d_in)
  let F_hkz : IntLPIneq → ℕ := fun P ↦
    C_out * (C_hkz * (4 * (IntLPIneq.enc P).length + F_in P + 4) ^ d_hkz + 1)
  have hF_hkz_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length) F_hkz :=
    (PolyBounded.const C_out).mul
      (((PolyBounded.const C_hkz).mul
        ((((PolyBounded.const 4).mul .self).add hF_in_poly).add (.const 4) |>.pow d_hkz)).add
        (.const 1))
  let F : IntLPIneq → ℕ := fun P ↦
    4 * F_solve P + 4 * F_in P + 4 * F_hkz P +
      20 * ((IntLPIneq.enc P).length + 1) ^ 2 +
      10 * ((IntLPIneq.enc P).length + 1) * (boxBitsOfLP P + 4) + 50
  have hF_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length) F :=
    ((((((PolyBounded.const 4).mul hF_solve_poly).add
      ((PolyBounded.const 4).mul hF_in_poly)).add
      ((PolyBounded.const 4).mul hF_hkz_poly)).add
      ((PolyBounded.const 20).mul ((PolyBounded.self.add (.const 1)).pow 2))).add
      (((PolyBounded.const 10).mul (PolyBounded.self.add (.const 1))).mul
        (hBbits_poly.add (.const 4)))).add (.const 50)
  -- Per-instance certificate bounds from `Scheme.certificate_le` and `lkScheme_eval`.
  let TL : IntLPIneq → ℕ := fun P ↦
    C_lf * (16 * (P.numCols + 1)) ^ (2 * P.numCols + 2) * (F P + 1) ^ d_lf
  let SL : IntLPIneq → ℕ := fun P ↦ C_lf * (F P + 1) ^ d_lf
  have hcRun_le : ∀ P : IntLPIneq,
      cRun.time P ≤
        cFuel.time P + cRoot.time P + 2 * (IntLPIneq.enc P).length +
          (lkFuel P.numCols + 1) *
            (K_sch * ((P.numCols + 1) * (F P + 1)) ^ K_sch + TL P +
              ((encNat (lkFuel P.numCols)).length + 1) ^ 2) ∧
      cRun.space P ≤
        cFuel.space P + cRoot.space P + 2 * (IntLPIneq.enc P).length +
          K_sch * ((P.numCols + 1) * (F P + 1)) ^ K_sch + SL P +
          (encNat (lkFuel P.numCols)).length := by
    intro P
    set L := (IntLPIneq.enc P).length
    set n := P.numCols
    have hn_le : n ≤ L := numCols_le_enc_length P
    have hB_enc : (encNat (boxBoundOfLP P)).length ≤ boxBitsOfLP P + 1 := by
      have h1 : boxBoundOfLP P = 2 ^ boxBitsOfLP P := twoPowUnary_eq _
      exact length_encNat_le_of_lt_two_pow
        (by rw [h1]; exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
    have hPbox_le : (IntLPIneq.enc (addBoxBounds P (boxBoundOfLP P))).length ≤ F_solve P := by
      dsimp only [F_solve]; omega
    have hhkz_in_len : ∀ xp : LKNode, IsValidSolveNode P xp →
        (encIntMat (lkHkzInputOf xp)).length ≤ F_in P := fun xp hxp ↦ by
      have hxs : (LKNode.enc xp).length ≤ F_solve P := isValidSolveNode_enc_le P xp hxp
      exact (hC_in xp).trans
        (Nat.mul_le_mul_left C_in (Nat.pow_le_pow_left (by omega) d_in))
    have hhkz_out_len : ∀ xp : LKNode, IsValidSolveNode P xp →
        LinearIndependent ℝ
          (realRowsOfList (lkHkzInputOf xp).length (lkHkzInputOf xp).length (lkHkzInputOf xp)) →
        (encIntMat (hkzReduce (lkHkzInputOf xp).length (lkHkzInputOf xp).length
          (lkHkzInputOf xp))).length ≤ F_hkz P := by
      intro xp hxp hli
      set Lin := lkHkzInputOf xp
      have hd'_le : Lin.length ≤ n := lkHkzInputOf_length_le P xp hxp
      have hLin_len : (encIntMat Lin).length ≤ F_in P := hhkz_in_len xp hxp
      have henc_in : (encHKZIn (Lin.length, Lin.length, Lin)).length ≤ 4 * L + F_in P + 2 := by
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        change 2 * Lin.length + 1 + (2 * Lin.length + 1 + (encIntMat Lin).length) ≤ _
        omega
      have hsp := (hC_hkz Lin.length Lin.length Lin hli).2
      have hout := hC_out (Lin.length, Lin.length, Lin)
      have hsp' : hkzReduceCertificate.space (Lin.length, Lin.length, Lin) ≤
          C_hkz * (4 * (IntLPIneq.enc P).length + F_in P + 4) ^ d_hkz :=
        hsp.trans (Nat.mul_le_mul_left C_hkz
          (Nat.pow_le_pow_left (by dsimp only [L] at henc_in; omega) d_hkz))
      exact hout.trans (Nat.mul_le_mul_left C_out (by omega))
    have hroot_valid := lkRoot_valid P
    have hroot_len : (lkRoot P).basis.length = n := (identityIntMat_spec n).1
    obtain ⟨opt, N, H, heval, _, hH_le, _, _⟩ :=
      lkScheme_eval P n (lkRoot P) hroot_len hroot_valid
    have hnode_inv : ∀ x, (lkInvariant P).node x → (LKNode.enc x).length ≤ F P ∧
        (lkScheme.isLeaf x = true →
          lkLeafCertificate.time x ≤ TL P ∧ lkLeafCertificate.space x ≤ SL P) := by
      intro x hx
      have hx_len : (LKNode.enc x).length ≤ F P := by
        rcases hx with h0 | h1 | h2
        · exact (isValidSolveNode_enc_le P x h0).trans (by dsimp only [F, F_solve]; omega)
        · obtain ⟨hk1, hprog, hbox, horig, xp, hxp, hbas, _⟩ := h1
          have hbl : (encList (encList encIntBin) (lkHkzInputOf xp)).length ≤ F_in P :=
            hhkz_in_len xp hxp
          rw [length_lkNode_enc, hk1, hprog, hbox, horig, hbas, encList_nil, List.length_nil]
          dsimp only [F, F_solve] at hPbox_le ⊢
          omega
        · obtain ⟨hk2, hprog, hbox, horig, hbas⟩ := h2
          rw [length_lkNode_enc, hk2, hprog, hbox, horig, hbas, encList_nil, encList_nil,
            List.length_nil]
          dsimp only [F, F_solve] at hPbox_le ⊢
          omega
      refine ⟨hx_len, fun _ ↦ ?_⟩
      have hli_cond : x.kind = 1 →
          LinearIndependent ℝ (realRowsOfList x.basis.length x.basis.length x.basis) := by
        intro hk1
        rcases hx with h0 | h1 | h2
        · exfalso; have := h0.1; omega
        · exact h1.2.2.2.2.choose_spec.2.2
        · exfalso; have := h2.1; omega
      obtain ⟨hT_x, hS_x⟩ := hC_lf x hli_cond
      have hpow_F : ((LKNode.enc x).length + 1) ^ d_lf ≤ (F P + 1) ^ d_lf :=
        Nat.pow_le_pow_left (by omega) d_lf
      have hfac_le :
          (if x.kind = 1 then (16 * (x.basis.length + 1)) ^ (2 * x.basis.length + 2) else 1) ≤
            (16 * (n + 1)) ^ (2 * n + 2) := by
        split_ifs with hk1
        · rcases hx with h0 | h1 | h2
          · exfalso; have := h0.1; omega
          · obtain ⟨_, _, _, _, xp, hxp, hbas, _⟩ := h1
            have hd'_le : x.basis.length ≤ n := by rw [hbas]; exact lkHkzInputOf_length_le P xp hxp
            exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 (by omega)) _).trans
              (Nat.pow_le_pow_right (by positivity) (by omega))
          · exfalso; have := h2.1; omega
        · exact Nat.one_le_pow _ _ (by positivity)
      exact ⟨hT_x.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C_lf hfac_le) hpow_F),
        hS_x.trans (Nat.mul_le_mul_left C_lf hpow_F)⟩
    have hframe_inv : ∀ x a, (lkInvariant P).frame x a →
        (encPair LKNode.enc LKAcc.enc (x, a)).length ≤ F P := by
      intro x a ⟨hvalid, hhkz_eq, hidx_le, hfound⟩
      have hx_len := isValidSolveNode_enc_le P x hvalid
      have hidx_len : (encNat a.nextIdx).length ≤ 4 * (L + 1) ^ 2 + 4 * L + 1 := by
        have hlt : a.nextIdx < 2 ^ (4 * (L + 1) ^ 2 + 4 * L + 1) := by
          have hb1 : 16 * (n + 1) ^ 4 ≤ 2 ^ (4 * (L + 1) + 4) := by
            have hn2 : n + 1 ≤ 2 ^ (L + 1) := (by omega : n + 1 ≤ L + 1).trans
              (le_of_lt Nat.lt_two_pow_self)
            have h4 : (n + 1) ^ 4 ≤ 2 ^ (4 * (L + 1)) := by
              calc (n + 1) ^ 4 ≤ (2 ^ (L + 1)) ^ 4 := Nat.pow_le_pow_left hn2 4
                _ = 2 ^ (4 * (L + 1)) := by rw [← pow_mul, mul_comm]
            have h16 : 16 * 2 ^ (4 * (L + 1)) = 2 ^ (4 * (L + 1) + 4) := by
              rw [pow_add]; norm_num; ring
            exact (Nat.mul_le_mul_left 16 h4).trans_eq h16
          calc a.nextIdx ≤ (16 * (n + 1) ^ 4) ^ n := hidx_le
            _ ≤ (2 ^ (4 * (L + 1) + 4)) ^ n := Nat.pow_le_pow_left hb1 n
            _ = 2 ^ ((4 * (L + 1) + 4) * n) := (pow_mul 2 _ _).symm
            _ < 2 ^ (4 * (L + 1) ^ 2 + 4 * L + 1) := by
                refine Nat.pow_lt_pow_right (by omega) ?_
                have : (4 * (L + 1) + 4) * n ≤ (4 * (L + 1) + 4) * L :=
                  Nat.mul_le_mul_left _ hn_le
                nlinarith
        exact length_encNat_le_of_lt_two_pow hlt
      have hB_len : (encIntMat a.hkzBasis).length ≤ F_hkz P := by
        rcases hhkz_eq with hnil | hred
        · rw [hnil, encList_nil, List.length_nil]; exact Nat.zero_le _
        · rw [hred]
          exact hhkz_out_len x hvalid (lkHkzInputOf_linearIndependent P x hvalid)
      rw [length_encPair, length_lkAcc_enc, hfound, length_encOption_none_lk]
      change 2 * (LKNode.enc x).length + 1 +
          (6 + (2 * (encIntMat a.hkzBasis).length + 1 + (2 * (encNat a.nextIdx).length + 1 + 0))) ≤
        F P
      have hL_sq : (IntLPIneq.enc P).length ≤ ((IntLPIneq.enc P).length + 1) ^ 2 := by nlinarith
      dsimp only [F, F_solve, L] at hx_len hidx_len ⊢
      omega
    have hval_inv : ∀ y, (lkInvariant P).value y → (encLKVal y).length ≤ F P := by
      intro y hy
      rcases hy with ⟨B_hkz, rfl, xp, hxp, rfl, hli⟩ | ⟨opt, rfl, hopt⟩
      · have hlen := hhkz_out_len xp hxp hli
        have hsum : (encLKVal (Sum.inl (hkzReduce (lkHkzInputOf xp).length (lkHkzInputOf xp).length
            (lkHkzInputOf xp)))).length =
            (encIntMat (hkzReduce (lkHkzInputOf xp).length (lkHkzInputOf xp).length
              (lkHkzInputOf xp))).length + 1 := by
          change (encSum encIntMat (encOption encIntRow) (Sum.inl _)).length = _
          simp [encSum]
        rw [hsum]; dsimp only [F]; omega
      · cases opt with
        | none =>
          rw [length_encLKVal_inr_none_lk]; dsimp only [F]; omega
        | some sol =>
          obtain ⟨hsol_len, hsol_bd⟩ := hopt sol rfl
          have hent : ∀ z ∈ sol, (encIntBin z).length ≤ boxBitsOfLP P + 2 := by
            intro z hz
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
            have hkn : k < n := by omega
            have hbd := hsol_bd ⟨k, hkn⟩
            rw [List.getD_eq_getElem _ _ hk] at hbd
            have hnat : sol[k].natAbs ≤ boxBoundOfLP P := by
              have : (sol[k].natAbs : ℤ) ≤ (boxBoundOfLP P : ℤ) := by
                simpa [Int.natCast_natAbs] using hbd
              exact_mod_cast this
            have hlt : sol[k].natAbs < 2 ^ (boxBitsOfLP P + 1) := by
              have h1 : boxBoundOfLP P = 2 ^ boxBitsOfLP P := twoPowUnary_eq _
              have h2 : 2 ^ boxBitsOfLP P < 2 ^ (boxBitsOfLP P + 1) :=
                Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
              omega
            exact length_encIntBin_le_of_abs_lt_two_pow hlt
          have hrow : (encIntRow sol).length ≤ n * (2 * (boxBitsOfLP P + 2) + 1) := by
            have h1 := length_encList_le_of_forall_lk encIntBin sol (boxBitsOfLP P + 2) hent
            rw [hsol_len] at h1
            exact h1
          have hsum : (encLKVal (Sum.inr (some sol))).length = (encIntRow sol).length + 2 := by
            change (encSum encIntMat (encOption encIntRow) (Sum.inr (some sol))).length = _
            simp [encSum, encOption]
          rw [hsum]
          have hmul : n * (2 * (boxBitsOfLP P + 2) + 1) ≤ (L + 1) * (2 * boxBitsOfLP P + 5) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hmul2 : (L + 1) * (2 * boxBitsOfLP P + 5) ≤
              10 * (L + 1) * (boxBitsOfLP P + 4) := by nlinarith
          dsimp only [F, L, n] at hrow hmul hmul2 ⊢; omega
    have hcert := hK_sch cFuel cRoot (lkInvariant P) (F P) (TL P) (SL P)
      hnode_inv hframe_inv hval_inv P (Sum.inr opt) N H heval
    have hH_pow : ((H + 1) * (F P + 1)) ^ K_sch ≤ ((n + 1) * (F P + 1)) ^ K_sch :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) K_sch
    exact ⟨hcert.1.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.mul_le_mul_left K_sch hH_pow) _) _)) _),
      hcert.2.trans (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left K_sch hH_pow) _) _) _)⟩
  -- Package `cRun` as `FactorTimePolySpace (fun P ↦ lkTimeFactor P.numCols)` and compose `hpost`.
  have hpreT_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length)
      (fun P ↦ cFuel.time P + cRoot.time P + 2 * (IntLPIneq.enc P).length) :=
    ((NativeCertificate.ofPolyTime_isPolynomial hfuel_poly).1.add
      (NativeCertificate.ofPolyTime_isPolynomial lkRoot_poly).1).add
      ((PolyBounded.const 2).mul .self)
  have hpreS_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length)
      (fun P ↦ cFuel.space P + cRoot.space P + 2 * (IntLPIneq.enc P).length) :=
    ((NativeCertificate.ofPolyTime_isPolynomial hfuel_poly).2.add
      (NativeCertificate.ofPolyTime_isPolynomial lkRoot_poly).2).add
      ((PolyBounded.const 2).mul .self)
  have hsch_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length)
      (fun P ↦ K_sch * ((P.numCols + 1) * (F P + 1)) ^ K_sch) := by
    have hn_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length)
        (fun P ↦ P.numCols + 1) :=
      (PolyBounded.self.add (.const 1)).mono fun P ↦ by have := numCols_le_enc_length P; omega
    exact (PolyBounded.const K_sch).mul ((hn_poly.mul (hF_poly.add (.const 1))).pow K_sch)
  have hSL_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length) SL :=
    (PolyBounded.const C_lf).mul ((hF_poly.add (.const 1)).pow d_lf)
  have hrun_space : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length) cRun.space :=
    (((hpreS_poly.add hsch_poly).add hSL_poly).add hfuelLen_poly).mono fun P ↦ (hcRun_le P).2
  have hT_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length)
      (fun P ↦ (cFuel.time P + cRoot.time P + 2 * (IntLPIneq.enc P).length) +
        4 * (K_sch * ((P.numCols + 1) * (F P + 1)) ^ K_sch + SL P +
          ((encNat (lkFuel P.numCols)).length + 1) ^ 2)) :=
    hpreT_poly.add ((PolyBounded.const 4).mul
      ((hsch_poly.add hSL_poly).add ((hfuelLen_poly.add (.const 1)).pow 2)))
  have hcRun_ftps : cRun.FactorTimePolySpace (fun P ↦ lkTimeFactor P.numCols) := by
    refine NativeCertificate.FactorTimePolySpace.of_polyBounded hT_poly hrun_space fun P ↦ ?_
    have h1 := (hcRun_le P).1
    have hfac1 : 1 ≤ lkTimeFactor P.numCols := one_le_lkTimeFactor P.numCols
    have hfuel_le : lkFuel P.numCols + 1 ≤ 4 * (64 * (P.numCols + 1) ^ 4) ^ P.numCols := by
      rw [lkFuel_eq]
      have : 1 ≤ (64 * (P.numCols + 1) ^ 4) ^ P.numCols := Nat.one_le_pow _ _ (by positivity)
      omega
    have h16_1 : 1 ≤ (16 * (P.numCols + 1)) ^ (2 * P.numCols + 2) :=
      Nat.one_le_pow _ _ (by positivity)
    have hstep_le :
        K_sch * ((P.numCols + 1) * (F P + 1)) ^ K_sch + TL P +
          ((encNat (lkFuel P.numCols)).length + 1) ^ 2 ≤
        (16 * (P.numCols + 1)) ^ (2 * P.numCols + 2) *
          (K_sch * ((P.numCols + 1) * (F P + 1)) ^ K_sch + SL P +
            ((encNat (lkFuel P.numCols)).length + 1) ^ 2) := by
      set A0 := K_sch * ((P.numCols + 1) * (F P + 1)) ^ K_sch
      set B0 := ((encNat (lkFuel P.numCols)).length + 1) ^ 2
      set M0 := (16 * (P.numCols + 1)) ^ (2 * P.numCols + 2)
      have hTL_eq : TL P = M0 * SL P := by dsimp only [TL, SL, M0]; ring
      have ha : A0 ≤ M0 * A0 := Nat.le_mul_of_pos_left _ h16_1
      have hb : B0 ≤ M0 * B0 := Nat.le_mul_of_pos_left _ h16_1
      rw [hTL_eq, show M0 * (A0 + SL P + B0) = M0 * A0 + M0 * SL P + M0 * B0 by ring]
      omega
    have hprod_le :
        (lkFuel P.numCols + 1) *
          (K_sch * ((P.numCols + 1) * (F P + 1)) ^ K_sch + TL P +
            ((encNat (lkFuel P.numCols)).length + 1) ^ 2) ≤
        lkTimeFactor P.numCols *
          (4 * (K_sch * ((P.numCols + 1) * (F P + 1)) ^ K_sch + SL P +
            ((encNat (lkFuel P.numCols)).length + 1) ^ 2)) := by
      calc (lkFuel P.numCols + 1) * _
          ≤ (4 * (64 * (P.numCols + 1) ^ 4) ^ P.numCols) *
              ((16 * (P.numCols + 1)) ^ (2 * P.numCols + 2) *
                (K_sch * ((P.numCols + 1) * (F P + 1)) ^ K_sch + SL P +
                  ((encNat (lkFuel P.numCols)).length + 1) ^ 2)) :=
            Nat.mul_le_mul hfuel_le hstep_le
        _ = lkTimeFactor P.numCols *
              (4 * (K_sch * ((P.numCols + 1) * (F P + 1)) ^ K_sch + SL P +
                ((encNat (lkFuel P.numCols)).length + 1) ^ 2)) := by
            unfold lkTimeFactor; ring
    have hpre_le : cFuel.time P + cRoot.time P + 2 * (IntLPIneq.enc P).length ≤
        lkTimeFactor P.numCols * (cFuel.time P + cRoot.time P + 2 * (IntLPIneq.enc P).length) :=
      Nat.le_mul_of_pos_left _ hfac1
    nlinarith
  exact (hcRun_ftps.comp_ofPolyTime (fun P ↦ one_le_lkTimeFactor P.numCols)
    lenstraFeas_post_poly).congr fun _ ↦ rfl

private theorem intBin_toNat_poly :
    ComputableInPolyTime Int.toNat encIntBin encNat :=
  ((intBin_le' (const (0 : ℤ)) (id' (encIn := encIntBin))).ite'
    intBin_natAbs (const (0 : ℕ))).of_enc_eq fun z ↦ congrArg encNat (by
      by_cases h : (0 : ℤ) ≤ z <;> simp [h] <;> omega)

private theorem nat_size_poly_unary :
    ComputableInPolyTime Nat.size encNat encUnary :=
  (ComputableInPolyTime.encoding_length encNat).of_enc_eq fun n ↦
    congrArg encUnary (length_encNat_eq_size_lk n).symm

private theorem intDotList_lkpoly :
    ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ intDotList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encIntRow encIntRow)) encIntBin := by
  let encP := encPair encUnary (encPair encIntRow encIntRow)
  have hm : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.1) encP encUnary := fst _ _
  have hu : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.2.1) encP encIntRow :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.2.2) encP encIntRow :=
    (snd _ _).comp (snd _ _)
  exact intBin_sum.comp (mapWithInput (unary_range' hm)
    (intBin_mul'
      (listGetDWithInput (hu.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))
      (listGetDWithInput (hv.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))))

private abbrev OptState := ℤ × ℤ × List ℤ

private abbrev encOptState : OptState ↪ List Bool :=
  encPair encIntBin (encPair encIntBin encIntRow)

private abbrev OptAcc := (IntLPIneq × List ℤ) × OptState

private abbrev encOptAcc : OptAcc ↪ List Bool :=
  encPair (encPair IntLPIneq.enc encIntRow) encOptState

private abbrev OptLoopIn := ((IntLPIneq × List ℤ) × List ℚ) × List ℤ

private abbrev encOptLoopIn : OptLoopIn ↪ List Bool :=
  encPair (encPair (encPair IntLPIneq.enc encIntRow) encRatRow) encIntRow

private def optMid (st : OptState) : ℤ :=
  st.1 + (((st.2.1 - st.1 + 1).toNat / 2 : ℕ) : ℤ)

private theorem optMid_poly :
    ComputableInPolyTime optMid encOptState encIntBin := by
  unfold optMid
  have hlo := fst encIntBin (encPair encIntBin encIntRow)
  have hhi := (fst encIntBin encIntRow).comp (snd encIntBin (encPair encIntBin encIntRow))
  have hdiff := intBin_add' (intBin_sub' hhi hlo) (const (1 : ℤ))
  have hhalf := binary_div' (intBin_toNat_poly.comp hdiff) (const (2 : ℕ))
  exact intBin_add' hlo (intBin_natCast.comp hhalf)

private theorem optStep_hlt_poly :
    ComputableInPolyTime (fun q : OptAcc ↦ decide (q.2.1 < q.2.2.1)) encOptAcc encBool := by
  have hst := snd (encPair IntLPIneq.enc encIntRow) encOptState
  have hlo := (fst encIntBin (encPair encIntBin encIntRow)).comp hst
  have hhi :=
    ((fst encIntBin encIntRow).comp (snd encIntBin (encPair encIntBin encIntRow))).comp hst
  exact intBin_lt' hlo hhi

private theorem optStep_hcut_poly :
    ComputableInPolyTime (fun q : OptAcc ↦ addObjLowerBound q.1.1 q.1.2 (optMid q.2))
      encOptAcc IntLPIneq.enc := by
  have hP := (fst IntLPIneq.enc encIntRow).comp (fst (encPair IntLPIneq.enc encIntRow) encOptState)
  have hc := (snd IntLPIneq.enc encIntRow).comp (fst (encPair IntLPIneq.enc encIntRow) encOptState)
  have hmid := optMid_poly.comp (snd (encPair IntLPIneq.enc encIntRow) encOptState)
  exact addObjLowerBound_poly.comp (hP.prod (hc.prod hmid))

private theorem optStep_hnone_poly :
    ComputableInPolyTime (fun q : OptAcc ↦ (q.2.1, optMid q.2 - 1, q.2.2.2))
      encOptAcc encOptState := by
  have hst := snd (encPair IntLPIneq.enc encIntRow) encOptState
  have hlo := (fst encIntBin (encPair encIntBin encIntRow)).comp hst
  have hbest :=
    ((snd encIntBin encIntRow).comp (snd encIntBin (encPair encIntBin encIntRow))).comp hst
  have hmid := optMid_poly.comp hst
  exact hlo.prod ((intBin_sub' hmid (const (1 : ℤ))).prod hbest)

private theorem optStep_hsome_poly :
    ComputableInPolyTime (fun r : OptAcc × List ℤ ↦ (optMid r.1.2, r.1.2.2.1, r.2))
      (encPair encOptAcc encIntRow) encOptState := by
  have hst := (snd (encPair IntLPIneq.enc encIntRow) encOptState).comp (fst encOptAcc encIntRow)
  have hhi :=
    ((fst encIntBin encIntRow).comp (snd encIntBin (encPair encIntBin encIntRow))).comp hst
  exact (optMid_poly.comp hst).prod (hhi.prod (snd encOptAcc encIntRow))

private noncomputable def lenstraOptStepCertificate :
    NativeCertificate (fun q : OptAcc ↦ lenstraOptStep q.1.1 q.1.2 q.2) encOptAcc encOptState :=
  let cYes := NativeCertificate.option
    (lenstraFeasCertificate.comp (NativeCertificate.ofPolyTime optStep_hcut_poly))
    (NativeCertificate.ofPolyTime optStep_hnone_poly)
    (NativeCertificate.ofPolyTime optStep_hsome_poly)
  (NativeCertificate.branch (NativeCertificate.ofPolyTime optStep_hlt_poly) cYes
    (NativeCertificate.ofPolyTime (snd (encPair IntLPIneq.enc encIntRow) encOptState))).congr
      fun q ↦ by
        rw [lenstraOptStep_eq]; unfold optMid; rfl

private theorem lenstraOptStepCertificate_factorTimePolySpace :
    lenstraOptStepCertificate.FactorTimePolySpace (fun q : OptAcc ↦ lkTimeFactor q.1.1.numCols)
      := by
  unfold lenstraOptStepCertificate
  have hK1 : ∀ q : OptAcc, 1 ≤ lkTimeFactor q.1.1.numCols := fun q ↦ one_le_lkTimeFactor _
  have htest :=
    (NativeCertificate.FactorTimePolySpace.ofPolyTime optStep_hlt_poly).mono fun q ↦ hK1 q
  have hno := (NativeCertificate.FactorTimePolySpace.ofPolyTime
    (snd (encPair IntLPIneq.enc encIntRow) encOptState)).mono fun q ↦ hK1 q
  have hfeas : (lenstraFeasCertificate.comp
      (NativeCertificate.ofPolyTime optStep_hcut_poly)).FactorTimePolySpace
      (fun q : OptAcc ↦ lkTimeFactor q.1.1.numCols) :=
    (lenstraFeasCertificate_factorTimePolySpace.comp_polyPre optStep_hcut_poly
      (fun q ↦ one_le_lkTimeFactor _)).mono fun _ ↦ le_rfl
  have hopt_none :=
    (NativeCertificate.FactorTimePolySpace.ofPolyTime optStep_hnone_poly).mono fun q ↦ hK1 q
  have hopt_some := NativeCertificate.FactorTimePolySpace.ofPolyTime optStep_hsome_poly
  have hyes : (NativeCertificate.option
      (lenstraFeasCertificate.comp (NativeCertificate.ofPolyTime optStep_hcut_poly))
      (NativeCertificate.ofPolyTime optStep_hnone_poly)
      (NativeCertificate.ofPolyTime optStep_hsome_poly)).FactorTimePolySpace
      (fun q : OptAcc ↦ lkTimeFactor q.1.1.numCols) :=
    NativeCertificate.FactorTimePolySpace.option hK1 hfeas hopt_none hopt_some
      (fun q _ _ ↦ hK1 q)
  exact (NativeCertificate.FactorTimePolySpace.branch htest hyes (fun _ _ ↦ le_rfl) hno).congr _

private def optLo0 (q : OptLoopIn) : ℤ :=
  intDotList q.1.1.1.numCols q.1.1.2 q.2

private def optHi0 (q : OptLoopIn) : ℤ :=
  ratFloorInt (ratDotList q.1.1.1.numCols (q.1.1.2.map (Int.cast : ℤ → ℚ)) q.1.2)

private def optRounds (q : OptLoopIn) : ℕ :=
  (optHi0 q - optLo0 q).toNat.size + 1

private theorem optLo0_poly : ComputableInPolyTime optLo0 encOptLoopIn encIntBin := by
  unfold optLo0
  have hP := (fst IntLPIneq.enc encIntRow).comp
    ((fst (encPair IntLPIneq.enc encIntRow) encRatRow).comp (fst _ encIntRow))
  have hc := (snd IntLPIneq.enc encIntRow).comp
    ((fst (encPair IntLPIneq.enc encIntRow) encRatRow).comp (fst _ encIntRow))
  have hx0 := snd (encPair (encPair IntLPIneq.enc encIntRow) encRatRow) encIntRow
  exact intDotList_lkpoly.comp ((IntLPIneq.enc_numCols_polyTime hP).prod (hc.prod hx0))

private theorem optHi0_poly : ComputableInPolyTime optHi0 encOptLoopIn encIntBin := by
  unfold optHi0
  have hP := (fst IntLPIneq.enc encIntRow).comp
    ((fst (encPair IntLPIneq.enc encIntRow) encRatRow).comp (fst _ encIntRow))
  have hc := (snd IntLPIneq.enc encIntRow).comp
    ((fst (encPair IntLPIneq.enc encIntRow) encRatRow).comp (fst _ encIntRow))
  have hxOpt := (snd (encPair IntLPIneq.enc encIntRow) encRatRow).comp (fst _ encIntRow)
  have hcQ := (ComputableInPolyTime.map rat_intCast).comp hc
  exact ratFloorInt_poly.comp
    (ratDotList_poly.comp ((IntLPIneq.enc_numCols_polyTime hP).prod (hcQ.prod hxOpt)))

private theorem optRounds_poly_unary : ComputableInPolyTime optRounds encOptLoopIn encUnary := by
  unfold optRounds
  exact unary_add' (nat_size_poly_unary.comp (intBin_toNat_poly.comp
    (intBin_sub' optHi0_poly optLo0_poly))) (const (1 : ℕ))

private theorem optRounds_poly : ComputableInPolyTime optRounds encOptLoopIn encNat :=
  unary_to_binary.comp optRounds_poly_unary

private def optLoopBody (r : ℕ × OptAcc) : OptAcc :=
  (r.2.1, lenstraOptStep r.2.1.1 r.2.1.2 r.2.2)

private lemma optLoopRun_eq (P : IntLPIneq) (c : List ℤ) (st0 : OptState) (j : ℕ) :
    (IndexFold.run optLoopBody j ((P, c), st0)).2 =
      ((P, c), (IndexFold.run (fun q : ℕ × OptState ↦ lenstraOptStep P c q.2) j st0).2) := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [IndexFold.run_succ, IndexFold.run_succ]
    change optLoopBody (IndexFold.run optLoopBody k ((P, c), st0)) = _
    dsimp only [optLoopBody]
    rw [ih]
    rfl

private def lenstraOptLoop (q : OptLoopIn) : Option (List ℤ) :=
  let finalSt := (IndexFold.run
    (fun r : ℕ × OptState ↦ lenstraOptStep q.1.1.1 q.1.1.2 r.2)
    (optRounds q) (optLo0 q, optHi0 q, q.2)).2
  some finalSt.2.2

private theorem optLoopInit_poly :
    ComputableInPolyTime
      (fun q : OptLoopIn ↦ (q.1.1, (optLo0 q, optHi0 q, q.2))) encOptLoopIn encOptAcc :=
  ((fst (encPair IntLPIneq.enc encIntRow) encRatRow).comp (fst _ encIntRow)).prod
    (optLo0_poly.prod (optHi0_poly.prod
      (snd (encPair (encPair IntLPIneq.enc encIntRow) encRatRow) encIntRow)))

private noncomputable def lenstraOptLoopCertificate :
    NativeCertificate lenstraOptLoop encOptLoopIn (encOption encIntRow) :=
  let cCount := NativeCertificate.ofPolyTime optRounds_poly
  let cInit := NativeCertificate.ofPolyTime optLoopInit_poly
  let cBody : NativeCertificate optLoopBody (encPair encNat encOptAcc) encOptAcc :=
    (NativeCertificate.ofPolyTime
      ((fst (encPair IntLPIneq.enc encIntRow) encOptState).comp (snd encNat encOptAcc))).prod
      (lenstraOptStepCertificate.comp (NativeCertificate.ofPolyTime (snd encNat encOptAcc)))
  let cFold := IndexFold.certificate cCount cInit cBody
  let cOut := cFold.snd.snd.snd.snd.some
  cOut.congr fun q ↦ by
    change some ((IndexFold.run optLoopBody (optRounds q)
      (q.1.1, (optLo0 q, optHi0 q, q.2))).2.2.2.2) = lenstraOptLoop q
    rw [optLoopRun_eq]
    rfl

private theorem lenstraOptLoopCertificate_factorTimePolySpace :
    lenstraOptLoopCertificate.FactorTimePolySpace
      (fun q : OptLoopIn ↦ lkTimeFactor q.1.1.1.numCols) := by
  have hcount_poly : PolyBounded (fun q : OptLoopIn ↦ (encOptLoopIn q).length) optRounds :=
    optRounds_poly_unary.polyBounded_length.mono fun q ↦ by simp [encUnary_apply]
  have hlo_len_poly : PolyBounded (fun q : OptLoopIn ↦ (encOptLoopIn q).length)
      (fun q ↦ (encIntBin (optLo0 q)).length) := optLo0_poly.polyBounded_length
  have hhi_len_poly : PolyBounded (fun q : OptLoopIn ↦ (encOptLoopIn q).length)
      (fun q ↦ (encIntBin (optHi0 q)).length) := optHi0_poly.polyBounded_length
  obtain ⟨C_cut, d_cut, hC_cut⟩ := addObjLowerBound_poly.polyBounded_length.exists_le
  obtain ⟨C_fsp, d_fsp, hC_fsp⟩ :=
    lenstraFeasCertificate_factorTimePolySpace.space_polyBounded.exists_le
  obtain ⟨C_fout, hC_fout⟩ := lenstraFeasCertificate.computes.length_le
  let M_mid : OptLoopIn → ℕ := fun q ↦
    (encIntBin (optLo0 q)).length + (encIntBin (optHi0 q)).length + 2
  have hM_mid_poly : PolyBounded (fun q : OptLoopIn ↦ (encOptLoopIn q).length) M_mid :=
    (hlo_len_poly.add hhi_len_poly).add (.const 2)
  let L_cut : OptLoopIn → ℕ := fun q ↦
    C_cut * (4 * (encOptLoopIn q).length + M_mid q + 10) ^ d_cut
  have hL_cut_poly : PolyBounded (fun q : OptLoopIn ↦ (encOptLoopIn q).length) L_cut :=
    (PolyBounded.const C_cut).mul
      (((((PolyBounded.const 4).mul .self).add hM_mid_poly).add (.const 10)).pow d_cut)
  let L_best : OptLoopIn → ℕ := fun q ↦
    (encOptLoopIn q).length + C_fout * (C_fsp * (L_cut q + 1) ^ d_fsp + 1)
  have hL_best_poly : PolyBounded (fun q : OptLoopIn ↦ (encOptLoopIn q).length) L_best :=
    PolyBounded.self.add ((PolyBounded.const C_fout).mul
      (((PolyBounded.const C_fsp).mul ((hL_cut_poly.add (.const 1)).pow d_fsp)).add (.const 1)))
  let B : OptLoopIn → ℕ := fun q ↦ 4 * (encOptLoopIn q).length + 8 * M_mid q + L_best q + 20
  have hB_poly : PolyBounded (fun q : OptLoopIn ↦ (encOptLoopIn q).length) B :=
    ((((PolyBounded.const 4).mul .self).add ((PolyBounded.const 8).mul hM_mid_poly)).add
      hL_best_poly).add (.const 20)
  -- Binary-search interval invariant on intermediate states.
  have hinv_bs : ∀ (q : OptLoopIn) (j : ℕ),
      let st := (IndexFold.run
        (fun r : ℕ × OptState ↦ lenstraOptStep q.1.1.1 q.1.1.2 r.2)
        j (optLo0 q, optHi0 q, q.2)).2
      optLo0 q ≤ st.1 ∧ st.2.1 ≤ optHi0 q ∧
      (st.2.2 = q.2 ∨ ∃ mid : ℤ, optLo0 q ≤ mid ∧ mid ≤ optHi0 q ∧
        lenstraFeas (addObjLowerBound q.1.1.1 q.1.1.2 mid) = some st.2.2) := by
    intro q j
    induction j with
    | zero =>
      rw [IndexFold.run_zero]
      exact ⟨le_rfl, le_rfl, Or.inl rfl⟩
    | succ k ih =>
      rw [IndexFold.run_succ]
      set st := (IndexFold.run
        (fun r : ℕ × OptState ↦ lenstraOptStep q.1.1.1 q.1.1.2 r.2)
        k (optLo0 q, optHi0 q, q.2)).2
      obtain ⟨hlo, hhi, hbest⟩ := ih
      change optLo0 q ≤ (lenstraOptStep q.1.1.1 q.1.1.2 st).1 ∧
        (lenstraOptStep q.1.1.1 q.1.1.2 st).2.1 ≤ optHi0 q ∧
        ((lenstraOptStep q.1.1.1 q.1.1.2 st).2.2 = q.2 ∨
          ∃ mid : ℤ, optLo0 q ≤ mid ∧ mid ≤ optHi0 q ∧
            lenstraFeas (addObjLowerBound q.1.1.1 q.1.1.2 mid) =
              some (lenstraOptStep q.1.1.1 q.1.1.2 st).2.2)
      rw [lenstraOptStep_eq]
      by_cases hlt : st.1 < st.2.1
      · simp only [hlt, decide_true, ↓reduceIte]
        set mid : ℤ := st.1 + (((st.2.1 - st.1 + 1).toNat / 2 : ℕ) : ℤ)
        have hmid_lo : st.1 < mid := by
          have : 1 ≤ (st.2.1 - st.1 + 1).toNat / 2 := by omega
          dsimp only [mid]; omega
        have hmid_hi : mid ≤ st.2.1 := by
          have : (st.2.1 - st.1 + 1).toNat / 2 ≤ (st.2.1 - st.1).toNat := by omega
          dsimp only [mid]; omega
        rcases hcf : lenstraFeas (addObjLowerBound q.1.1.1 q.1.1.2 mid) with _ | x'
        · simp only [Option.elim_none]
          exact ⟨hlo, by omega, hbest⟩
        · simp only [Option.elim_some]
          exact ⟨by omega, hhi, Or.inr ⟨mid, by omega, by omega, hcf⟩⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hlo, hhi, hbest⟩
  have hmid_enc_le : ∀ (q : OptLoopIn) (z : ℤ), optLo0 q ≤ z → z ≤ optHi0 q →
      (encIntBin z).length ≤ M_mid q := by
    intro q z hlo hhi
    have hnat : z.natAbs ≤ (optLo0 q).natAbs + (optHi0 q).natAbs := by omega
    have h1 : (optLo0 q).natAbs < 2 ^ (encIntBin (optLo0 q)).length := by
      have hsz := length_encIntBin (optLo0 q)
      have hlt : (optLo0 q).natAbs < 2 ^ (optLo0 q).natAbs.size := Nat.size_le.mp le_rfl
      exact hlt.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    have h2 : (optHi0 q).natAbs < 2 ^ (encIntBin (optHi0 q)).length := by
      have hsz := length_encIntBin (optHi0 q)
      have hlt : (optHi0 q).natAbs < 2 ^ (optHi0 q).natAbs.size := Nat.size_le.mp le_rfl
      exact hlt.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    have hlt : z.natAbs < 2 ^ ((encIntBin (optLo0 q)).length + (encIntBin (optHi0 q)).length +
      1) := by
      have hp1 : 2 ^ (encIntBin (optLo0 q)).length ≤
          2 ^ ((encIntBin (optLo0 q)).length + (encIntBin (optHi0 q)).length) :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have hp2 : 2 ^ (encIntBin (optHi0 q)).length ≤
          2 ^ ((encIntBin (optLo0 q)).length + (encIntBin (optHi0 q)).length) :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have h2p : 2 ^ ((encIntBin (optLo0 q)).length + (encIntBin (optHi0 q)).length + 1) =
          2 ^ ((encIntBin (optLo0 q)).length + (encIntBin (optHi0 q)).length) +
          2 ^ ((encIntBin (optLo0 q)).length + (encIntBin (optHi0 q)).length) := by
        rw [pow_succ]; ring
      omega
    exact length_encIntBin_le_of_abs_lt_two_pow hlt
  have hst_len_le : ∀ (q : OptLoopIn) (j : ℕ), j ≤ optRounds q →
      (encOptAcc (IndexFold.run optLoopBody j (q.1.1, (optLo0 q, optHi0 q, q.2))).2).length ≤
        B q := by
    intro q j _
    rw [optLoopRun_eq]
    set st := (IndexFold.run
      (fun r : ℕ × OptState ↦ lenstraOptStep q.1.1.1 q.1.1.2 r.2)
      j (optLo0 q, optHi0 q, q.2)).2
    obtain ⟨hlo, hhi, hbest⟩ := hinv_bs q j
    have hPc_le : (encPair IntLPIneq.enc encIntRow q.1.1).length ≤ (encOptLoopIn q).length := by
      have h1 := length_le_encPair_left (encPair IntLPIneq.enc encIntRow) encRatRow q.1
      have h2 := length_le_encPair_left (encPair (encPair IntLPIneq.enc encIntRow) encRatRow)
        encIntRow q
      exact h1.trans h2
    have hq2_le : (encIntRow q.2).length ≤ (encOptLoopIn q).length :=
      length_le_encPair_right _ encIntRow q
    have hlo_hi_ord : optLo0 q ≤ optHi0 q ∨ optHi0 q < optLo0 q := le_or_gt _ _
    have hst1_enc : (encIntBin st.1).length ≤ M_mid q := by
      rcases hlo_hi_ord with hord | hord
      · by_cases hle : st.1 ≤ optHi0 q
        · exact hmid_enc_le q st.1 hlo hle
        · -- Invariant: `st.1 ≤ optHi0 q` whenever `optLo0 q ≤ optHi0 q`.
          have : False := by
            have h1 : ∀ k, (IndexFold.run
                (fun r : ℕ × OptState ↦ lenstraOptStep q.1.1.1 q.1.1.2 r.2)
                k (optLo0 q, optHi0 q, q.2)).2.1 ≤ optHi0 q := by
              intro k; induction k with
              | zero => simpa using hord
              | succ m ihm =>
                rw [IndexFold.run_succ]
                set s := (IndexFold.run _ m _).2
                change (lenstraOptStep q.1.1.1 q.1.1.2 s).1 ≤ optHi0 q
                rw [lenstraOptStep_eq]
                split_ifs with hlt
                · simp only [decide_eq_true_eq] at hlt
                  have hmid_le : s.1 + (((s.2.1 - s.1 + 1).toNat / 2 : ℕ) : ℤ) ≤ s.2.1 := by
                    omega
                  have hs2 : s.2.1 ≤ optHi0 q := (hinv_bs q m).2.1
                  dsimp only
                  cases lenstraFeas _ <;> simp only [Option.elim_none, Option.elim_some] <;> omega
                · exact ihm
            exact hle (h1 j)
          exact this.elim
      · have hst_eq : st = (optLo0 q, optHi0 q, q.2) := by
          have : ∀ k, (IndexFold.run
              (fun r : ℕ × OptState ↦ lenstraOptStep q.1.1.1 q.1.1.2 r.2)
              k (optLo0 q, optHi0 q, q.2)).2 = (optLo0 q, optHi0 q, q.2) := by
            intro k; induction k with
            | zero => rfl
            | succ m ihm =>
              rw [IndexFold.run_succ]
              change lenstraOptStep q.1.1.1 q.1.1.2 _ = _
              rw [ihm, lenstraOptStep_eq]
              have hnot : ¬ (optLo0 q < optHi0 q) := by omega
              simp [hnot]
          exact this j
        rw [hst_eq]; dsimp only [M_mid]; omega
    have hst2_enc : (encIntBin st.2.1).length ≤ M_mid q := by
      rcases hlo_hi_ord with hord | hord
      · have hge : optLo0 q ≤ st.2.1 := by
          have : ∀ k, optLo0 q ≤ (IndexFold.run
              (fun r : ℕ × OptState ↦ lenstraOptStep q.1.1.1 q.1.1.2 r.2)
              k (optLo0 q, optHi0 q, q.2)).2.2.1 := by
            intro k; induction k with
            | zero => simpa using hord
            | succ m ihm =>
              rw [IndexFold.run_succ]
              set s := (IndexFold.run _ m _).2
              change optLo0 q ≤ (lenstraOptStep q.1.1.1 q.1.1.2 s).2.1
              rw [lenstraOptStep_eq]
              split_ifs with hlt
              · simp only [decide_eq_true_eq] at hlt
                have hs1 : optLo0 q ≤ s.1 := (hinv_bs q m).1
                have hmid_gt : s.1 < s.1 + (((s.2.1 - s.1 + 1).toNat / 2 : ℕ) : ℤ) := by omega
                dsimp only
                cases lenstraFeas _ <;> simp only [Option.elim_none, Option.elim_some] <;> omega
              · exact ihm
          exact this j
        exact hmid_enc_le q st.2.1 hge hhi
      · have hst_eq : st = (optLo0 q, optHi0 q, q.2) := by
          have : ∀ k, (IndexFold.run
              (fun r : ℕ × OptState ↦ lenstraOptStep q.1.1.1 q.1.1.2 r.2)
              k (optLo0 q, optHi0 q, q.2)).2 = (optLo0 q, optHi0 q, q.2) := by
            intro k; induction k with
            | zero => rfl
            | succ m ihm =>
              rw [IndexFold.run_succ]
              change lenstraOptStep q.1.1.1 q.1.1.2 _ = _
              rw [ihm, lenstraOptStep_eq]
              have hnot : ¬ (optLo0 q < optHi0 q) := by omega
              simp [hnot]
          exact this j
        rw [hst_eq]; dsimp only [M_mid]; omega
    have hbest_enc : (encIntRow st.2.2).length ≤ L_best q := by
      rcases hbest with heq | ⟨mid, hmlo, hmhi, hcf⟩
      · rw [heq]; dsimp only [L_best]; omega
      · have hm_enc := hmid_enc_le q mid hmlo hmhi
        have hP_le : (IntLPIneq.enc q.1.1.1).length ≤ (encOptLoopIn q).length :=
          (length_le_encPair_left IntLPIneq.enc encIntRow q.1.1).trans hPc_le
        have hc_le : (encIntRow q.1.1.2).length ≤ (encOptLoopIn q).length :=
          (length_le_encPair_right IntLPIneq.enc encIntRow q.1.1).trans hPc_le
        have harg_le :
            (encPair IntLPIneq.enc (encPair encIntRow encIntBin) (q.1.1.1, q.1.1.2, mid)).length ≤
              4 * (encOptLoopIn q).length + M_mid q + 2 := by
          rw [length_encPair, length_encPair]; dsimp only; omega
        have hcut_len : (IntLPIneq.enc (addObjLowerBound q.1.1.1 q.1.1.2 mid)).length ≤ L_cut q :=
          (hC_cut (q.1.1.1, q.1.1.2, mid)).trans
            (Nat.mul_le_mul_left C_cut
              (Nat.pow_le_pow_left (by omega : _ + 1 ≤ 4 * (encOptLoopIn q).length + M_mid q + 10)
                d_cut))
        have hout := hC_fout (addObjLowerBound q.1.1.1 q.1.1.2 mid)
        rw [hcf, encOption_some, List.length_cons] at hout
        have hsp : lenstraFeasCertificate.space (addObjLowerBound q.1.1.1 q.1.1.2 mid) ≤
            C_fsp * (L_cut q + 1) ^ d_fsp :=
          (hC_fsp (addObjLowerBound q.1.1.1 q.1.1.2 mid)).trans
            (Nat.mul_le_mul_left C_fsp (Nat.pow_le_pow_left (by omega) d_fsp))
        have hbound : (encIntRow st.2.2).length ≤ C_fout * (C_fsp * (L_cut q + 1) ^ d_fsp + 1) :=
          (by omega : (encIntRow st.2.2).length ≤ (encIntRow st.2.2).length + 1).trans
            (hout.trans (Nat.mul_le_mul_left C_fout (by omega)))
        dsimp only [L_best]; omega
    have hlen_acc : (encOptAcc (q.1.1, st)).length =
        2 * (encPair IntLPIneq.enc encIntRow q.1.1).length + 1 +
          (2 * (encIntBin st.1).length + 1 +
            (2 * (encIntBin st.2.1).length + 1 + (encIntRow st.2.2).length)) := by
      have h1 : (encOptAcc (q.1.1, st)).length =
          2 * (encPair IntLPIneq.enc encIntRow q.1.1).length + 1 + (encOptState st).length :=
        length_encPair (q.1.1, st)
      have h2 : (encOptState st).length =
          2 * (encIntBin st.1).length + 1 + (encPair encIntBin encIntRow st.2).length :=
        length_encPair st
      have h3 : (encPair encIntBin encIntRow st.2).length =
          2 * (encIntBin st.2.1).length + 1 + (encIntRow st.2.2).length :=
        length_encPair st.2
      omega
    rw [hlen_acc]
    dsimp only [B]
    omega
  -- Invoke `IndexFold.certificate_factorTimePolySpace_of_polyBounded`.
  unfold lenstraOptLoopCertificate
  have hbody_ftps :
      ((NativeCertificate.ofPolyTime
        ((fst (encPair IntLPIneq.enc encIntRow) encOptState).comp (snd encNat encOptAcc))).prod
        (lenstraOptStepCertificate.comp
          (NativeCertificate.ofPolyTime (snd encNat encOptAcc)))).FactorTimePolySpace
      (fun r : ℕ × OptAcc ↦ lkTimeFactor r.2.1.1.numCols) := by
    have h1 := NativeCertificate.FactorTimePolySpace.ofPolyTime
      ((fst (encPair IntLPIneq.enc encIntRow) encOptState).comp (snd encNat encOptAcc))
    have h2 := lenstraOptStepCertificate_factorTimePolySpace.comp_polyPre
      (snd encNat encOptAcc) (fun r ↦ one_le_lkTimeFactor r.2.1.1.numCols)
    exact (h1.prod h2).mono_const 2 fun r ↦ by
      have := one_le_lkTimeFactor r.2.1.1.numCols; omega
  have hfold_ftps := IndexFold.certificate_factorTimePolySpace_of_polyBounded
    (NativeCertificate.ofPolyTime_isPolynomial optRounds_poly)
    (NativeCertificate.ofPolyTime_isPolynomial optLoopInit_poly)
    hbody_ftps hcount_poly
    (fun q ↦ one_le_lkTimeFactor q.1.1.1.numCols)
    hB_poly
    (fun q j _ ↦ by
      change lkTimeFactor (IndexFold.run optLoopBody j (q.1.1, (optLo0 q, optHi0 q,
        q.2))).2.1.1.numCols ≤ _
      rw [optLoopRun_eq])
    hst_len_le
  exact hfold_ftps.snd.snd.snd.snd

/-- Native multi-tape Turing-machine certificate for `lenstraOpt`. -/
noncomputable def lenstraOptCertificate :
    NativeCertificate (fun p : IntLPIneq × List ℤ ↦ lenstraOpt p.1 p.2)
      (encPair IntLPIneq.enc encIntRow) (encOption encIntRow) :=
  let cInner : NativeCertificate
      (fun q : (IntLPIneq × List ℤ) × List ℚ ↦
        (lenstraFeas q.1.1).elim none fun x0 ↦ lenstraOptLoop (q, x0))
      (encPair (encPair IntLPIneq.enc encIntRow) encRatRow) (encOption encIntRow) :=
    NativeCertificate.option
      (lenstraFeasCertificate.comp (NativeCertificate.ofPolyTime
        ((fst IntLPIneq.enc encIntRow).comp (fst (encPair IntLPIneq.enc encIntRow) encRatRow))))
      (NativeCertificate.const none)
      lenstraOptLoopCertificate
  (NativeCertificate.option
    (NativeCertificate.ofPolyTime lpOptimize_poly)
    (NativeCertificate.const none)
    cInner).congr fun p ↦ by
      rw [lenstraOpt_eq]; unfold lenstraOptLoop optRounds optLo0 optHi0
      cases lpOptimize p.1 p.2 with
      | none => rfl
      | some xOptQ => simp only [Option.elim_some]

/-- **Factored-time and polynomial-space certificate for `lenstraOpt`**:
runs in `O(lkTimeFactor P.numCols * poly(I))` time (`= n ^ O(n) * poly(I)`) and polynomial space. -/
theorem lenstraOptCertificate_factorTimePolySpace :
    lenstraOptCertificate.FactorTimePolySpace
      (fun p : IntLPIneq × List ℤ ↦ lkTimeFactor p.1.numCols) := by
  unfold lenstraOptCertificate
  have hK1_p : ∀ p : IntLPIneq × List ℤ, 1 ≤ lkTimeFactor p.1.numCols :=
    fun _ ↦ one_le_lkTimeFactor _
  have hK1_q : ∀ q : (IntLPIneq × List ℤ) × List ℚ, 1 ≤ lkTimeFactor q.1.1.numCols :=
    fun _ ↦ one_le_lkTimeFactor _
  have hfeas_q := lenstraFeasCertificate_factorTimePolySpace.comp_polyPre
    ((fst IntLPIneq.enc encIntRow).comp (fst (encPair IntLPIneq.enc encIntRow) encRatRow))
    (fun q ↦ hK1_q q)
  have hinner : (NativeCertificate.option
      (lenstraFeasCertificate.comp (NativeCertificate.ofPolyTime
        ((fst IntLPIneq.enc encIntRow).comp (fst (encPair IntLPIneq.enc encIntRow) encRatRow))))
      (NativeCertificate.const none)
      lenstraOptLoopCertificate).FactorTimePolySpace
      (fun q : (IntLPIneq × List ℤ) × List ℚ ↦ lkTimeFactor q.1.1.numCols) :=
    NativeCertificate.FactorTimePolySpace.option hK1_q hfeas_q
      ((NativeCertificate.FactorTimePolySpace.ofIsPolynomial
        (NativeCertificate.const_isPolynomial none)).mono hK1_q)
      lenstraOptLoopCertificate_factorTimePolySpace
      (fun _ _ _ ↦ le_rfl)
  have houter := NativeCertificate.FactorTimePolySpace.option hK1_p
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime lpOptimize_poly).mono hK1_p)
    ((NativeCertificate.FactorTimePolySpace.ofIsPolynomial
      (NativeCertificate.const_isPolynomial none)).mono hK1_p)
    hinner
    (fun _ _ _ ↦ le_rfl)
  exact houter.congr _

/-- Native multi-tape Turing-machine certificate for `lenstraOptIneq` (`IneqILPInput`). -/
noncomputable def lenstraOptIneqCertificate :
    NativeCertificate lenstraOptIneq IneqILPInput.enc encIneqSolOutput :=
  (lenstraOptCertificate.comp
    (NativeCertificate.ofPolyTime
      (ineqInputToLP_poly.prod
        (IneqILPInput.enc_obj_polyTime (id' (encIn := IneqILPInput.enc)))))).congr fun _ ↦ rfl

/-- **Factored-time and polynomial-space certificate for `lenstraOptIneq`**:
runs in `O(lkTimeFactor P.numVars * poly(I))` time (`= n ^ O(n) * poly(I)`) and polynomial space. -/
theorem lenstraOptIneqCertificate_factorTimePolySpace :
    lenstraOptIneqCertificate.FactorTimePolySpace (fun P : IneqILPInput ↦ lkTimeFactor P.numVars)
      := by
  unfold lenstraOptIneqCertificate
  have h := lenstraOptCertificate_factorTimePolySpace.comp_polyPre
    (ineqInputToLP_poly.prod (IneqILPInput.enc_obj_polyTime (id' (encIn := IneqILPInput.enc))))
    (fun P ↦ one_le_lkTimeFactor (ineqInputToLP P).numCols)
  exact (h.mono fun P ↦ le_rfl).congr _

/-- **Theorem 4 (`thm:lenstra`, `main.tex:644-650`, Lenstra 1983 / Kannan 1987 / Frank–Tardos
1987)**: There exists an algorithm solving inequality-form integer linear programming
`max { cᵀ x : A x ≤ b, x ∈ ℤ^n }` in time `n ^ O(n) * poly(I)` (explicitly bounded by
`(n + 2) ^ (20 * (n + 1)) * poly(I)`) and polynomial space, returning an optimal integer vector
`x ∈ ℤ^n` iff the program is feasible and bounded above, and `none` otherwise. -/
theorem thm_lenstra :
    ∃ (solver : IneqILPInput → IneqSolOutput)
      (cert : NativeCertificate solver IneqILPInput.enc encIneqSolOutput),
      (∀ P : IneqILPInput,
        (∀ x, solver P = some x →
          x.length = P.numVars ∧
          IneqOptimal P.toMatrix P.toRhs P.toObj (listToIntVec P.numVars x)) ∧
        (solver P = none ↔
          ¬ ((∃ x : Fin P.numVars → ℤ, IneqFeasible P.toMatrix P.toRhs x) ∧
             IneqBounded P.toMatrix P.toRhs P.toObj))) ∧
      cert.FactorTimePolySpace (fun P ↦ (P.numVars + 2) ^ (20 * (P.numVars + 1))) ∧
      ComputableInPolySpace solver IneqILPInput.enc encIneqSolOutput := by
  have hftps : lenstraOptIneqCertificate.FactorTimePolySpace
      (fun P ↦ (P.numVars + 2) ^ (20 * (P.numVars + 1))) :=
    lenstraOptIneqCertificate_factorTimePolySpace.mono fun P ↦ lkTimeFactor_le_pow P.numVars
  exact ⟨lenstraOptIneq, lenstraOptIneqCertificate, lenstraOptIneq_spec, hftps,
    hftps.computableInPolySpace⟩

end LKCertificates

end Papers.arxiv_2409_03681
