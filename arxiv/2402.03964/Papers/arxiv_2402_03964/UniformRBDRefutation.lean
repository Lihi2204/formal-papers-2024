module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Subhamoy Maitra, Somjit Roy,
   "Almost Perfect Mutually Unbiased Bases that are Sparse", arXiv:2402.03964 (v2),
   https://arxiv.org/abs/2402.03964v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.IsPrimePow
public import Papers.arxiv_2402_03964.SparseRigidity

/-!
# Refutation of $6$-Class $(4, 5, 1)$-RBDs and Counterexamples to Unedited $q + 1$ in Corollary 2

Proves via off-diagonal $5 \times 5$ grid normalization, row-0 stabilizer orbit reduction, and a
certified finite branch-and-bound checker that no $6$-class uniform resolvable block design with
$(k, s, \mu) = (4, 5, 1)$ exists on $20$ points, and deduces compiling counterexamples to the
unedited $q + 1$ count in Section 5.1, Corollary 2 of `arXiv:2402.03964v2`
under standard Lean axioms.

## Main declarations

- **RBD non-existence at $(k, s, \mu, r) = (4, 5, 1, 6)$**:
  `Papers.arxiv_2402_03964.not_exists_isUniformRBD_four_five_one_six`.
- **Counterexamples to unedited $q + 1$ in Corollary 2**:
  `Papers.arxiv_2402_03964.not_exists_q_add_one_aprmub_corollary_two_counterexample`,
  `Papers.arxiv_2402_03964.not_forall_exists_q_add_one_aprmub_corollary_two`,
  `Papers.arxiv_2402_03964.not_forall_corollary_two_unedited`.

## Source correspondence

- `main.tex` (`arXiv:2402.03964v2`):
  - Section 5.1, Corollary 2 (, lines 761–764) and Corollary 3
    (, lines 768–771): `not_exists_isUniformRBD_four_five_one_six`,
    `not_exists_q_add_one_aprmub_corollary_two_counterexample`,
    `not_forall_exists_q_add_one_aprmub_corollary_two`,
    `not_forall_corollary_two_unedited`.

## Formalization Notes

- `main.tex` (`arXiv:2402.03964v2`), Section 5.1, Corollary 2
  (, lines 761–764): states $q + 1$ APMUBs and (when a real Hadamard matrix of
  order $q - e$ exists) $q + 1$ APRMUBs in dimension $d = (q - e)q$, whereas Theorem 2 yields
  $N(q) + 1 = q$ bases (matching lines 131, 757, 770, and 778; see `TruncatedMOLS.lean` and
  `README.md#formalization-notes`). At $(q, e, d) = (5, 1, 20)$, all hypotheses of Corollary 2
  hold, yet no $6$ sparse APRMUBs exist on $\mathbb{R}^{20}$.
-/

public section

namespace Papers.arxiv_2402_03964

open Finset Matrix BlockDesign
open scoped Matrix

/-! ### 1. Certified Finite Checker and Off-Diagonal Grid Normalization -/

section UniformRBDRefutation

private inductive Blk where
  | mk (p0 p1 p2 p3 prod rp cp : Nat)
  deriving DecidableEq
private def Blk.prod : Blk → Nat | .mk _ _ _ _ pr _ _ => pr
private def Blk.rp : Blk → Nat | .mk _ _ _ _ _ rp _ => rp
private def Blk.cp : Blk → Nat | .mk _ _ _ _ _ _ cp => cp
private def Blk.skProd : Blk → Nat | .mk _ _ _ _ _ rp cp => Nat.mul rp cp
private def Blk.ps : Blk → List Nat | .mk p0 p1 p2 p3 _ _ _ => [p0, p1, p2, p3]

private def cellPrimes : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
private def cellPrime (idx : Nat) : Nat := cellPrimes.getD idx 1
private def nzMod (m p : Nat) : Bool := !Nat.beq (Nat.mod m p) .zero
private def blkDisj : Blk → Nat → Bool
  | .mk p0 p1 p2 p3 _ _ _, m => nzMod m p0 && nzMod m p1 && nzMod m p2 && nzMod m p3
private def blkDisjSk : Blk → Nat → Nat → Bool
  | .mk p0 p1 p2 p3 _ rp cp, m, sk =>
    nzMod sk rp && nzMod sk cp && nzMod m p0 && nzMod m p1 && nzMod m p2 && nzMod m p3
private def blkLe1 : Blk → Nat → Bool
  | .mk p0 p1 p2 p3 _ _ _, m =>
    match nzMod m p0 with
    | true => match nzMod m p1 with
      | true => nzMod m p2 || nzMod m p3
      | false => nzMod m p2 && nzMod m p3
    | false => nzMod m p1 && nzMod m p2 && nzMod m p3

private def rowCells : Nat → List (Nat × Nat)
  | 0 => [(2, 103), (3, 107), (5, 109), (7, 113)]
  | 1 => [(11, 101), (13, 107), (17, 109), (19, 113)]
  | 2 => [(23, 101), (29, 103), (31, 109), (37, 113)]
  | 3 => [(41, 101), (43, 103), (47, 107), (53, 113)]
  | _ => [(59, 101), (61, 103), (67, 107), (71, 109)]

private def appL {α : Type} (xs ys : List α) : List α :=
  @List.rec α (fun _ ↦ List α) ys (fun x _ ih ↦ x :: ih) xs
private def filtL {α : Type} (p : α → Bool) (xs : List α) : List α :=
  @List.rec α (fun _ ↦ List α) [] (fun x _ ih ↦ cond (p x) (x :: ih) ih) xs
private def anyL {α : Type} (xs : List α) (p : α → Bool) : Bool :=
  @List.rec α (fun _ ↦ Bool) false (fun x _ ih ↦ cond (p x) true ih) xs
private def findL {α : Type} (xs : List α) (p : α → Bool) : Option α :=
  @List.rec α (fun _ ↦ Option α) none (fun x _ ih ↦ cond (p x) (some x) ih) xs
private def flatMapL {α β : Type} (xs : List α) (f : α → List β) : List β :=
  @List.rec α (fun _ ↦ List β) [] (fun x _ ih ↦ appL (f x) ih) xs
private def forceL {α : Type} (xs : List α) (k : List α → Bool) : Bool :=
  @List.rec α (fun _ ↦ List α → Bool) (fun acc ↦ k acc) (fun x _ ih acc ↦ ih (x :: acc)) xs []
private def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  @Nat.casesOn (fun _ ↦ α) n (k .zero) (fun m ↦ k (.succ m))

private def genBlocks4Rows (rp : Nat) (rA rB rC rD : List (Nat × Nat)) : List Blk :=
  flatMapL rA fun (p0, c0) ↦ flatMapL rB fun (p1, c1) ↦ cond (Nat.beq c1 c0) [] <|
    flatMapL rC fun (p2, c2) ↦ cond (Nat.beq c2 c0 || Nat.beq c2 c1) [] <|
      flatMapL rD fun (p3, c3) ↦ cond (Nat.beq c3 c0 || Nat.beq c3 c1 || Nat.beq c3 c2) []
        [Blk.mk p0 p1 p2 p3 (Nat.mul (Nat.mul p0 p1) (Nat.mul p2 p3)) rp
          (Nat.div 13710311357 (Nat.mul (Nat.mul c0 c1) (Nat.mul c2 c3)))]

private def blocksForRow0Cell (pc : Nat × Nat) : List Blk :=
  let r0 := [pc]; let r1 := rowCells 1; let r2 := rowCells 2; let r3 := rowCells 3
  let r4 := rowCells 4
  appL (genBlocks4Rows 97 r0 r1 r2 r3) <| appL (genBlocks4Rows 89 r0 r1 r2 r4) <|
    appL (genBlocks4Rows 83 r0 r1 r3 r4) (genBlocks4Rows 79 r0 r2 r3 r4)

private def blocksMissingRow0 : List Blk :=
  genBlocks4Rows 73 (rowCells 1) (rowCells 2) (rowCells 3) (rowCells 4)

private def remDisj : Blk → Nat → Nat → Bool
  | .mk p0 p1 p2 p3 _ _ _, m, p =>
    (Nat.beq p0 p || nzMod m p0) && (Nat.beq p1 p || nzMod m p1) &&
      (Nat.beq p2 p || nzMod m p2) && (Nat.beq p3 p || nzMod m p3)

private def hasDisjointTriple (p : Nat) (xs : List Blk) : Bool :=
  @List.rec Blk (fun _ ↦ Bool) false (fun b₁ rest ih ↦
    let m₁ := Nat.div b₁.prod p
    cond (anyL rest fun b₂ ↦
      remDisj b₂ m₁ p && anyL rest (fun b₃ ↦ remDisj b₃ (Nat.mul m₁ (Nat.div b₂.prod p)) p))
      true ih) xs

private inductive Cls where | mk (b0 b1 b2 b3 b4 : Blk)

private def classesCompat : Cls → Cls → Bool
  | .mk a₀ a₁ a₂ a₃ a₄, .mk b₀ b₁ b₂ b₃ b₄ =>
    let ok (a : Blk) : Bool :=
      blkLe1 a b₀.prod && blkLe1 a b₁.prod && blkLe1 a b₂.prod &&
        blkLe1 a b₃.prod && blkLe1 a b₄.prod
    ok a₀ && ok a₁ && ok a₂ && ok a₃ && ok a₄

private def hasThreeCompat (xs : List Cls) : Bool :=
  @List.rec Cls (fun _ ↦ Bool) false (fun c₁ rest ih ↦
    cond (forceL (filtL (classesCompat c₁) rest) fun compat1 ↦
      anyL compat1 fun c₂ ↦ anyL compat1 fun c₃ ↦ classesCompat c₂ c₃) true ih) xs

private def blkHasPrime : Blk → Nat → Bool
  | .mk p0 p1 p2 p3 _ _ _, p => Nat.beq p0 p || Nat.beq p1 p || Nat.beq p2 p || Nat.beq p3 p

private def anyH {α : Type} (xs : List α) (step : α → Nat × List Nat → Bool × (Nat × List Nat))
    (hs : Nat × List Nat) : Bool × (Nat × List Nat) :=
  @List.rec α (fun _ ↦ Nat × List Nat → Bool × (Nat × List Nat)) (fun hs ↦ (false, hs))
    (fun x _ ih hs ↦ match step x hs with | (true, hs') => (true, hs') | (false, hs') => ih hs')
    xs hs

private def popHint : Nat × List Nat → Nat × (Nat × List Nat)
  | (.zero, []) => (.zero, (.zero, []))
  | (.zero, c :: cs) =>
    forceNat (Nat.mod c 32) fun d ↦ forceNat (Nat.div c 32) fun q ↦ (d, (q, cs))
  | (c, cs) => forceNat (Nat.mod c 32) fun d ↦ forceNat (Nat.div c 32) fun q ↦ (d, (q, cs))

private def checkLeaf (l0 l1 l2 l3 l4 : List Blk) (b0m b1m b2m b3m code : Nat) : Bool :=
  let compat (b : Blk) : Bool :=
    blkLe1 b b0m && blkLe1 b b1m && blkLe1 b b2m && blkLe1 b b3m
  cond (Nat.ble 2 code && Nat.ble code 21)
    (let p := cellPrime (Nat.sub code 2)
     let hasP (b : Blk) : Bool := blkHasPrime b p && compat b
     hasDisjointTriple p (appL (filtL hasP l0) <| appL (filtL hasP l1) <|
       appL (filtL hasP l2) <| appL (filtL hasP l3) (filtL hasP l4)))
    (forceL (filtL compat l0) fun c0 ↦ forceL (filtL compat l1) fun c1 ↦
     forceL (filtL compat l2) fun c2 ↦ forceL (filtL compat l3) fun c3 ↦
     forceL (filtL compat l4) fun mr0 ↦
     hasThreeCompat (flatMapL c0 fun x0 ↦
       let x0m := x0.prod; let xsk0 := x0.skProd
       flatMapL c1 fun x1 ↦ cond (blkDisjSk x1 x0m xsk0)
         (forceNat (Nat.mul x0m x1.prod) fun u ↦ forceNat (Nat.mul xsk0 x1.skProd) fun xsk1 ↦
          flatMapL c2 fun x2 ↦ cond (blkDisjSk x2 u xsk1)
            (forceNat (Nat.mul u x2.prod) fun u2 ↦ forceNat (Nat.mul xsk1 x2.skProd) fun xsk2 ↦
             flatMapL c3 fun x3 ↦ cond (blkDisjSk x3 u2 xsk2)
               (match findL mr0 (fun x4 ↦ blkDisj x4 (Nat.mul u2 x3.prod)) with
                | some x4 => [Cls.mk x0 x1 x2 x3 x4] | none => []) []) []) []))

private def checkOneRep (r4m r4sk : Nat) (hints : List Nat) : Bool :=
  forceL (filtL (fun b ↦ blkLe1 b r4m) (blocksForRow0Cell (2, 103))) fun l0 ↦
  forceL (filtL (fun b ↦ blkLe1 b r4m) (blocksForRow0Cell (3, 107))) fun l1 ↦
  forceL (filtL (fun b ↦ blkLe1 b r4m) (blocksForRow0Cell (5, 109))) fun l2 ↦
  forceL (filtL (fun b ↦ blkLe1 b r4m) (blocksForRow0Cell (7, 113))) fun l3 ↦
  forceL (filtL (fun b ↦ !Nat.beq b.prod r4m && blkLe1 b r4m) blocksMissingRow0) fun l4 ↦
  forceL (filtL (fun b ↦ blkDisj b r4m) l1) fun d1 ↦
  forceL (filtL (fun b ↦ blkDisj b r4m) l2) fun d2 ↦
  forceL (filtL (fun b ↦ blkDisj b r4m) l3) fun d3 ↦
    (anyH l0 (fun b0 hs0 ↦ cond (blkDisjSk b0 r4m r4sk)
      (forceNat b0.prod fun b0m ↦ forceNat (Nat.mul r4sk b0.skProd) fun sk0 ↦
       anyH d1 (fun b1 hs1 ↦ cond (blkDisjSk b1 b0m sk0)
         (forceNat b1.prod fun b1m ↦ forceNat (Nat.mul b0m b1m) fun u01 ↦
          forceNat (Nat.mul sk0 b1.skProd) fun sk01 ↦
          anyH d2 (fun b2 hs2 ↦ cond (blkDisjSk b2 u01 sk01)
            (forceNat b2.prod fun b2m ↦ forceNat (Nat.mul u01 b2m) fun u012 ↦
             forceNat (Nat.mul sk01 b2.skProd) fun sk012 ↦
             match findL d3 (fun b3 ↦ blkDisjSk b3 u012 sk012) with
             | none => (false, hs2)
             | some b3 => let (code, hs3) := popHint hs2
               (forceNat b3.prod fun b3m ↦ checkLeaf l0 l1 l2 l3 l4 b0m b1m b2m b3m code, hs3))
            (false, hs2)) hs1) (false, hs1)) hs0) (false, hs0)) (.zero, hints)).1

private def hints0 : List Nat :=
  [77909301492091970, 84515372237231266, 265858787113472164, 221911310506495109,
   117238834400400546, 112733069068307683, 74487653419297034, 74487585973536866,
   366025400311254149, 117167330676510850, 507998738527161602, 254817421521752161,
   112805703342730403, 189226229342211138]
private def hints1 : List Nat :=
  [183631742382476354, 111571986064444494, 148761829577953412, 221916843698490565,
   74522806753244295, 146444230766792803, 296326258649797732, 183595561614776485,
   184935727672433734, 84556952921868387, 75543121162769476, 187007313979181155,
   149959302970444898, 113790766033274979, 73084768325]
private def hints2 : List Nat :=
  [74382032555280450, 111612669872703722, 146441864374978724, 75511336326466725,
   75512368156707047, 187078814685366339, 259102294566996226, 148728947377506370,
   183877069839599810, 74382278442296419, 74490920713689189, 147564428162861410,
   182468562159504516, 148836875608623170, 74454670251329604, 80047884729388259]
private def hints3 : List Nat :=
  [110417425573422402, 74418316542775426, 193763848505855047, 74419492193701954,
   185952776132725026, 82403039714154538, 292845142755550282, 146475946147455208,
   405503258869828642, 83431081976831334, 74418316438997058, 74628396174349452,
   114105265986570306, 109430106039063651, 175227735174]
private def hints4 : List Nat :=
  [74418318626394178, 40780957212608579, 40606134866939970, 74594341380820035,
   74452511867603042, 78920825346001122, 79061555360106562, 74593145196742820,
   148902535860652104, 74385365483457636, 111574188007137346, 42892364205952066,
   259030753465305154, 298436114019125314, 75580570057384996, 77970840655824969,
   75583833159896162, 110376887521449059, 207301451138]

private lemma checkRep0 : checkOneRep 912847 8249 hints0 = false := by decide
private lemma checkRep1 : checkOneRep 977647 8249 hints1 = false := by decide
private lemma checkRep2 : checkOneRep 1022411 8249 hints2 = false := by decide
private lemma checkRep3 : checkOneRep 1302899 7373 hints3 = false := by decide
private lemma checkRep4 : checkOneRep 1418651 7373 hints4 = false := by decide

private lemma appL_eq {α : Type} (xs ys : List α) : appL xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (x :: ·) ih
private lemma filtL_eq {α : Type} (p : α → Bool) (xs : List α) : filtL p xs = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change cond (p x) (x :: filtL p tail) (filtL p tail) = (x :: tail).filter p
    rw [ih, List.filter_cons]; cases p x <;> rfl
private lemma anyL_eq {α : Type} (xs : List α) (p : α → Bool) : anyL xs p = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change cond (p x) true (anyL tail p) = (x :: tail).any p
    rw [ih, List.any_cons]; cases p x <;> rfl
private lemma findL_eq {α : Type} (xs : List α) (p : α → Bool) : findL xs p = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change cond (p x) (some x) (findL tail p) = (x :: tail).find? p
    rw [ih, List.find?_cons]; cases p x <;> rfl
private lemma flatMapL_eq {α β : Type} (xs : List α) (f : α → List β) :
    flatMapL xs f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change appL (f x) (flatMapL tail f) = (x :: tail).flatMap f
    rw [appL_eq, ih, List.flatMap_cons]
private lemma forceL_eq {α : Type} (xs : List α) (k : List α → Bool) :
    forceL xs k = k xs.reverse := by
  have h : ∀ ys acc : List α, @List.rec α (fun _ ↦ List α → Bool) k
      (fun x _ ih a ↦ ih (x :: a)) ys acc = k (ys.reverseAux acc) := by
    intro ys; induction ys with
    | nil => intro _; rfl
    | cons x _ ih => intro acc; exact ih (x :: acc)
  exact h xs []
private lemma forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl
private lemma anyH_true {α : Type} {xs : List α}
    {step : α → Nat × List Nat → Bool × (Nat × List Nat)} {x : α} (hx : x ∈ xs)
    (hstep : ∀ hs, (step x hs).1 = true) (hs₀ : Nat × List Nat) : (anyH xs step hs₀).1 = true := by
  induction xs generalizing hs₀ with
  | nil => cases hx
  | cons y ys ih =>
    change (match step y hs₀ with
      | (true, hs') => (true, hs')
      | (false, hs') => anyH ys step hs').1 = true
    rcases List.mem_cons.mp hx with rfl | hmem
    · cases hsy : step x hs₀ with
      | mk b _ =>
        have hb : b = true := by simpa [hsy] using hstep hs₀
        subst hb; rfl
    · cases hsy : step y hs₀ with
      | mk b hs' =>
        cases b
        · exact ih hmem hs'
        · rfl

private def cellRow (k : Fin 20) : Fin 5 := ⟨k.1 / 4, by omega⟩
private def cellCol (k : Fin 20) : Fin 5 :=
  ⟨if k.1 % 4 < k.1 / 4 then k.1 % 4 else k.1 % 4 + 1, by split_ifs <;> omega⟩
private def mkCell (r c : Fin 5) : Fin 20 :=
  ⟨4 * r.1 + if c.1 < r.1 then c.1 else c.1 - 1, by split_ifs <;> omega⟩
private def rowElem (r : Fin 5) (t : Fin 4) : Fin 20 := ⟨4 * r.1 + t.1, by omega⟩
private def rowBlk (i : Fin 5) : Finset (Fin 20) := Finset.univ.filter fun k ↦ cellRow k = i
private def colBlk (j : Fin 5) : Finset (Fin 20) := Finset.univ.filter fun k ↦ cellCol k = j
private def rowSkipP : Fin 5 → ℕ | 0 => 73 | 1 => 79 | 2 => 83 | 3 => 89 | _ => 97
private def colSkipP : Fin 5 → ℕ | 0 => 101 | 1 => 103 | 2 => 107 | 3 => 109 | _ => 113

private lemma cellRow_ne_cellCol : ∀ k : Fin 20, cellRow k ≠ cellCol k := by decide
private lemma mkCell_row_col : ∀ k : Fin 20, mkCell (cellRow k) (cellCol k) = k := by decide
private lemma cellRow_mkCell : ∀ r c : Fin 5, r ≠ c → cellRow (mkCell r c) = r := by decide
private lemma cellCol_mkCell : ∀ r c : Fin 5, r ≠ c → cellCol (mkCell r c) = c := by decide
private lemma rowElem_div_mod : ∀ k : Fin 20, rowElem (cellRow k) ⟨k.1 % 4, by omega⟩ = k := by
  decide
private lemma card_rowBlk : ∀ i : Fin 5, #(rowBlk i) = 4 := by decide
private lemma card_colBlk : ∀ j : Fin 5, #(colBlk j) = 4 := by decide
private lemma prime_cellPrime : ∀ k : Fin 20, Nat.Prime (cellPrime k.1) := by decide
private lemma cellPrime_lt_succ : ∀ i : Fin 19, cellPrime i.1 < cellPrime (i.1 + 1) := by decide
private lemma prime_rowSkipP : ∀ i : Fin 5, Nat.Prime (rowSkipP i) := by decide
private lemma prime_colSkipP : ∀ j : Fin 5, Nat.Prime (colSkipP j) := by decide
private lemma rowSkipP_inj : ∀ i₁ i₂ : Fin 5, rowSkipP i₁ = rowSkipP i₂ ↔ i₁ = i₂ := by decide
private lemma colSkipP_inj : ∀ j₁ j₂ : Fin 5, colSkipP j₁ = colSkipP j₂ ↔ j₁ = j₂ := by decide
private lemma rowSkipP_ne_colSkipP : ∀ i j : Fin 5, rowSkipP i ≠ colSkipP j := by decide
private lemma cellPrime_inj {a b : Fin 20} (h : cellPrime a.1 = cellPrime b.1) : a = b :=
  ((Fin.strictMono_iff_lt_succ (f := fun x : Fin 20 ↦ cellPrime x.1)).mpr
    fun i ↦ cellPrime_lt_succ ⟨i.1, i.2⟩).injective h

private lemma nat_beq_eq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

private def finsetProd (S : Finset (Fin 20)) : ℕ := ∏ k ∈ S, cellPrime k.1
private lemma dvd_finsetProd_iff {k : Fin 20} {S : Finset (Fin 20)} :
    cellPrime k.1 ∣ finsetProd S ↔ k ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [finsetProd, (prime_cellPrime k).not_dvd_one]
  | @insert x T hx ih =>
    rw [finsetProd, Finset.prod_insert hx, (prime_cellPrime k).dvd_mul, ← finsetProd, ih,
      Finset.mem_insert]
    exact or_congr ⟨fun hd ↦ cellPrime_inj
      ((Nat.prime_dvd_prime_iff_eq (prime_cellPrime k) (prime_cellPrime x)).mp hd),
      fun h ↦ h ▸ dvd_rfl⟩ Iff.rfl
private lemma finsetProd_inj {S₁ S₂ : Finset (Fin 20)} (h : finsetProd S₁ = finsetProd S₂) :
    S₁ = S₂ := by ext k; rw [← dvd_finsetProd_iff, h, dvd_finsetProd_iff]
private lemma nzMod_eq_true_iff {m p : ℕ} : nzMod m p = true ↔ ¬ p ∣ m := by
  change (!Nat.beq (m % p) 0) = true ↔ ¬ p ∣ m
  rw [Bool.not_eq_true', nat_beq_eq_false_iff, Nat.dvd_iff_mod_eq_zero]
private lemma nzMod_finsetProd {k : Fin 20} {S : Finset (Fin 20)} :
    nzMod (finsetProd S) (cellPrime k.1) = true ↔ k ∉ S := by
  rw [nzMod_eq_true_iff, dvd_finsetProd_iff]

private def blkSet (b : Blk) : Finset (Fin 20) :=
  Finset.univ.filter fun k : Fin 20 ↦ !nzMod b.prod (cellPrime k.1)
private abbrev wfBlk (b : Blk) : Prop :=
  #(blkSet b) = 4 ∧ b.prod = finsetProd (blkSet b) ∧ b.ps.Nodup ∧
    (∀ p ∈ b.ps, ∃ k ∈ blkSet b, cellPrime k.1 = p) ∧ (∀ k ∈ blkSet b, cellPrime k.1 ∈ b.ps) ∧
    (∃ i : Fin 5, b.rp = rowSkipP i ∧ Disjoint (blkSet b) (rowBlk i)) ∧
    (∃ j : Fin 5, b.cp = colSkipP j ∧ Disjoint (blkSet b) (colBlk j))
private def blkList : Fin 5 → List Blk
  | 0 => blocksForRow0Cell (2, 103) | 1 => blocksForRow0Cell (3, 107)
  | 2 => blocksForRow0Cell (5, 109) | 3 => blocksForRow0Cell (7, 113) | _ => blocksMissingRow0
private lemma wfBlk_of_mem_blkList {t : Fin 5} {b : Blk} (hb : b ∈ blkList t) : wfBlk b := by
  have h : ∀ x ∈ blkList t, wfBlk x := by fin_cases t <;> decide
  exact h b hb
private lemma blkList_prod_inj {t : Fin 5} {b₁ b₂ : Blk} (h₁ : b₁ ∈ blkList t)
    (h₂ : b₂ ∈ blkList t) (heq : b₁.prod = b₂.prod) : b₁ = b₂ := by
  have h : ∀ a ∈ blkList t, ∀ b ∈ blkList t, a.prod = b.prod → a = b := by
    fin_cases t <;> decide
  exact h b₁ h₁ b₂ h₂ heq

private def colsOk (k₀ k₁ k₂ k₃ : Fin 20) : Bool :=
  decide (cellCol k₀ ≠ cellCol k₁ ∧ cellCol k₀ ≠ cellCol k₂ ∧ cellCol k₀ ≠ cellCol k₃ ∧
    cellCol k₁ ≠ cellCol k₂ ∧ cellCol k₁ ≠ cellCol k₃ ∧ cellCol k₂ ≠ cellCol k₃)
private def hasBlkProd (t : Fin 5) (k₀ k₁ k₂ k₃ : Fin 20) : Bool :=
  ((blkList t).map Blk.prod).contains (finsetProd {k₀, k₁, k₂, k₃})
private def skipRowIdx (sr : Fin 5) (u : Fin 4) : Fin 5 :=
  ⟨if u.1 < sr.1 then u.1 else u.1 + 1, by split_ifs <;> omega⟩
private lemma mem_blkList_skip (sr : Fin 5) (a b c d : Fin 4) :
    let k0 := rowElem (skipRowIdx sr 0) a; let k1 := rowElem (skipRowIdx sr 1) b
    let k2 := rowElem (skipRowIdx sr 2) c; let k3 := rowElem (skipRowIdx sr 3) d
    colsOk k0 k1 k2 k3 = true →
      hasBlkProd (if sr = 0 then 4 else ⟨a.1, by omega⟩) k0 k1 k2 k3 = true := by
  revert b c d; fin_cases sr <;> fin_cases a <;> decide

private lemma exists_mem_blkList {B : Finset (Fin 20)} (hB4 : #B = 4)
    (hrow : ∀ i : Fin 5, #(B ∩ rowBlk i) ≤ 1) (hcol : ∀ j : Fin 5, #(B ∩ colBlk j) ≤ 1) :
    (Disjoint B (rowBlk 0) → ∃ b ∈ blkList 4, blkSet b = B) ∧
      ∀ a : Fin 4, ⟨a.1, by omega⟩ ∈ B → ∃ b ∈ blkList ⟨a.1, by omega⟩, blkSet b = B := by
  let f := B.orderEmbOfFin hB4
  have hBf : B = {f 0, f 1, f 2, f 3} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> exact B.orderEmbOfFin_mem hB4 _⟩
    have hx' : x ∈ (B : Set (Fin 20)) := hx
    rw [← B.range_orderEmbOfFin hB4] at hx'
    obtain ⟨u, rfl⟩ := hx'; fin_cases u <;> simp [f]
  have hne_of : ∀ {P : Fin 20 → Fin 5}, (∀ i, #(B ∩ Finset.univ.filter (fun k ↦ P k = i)) ≤ 1) →
      ∀ {u v : Fin 4}, u ≠ v → P (f u) ≠ P (f v) := fun {P} hP {u v} huv heq ↦ by
    have hsub : ({f u, f v} : Finset (Fin 20)) ⊆ B ∩ Finset.univ.filter (fun k ↦ P k = P (f u)) :=
      fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨B.orderEmbOfFin_mem hB4 u, by simp⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_inter.mpr ⟨B.orderEmbOfFin_mem hB4 v, by simp [heq]⟩
    have := (Finset.card_pair (f.injective.ne huv) ▸ Finset.card_le_card hsub).trans (hP (P (f u)))
    omega
  have hrlt : ∀ {u v : Fin 4}, u < v → (cellRow (f u)).1 < (cellRow (f v)).1 := fun huv ↦
    lt_of_le_of_ne (Nat.div_le_div_right (f.strictMono huv).le)
      (Fin.val_ne_of_ne (hne_of hrow huv.ne))
  have hcok : colsOk (f 0) (f 1) (f 2) (f 3) = true := by
    simp only [colsOk, decide_eq_true_eq]
    exact ⟨hne_of hcol (by decide), hne_of hcol (by decide), hne_of hcol (by decide),
      hne_of hcol (by decide), hne_of hcol (by decide), hne_of hcol (by decide)⟩
  have hsr : ∃ sr : Fin 5, ∀ u : Fin 4, cellRow (f u) = skipRowIdx sr u := by
    have h01 : (cellRow (f 0)).1 < (cellRow (f 1)).1 := hrlt (by decide)
    have h12 : (cellRow (f 1)).1 < (cellRow (f 2)).1 := hrlt (by decide)
    have h23 : (cellRow (f 2)).1 < (cellRow (f 3)).1 := hrlt (by decide)
    have h35 : (cellRow (f 3)).1 < 5 := (cellRow (f 3)).2
    have hd : (cellRow (f 0)).1 = 1 ∨
        ((cellRow (f 0)).1 = 0 ∧ (cellRow (f 1)).1 = 2) ∨
        ((cellRow (f 1)).1 = 1 ∧ (cellRow (f 2)).1 = 3) ∨
        ((cellRow (f 2)).1 = 2 ∧ (cellRow (f 3)).1 = 4) ∨
        (cellRow (f 3)).1 = 3 := by omega
    rcases hd with h | h | h | h | h
    · exact ⟨0, fun u ↦ Fin.ext (by fin_cases u <;> dsimp [skipRowIdx] <;> omega)⟩
    · exact ⟨1, fun u ↦ Fin.ext (by fin_cases u <;> dsimp [skipRowIdx] <;> omega)⟩
    · exact ⟨2, fun u ↦ Fin.ext (by fin_cases u <;> dsimp [skipRowIdx] <;> omega)⟩
    · exact ⟨3, fun u ↦ Fin.ext (by fin_cases u <;> dsimp [skipRowIdx] <;> omega)⟩
    · exact ⟨4, fun u ↦ Fin.ext (by fin_cases u <;> dsimp [skipRowIdx] <;> omega)⟩
  rcases hsr with ⟨sr, hsr_eq⟩
  let t (u : Fin 4) : Fin 4 := ⟨(f u).1 % 4, by omega⟩
  have hfeq : ∀ u : Fin 4, rowElem (skipRowIdx sr u) (t u) = f u := fun u ↦
    hsr_eq u ▸ rowElem_div_mod (f u)
  have hhas := mem_blkList_skip sr (t 0) (t 1) (t 2) (t 3) (by simpa [hfeq] using hcok)
  simp only [hfeq] at hhas
  rw [hasBlkProd, List.contains_iff_exists_mem_beq] at hhas
  rcases hhas with ⟨_, hmem, hbeq⟩
  rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
  have hset : blkSet b = B := finsetProd_inj ((wfBlk_of_mem_blkList hb).2.1.symm.trans
    ((beq_iff_eq.mp hbeq).symm.trans (congrArg finsetProd hBf.symm)))
  refine ⟨fun hdisj ↦ ?_, fun a ha ↦ ?_⟩
  · have hsr0 : sr = 0 := by
      by_contra hne
      have hr0 : cellRow (f 0) = 0 := by
        rw [hsr_eq 0]; simp [skipRowIdx, Fin.pos_iff_ne_zero.mpr hne]
      exact Finset.disjoint_left.mp hdisj (B.orderEmbOfFin_mem hB4 0)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (f 0), hr0⟩)
    exact ⟨b, by simpa [hsr0] using hb, hset⟩
  · have hsrne : sr ≠ 0 := by
      rintro rfl; rw [hBf] at ha
      have ha0 : (cellRow ⟨a.1, by omega⟩).1 = 0 := by simp [cellRow]
      have hall : ∀ u : Fin 4, (cellRow (f u)).1 ≠ 0 := fun u ↦ by
        rw [hsr_eq u]; simp [skipRowIdx]
      rcases Finset.mem_insert.mp ha with h | h
      · exact hall 0 (h ▸ ha0)
      · rcases Finset.mem_insert.mp h with h | h
        · exact hall 1 (h ▸ ha0)
        · rcases Finset.mem_insert.mp h with h | h
          · exact hall 2 (h ▸ ha0)
          · exact hall 3 (Finset.mem_singleton.mp h ▸ ha0)
    have hf0 : f 0 = ⟨a.1, by omega⟩ := by
      by_contra hne
      have hr0 : cellRow (f 0) = 0 := by
        rw [hsr_eq 0]; simp [skipRowIdx, Fin.pos_iff_ne_zero.mpr hsrne]
      have hsub : ({f 0, ⟨a.1, by omega⟩} : Finset (Fin 20)) ⊆ B ∩ rowBlk 0 := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨B.orderEmbOfFin_mem hB4 0,
            Finset.mem_filter.mpr ⟨Finset.mem_univ (f 0), hr0⟩⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_inter.mpr ⟨ha, by simp [rowBlk, cellRow, Fin.ext_iff]⟩
      have := (Finset.card_pair hne ▸ Finset.card_le_card hsub).trans (hrow 0); omega
    have hta : t 0 = a := by ext; simp [t, hf0]
    exact ⟨b, by simpa [hsrne, hta] using hb, hset⟩

private lemma blkDisj_iff {b : Blk} (hb : wfBlk b) {S : Finset (Fin 20)} :
    blkDisj b (finsetProd S) = true ↔ Disjoint (blkSet b) S := by
  rcases b with ⟨p0, p1, p2, p3, pr, rp, cp⟩
  simp only [blkDisj, Bool.and_eq_true, Finset.disjoint_left]
  refine ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ k hk ↦ ?_, fun h ↦ ?_⟩
  · have hm := hb.2.2.2.2.1 k hk
    simp only [Blk.ps, List.mem_cons, List.not_mem_nil, or_false] at hm
    exact nzMod_finsetProd.mp (by rcases hm with e | e | e | e <;> rwa [e])
  · have hp : ∀ p ∈ [p0, p1, p2, p3], nzMod (finsetProd S) p = true := fun p hp ↦ by
      obtain ⟨k, hk, rfl⟩ := hb.2.2.2.1 p hp; exact nzMod_finsetProd.mpr (h hk)
    exact ⟨⟨⟨hp p0 (by simp), hp p1 (by simp)⟩, hp p2 (by simp)⟩, hp p3 (by simp)⟩

private lemma blkLe1_true {b : Blk} (hb : wfBlk b) {S : Finset (Fin 20)}
    (hle : #(blkSet b ∩ S) ≤ 1) : blkLe1 b (finsetProd S) = true := by
  rcases b with ⟨p0, p1, p2, p3, pr, rp, cp⟩
  by_contra hfalse
  rcases List.nodup_cons.mp hb.2.2.1 with ⟨hm0, hnd1⟩
  rcases List.nodup_cons.mp hnd1 with ⟨hm1, hnd2⟩
  rcases List.nodup_cons.mp hnd2 with ⟨hm2, _⟩
  have h01 : p0 ≠ p1 := fun h ↦ hm0 (by simp [h])
  have h02 : p0 ≠ p2 := fun h ↦ hm0 (by simp [h])
  have h03 : p0 ≠ p3 := fun h ↦ hm0 (by simp [h])
  have h12 : p1 ≠ p2 := fun h ↦ hm1 (by simp [h])
  have h13 : p1 ≠ p3 := fun h ↦ hm1 (by simp [h])
  have h23 : p2 ≠ p3 := fun h ↦ hm2 (by simp [h])
  have h2 : ∃ q₁ q₂ : ℕ, q₁ ≠ q₂ ∧ q₁ ∈ [p0, p1, p2, p3] ∧ q₂ ∈ [p0, p1, p2, p3] ∧
      nzMod (finsetProd S) q₁ = false ∧ nzMod (finsetProd S) q₂ = false := by
    simp only [blkLe1] at hfalse
    cases c0 : nzMod (finsetProd S) p0 <;> cases c1 : nzMod (finsetProd S) p1 <;>
      cases c2 : nzMod (finsetProd S) p2 <;> cases c3 : nzMod (finsetProd S) p3 <;>
      rw [c0, c1, c2, c3] at hfalse
    · exact ⟨p0, p1, h01, by simp, by simp, c0, c1⟩
    · exact ⟨p0, p1, h01, by simp, by simp, c0, c1⟩
    · exact ⟨p0, p1, h01, by simp, by simp, c0, c1⟩
    · exact ⟨p0, p1, h01, by simp, by simp, c0, c1⟩
    · exact ⟨p0, p2, h02, by simp, by simp, c0, c2⟩
    · exact ⟨p0, p2, h02, by simp, by simp, c0, c2⟩
    · exact ⟨p0, p3, h03, by simp, by simp, c0, c3⟩
    · exact False.elim (hfalse rfl)
    · exact ⟨p1, p2, h12, by simp, by simp, c1, c2⟩
    · exact ⟨p1, p2, h12, by simp, by simp, c1, c2⟩
    · exact ⟨p1, p3, h13, by simp, by simp, c1, c3⟩
    · exact False.elim (hfalse rfl)
    · exact ⟨p2, p3, h23, by simp, by simp, c2, c3⟩
    · exact False.elim (hfalse rfl)
    · exact False.elim (hfalse rfl)
    · exact False.elim (hfalse rfl)
  rcases h2 with ⟨q₁, q₂, hqne, hq₁, hq₂, hz₁, hz₂⟩
  obtain ⟨k₁, hk₁, rfl⟩ := hb.2.2.2.1 q₁ hq₁; obtain ⟨k₂, hk₂, rfl⟩ := hb.2.2.2.1 q₂ hq₂
  have hS₁ : k₁ ∈ S := by by_contra h; rw [nzMod_finsetProd.mpr h] at hz₁; cases hz₁
  have hS₂ : k₂ ∈ S := by by_contra h; rw [nzMod_finsetProd.mpr h] at hz₂; cases hz₂
  have hsub : ({k₁, k₂} : Finset (Fin 20)) ⊆ blkSet (.mk p0 p1 p2 p3 pr rp cp) ∩ S := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_inter.mpr ⟨hk₁, hS₁⟩
    · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hk₂, hS₂⟩
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hqne (congrArg (fun x : Fin 20 ↦ cellPrime x.1) h)
  have := (Finset.card_pair hk_ne ▸ Finset.card_le_card hsub).trans hle; omega

private lemma blkHasPrime_true {b : Blk} (hb : wfBlk b) {k : Fin 20} (hk : k ∈ blkSet b) :
    blkHasPrime b (cellPrime k.1) = true := by
  rcases b with ⟨p0, p1, p2, p3, pr, rp, cp⟩
  have hm := hb.2.2.2.2.1 k hk
  simp only [Blk.ps, List.mem_cons, List.not_mem_nil, or_false] at hm
  simp only [blkHasPrime, Bool.or_eq_true, Nat.beq_eq]
  rcases hm with h | h | h | h <;> simp [h]

private lemma remDisj_true {b : Blk} (hb : wfBlk b) {k : Fin 20} {T : Finset (Fin 20)}
    (hdisj : Disjoint ((blkSet b).erase k) T) :
    remDisj b (finsetProd T) (cellPrime k.1) = true := by
  rcases b with ⟨p0, p1, p2, p3, pr, rp, cp⟩
  have hp : ∀ q ∈ [p0, p1, p2, p3],
      (Nat.beq q (cellPrime k.1) || nzMod (finsetProd T) q) = true := fun q hq ↦ by
    obtain ⟨y, hy, rfl⟩ := hb.2.2.2.1 q hq
    by_cases hyk : y = k
    · subst hyk; simp
    · exact Bool.or_eq_true_iff.mpr (Or.inr (nzMod_finsetProd.mpr
        (Finset.disjoint_left.mp hdisj (Finset.mem_erase.mpr ⟨hyk, hy⟩))))
  simp only [remDisj, Bool.and_eq_true]
  exact ⟨⟨⟨hp p0 (by simp), hp p1 (by simp)⟩, hp p2 (by simp)⟩, hp p3 (by simp)⟩

private lemma div_prod_cellPrime {b : Blk} (hb : wfBlk b) {k : Fin 20} (hk : k ∈ blkSet b) :
    Nat.div b.prod (cellPrime k.1) = finsetProd ((blkSet b).erase k) := by
  change b.prod / cellPrime k.1 = finsetProd ((blkSet b).erase k)
  rw [hb.2.1, finsetProd, ← Finset.mul_prod_erase _ _ hk,
    Nat.mul_div_cancel_left _ (prime_cellPrime k).pos]; rfl

private lemma exists_triple_head {α : Type} {xs : List α} {P : α → List α → Bool}
    {u₀ u₁ u₂ : α} (hu₀ : u₀ ∈ xs) (hu₁ : u₁ ∈ xs) (hu₂ : u₂ ∈ xs)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hstep : ∀ x rest, x ∈ [u₀, u₁, u₂] →
      (∀ y ∈ [u₀, u₁, u₂], y ≠ x → y ∈ rest) → P x rest = true) :
    @List.rec α (fun _ ↦ Bool) false (fun x rest ih ↦ cond (P x rest) true ih) xs = true := by
  induction xs with
  | nil => cases hu₀
  | cons x rest ih =>
    dsimp only
    by_cases hx : x ∈ [u₀, u₁, u₂]
    · have hrest : ∀ y ∈ [u₀, u₁, u₂], y ≠ x → y ∈ rest := fun y hy hyx ↦ by
        have hmx : y ∈ x :: rest := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        exact (List.mem_cons.mp hmx).resolve_left hyx
      rw [hstep x rest hx hrest]; rfl
    · have hne : ∀ y ∈ [u₀, u₁, u₂], y ≠ x := fun y hy heq ↦ hx (heq ▸ hy)
      rw [ih ((List.mem_cons.mp hu₀).resolve_left (hne u₀ (by simp)))
        ((List.mem_cons.mp hu₁).resolve_left (hne u₁ (by simp)))
        ((List.mem_cons.mp hu₂).resolve_left (hne u₂ (by simp)))]
      cases P x rest <;> rfl

private lemma isPrime_rp {b : Blk} (hb : wfBlk b) : Nat.Prime b.rp := by
  rcases hb.2.2.2.2.2.1 with ⟨i, hi, _⟩; exact hi ▸ prime_rowSkipP i
private lemma isPrime_cp {b : Blk} (hb : wfBlk b) : Nat.Prime b.cp := by
  rcases hb.2.2.2.2.2.2 with ⟨j, hj, _⟩; exact hj ▸ prime_colSkipP j
private lemma rp_ne_cp {b₁ b₂ : Blk} (h₁ : wfBlk b₁) (h₂ : wfBlk b₂) : b₁.rp ≠ b₂.cp := by
  rcases h₁.2.2.2.2.2.1 with ⟨i, hi, _⟩; rcases h₂.2.2.2.2.2.2 with ⟨j, hj, _⟩
  exact hi ▸ hj ▸ rowSkipP_ne_colSkipP i j

private lemma not_dvd_foldl_skProd {bs : List Blk} {p : ℕ} (hp : Nat.Prime p)
    (hwf : ∀ a ∈ bs, wfBlk a) (hall : ∀ a ∈ bs, p ≠ a.rp ∧ p ≠ a.cp) :
    ∀ init : ℕ, ¬ p ∣ init → ¬ p ∣ bs.foldl (fun acc a ↦ Nat.mul acc a.skProd) init := by
  induction bs with
  | nil => exact fun _ h ↦ h
  | cons a as ih =>
    intro init hinit
    have ha := hall a List.mem_cons_self
    have hwa := hwf a List.mem_cons_self
    have hnd_a : ¬ p ∣ a.skProd := fun hd ↦ by
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact ha.1 ((Nat.prime_dvd_prime_iff_eq hp (isPrime_rp hwa)).mp h1)
      · exact ha.2 ((Nat.prime_dvd_prime_iff_eq hp (isPrime_cp hwa)).mp h2)
    exact ih (fun x hx ↦ hwf x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)) (Nat.mul init a.skProd)
      (fun hd ↦ (hp.dvd_mul.mp hd).elim hinit hnd_a)

private lemma nzMod_sk_prod {b : Blk} (hb : wfBlk b) {bs : List Blk}
    (hwf : ∀ a ∈ bs, wfBlk a) (hrp : ∀ a ∈ bs, b.rp ≠ a.rp) (hcp : ∀ a ∈ bs, b.cp ≠ a.cp) :
    nzMod (bs.foldl (fun acc a ↦ Nat.mul acc a.skProd) 1) b.rp = true ∧
      nzMod (bs.foldl (fun acc a ↦ Nat.mul acc a.skProd) 1) b.cp = true :=
  ⟨nzMod_eq_true_iff.mpr (not_dvd_foldl_skProd (isPrime_rp hb) hwf
      (fun a ha ↦ ⟨hrp a ha, rp_ne_cp hb (hwf a ha)⟩) 1 (isPrime_rp hb).not_dvd_one),
    nzMod_eq_true_iff.mpr (not_dvd_foldl_skProd (isPrime_cp hb) hwf
      (fun a ha ↦ ⟨(rp_ne_cp (hwf a ha) hb).symm, hcp a ha⟩) 1 (isPrime_cp hb).not_dvd_one)⟩

private def IsGridClass (C : Finset (Finset (Fin 20))) : Prop :=
  IsParallelClass C ∧ #C = 5 ∧ (∀ B ∈ C, #B = 4) ∧
    (∀ B ∈ C, ∀ i : Fin 5, #(B ∩ rowBlk i) ≤ 1) ∧ ∀ B ∈ C, ∀ j : Fin 5, #(B ∩ colBlk j) ≤ 1

private lemma exists_class_blocks {C : Finset (Finset (Fin 20))} (hC : IsGridClass C) :
    ∃ b : Fin 5 → Blk, (∀ t : Fin 5, b t ∈ blkList t) ∧
      (∀ t₁ t₂ : Fin 5, t₁ ≠ t₂ → Disjoint (blkSet (b t₁)) (blkSet (b t₂)) ∧
        (b t₁).rp ≠ (b t₂).rp ∧ (b t₁).cp ≠ (b t₂).cp) ∧
      C = Finset.univ.image (fun t : Fin 5 ↦ blkSet (b t)) := by
  rcases hC with ⟨hPC, hcardC, hB4, hrow, hcol⟩
  let r0 (a : Fin 4) : Fin 20 := ⟨a.1, by omega⟩
  let B03 (a : Fin 4) : Finset (Fin 20) := (hPC.existsUnique_mem (r0 a)).choose
  have hB03 : ∀ a : Fin 4, B03 a ∈ C ∧ r0 a ∈ B03 a :=
    fun a ↦ (hPC.existsUnique_mem (r0 a)).choose_spec.1
  have hB03_inj : Function.Injective B03 := fun a₁ a₂ heq ↦ by
    by_contra hne
    have hr0 : ∀ a : Fin 4, r0 a ∈ rowBlk 0 := fun a ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simp [cellRow, r0])⟩
    have hsub : ({r0 a₁, r0 a₂} : Finset (Fin 20)) ⊆ B03 a₁ ∩ rowBlk 0 := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨(hB03 a₁).2, hr0 a₁⟩
      · rw [Finset.mem_singleton.mp hz', heq]; exact Finset.mem_inter.mpr ⟨(hB03 a₂).2, hr0 a₂⟩
    have := (Finset.card_pair (fun h ↦ hne (Fin.ext (Fin.mk.inj h))) ▸
      Finset.card_le_card hsub).trans (hrow (B03 a₁) (hB03 a₁).1 0); omega
  let S4 := Finset.univ.image B03
  have hS4_sub : S4 ⊆ C := Finset.image_subset_iff.mpr fun a _ ↦ (hB03 a).1
  obtain ⟨B4, hB4_eq⟩ := Finset.card_eq_one.mp (show #(C \ S4) = 1 by
    rw [Finset.card_sdiff_of_subset hS4_sub, hcardC, Finset.card_image_of_injective _ hB03_inj]
    decide)
  have hB4_sdiff : B4 ∈ C \ S4 := hB4_eq ▸ Finset.mem_singleton_self B4
  have hB4_disj0 : Disjoint B4 (rowBlk 0) := Finset.disjoint_left.mpr fun y hyB4 hyr0 ↦ by
    have hlt : y.1 < 4 := by
      have : cellRow y = 0 := (Finset.mem_filter.mp hyr0).2
      simp [cellRow, Fin.ext_iff] at this; omega
    have heq := hPC.eq_of_mem (Finset.mem_sdiff.mp hB4_sdiff).1 (hB03 ⟨y.1, hlt⟩).1 hyB4
      (show y ∈ B03 ⟨y.1, hlt⟩ from (hB03 ⟨y.1, hlt⟩).2)
    exact (Finset.mem_sdiff.mp hB4_sdiff).2 (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let B : Fin 5 → Finset (Fin 20) := fun t ↦ if h : t.1 < 4 then B03 ⟨t.1, h⟩ else B4
  have hB_C : ∀ t, B t ∈ C := fun t ↦ by
    dsimp only [B]; split_ifs with h
    · exact (hB03 ⟨t.1, h⟩).1
    · exact (Finset.mem_sdiff.mp hB4_sdiff).1
  have hB_inj : Function.Injective B := fun t₁ t₂ heq ↦ by
    dsimp only [B] at heq; split_ifs at heq with h₁ h₂ h₃
    · exact Fin.ext (Fin.mk.inj (hB03_inj heq))
    · exact False.elim ((Finset.mem_sdiff.mp hB4_sdiff).2
        (heq ▸ Finset.mem_image_of_mem B03 (Finset.mem_univ (⟨t₁.1, h₁⟩ : Fin 4))))
    · exact False.elim ((Finset.mem_sdiff.mp hB4_sdiff).2
        (heq.symm ▸ Finset.mem_image_of_mem B03 (Finset.mem_univ (⟨t₂.1, h₃⟩ : Fin 4))))
    · omega
  have hC_eq : C = Finset.univ.image B := (Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun t _ ↦ hB_C t)
    (by rw [hcardC, Finset.card_image_of_injective _ hB_inj]; decide)).symm
  have hex_b : ∀ t : Fin 5, ∃ b ∈ blkList t, blkSet b = B t := fun t ↦ by
    have hcomp := exists_mem_blkList (hB4 (B t) (hB_C t))
      (hrow (B t) (hB_C t)) (hcol (B t) (hB_C t))
    by_cases ht : t.1 < 4
    · have hBt : B t = B03 ⟨t.1, ht⟩ := by simp [B, ht]
      have hm : (⟨t.1, by omega⟩ : Fin 20) ∈ B t := hBt ▸ (hB03 ⟨t.1, ht⟩).2
      exact hcomp.2 ⟨t.1, ht⟩ hm
    · have ht4 : t = 4 := by ext; omega
      have hBt : B t = B4 := by simp [B, ht]
      exact ht4 ▸ hcomp.1 (hBt ▸ hB4_disj0)
  choose b hb_mem hb_set using hex_b
  have hno_dup : ∀ {L : Finset (Fin 20)}, #L = 4 → (∀ u, #(B u ∩ L) ≤ 1) →
      ∀ {t₁ t₂ : Fin 5}, t₁ ≠ t₂ → Disjoint (B t₁) L → Disjoint (B t₂) L → False :=
    fun {L} hL hle {t₁ t₂} hne hd₁ hd₂ ↦ by
      let rem := ((Finset.univ : Finset (Fin 5)).erase t₁).erase t₂
      have hsub : L ⊆ rem.biUnion (fun u ↦ B u ∩ L) := fun y hy ↦ by
        obtain ⟨D, hDC, hyD⟩ := (isParallelClass_iff_forall.mp hPC).2.2 y
        rw [hC_eq] at hDC; rcases Finset.mem_image.mp hDC with ⟨u, -, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr
          ⟨fun h ↦ Finset.disjoint_left.mp (h ▸ hd₂) hyD hy, Finset.mem_erase.mpr
            ⟨fun h ↦ Finset.disjoint_left.mp (h ▸ hd₁) hyD hy, Finset.mem_univ u⟩⟩,
          Finset.mem_inter.mpr ⟨hyD, hy⟩⟩
      have hcr : #rem = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
      have hle3 : #L ≤ 3 := (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun u _ ↦ hle u).trans (by rw [Finset.sum_const, hcr]; decide)))
      omega
  refine ⟨b, hb_mem, fun t₁ t₂ hne ↦ ?_, by simpa [funext hb_set] using hC_eq⟩
  have hw₁ := wfBlk_of_mem_blkList (hb_mem t₁); have hw₂ := wfBlk_of_mem_blkList (hb_mem t₂)
  refine ⟨hb_set t₁ ▸ hb_set t₂ ▸ (isParallelClass_iff_forall.mp hPC).2.1
    (B t₁) (hB_C t₁) (B t₂) (hB_C t₂) (hB_inj.ne hne), ?_, ?_⟩
  · rcases hw₁.2.2.2.2.2.1 with ⟨i₁, hrp₁, hd₁⟩; rcases hw₂.2.2.2.2.2.1 with ⟨i₂, hrp₂, hd₂⟩
    rw [hrp₁, hrp₂, ne_eq, rowSkipP_inj]; rintro rfl
    exact hno_dup (card_rowBlk i₁) (fun u ↦ hrow (B u) (hB_C u) i₁) hne
      (hb_set t₁ ▸ hd₁) (hb_set t₂ ▸ hd₂)
  · rcases hw₁.2.2.2.2.2.2 with ⟨j₁, hcp₁, hd₁⟩; rcases hw₂.2.2.2.2.2.2 with ⟨j₂, hcp₂, hd₂⟩
    rw [hcp₁, hcp₂, ne_eq, colSkipP_inj]; rintro rfl
    exact hno_dup (card_colBlk j₁) (fun u ↦ hcol (B u) (hB_C u) j₁) hne
      (hb_set t₁ ▸ hd₁) (hb_set t₂ ▸ hd₂)

private lemma exists_normalized_rbd {P : Fin 6 → Finset (Finset (Fin 20))}
    (hP : IsUniformRBD 4 5 1 P) :
    ∃ Q : Fin 6 → Finset (Finset (Fin 20)), IsUniformRBD 4 5 1 Q ∧
      Q 0 = Finset.univ.image rowBlk ∧ Q 1 = Finset.univ.image colBlk := by
  classical
  have e₀ : P 0 ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp [hP.card_class 0])
  have e₁ : P 1 ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp [hP.card_class 1])
  let b₀ (x : Fin 20) : P 0 := ⟨((hP.isParallelClass 0).existsUnique_mem x).choose,
    ((hP.isParallelClass 0).existsUnique_mem x).choose_spec.1.1⟩
  let b₁ (x : Fin 20) : P 1 := ⟨((hP.isParallelClass 1).existsUnique_mem x).choose,
    ((hP.isParallelClass 1).existsUnique_mem x).choose_spec.1.1⟩
  let rIdx (x : Fin 20) : Fin 5 := e₀ (b₀ x)
  let cIdx (x : Fin 20) : Fin 5 := e₁ (b₁ x)
  have hr_iff : ∀ i x, x ∈ (e₀.symm i).1 ↔ rIdx x = i := fun i x ↦ by
    rw [show rIdx x = i ↔ b₀ x = e₀.symm i from (Equiv.eq_symm_apply e₀).symm]
    exact ⟨fun hx ↦ Subtype.ext (((hP.isParallelClass 0).existsUnique_mem x).choose_spec.2
      (e₀.symm i).1 ⟨(e₀.symm i).2, hx⟩).symm,
      fun h ↦ h ▸ ((hP.isParallelClass 0).existsUnique_mem x).choose_spec.1.2⟩
  have hc_iff : ∀ j x, x ∈ (e₁.symm j).1 ↔ cIdx x = j := fun j x ↦ by
    rw [show cIdx x = j ↔ b₁ x = e₁.symm j from (Equiv.eq_symm_apply e₁).symm]
    exact ⟨fun hx ↦ Subtype.ext (((hP.isParallelClass 1).existsUnique_mem x).choose_spec.2
      (e₁.symm j).1 ⟨(e₁.symm j).2, hx⟩).symm,
      fun h ↦ h ▸ ((hP.isParallelClass 1).existsUnique_mem x).choose_spec.1.2⟩
  have hφ_inj : Function.Injective (fun x : Fin 20 ↦ (rIdx x, cIdx x)) := fun x y hxy ↦ by
    by_contra hne
    have hb0 : b₀ x = b₀ y := e₀.injective (Prod.mk.inj hxy).1
    have hb1 : b₁ x = b₁ y := e₁.injective (Prod.mk.inj hxy).2
    have hsub : ({x, y} : Finset (Fin 20)) ⊆ (b₀ x).1 ∩ (b₁ x).1 := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨((hP.isParallelClass 0).existsUnique_mem z).choose_spec.1.2,
          ((hP.isParallelClass 1).existsUnique_mem z).choose_spec.1.2⟩
      · rw [Finset.mem_singleton.mp hz', hb0, hb1]
        exact Finset.mem_inter.mpr ⟨((hP.isParallelClass 0).existsUnique_mem y).choose_spec.1.2,
          ((hP.isParallelClass 1).existsUnique_mem y).choose_spec.1.2⟩
    have := (Finset.card_pair hne ▸ Finset.card_le_card hsub).trans
      (hP.card_inter_le (by decide : (0 : Fin 6) ≠ 1) (b₀ x).2 (b₁ x).2); omega
  let C (i : Fin 5) : Finset (Fin 5) := ((e₀.symm i).1).image cIdx
  have hC_card : ∀ i : Fin 5, #(C i) = 4 := fun i ↦ by
    rw [Finset.card_image_of_injOn fun x hx y hy hxy ↦
      hφ_inj (Prod.ext (((hr_iff i x).mp hx).trans ((hr_iff i y).mp hy).symm) hxy)]
    exact hP.card_block (e₀.symm i).2
  choose π hπ_eq using fun i : Fin 5 ↦ Finset.card_eq_one.mp (show #(Finset.univ \ C i) = 1 by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hC_card i]; decide)
  have hπ_inj : Function.Injective π := fun i₁ i₂ heq ↦ by
    by_contra hne
    let j := π i₁; let R : Finset (Fin 5) := ((e₁.symm j).1).image rIdx
    have hR_card : #R = 4 := by
      rw [Finset.card_image_of_injOn fun x hx y hy hxy ↦
        hφ_inj (Prod.ext hxy (((hc_iff j x).mp hx).trans ((hc_iff j y).mp hy).symm))]
      exact hP.card_block (e₁.symm j).2
    have hnotR : ∀ i, π i = j → i ∉ R := fun i hi hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      have hS : j ∈ Finset.univ \ C (rIdx x) := by
        rw [hπ_eq, hi]; exact Finset.mem_singleton_self j
      exact (Finset.mem_sdiff.mp hS).2
        (Finset.mem_image.mpr ⟨x, (hr_iff _ x).mpr rfl, (hc_iff j x).mp hx⟩)
    have hsub : R ⊆ ((Finset.univ : Finset (Fin 5)).erase i₁).erase i₂ := fun u hu ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hnotR i₂ heq.symm (h ▸ hu),
        Finset.mem_erase.mpr ⟨fun h ↦ hnotR i₁ rfl (h ▸ hu), Finset.mem_univ u⟩⟩
    have hc3 : #(((Finset.univ : Finset (Fin 5)).erase i₁).erase i₂) = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
    have := Finset.card_le_card hsub; omega
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ_inj)
  have hrc : ∀ x : Fin 20, rIdx x ≠ σ.symm (cIdx x) := fun x h ↦ by
    have hcx : cIdx x = π (rIdx x) := by simpa [σ] using ((Equiv.eq_symm_apply σ).mp h).symm
    have hs : cIdx x ∈ Finset.univ \ C (rIdx x) := by
      rw [hπ_eq, hcx]; exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_image.mpr ⟨x, (hr_iff _ x).mpr rfl, rfl⟩)
  let ψ (x : Fin 20) : Fin 20 := mkCell (rIdx x) (σ.symm (cIdx x))
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦ hφ_inj (Prod.ext
    (by
      have := congr_arg cellRow hxy
      rwa [cellRow_mkCell _ _ (hrc x), cellRow_mkCell _ _ (hrc y)] at this)
    (σ.symm.injective (by
      have := congr_arg cellCol hxy
      rwa [cellCol_mkCell _ _ (hrc x), cellCol_mkCell _ _ (hrc y)] at this)))
  let e : Fin 20 ≃ Fin 20 := Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
  refine ⟨fun l ↦ (P l).map e.finsetCongr.toEmbedding, hP.map e, ?_, ?_⟩
  · have hm : ∀ i : Fin 5, ((e₀.symm i).1).map e.toEmbedding = rowBlk i := fun i ↦
      Finset.eq_of_subset_of_card_le (fun y hy ↦ by
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (cellRow_mkCell _ _ (hrc x)).trans ((hr_iff i x).mp hx)⟩)
        (by rw [card_rowBlk i, Finset.card_map, hP.card_block (e₀.symm i).2])
    ext B; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨D, hD, hDB⟩ ↦ ⟨e₀ ⟨D, hD⟩, by
        rw [← hm (e₀ ⟨D, hD⟩), Equiv.symm_apply_apply]; exact hDB⟩,
      fun ⟨i, hi⟩ ↦ ⟨(e₀.symm i).1, (e₀.symm i).2, hi ▸ hm i⟩⟩
  · have hm : ∀ j : Fin 5, ((e₁.symm (σ j)).1).map e.toEmbedding = colBlk j := fun j ↦
      Finset.eq_of_subset_of_card_le (fun y hy ↦ by
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cellCol_mkCell _ _ (hrc x)).trans
          (by rw [(hc_iff (σ j) x).mp hx, σ.symm_apply_apply])⟩)
        (by rw [card_colBlk j, Finset.card_map, hP.card_block (e₁.symm (σ j)).2])
    ext B; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨D, hD, hDB⟩ ↦ ⟨σ.symm (e₁ ⟨D, hD⟩), by
        rw [← hm (σ.symm (e₁ ⟨D, hD⟩)), σ.apply_symm_apply, Equiv.symm_apply_apply]; exact hDB⟩,
      fun ⟨j, hj⟩ ↦ ⟨(e₁.symm (σ j)).1, (e₁.symm (σ j)).2, hj ▸ hm j⟩⟩

private def p5Apply (p : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Fin 5 → Fin 5
  | 0 => 0 | 1 => p.1 | 2 => p.2.1 | 3 => p.2.2.1 | _ => p.2.2.2
private def perms24T : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(1, 2, 3, 4), (1, 2, 4, 3), (1, 3, 2, 4), (1, 3, 4, 2), (1, 4, 2, 3), (1, 4, 3, 2),
   (2, 1, 3, 4), (2, 1, 4, 3), (2, 3, 1, 4), (2, 3, 4, 1), (2, 4, 1, 3), (2, 4, 3, 1),
   (3, 1, 2, 4), (3, 1, 4, 2), (3, 2, 1, 4), (3, 2, 4, 1), (3, 4, 1, 2), (3, 4, 2, 1),
   (4, 1, 2, 3), (4, 1, 3, 2), (4, 2, 1, 3), (4, 2, 3, 1), (4, 3, 1, 2), (4, 3, 2, 1)]
private def permProdT (p : Fin 5 × Fin 5 × Fin 5 × Fin 5) (m : ℕ) : ℕ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin 20 ↦ !nzMod m (cellPrime k.1)),
    cellPrime ((mkCell (p5Apply p (cellRow k)) (p5Apply p (cellCol k))).1)
private def p5InjB (p : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Bool :=
  decide (Function.Injective (p5Apply p))
private lemma all_perms24T_injB : perms24T.all p5InjB = true := by decide
private lemma perms24T_inj {p : Fin 5 × Fin 5 × Fin 5 × Fin 5} (hp : p ∈ perms24T) :
    Function.Injective (p5Apply p) :=
  of_decide_eq_true (List.all_eq_true.mp all_perms24T_injB p hp)
private lemma orbit_blocksMissingRow0 : ∀ b ∈ blocksMissingRow0, ∃ p ∈ perms24T,
    permProdT p b.prod ∈ ([912847, 977647, 1022411, 1302899, 1418651] : List ℕ) := by decide
private lemma skProd_of_rep_mem : ∀ b ∈ blocksMissingRow0,
    (b.prod = 912847 → b.skProd = 8249) ∧ (b.prod = 977647 → b.skProd = 8249) ∧
    (b.prod = 1022411 → b.skProd = 8249) ∧ (b.prod = 1302899 → b.skProd = 7373) ∧
    (b.prod = 1418651 → b.skProd = 7373) := by decide
private lemma mem_blkSet_of_mem_blkList_lt4 :
    ∀ u : Fin 4, ∀ b ∈ blkList ⟨u.1, by omega⟩, (⟨u.1, by omega⟩ : Fin 20) ∈ blkSet b := by decide

private lemma foldl_prod_eq_finsetProd {c : Fin 5 → Blk} (hcm : ∀ t, c t ∈ blkList t)
    (hcd : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (blkSet (c t₁)) (blkSet (c t₂))) :
    ∀ (L : List (Fin 5)) (U₀ : Finset (Fin 20)), L.Nodup →
      (∀ s ∈ L, Disjoint (blkSet (c s)) U₀) →
      ∃ U : Finset (Fin 20),
        L.foldl (fun acc s ↦ Nat.mul acc (c s).prod) (finsetProd U₀) = finsetProd U ∧
          #U = #U₀ + 4 * L.length ∧
          ∀ u, u ∉ L → Disjoint (blkSet (c u)) U₀ → Disjoint (blkSet (c u)) U := by
  intro L; induction L with
  | nil => intro U₀ _ _; exact ⟨U₀, rfl, by simp, fun _ _ h ↦ h⟩
  | cons s ss ih =>
    intro U₀ hndL hd₀
    rcases List.nodup_cons.mp hndL with ⟨hs_ss, hnd_ss⟩
    have hd_s := hd₀ s List.mem_cons_self
    have hmul : Nat.mul (finsetProd U₀) (c s).prod = finsetProd (U₀ ∪ blkSet (c s)) := by
      change finsetProd U₀ * (c s).prod = finsetProd (U₀ ∪ blkSet (c s))
      rw [(wfBlk_of_mem_blkList (hcm s)).2.1]
      unfold finsetProd; exact (Finset.prod_union hd_s.symm).symm
    obtain ⟨U, hU, hcard, hdU⟩ := ih (U₀ ∪ blkSet (c s)) hnd_ss fun y hy ↦
      Finset.disjoint_union_right.mpr ⟨hd₀ y (List.mem_cons_of_mem _ hy),
        hcd y s fun h ↦ hs_ss (h ▸ hy)⟩
    refine ⟨U, by simpa only [List.foldl_cons, hmul] using hU, ?_, fun u hu hd_u ↦ hdU u
      (fun h ↦ hu (List.mem_cons_of_mem _ h)) (Finset.disjoint_union_right.mpr
        ⟨hd_u, hcd u s fun h ↦ hu (h ▸ List.mem_cons_self)⟩)⟩
    rw [hcard, Finset.card_union_of_disjoint hd_s.symm, (wfBlk_of_mem_blkList (hcm s)).1,
      List.length_cons]; omega

private lemma checkOneRep_true_of_rbd {Q : Fin 6 → Finset (Finset (Fin 20))}
    (hQ : IsUniformRBD 4 5 1 Q) (hQ0 : Q 0 = Finset.univ.image rowBlk)
    (hQ1 : Q 1 = Finset.univ.image colBlk) {r4 : Blk} (hr4m : r4 ∈ blocksMissingRow0)
    (hr4Q : blkSet r4 ∈ Q 2) (hints : List Nat) : checkOneRep r4.prod r4.skProd hints = true := by
  have hgrid : ∀ l : Fin 6, 2 ≤ l.1 → IsGridClass (Q l) := fun l hl ↦
    ⟨hQ.isParallelClass l, hQ.card_class l, fun _ hB ↦ hQ.card_block hB,
      fun B hB i ↦ hQ.card_inter_le (by rintro rfl; simp at hl) hB
        (hQ0 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      fun B hB j ↦ hQ.card_inter_le (by rintro rfl; simp at hl) hB
        (hQ1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  obtain ⟨c2, hc2m, hc2p, hc2q⟩ := exists_class_blocks (hgrid 2 (by omega))
  obtain ⟨c3, hc3m, hc3p, hc3q⟩ := exists_class_blocks (hgrid 3 (by omega))
  obtain ⟨c4, hc4m, hc4p, hc4q⟩ := exists_class_blocks (hgrid 4 (by omega))
  obtain ⟨c5, hc5m, hc5p, hc5q⟩ := exists_class_blocks (hgrid 5 (by omega))
  have hwf : ∀ {t : Fin 5} {b : Blk}, b ∈ blkList t → wfBlk b := wfBlk_of_mem_blkList
  have hwfr4 : wfBlk r4 := wfBlk_of_mem_blkList (t := 4) hr4m
  have hc24 : c2 4 = r4 := by
    rw [hc2q] at hr4Q; rcases Finset.mem_image.mp hr4Q with ⟨t, -, hteq⟩
    have ht4 : t = 4 := by
      by_contra hne
      have hdisj : Disjoint (blkSet r4) (rowBlk 0) := by
        rcases hwfr4.2.2.2.2.2.1 with ⟨i, hi, hd⟩
        have hrp73 : r4.rp = 73 :=
          (by decide : ∀ b ∈ blocksMissingRow0, b.rp = 73) r4 hr4m
        exact ((rowSkipP_inj i 0).mp (hi.symm.trans hrp73)) ▸ hd
      have htlt : t.1 < 4 := by omega
      exact Finset.disjoint_left.mp hdisj
        (hteq ▸ mem_blkSet_of_mem_blkList_lt4 ⟨t.1, htlt⟩ (c2 t) (hc2m t))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simp [cellRow]; omega)⟩)
    subst ht4
    exact blkList_prod_inj (t := 4) (hc2m 4) hr4m
      ((hwf (hc2m 4)).2.1.trans (hteq ▸ hwfr4.2.1.symm))
  have hle1_c : ∀ {l m : Fin 6} {a b : Blk} {ta tb : Fin 5}, l ≠ m →
      a ∈ blkList ta → b ∈ blkList tb → blkSet a ∈ Q l → blkSet b ∈ Q m →
      blkLe1 a b.prod = true := fun hlm ha hb haQ hbQ ↦ by
    rw [(hwf hb).2.1]; exact blkLe1_true (hwf ha) (hQ.card_inter_le hlm haQ hbQ)
  have hdisj_sk : ∀ {c : Fin 5 → Blk}, (∀ t, c t ∈ blkList t) →
      (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (blkSet (c t₁)) (blkSet (c t₂)) ∧
        (c t₁).rp ≠ (c t₂).rp ∧ (c t₁).cp ≠ (c t₂).cp) →
      ∀ (S : List (Fin 5)) (t : Fin 5), S.Nodup → t ∉ S →
        blkDisjSk (c t) (S.foldl (fun acc s ↦ Nat.mul acc (c s).prod) 1)
          (S.foldl (fun acc s ↦ Nat.mul acc (c s).skProd) 1) = true :=
    fun {c} hcm hcp S t hnd ht ↦ by
      obtain ⟨U, hU, -, hdU⟩ := foldl_prod_eq_finsetProd hcm (fun a b h ↦ (hcp a b h).1)
        S ∅ hnd fun _ _ ↦ Finset.disjoint_empty_right _
      have hsk := nzMod_sk_prod (hwf (hcm t)) (bs := S.map c)
        (fun a ha ↦ by rcases List.mem_map.mp ha with ⟨s, _, rfl⟩; exact hwf (hcm s))
        (fun a ha ↦ by
          rcases List.mem_map.mp ha with ⟨s, hs, rfl⟩; exact (hcp t s fun h ↦ ht (h ▸ hs)).2.1)
        (fun a ha ↦ by
          rcases List.mem_map.mp ha with ⟨s, hs, rfl⟩; exact (hcp t s fun h ↦ ht (h ▸ hs)).2.2)
      rw [show (S.map c).foldl (fun acc a ↦ Nat.mul acc a.skProd) 1 =
          S.foldl (fun acc s ↦ Nat.mul acc (c s).skProd) 1 by simp [List.foldl_map]] at hsk
      have hbd := (blkDisj_iff (hwf (hcm t))).mpr (hdU t ht (Finset.disjoint_empty_right _))
      rcases hct : c t with ⟨p0, p1, p2, p3, pr, rp, cp⟩
      rw [show finsetProd ∅ = 1 from rfl] at hU
      rw [hU]; rw [hct] at hbd hsk; simp only [blkDisj, Bool.and_eq_true] at hbd
      simp only [blkDisjSk, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨hsk.1, hsk.2⟩, hbd.1.1.1⟩, hbd.1.1.2⟩, hbd.1.2⟩, hbd.2⟩
  have huniq : ∀ {c : Fin 5 → Blk} {S : List (Fin 5)} {t : Fin 5} {ds : List Blk} {p : Blk → Bool},
      (∀ u, c u ∈ blkList u) → (∀ u₁ u₂, u₁ ≠ u₂ → Disjoint (blkSet (c u₁)) (blkSet (c u₂))) →
      S.Nodup → S.length = 4 → t ∉ S → c t ∈ ds → p (c t) = true →
      (∀ x ∈ ds, x ∈ blkList t) →
      (∀ x ∈ ds, p x = true → blkDisj x (S.foldl (fun acc s ↦ Nat.mul acc (c s).prod) 1) = true) →
      findL ds p = some (c t) := fun {c S t ds p} hcm hcd hnd hlen ht hmem hp hds_m hds_d ↦ by
    obtain ⟨U, hU, hcard, hdU⟩ := foldl_prod_eq_finsetProd hcm hcd S ∅ hnd
      fun _ _ ↦ Finset.disjoint_empty_right _
    rw [show finsetProd ∅ = 1 from rfl] at hU
    have hU16 : #U = 16 := by rw [hcard, Finset.card_empty, hlen]
    have hd_ct := hdU t ht (Finset.disjoint_empty_right _)
    rw [findL_eq]
    cases hfind : ds.find? p with
    | none => exact False.elim (by simpa [hp] using List.find?_eq_none.mp hfind (c t) hmem)
    | some x =>
      have hx_mem := List.mem_of_find?_eq_some hfind
      have hx_d : Disjoint (blkSet x) U :=
        (blkDisj_iff (hwf (hds_m x hx_mem))).mp (hU ▸ hds_d x hx_mem (List.find?_some hfind))
      have hcompl : ∀ A : Finset (Fin 20), #A = 4 → Disjoint A U → A = Finset.univ \ U :=
        fun A hA hdA ↦ Finset.eq_of_subset_of_card_le
          (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdA⟩)
          (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hU16, hA]; decide)
      have hset_eq : blkSet x = blkSet (c t) :=
        (hcompl (blkSet x) (hwf (hds_m x hx_mem)).1 hx_d).trans
          (hcompl (blkSet (c t)) (hwf (hcm t)).1 hd_ct).symm
      exact congr_arg some (blkList_prod_inj (hds_m x hx_mem) (hcm t)
        ((hwf (hds_m x hx_mem)).2.1.trans (hset_eq ▸ (hwf (hcm t)).2.1.symm)))
  have hQ_mem : ∀ {c : Fin 5 → Blk} {l : Fin 6},
      Q l = Finset.univ.image (fun t ↦ blkSet (c t)) → ∀ t, blkSet (c t) ∈ Q l :=
    fun h t ↦ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)
  simp only [checkOneRep, forceL_eq, filtL_eq, forceNat_eq]
  have hr4_eq : r4 = c2 4 := hc24.symm
  have hle1_2 : ∀ t : Fin 5, t ≠ 4 → blkLe1 (c2 t) r4.prod = true := fun t ht ↦ by
    rw [hr4_eq, (hwf (hc2m 4)).2.1]
    exact blkLe1_true (hwf (hc2m t))
      (by rw [Finset.disjoint_iff_inter_eq_empty.mp (hc2p t 4 ht).1]; simp)
  have hdisj_r4 : ∀ t : Fin 5, t ≠ 4 → blkDisj (c2 t) r4.prod = true := fun t ht ↦ by
    rw [hr4_eq, (hwf (hc2m 4)).2.1]; exact (blkDisj_iff (hwf (hc2m t))).mpr (hc2p t 4 ht).1
  have hcomb_c2 : ∀ (S : List (Fin 5)) (t : Fin 5), (4 :: S).Nodup → t ∉ 4 :: S →
      blkDisjSk (c2 t) (S.foldl (fun acc s ↦ Nat.mul acc (c2 s).prod) 1)
        ((4 :: S).foldl (fun acc s ↦ Nat.mul acc (c2 s).skProd) 1) = true :=
    fun S t hnd ht ↦ by
      have h1 := hdisj_sk hc2m hc2p (4 :: S) t hnd ht
      have h2 := hdisj_sk hc2m hc2p S t (List.nodup_cons.mp hnd).2
        (fun h ↦ ht (List.mem_cons_of_mem _ h))
      rcases hct : c2 t with ⟨p0, p1, p2, p3, pr, rp, cp⟩
      rw [hct] at h1 h2; simp only [blkDisjSk, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨⟨⟨⟨h1.1.1.1.1.1, h1.1.1.1.1.2⟩, h2.1.1.1.2⟩, h2.1.1.2⟩, h2.1.2⟩, h2.2⟩
  refine anyH_true (x := c2 0)
    (List.mem_reverse.mpr (List.mem_filter.mpr ⟨hc2m 0, hle1_2 0 (by decide)⟩))
    (fun hs0 ↦ ?_) (.zero, hints)
  have hb0 : blkDisjSk (c2 0) r4.prod r4.skProd = true := by
    simpa [List.foldl, Nat.one_mul, hr4_eq] using hdisj_sk hc2m hc2p [4] 0 (by decide) (by decide)
  rw [hb0]; dsimp only [cond]
  refine anyH_true (x := c2 1) (List.mem_reverse.mpr (List.mem_filter.mpr
    ⟨List.mem_reverse.mpr (List.mem_filter.mpr ⟨hc2m 1, hle1_2 1 (by decide)⟩),
      hdisj_r4 1 (by decide)⟩)) (fun hs1 ↦ ?_) hs0
  have hb1 : blkDisjSk (c2 1) (c2 0).prod (Nat.mul r4.skProd (c2 0).skProd) = true := by
    simpa [List.foldl, Nat.one_mul, hr4_eq] using hcomb_c2 [0] 1 (by decide) (by decide)
  rw [hb1]; dsimp only [cond]
  refine anyH_true (x := c2 2) (List.mem_reverse.mpr (List.mem_filter.mpr
    ⟨List.mem_reverse.mpr (List.mem_filter.mpr ⟨hc2m 2, hle1_2 2 (by decide)⟩),
      hdisj_r4 2 (by decide)⟩)) (fun hs2 ↦ ?_) hs1
  have hb2 : blkDisjSk (c2 2) (Nat.mul (c2 0).prod (c2 1).prod)
      (Nat.mul (Nat.mul r4.skProd (c2 0).skProd) (c2 1).skProd) = true := by
    simpa [List.foldl, Nat.one_mul, hr4_eq] using hcomb_c2 [0, 1] 2 (by decide) (by decide)
  rw [hb2]; dsimp only [cond]
  have hb3_find : findL (List.filter (fun b ↦ blkDisj b r4.prod)
      (List.filter (fun b ↦ blkLe1 b r4.prod) (blocksForRow0Cell (7, 113))).reverse).reverse
      (fun b3 ↦ blkDisjSk b3 (Nat.mul (Nat.mul (c2 0).prod (c2 1).prod) (c2 2).prod)
        (Nat.mul (Nat.mul (Nat.mul r4.skProd (c2 0).skProd) (c2 1).skProd) (c2 2).skProd)) =
      some (c2 3) := by
    refine huniq (S := [4, 0, 1, 2]) (t := 3) hc2m (fun u₁ u₂ h ↦ (hc2p u₁ u₂ h).1)
      (by decide) rfl (by decide)
      (List.mem_reverse.mpr (List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_filter.mpr
        ⟨hc2m 3, hle1_2 3 (by decide)⟩), hdisj_r4 3 (by decide)⟩))
      (by simpa [List.foldl, Nat.one_mul, hr4_eq] using
        hcomb_c2 [0, 1, 2] 3 (by decide) (by decide))
      (fun x hx ↦ (List.mem_filter.mp (List.mem_reverse.mp (List.mem_filter.mp
        (List.mem_reverse.mp hx)).1)).1)
      fun x hx hpx ↦ ?_
    have hxd4 := (List.mem_filter.mp (List.mem_reverse.mp hx)).2
    have hxm : x ∈ blkList 3 := (List.mem_filter.mp (List.mem_reverse.mp (List.mem_filter.mp
      (List.mem_reverse.mp hx)).1)).1
    rcases x with ⟨p0, p1, p2, p3, pr, rp, cp⟩
    simp only [blkDisjSk, blkDisj, Bool.and_eq_true, List.foldl, Nat.mul_eq, one_mul, hr4_eq]
      at hxd4 hpx ⊢
    have hm : ∀ q, nzMod (c2 4).prod q = true →
        nzMod (((c2 0).prod * (c2 1).prod) * (c2 2).prod) q = true → Nat.Prime q →
        nzMod ((((c2 4).prod * (c2 0).prod) * (c2 1).prod) * (c2 2).prod) q = true :=
      fun q hq1 hq2 hqp ↦ nzMod_eq_true_iff.mpr fun hd ↦ by
        have : q ∣ (c2 4).prod * (((c2 0).prod * (c2 1).prod) * (c2 2).prod) := by
          convert hd using 1; ring
        exact (hqp.dvd_mul.mp this).elim (nzMod_eq_true_iff.mp hq1) (nzMod_eq_true_iff.mp hq2)
    have hp : ∀ q ∈ [p0, p1, p2, p3], Nat.Prime q := fun q hq ↦ by
      obtain ⟨k, _, rfl⟩ := (hwf hxm).2.2.2.1 q hq; exact prime_cellPrime k
    exact ⟨⟨⟨hm p0 hxd4.1.1.1 hpx.1.1.1.2 (hp p0 (by simp)),
      hm p1 hxd4.1.1.2 hpx.1.1.2 (hp p1 (by simp))⟩,
      hm p2 hxd4.1.2 hpx.1.2 (hp p2 (by simp))⟩,
      hm p3 hxd4.2 hpx.2 (hp p3 (by simp))⟩
  rw [hb3_find]; dsimp only
  cases hpop : popHint hs2 with
  | mk code hs3 =>
    dsimp only; simp only [checkLeaf]
    let compat (b : Blk) : Bool :=
      blkLe1 b (c2 0).prod && blkLe1 b (c2 1).prod && blkLe1 b (c2 2).prod && blkLe1 b (c2 3).prod
    have hcompat_m : ∀ {l : Fin 6} {c : Fin 5 → Blk}, l ≠ 2 → (∀ t, c t ∈ blkList t) →
        Q l = Finset.univ.image (fun t ↦ blkSet (c t)) → ∀ t,
        compat (c t) = true ∧ blkLe1 (c t) r4.prod = true ∧
          (t = 4 → Nat.beq (c 4).prod r4.prod = false) := by
      intro l c hl2 hcm hcq t
      refine ⟨?_, hr4_eq ▸ hle1_c hl2 (hcm t) (hc2m 4) (hQ_mem hcq t) (hQ_mem hc2q 4), fun ht4 ↦ ?_⟩
      · simp only [compat, Bool.and_eq_true]
        exact ⟨⟨⟨hle1_c hl2 (hcm t) (hc2m 0) (hQ_mem hcq t) (hQ_mem hc2q 0),
          hle1_c hl2 (hcm t) (hc2m 1) (hQ_mem hcq t) (hQ_mem hc2q 1)⟩,
          hle1_c hl2 (hcm t) (hc2m 2) (hQ_mem hcq t) (hQ_mem hc2q 2)⟩,
          hle1_c hl2 (hcm t) (hc2m 3) (hQ_mem hcq t) (hQ_mem hc2q 3)⟩
      · subst ht4; refine nat_beq_eq_false_iff.mpr fun heq ↦ ?_
        have hset : blkSet (c 4) = blkSet r4 := finsetProd_inj ((hwf (hcm 4)).2.1.symm.trans
          (heq.trans hwfr4.2.1))
        have hle := hQ.card_inter_le hl2 (hQ_mem hcq 4) (hr4_eq ▸ hQ_mem hc2q 4)
        rw [hset, Finset.inter_self, hwfr4.1] at hle; omega
    let l0 := (List.filter (fun b ↦ blkLe1 b r4.prod) (blocksForRow0Cell (2, 103))).reverse
    let l1 := (List.filter (fun b ↦ blkLe1 b r4.prod) (blocksForRow0Cell (3, 107))).reverse
    let l2 := (List.filter (fun b ↦ blkLe1 b r4.prod) (blocksForRow0Cell (5, 109))).reverse
    let l3 := (List.filter (fun b ↦ blkLe1 b r4.prod) (blocksForRow0Cell (7, 113))).reverse
    let l4 := (List.filter (fun b ↦ !Nat.beq b.prod r4.prod && blkLe1 b r4.prod)
      blocksMissingRow0).reverse
    by_cases hcode : (Nat.ble 2 code && Nat.ble code 21) = true
    · rw [hcode]; dsimp only [cond]
      have hlt20 : code - 2 < 20 := by simp only [Bool.and_eq_true, Nat.ble_eq] at hcode; omega
      let k : Fin 20 := ⟨code - 2, hlt20⟩
      let hasP (b : Blk) : Bool := blkHasPrime b (cellPrime k.1) && compat b
      let cand := appL (filtL hasP l0) <| appL (filtL hasP l1) <|
        appL (filtL hasP l2) <| appL (filtL hasP l3) (filtL hasP l4)
      change hasDisjointTriple (cellPrime k.1) cand = true
      have hpick : ∀ {l : Fin 6} {c : Fin 5 → Blk}, l ≠ 2 → (∀ t, c t ∈ blkList t) →
          Q l = Finset.univ.image (fun t ↦ blkSet (c t)) →
          ∃ t : Fin 5, k ∈ blkSet (c t) ∧ c t ∈ cand := by
        intro l c hl2 hcm hcq
        obtain ⟨D, hDQ, hkD⟩ := (isParallelClass_iff_forall.mp (hQ.isParallelClass l)).2.2 k
        rw [hcq] at hDQ; rcases Finset.mem_image.mp hDQ with ⟨t, -, rfl⟩
        refine ⟨t, hkD, ?_⟩
        obtain ⟨hcp, hlr, hne4⟩ := hcompat_m hl2 hcm hcq t
        have hhp : blkHasPrime (c t) (cellPrime k.1) = true := blkHasPrime_true (hwf (hcm t)) hkD
        simp only [cand, hasP, l0, l1, l2, l3, l4, appL_eq, filtL_eq, List.mem_append,
          List.mem_filter, List.mem_reverse, Bool.and_eq_true, Bool.not_eq_true',
          hhp, hcp, hlr, and_true]
        fin_cases t
        · exact Or.inl (hcm 0)
        · exact Or.inr (Or.inl (hcm 1))
        · exact Or.inr (Or.inr (Or.inl (hcm 2)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hcm 3))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hcm 4, hne4 rfl⟩)))
      obtain ⟨t3, hk3, hm3⟩ := hpick (by decide) hc3m hc3q
      obtain ⟨t4, hk4, hm4⟩ := hpick (by decide) hc4m hc4q
      obtain ⟨t5, hk5, hm5⟩ := hpick (by decide) hc5m hc5q
      have hdisj_k : ∀ {l m : Fin 6} {a b : Blk} {ta tb : Fin 5}, l ≠ m →
          a ∈ blkList ta → b ∈ blkList tb → blkSet a ∈ Q l → blkSet b ∈ Q m →
          k ∈ blkSet a → k ∈ blkSet b →
          a ≠ b ∧ Disjoint ((blkSet a).erase k) ((blkSet b).erase k) := by
        intro l m a b _ _ hlm ha hb haQ hbQ hka hkb
        have hle := hQ.card_inter_le hlm haQ hbQ
        have hdisj : Disjoint ((blkSet a).erase k) ((blkSet b).erase k) :=
          Finset.disjoint_left.mpr fun y hya hyb ↦ by
            have hne : k ≠ y := (Finset.mem_erase.mp hya).1.symm
            have hsub : ({k, y} : Finset (Fin 20)) ⊆ blkSet a ∩ blkSet b := fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_inter.mpr ⟨hka, hkb⟩
              · rw [Finset.mem_singleton.mp hz']
                exact Finset.mem_inter.mpr ⟨Finset.erase_subset _ _ hya,
                  Finset.erase_subset _ _ hyb⟩
            have := (Finset.card_pair hne ▸ Finset.card_le_card hsub).trans hle; omega
        refine ⟨fun heq ↦ ?_, hdisj⟩
        rw [heq, Finset.inter_self, (hwf hb).1] at hle; omega
      obtain ⟨hne34, hd34⟩ :=
        hdisj_k (by decide) (hc3m t3) (hc4m t4) (hQ_mem hc3q t3) (hQ_mem hc4q t4) hk3 hk4
      obtain ⟨hne35, hd35⟩ :=
        hdisj_k (by decide) (hc3m t3) (hc5m t5) (hQ_mem hc3q t3) (hQ_mem hc5q t5) hk3 hk5
      obtain ⟨hne45, hd45⟩ :=
        hdisj_k (by decide) (hc4m t4) (hc5m t5) (hQ_mem hc4q t4) (hQ_mem hc5q t5) hk4 hk5
      have hstep : ∀ {a b c : Blk}, wfBlk a → wfBlk b → wfBlk c →
          k ∈ blkSet a → k ∈ blkSet b → k ∈ blkSet c →
          Disjoint ((blkSet a).erase k) ((blkSet b).erase k) →
          Disjoint ((blkSet a).erase k) ((blkSet c).erase k) →
          Disjoint ((blkSet b).erase k) ((blkSet c).erase k) →
          remDisj b (Nat.div a.prod (cellPrime k.1)) (cellPrime k.1) = true ∧
          remDisj c (Nat.mul (Nat.div a.prod (cellPrime k.1))
            (Nat.div b.prod (cellPrime k.1))) (cellPrime k.1) = true :=
        fun {a b c} ha hb hc hka hkb _ dab dac dbc ↦ by
          rw [div_prod_cellPrime ha hka, div_prod_cellPrime hb hkb]
          have hmul : Nat.mul (finsetProd ((blkSet a).erase k)) (finsetProd ((blkSet b).erase k)) =
              finsetProd ((blkSet a).erase k ∪ (blkSet b).erase k) := by
            change finsetProd _ * finsetProd _ = _
            unfold finsetProd; exact (Finset.prod_union dab).symm
          rw [hmul]
          exact ⟨remDisj_true hb dab.symm,
            remDisj_true hc (Finset.disjoint_union_right.mpr ⟨dac.symm, dbc.symm⟩)⟩
      exact exists_triple_head hm3 hm4 hm5 hne34 hne35 hne45 fun x rest hx hrest ↦ by
        simp only [anyL_eq, List.any_eq_true, Bool.and_eq_true]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · obtain ⟨r1, r2⟩ := hstep (hwf (hc3m t3)) (hwf (hc4m t4)) (hwf (hc5m t5))
            hk3 hk4 hk5 hd34 hd35 hd45
          exact ⟨c4 t4, hrest _ (by simp) hne34.symm, r1, c5 t5, hrest _ (by simp) hne35.symm, r2⟩
        · obtain ⟨r1, r2⟩ := hstep (hwf (hc4m t4)) (hwf (hc3m t3)) (hwf (hc5m t5))
            hk4 hk3 hk5 hd34.symm hd45 hd35
          exact ⟨c3 t3, hrest _ (by simp) hne34, r1, c5 t5, hrest _ (by simp) hne45.symm, r2⟩
        · obtain ⟨r1, r2⟩ := hstep (hwf (hc5m t5)) (hwf (hc3m t3)) (hwf (hc4m t4))
            hk5 hk3 hk4 hd35.symm hd45.symm hd34
          exact ⟨c3 t3, hrest _ (by simp) hne35, r1, c4 t4, hrest _ (by simp) hne45, r2⟩
    · rw [Bool.eq_false_iff.mpr hcode]; dsimp only [cond]
      simp only [forceL_eq, filtL_eq]
      let c0L := (List.filter compat l0).reverse
      let c1L := (List.filter compat l1).reverse
      let c2L := (List.filter compat l2).reverse
      let c3L := (List.filter compat l3).reverse
      let mr0L := (List.filter compat l4).reverse
      let clsList := flatMapL c0L fun x0 ↦
        flatMapL c1L fun x1 ↦ cond (blkDisjSk x1 x0.prod x0.skProd)
          (forceNat (Nat.mul x0.prod x1.prod) fun u ↦
           forceNat (Nat.mul x0.skProd x1.skProd) fun xsk1 ↦
           flatMapL c2L fun x2 ↦ cond (blkDisjSk x2 u xsk1)
             (forceNat (Nat.mul u x2.prod) fun u2 ↦
              forceNat (Nat.mul xsk1 x2.skProd) fun xsk2 ↦
              flatMapL c3L fun x3 ↦ cond (blkDisjSk x3 u2 xsk2)
                (match findL mr0L (fun x4 ↦ blkDisj x4 (Nat.mul u2 x3.prod)) with
                 | some x4 => [Cls.mk x0 x1 x2 x3 x4] | none => []) []) []) []
      change hasThreeCompat clsList = true
      let mkC (c : Fin 5 → Blk) : Cls := Cls.mk (c 0) (c 1) (c 2) (c 3) (c 4)
      have hmemC : ∀ {l : Fin 6} {c : Fin 5 → Blk}, l ≠ 2 → (∀ t, c t ∈ blkList t) →
          (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (blkSet (c t₁)) (blkSet (c t₂)) ∧
            (c t₁).rp ≠ (c t₂).rp ∧ (c t₁).cp ≠ (c t₂).cp) →
          Q l = Finset.univ.image (fun t ↦ blkSet (c t)) → mkC c ∈ clsList := by
        intro l c hl2 hcm hcp hcq
        simp only [clsList, c0L, c1L, c2L, c3L, mr0L, l0, l1, l2, l3, l4, flatMapL_eq,
          List.mem_flatMap, List.mem_reverse, List.mem_filter, forceNat_eq]
        have hm := fun t ↦ hcompat_m hl2 hcm hcq t
        refine ⟨c 0, ⟨⟨hcm 0, (hm 0).2.1⟩, (hm 0).1⟩, c 1, ⟨⟨hcm 1, (hm 1).2.1⟩, (hm 1).1⟩, ?_⟩
        have hd1 : blkDisjSk (c 1) (c 0).prod (c 0).skProd = true := by
          simpa [List.foldl, Nat.one_mul] using hdisj_sk hcm hcp [0] 1 (by decide) (by decide)
        rw [hd1]; dsimp only [cond]
        simp only [List.mem_flatMap, List.mem_reverse, List.mem_filter]
        refine ⟨c 2, ⟨⟨hcm 2, (hm 2).2.1⟩, (hm 2).1⟩, ?_⟩
        have hd2 : blkDisjSk (c 2) (Nat.mul (c 0).prod (c 1).prod)
            (Nat.mul (c 0).skProd (c 1).skProd) = true := by
          simpa [List.foldl, Nat.one_mul] using hdisj_sk hcm hcp [0, 1] 2 (by decide) (by decide)
        rw [hd2]; dsimp only [cond]
        simp only [List.mem_flatMap, List.mem_reverse, List.mem_filter]
        refine ⟨c 3, ⟨⟨hcm 3, (hm 3).2.1⟩, (hm 3).1⟩, ?_⟩
        have hd3 : blkDisjSk (c 3) (Nat.mul (Nat.mul (c 0).prod (c 1).prod) (c 2).prod)
            (Nat.mul (Nat.mul (c 0).skProd (c 1).skProd) (c 2).skProd) = true := by
          simpa [List.foldl, Nat.one_mul] using hdisj_sk hcm hcp [0, 1, 2] 3 (by decide) (by decide)
        rw [hd3]; dsimp only [cond]
        have hfind4 : findL (List.filter compat
            (List.filter (fun b ↦ !Nat.beq b.prod r4.prod && blkLe1 b r4.prod)
              blocksMissingRow0).reverse).reverse
            (fun x4 ↦ blkDisj x4
              (Nat.mul (Nat.mul (Nat.mul (c 0).prod (c 1).prod) (c 2).prod) (c 3).prod)) =
            some (c 4) := by
          refine huniq (S := [0, 1, 2, 3]) (t := 4) hcm (fun u₁ u₂ h ↦ (hcp u₁ u₂ h).1)
            (by decide) rfl (by decide)
            (List.mem_reverse.mpr (List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_filter.mpr
              ⟨hcm 4, by simp [(hm 4).2.2 rfl, (hm 4).2.1]⟩), (hm 4).1⟩)) ?_
            (fun x hx ↦ (List.mem_filter.mp (List.mem_reverse.mp (List.mem_filter.mp
              (List.mem_reverse.mp hx)).1)).1)
            (fun _ _ hp ↦ by simpa [List.foldl, Nat.mul_eq, one_mul] using hp)
          have h4 := hdisj_sk hcm hcp [0, 1, 2, 3] 4 (by decide) (by decide)
          rcases h4c : c 4 with ⟨p0, p1, p2, p3, pr, rp, cp⟩
          rw [h4c] at h4
          simp only [List.foldl, Nat.mul_eq, one_mul, blkDisjSk, Bool.and_eq_true] at h4
          simp only [blkDisj, Nat.mul_eq, Bool.and_eq_true]
          exact ⟨⟨⟨h4.1.1.1.2, h4.1.1.2⟩, h4.1.2⟩, h4.2⟩
        rw [hfind4]; exact List.mem_singleton_self _
      have hcc : ∀ {l m : Fin 6} {a b : Fin 5 → Blk}, l ≠ m → (∀ t, a t ∈ blkList t) →
          (∀ t, b t ∈ blkList t) → Q l = Finset.univ.image (fun t ↦ blkSet (a t)) →
          Q m = Finset.univ.image (fun t ↦ blkSet (b t)) →
          mkC a ≠ mkC b ∧ classesCompat (mkC a) (mkC b) = true := by
        intro l m a b hlm ham hbm haq hbq
        refine ⟨fun heq ↦ ?_, ?_⟩
        · injection heq with h0 _ _ _ _
          have hle := hQ.card_inter_le hlm (hQ_mem haq 0) (hQ_mem hbq 0)
          rw [h0, Finset.inter_self, (hwf (hbm 0)).1] at hle; omega
        · simp only [classesCompat, Bool.and_eq_true]
          have hok : ∀ i : Fin 5, blkLe1 (a i) (b 0).prod = true ∧ blkLe1 (a i) (b 1).prod = true ∧
              blkLe1 (a i) (b 2).prod = true ∧ blkLe1 (a i) (b 3).prod = true ∧
              blkLe1 (a i) (b 4).prod = true := fun i ↦
            ⟨hle1_c hlm (ham i) (hbm 0) (hQ_mem haq i) (hQ_mem hbq 0),
             hle1_c hlm (ham i) (hbm 1) (hQ_mem haq i) (hQ_mem hbq 1),
             hle1_c hlm (ham i) (hbm 2) (hQ_mem haq i) (hQ_mem hbq 2),
             hle1_c hlm (ham i) (hbm 3) (hQ_mem haq i) (hQ_mem hbq 3),
             hle1_c hlm (ham i) (hbm 4) (hQ_mem haq i) (hQ_mem hbq 4)⟩
          exact ⟨⟨⟨⟨⟨⟨⟨⟨(hok 0).1, (hok 0).2.1⟩, (hok 0).2.2.1⟩, (hok 0).2.2.2.1⟩, (hok 0).2.2.2.2⟩,
            ⟨⟨⟨⟨(hok 1).1, (hok 1).2.1⟩, (hok 1).2.2.1⟩, (hok 1).2.2.2.1⟩, (hok 1).2.2.2.2⟩⟩,
            ⟨⟨⟨⟨(hok 2).1, (hok 2).2.1⟩, (hok 2).2.2.1⟩, (hok 2).2.2.2.1⟩, (hok 2).2.2.2.2⟩⟩,
            ⟨⟨⟨⟨(hok 3).1, (hok 3).2.1⟩, (hok 3).2.2.1⟩, (hok 3).2.2.2.1⟩, (hok 3).2.2.2.2⟩⟩,
            ⟨⟨⟨⟨(hok 4).1, (hok 4).2.1⟩, (hok 4).2.2.1⟩, (hok 4).2.2.2.1⟩, (hok 4).2.2.2.2⟩⟩
      obtain ⟨hne34, hc34⟩ := hcc (by decide) hc3m hc4m hc3q hc4q
      obtain ⟨hne35, hc35⟩ := hcc (by decide) hc3m hc5m hc3q hc5q
      obtain ⟨hne45, hc45⟩ := hcc (by decide) hc4m hc5m hc4q hc5q
      obtain ⟨_, hc43⟩ := hcc (by decide) hc4m hc3m hc4q hc3q
      obtain ⟨_, hc53⟩ := hcc (by decide) hc5m hc3m hc5q hc3q
      obtain ⟨_, hc54⟩ := hcc (by decide) hc5m hc4m hc5q hc4q
      exact exists_triple_head (hmemC (by decide) hc3m hc3p hc3q)
        (hmemC (by decide) hc4m hc4p hc4q) (hmemC (by decide) hc5m hc5p hc5q)
        hne34 hne35 hne45 fun x rest hx hrest ↦ by
        simp only [forceL_eq, filtL_eq, anyL_eq, List.any_eq_true, List.mem_reverse,
          List.mem_filter]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨mkC c4, ⟨hrest _ (by simp) hne34.symm, hc34⟩,
            mkC c5, ⟨hrest _ (by simp) hne35.symm, hc35⟩, hc45⟩
        · exact ⟨mkC c3, ⟨hrest _ (by simp) hne34, hc43⟩,
            mkC c5, ⟨hrest _ (by simp) hne45.symm, hc45⟩, hc35⟩
        · exact ⟨mkC c3, ⟨hrest _ (by simp) hne35, hc53⟩,
            mkC c4, ⟨hrest _ (by simp) hne45, hc54⟩, hc34⟩

/-- No `6`-class uniform resolvable block design with block size `4`, `5` blocks per class, and
cross-class intersection bound `1` exists on `20` points. -/
theorem not_exists_isUniformRBD_four_five_one_six :
    ¬ ∃ P : Fin 6 → Finset (Finset (Fin 20)), IsUniformRBD 4 5 1 P := by
  rintro ⟨P, hP⟩
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := exists_normalized_rbd hP
  have hG2 : IsGridClass (Q 2) :=
    ⟨hQ.isParallelClass 2, hQ.card_class 2, fun _ hB ↦ hQ.card_block hB,
      fun B hB i ↦ hQ.card_inter_le (by decide : (2 : Fin 6) ≠ 0) hB
        (hQ0 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      fun B hB j ↦ hQ.card_inter_le (by decide : (2 : Fin 6) ≠ 1) hB
        (hQ1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  obtain ⟨b, hbm, _, hbq⟩ := exists_class_blocks hG2
  obtain ⟨p, hp_mem, hp_rep⟩ := orbit_blocksMissingRow0 (b 4) (hbm 4)
  let π : Equiv.Perm (Fin 5) := Equiv.ofBijective (p5Apply p)
    (Finite.injective_iff_bijective.mp (perms24T_inj hp_mem))
  let e : Equiv.Perm (Fin 20) :=
    { toFun := fun k ↦ mkCell (π (cellRow k)) (π (cellCol k))
      invFun := fun k ↦ mkCell (π.symm (cellRow k)) (π.symm (cellCol k))
      left_inv := fun k ↦ by
        dsimp only
        have hne := π.injective.ne (cellRow_ne_cellCol k)
        rw [cellRow_mkCell _ _ hne, cellCol_mkCell _ _ hne, π.symm_apply_apply,
          π.symm_apply_apply, mkCell_row_col]
      right_inv := fun k ↦ by
        dsimp only
        have hne := π.symm.injective.ne (cellRow_ne_cellCol k)
        rw [cellRow_mkCell _ _ hne, cellCol_mkCell _ _ hne, π.apply_symm_apply,
          π.apply_symm_apply, mkCell_row_col] }
  let Q' : Fin 6 → Finset (Finset (Fin 20)) := fun l ↦ (Q l).map e.finsetCongr.toEmbedding
  have hQ' : IsUniformRBD 4 5 1 Q' := hQ.map e
  have hrow_map : ∀ i : Fin 5, (rowBlk i).map e.toEmbedding = rowBlk (π i) := fun i ↦
    Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cellRow_mkCell _ _ (π.injective.ne (cellRow_ne_cellCol x))).trans
          (congr_arg π (Finset.mem_filter.mp hx).2)⟩)
      (by rw [card_rowBlk, Finset.card_map, card_rowBlk])
  have hcol_map : ∀ j : Fin 5, (colBlk j).map e.toEmbedding = colBlk (π j) := fun j ↦
    Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cellCol_mkCell _ _ (π.injective.ne (cellRow_ne_cellCol x))).trans
          (congr_arg π (Finset.mem_filter.mp hx).2)⟩)
      (by rw [card_colBlk, Finset.card_map, card_colBlk])
  have hQ'0 : Q' 0 = Finset.univ.image rowBlk := by
    ext B; simp only [Q', hQ0, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hB⟩ ↦ ⟨π i, hB ▸ (hrow_map i).symm⟩,
      fun ⟨i, hi⟩ ↦
        ⟨rowBlk (π.symm i), ⟨π.symm i, rfl⟩, hi ▸ (hrow_map (π.symm i)).trans (by simp)⟩⟩
  have hQ'1 : Q' 1 = Finset.univ.image colBlk := by
    ext B; simp only [Q', hQ1, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, hB⟩ ↦ ⟨π j, hB ▸ (hcol_map j).symm⟩,
      fun ⟨j, hj⟩ ↦
        ⟨colBlk (π.symm j), ⟨π.symm j, rfl⟩, hj ▸ (hcol_map (π.symm j)).trans (by simp)⟩⟩
  have hB' : (blkSet (b 4)).map e.toEmbedding ∈ Q' 2 := Finset.mem_map.mpr
    ⟨blkSet (b 4), hbq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 4), rfl⟩
  have hdisj' : Disjoint ((blkSet (b 4)).map e.toEmbedding) (rowBlk 0) := by
    have hπ0 : π 0 = 0 := rfl
    rw [← hπ0, ← hrow_map 0]
    have hd0 : Disjoint (blkSet (b 4)) (rowBlk 0) := by
      rcases (wfBlk_of_mem_blkList (hbm 4)).2.2.2.2.2.1 with ⟨i, hi, hd⟩
      have hrp73 : (b 4).rp = 73 := (by decide : ∀ x ∈ blocksMissingRow0, x.rp = 73) (b 4) (hbm 4)
      exact ((rowSkipP_inj i 0).mp (hi.symm.trans hrp73)) ▸ hd
    exact Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
      rcases Finset.mem_map.mp hy1 with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_map.mp hy2 with ⟨x₂, hx₂, heq⟩
      exact Finset.disjoint_left.mp hd0 hx₁ (e.injective heq.symm ▸ hx₂)
  obtain ⟨r4, hr4m, hr4set⟩ := (exists_mem_blkList (hQ'.card_block hB')
    (fun i ↦ hQ'.card_inter_le (by decide : (2 : Fin 6) ≠ 0) hB'
      (hQ'0 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (fun j ↦ hQ'.card_inter_le (by decide : (2 : Fin 6) ≠ 1) hB'
      (hQ'1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))).1 hdisj'
  have hr4_prod : r4.prod = permProdT p (b 4).prod := by
    rw [(wfBlk_of_mem_blkList (t := 4) hr4m).2.1, hr4set, finsetProd, Finset.prod_map]; rfl
  rw [← hr4_prod] at hp_rep
  have hsk := skProd_of_rep_mem r4 hr4m
  have hchk := fun hs ↦ checkOneRep_true_of_rbd hQ' hQ'0 hQ'1 hr4m (hr4set ▸ hB') hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_rep
  rcases hp_rep with h | h | h | h | h
  · exact Bool.false_ne_true (checkRep0.symm.trans (h ▸ hsk.1 h ▸ hchk hints0))
  · exact Bool.false_ne_true (checkRep1.symm.trans (h ▸ hsk.2.1 h ▸ hchk hints1))
  · exact Bool.false_ne_true (checkRep2.symm.trans (h ▸ hsk.2.2.1 h ▸ hchk hints2))
  · exact Bool.false_ne_true (checkRep3.symm.trans (h ▸ hsk.2.2.2.1 h ▸ hchk hints3))
  · exact Bool.false_ne_true (checkRep4.symm.trans (h ▸ hsk.2.2.2.2 h ▸ hchk hints4))

end UniformRBDRefutation

/-! ### 2. Counterexamples to the Unedited $q + 1$ Count in Corollary 2 -/

section Counterexamples

/-- At `q = 5`, `e = 1`, `d = (q - e) * q = 20`, every hypothesis of the `(q - e) * q` real
Hadamard APRMUB parameter regime holds (`IsPrimePow 5`, `0 < 1 ≤ (3 / 2) * Real.sqrt 20`, and
`Matrix.ExistsHadamard 4`), yet no family of `q + 1 = 6` real orthonormal bases on `ℝ^20` with
`β = Real.sqrt (5 / 4)` and basis sparsity `1 - 1 / 5` exists. -/
theorem not_exists_q_add_one_aprmub_corollary_two_counterexample :
    IsPrimePow 5 ∧ 0 < (1 : ℕ) ∧ (1 : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt 20 ∧
      Matrix.ExistsHadamard 4 ∧
      ¬ ∃ M : Fin 6 → Matrix (Fin 20) (Fin 20) ℝ,
        IsAPRMUBFamily (Real.sqrt (5 / 4)) M ∧ HasBasisSparsity (1 - 1 / 5) M := by
  refine ⟨(by decide : Nat.Prime 5).isPrimePow, by omega, ?_, Matrix.existsHadamard_four, ?_⟩
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 20 by norm_num), Real.sqrt_nonneg 20]
  · rintro ⟨M, hM, hsp⟩
    exact not_exists_isUniformRBD_four_five_one_six
      (exists_isUniformRBD_of_six_sparse_aprmub_twenty hM hsp)

/-- Refutation of the universal `q + 1` APRMUB existence statement for `d = (q - e) * q`: the
parameters `q = 5`, `e = 1` satisfy every hypothesis yet admit no `q + 1 = 6` sparse APRMUBs. -/
theorem not_forall_exists_q_add_one_aprmub_corollary_two :
    ¬ ∀ q e : ℕ, IsPrimePow q → 0 < e → e < q →
      (e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((q - e) * q : ℕ) : ℝ) →
      Matrix.ExistsHadamard (q - e) →
      ∃ M : Fin (q + 1) → Matrix (Fin ((q - e) * q)) (Fin ((q - e) * q)) ℝ,
        IsAPRMUBFamily (Real.sqrt ((q : ℝ) / ((q - e : ℕ) : ℝ))) M ∧
          HasBasisSparsity (1 - 1 / (q : ℝ)) M := by
  intro hall
  rcases not_exists_q_add_one_aprmub_corollary_two_counterexample with ⟨hp, hpos, hle, hH, hnot⟩
  exact hnot (by simpa [Nat.cast_ofNat] using hall 5 1 hp hpos (by omega) (by simpa using hle) hH)

/-- Refutation of the universal combined `q + 1` APMUB/APRMUB existence assertion on
`d = (q - e) * q` coordinates (specialized at `q = 5`, `e = 1`). -/
theorem not_forall_corollary_two_unedited :
    ¬ ∀ q e : ℕ, IsPrimePow q → 0 < e →
      (e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((q - e) * q : ℕ) : ℝ) →
      (∃ M : Fin (q + 1) → Matrix (Fin ((q - e) * q)) (Fin ((q - e) * q)) ℂ,
        IsAPMUBFamily (Real.sqrt ((q : ℝ) / ((q - e : ℕ) : ℝ))) M ∧
          HasBasisSparsity (1 - 1 / (q : ℝ)) M ∧
          crossInnerMagnitudes M = {0, 1 / ((q - e : ℕ) : ℝ)}) ∧
      (Matrix.ExistsHadamard (q - e) →
        ∃ M : Fin (q + 1) → Matrix (Fin ((q - e) * q)) (Fin ((q - e) * q)) ℝ,
          IsAPRMUBFamily (Real.sqrt ((q : ℝ) / ((q - e : ℕ) : ℝ))) M ∧
            HasBasisSparsity (1 - 1 / (q : ℝ)) M ∧
            realCrossInnerMagnitudes M = {0, 1 / ((q - e : ℕ) : ℝ)}) := by
  intro hall
  rcases not_exists_q_add_one_aprmub_corollary_two_counterexample with ⟨hp, hpos, hle, hH, hnot⟩
  obtain ⟨M, hM, hsp, -⟩ := (hall 5 1 hp hpos (by simpa using hle)).2 hH
  exact hnot ⟨M, by simpa [Nat.cast_ofNat] using hM, by simpa [Nat.cast_ofNat] using hsp⟩

end Counterexamples

end Papers.arxiv_2402_03964
