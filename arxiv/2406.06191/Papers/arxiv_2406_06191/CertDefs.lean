module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

/-!
# Kernel-Checked Algorithm 1 Verifier Definitions (`Section 4` & `Theorem 1.3`)

Pure `Nat`/`Bool` fixed-point interval-arithmetic and Chebyshev/PQA certificate checker for
Algorithm 1 of Hilgart and Ziegler (`arXiv:2406.06191v1`) over `2 ≤ b ≤ 10000`.
This module has zero external imports so certificate leaf chunks elaborate with minimal memory
and kernel-reduction overhead under `by decide`.
-/

public section

namespace Papers.arxiv_2406_06191

/-- Fixed-point fractional bit precision (`224` bits). -/
@[expose] def prec : Nat := 224

/-- Fixed-point unit `2 ^ 224`. -/
@[expose] def oneFP : Nat := 1 <<< 224

/-- Uniform Matveev + LMN upper bound `2 ^ 64` on `m₂` over `2 ≤ b ≤ 10000`. -/
@[expose] def cmMax : Nat := 1 <<< 64

/-- Certified lower bound on `2 ^ 224 * log 2`. -/
@[expose] def cLn2Lo : Nat := 18687211020381960287278961438292188228571477255688502128730264377179
/-- Certified upper bound on `2 ^ 224 * log 2`. -/
@[expose] def cLn2Hi : Nat := 18687211020381960287278961438292188228571477255688502128730264377180
/-- Certified lower bound on `2 ^ 224 * log (4 / 3)`. -/
@[expose] def cB2Lo  : Nat := 7755893330395380101252658922159326134616381958750252041183441338316
/-- Certified upper bound on `2 ^ 224 * log (4 / 3)`. -/
@[expose] def cB2Hi  : Nat := 7755893330395380101252658922159326134616381958750252041183441338317
/-- Certified lower bound on `2 ^ 224 * log (8 / 7)`. -/
@[expose] def cB3Lo  : Nat := 3599999223547482217926922417135263445153116430026704860037152635733
/-- Certified upper bound on `2 ^ 224 * log (8 / 7)`. -/
@[expose] def cB3Hi  : Nat := 3599999223547482217926922417135263445153116430026704860037152635734
/-- Certified lower bound on `2 ^ 224 * log (16 / 15)`. -/
@[expose] def cB4Lo  : Nat := 1739955087845693027791006469043097370684433591767940980151059286999
/-- Certified upper bound on `2 ^ 224 * log (16 / 15)`. -/
@[expose] def cB4Hi  : Nat := 1739955087845693027791006469043097370684433591767940980151059287000
/-- Certified lower bound on `2 ^ 224 * log (32 / 31)`. -/
@[expose] def cB5Lo  : Nat := 855943213312540325076471561349310818701385033325804027115362083112
/-- Certified upper bound on `2 ^ 224 * log (32 / 31)`. -/
@[expose] def cB5Hi  : Nat := 855943213312540325076471561349310818701385033325804027115362083113
/-- Certified lower bound on `2 ^ 224 * log (64 / 63)`. -/
@[expose] def cB6Lo  : Nat := 424574863956282133153278823161727485814403091838706813673770935187
/-- Certified upper bound on `2 ^ 224 * log (64 / 63)`. -/
@[expose] def cB6Hi  : Nat := 424574863956282133153278823161727485814403091838706813673770935188

/-- Logarithmic binary search helper for bit-length up to `2 ^ 512`. -/
@[expose] def bitLenAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let shift := 1 <<< k
    if x >>> shift != 0 then
      bitLenAux k (x >>> shift) (acc + shift)
    else
      bitLenAux k x acc

/-- Strictly evaluate `x : Nat` to a flat literal before applying continuation `k`, preventing
call-by-name thunk accumulation in deep `decide` reductions. -/
@[expose] def withNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

theorem withNat_eq {α : Type} (x : Nat) (k : Nat → α) : withNat x k = k x := by
  cases x <;> rfl

/-- Bit-length of `x` (for `x < 2 ^ 512`). -/
@[expose] def bitLen (x : Nat) : Nat :=
  if x == 0 then 0 else bitLenAux 9 x 1

/-- Fast integer square root candidate for small `b`. -/
@[expose] def isqrtSmall (b : Nat) : Nat :=
  let s0 := 1 <<< ((bitLen b + 1) >>> 1)
  let s1 := (s0 + b / s0) >>> 1
  let s2 := (s1 + b / s1) >>> 1
  let s3 := (s2 + b / s2) >>> 1
  let s4 := (s3 + b / s3) >>> 1
  if s4 * s4 > b then s4 - 1 else s4

/-- Fast 224-bit fixed-point floor candidate for `√b`. -/
@[expose] def fpSqrtB (b sb : Nat) : Nat :=
  let n := b <<< 448
  let x0 := (sb <<< 224) + (1 <<< 223)
  let x1 := (x0 + n / x0) >>> 1
  let x2 := (x1 + n / x1) >>> 1
  let x3 := (x2 + n / x2) >>> 1
  let x4 := (x3 + n / x3) >>> 1
  let x5 := (x4 + n / x4) >>> 1
  let x6 := (x5 + n / x5) >>> 1
  let x7 := (x6 + n / x6) >>> 1
  let x8 := (x7 + n / x7) >>> 1
  if x8 * x8 > n then x8 - 1 else x8

/-- Fast 224-bit fixed-point floor candidate for `√(xn^2 - 1)`. -/
@[expose] def fpSqrtPredSq (xn : Nat) : Nat :=
  let n := (xn * xn - 1) <<< 448
  let x0 := xn <<< 224
  let x1 := (x0 + n / x0) >>> 1
  let x2 := (x1 + n / x1) >>> 1
  let x3 := (x2 + n / x2) >>> 1
  let x4 := (x3 + n / x3) >>> 1
  let x5 := (x4 + n / x4) >>> 1
  let x6 := (x5 + n / x5) >>> 1
  let x7 := (x6 + n / x6) >>> 1
  if x7 * x7 > n then x7 - 1 else x7

/-- Fast integer square root candidate for integers up to `~140` bits. -/
@[expose] def isqrt70 (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let x0 := 1 <<< ((bitLen n + 1) >>> 1)
    let x1 := (x0 + n / x0) >>> 1
    let x2 := (x1 + n / x1) >>> 1
    let x3 := (x2 + n / x2) >>> 1
    let x4 := (x3 + n / x3) >>> 1
    let x5 := (x4 + n / x4) >>> 1
    let x6 := (x5 + n / x5) >>> 1
    let x7 := (x6 + n / x6) >>> 1
    if x7 * x7 > n then x7 - 1 else x7

/-- State of Briggs range reduction for fixed-point natural logarithm. -/
structure BriggsState where
  /-- Current scaled argument `r` (`oneFP ≤ r`). -/
  r : Nat
  /-- Accumulated lower bound on `2 ^ 224 * log(x₀ / r)`. -/
  lo : Nat
  /-- Accumulated upper bound on `2 ^ 224 * log(x₀ / r)`. -/
  hi : Nat

/-- Result of a certified 224-bit fixed-point logarithm computation. -/
structure LnRes where
  /-- Lower bound on `2 ^ 224 * log(x / 2 ^ 224)`. -/
  lo : Nat
  /-- Upper bound on `2 ^ 224 * log(x / 2 ^ 224)`. -/
  hi : Nat
  /-- Validity flag certifying range-reduction invariants. -/
  ok : Bool

/-- Single Briggs range-reduction step multiplying `r` by `m / 2 ^ k` (`m = 2 ^ k - 1`) when
`m * r ≥ 2 ^ k * oneFP`. -/
@[expose] def briggsStep (m k cLo cHi : Nat) (st : BriggsState) : BriggsState :=
  if m * st.r >= (1 <<< k) * oneFP then
    withNat ((st.r * m) >>> k) fun r' =>
    withNat (st.lo + cLo) fun lo' =>
    withNat (st.hi + cHi + 1) fun hi' =>
    { r := r', lo := lo', hi := hi' }
  else
    st

theorem briggsStep_def (m k cLo cHi : Nat) (st : BriggsState) :
    briggsStep m k cLo cHi st =
      (if m * st.r >= (1 <<< k) * oneFP then
        { r := (st.r * m) >>> k, lo := st.lo + cLo, hi := st.hi + cHi + 1 }
      else st) := by
  simp only [briggsStep, withNat_eq]

/-- Ten-step Briggs range reduction chain on `BriggsState`. -/
@[expose] def briggsChain (st0 : BriggsState) : BriggsState :=
  briggsStep 63 6 cB6Lo cB6Hi <|
  briggsStep 63 6 cB6Lo cB6Hi <|
  briggsStep 31 5 cB5Lo cB5Hi <|
  briggsStep 31 5 cB5Lo cB5Hi <|
  briggsStep 15 4 cB4Lo cB4Hi <|
  briggsStep 15 4 cB4Lo cB4Hi <|
  briggsStep 7 3 cB3Lo cB3Hi <|
  briggsStep 7 3 cB3Lo cB3Hi <|
  briggsStep 3 2 cB2Lo cB2Hi <|
  briggsStep 3 2 cB2Lo cB2Hi st0

theorem briggsChain_def (st0 : BriggsState) :
    briggsChain st0 =
      (briggsStep 63 6 cB6Lo cB6Hi <|
      briggsStep 63 6 cB6Lo cB6Hi <|
      briggsStep 31 5 cB5Lo cB5Hi <|
      briggsStep 31 5 cB5Lo cB5Hi <|
      briggsStep 15 4 cB4Lo cB4Hi <|
      briggsStep 15 4 cB4Lo cB4Hi <|
      briggsStep 7 3 cB3Lo cB3Hi <|
      briggsStep 7 3 cB3Lo cB3Hi <|
      briggsStep 3 2 cB2Lo cB2Hi <|
      briggsStep 3 2 cB2Lo cB2Hi st0) := rfl

/-- Degree-33 fixed-point `atanh` Taylor sum `sLo` on `rf ∈ [oneFP, 64 / 63 * oneFP]`. -/
@[expose] def atanhTaylor (rf : Nat) : Nat :=
  let num := rf - oneFP
  let den := rf + oneFP
  let t0 := (num <<< 224) / den
  let t2 := (t0 * t0) >>> 224
  let p3 := (t0 * t2) >>> 224
  let p5 := (p3 * t2) >>> 224
  let p7 := (p5 * t2) >>> 224
  let p9 := (p7 * t2) >>> 224
  let p11 := (p9 * t2) >>> 224
  let p13 := (p11 * t2) >>> 224
  let p15 := (p13 * t2) >>> 224
  let p17 := (p15 * t2) >>> 224
  let p19 := (p17 * t2) >>> 224
  let p21 := (p19 * t2) >>> 224
  let p23 := (p21 * t2) >>> 224
  let p25 := (p23 * t2) >>> 224
  let p27 := (p25 * t2) >>> 224
  let p29 := (p27 * t2) >>> 224
  let p31 := (p29 * t2) >>> 224
  let p33 := (p31 * t2) >>> 224
  2 * (t0 + p3 / 3 + p5 / 5 + p7 / 7 + p9 / 9 + p11 / 11 + p13 / 13 +
    p15 / 15 + p17 / 17 + p19 / 19 + p21 / 21 + p23 / 23 + p25 / 25 + p27 / 27 +
    p29 / 29 + p31 / 31 + p33 / 33)

/-- Certified 224-bit interval logarithm `fpLnBounds x` for `x ≥ oneFP`. -/
@[expose] def fpLnBounds (x : Nat) : LnRes :=
  let sh := bitLen (x >>> 224) - 1
  let r0 := x >>> sh
  let ok0 := (oneFP <= r0) && (r0 < 2 * oneFP) &&
    ((r0 <<< sh) <= x) && (x < ((r0 + 1) <<< sh))
  let st0 : BriggsState := { r := r0, lo := sh * cLn2Lo, hi := sh * cLn2Hi + 1 }
  let stf := briggsChain st0
  let rf := stf.r
  let okf := ok0 && (oneFP <= rf) && (63 * rf <= 64 * oneFP)
  let sLo := atanhTaylor rf
  { lo := sLo + stf.lo, hi := sLo + 128 + stf.hi, ok := okf }

theorem fpLnBounds_def (x : Nat) :
    fpLnBounds x =
      (let sh := bitLen (x >>> 224) - 1
      let r0 := x >>> sh
      let ok0 := (oneFP <= r0) && (r0 < 2 * oneFP) &&
        ((r0 <<< sh) <= x) && (x < ((r0 + 1) <<< sh))
      let st0 : BriggsState := { r := r0, lo := sh * cLn2Lo, hi := sh * cLn2Hi + 1 }
      let stf := briggsChain st0
      let rf := stf.r
      let okf := ok0 && (oneFP <= rf) && (63 * rf <= 64 * oneFP)
      let sLo := atanhTaylor rf
      { lo := sLo + stf.lo, hi := sLo + 128 + stf.hi, ok := okf }) := rfl

/-- State of the periodic quadratic algorithm (PQA) computing `(minPellFourM b, minPellFourN b)`. -/
inductive PQARes where
  /-- Active PQA state `(P, Q, a, pPrev, pCurr, qPrev, qCurr)`. -/
  | step : Nat → Nat → Nat → Nat → Nat → Nat → Nat → PQARes
  /-- Terminated PQA state `(p, q, ok)`. -/
  | done : Nat → Nat → Bool → PQARes

/-- Single PQA transition step with explicit non-underflow and `Q' > qStop` checks. -/
@[expose] def pqaOne (b s qStop : Nat) (st : PQARes) : PQARes :=
  match st with
  | .done p q ok => .done p q ok
  | .step P Q a pPrev pCurr qPrev qCurr =>
    if P <= a * Q && Q > 0 then
      withNat (a * Q - P) fun P' =>
      if P' * P' < b && (b - P' * P') % Q == 0 then
        withNat ((b - P' * P') / Q) fun Q' =>
        if Q' == qStop then .done pCurr qCurr true
        else if Q' > qStop then
          withNat ((P' + s) / Q') fun a' =>
          if a' >= 1 then
            withNat (a' * pCurr + pPrev) fun pNext =>
            withNat (a' * qCurr + qPrev) fun qNext =>
            .step P' Q' a' pCurr pNext qCurr qNext
          else .done pCurr qCurr false
        else .done pCurr qCurr false
      else .done pCurr qCurr false
    else .done pCurr qCurr false

theorem pqaOne_step (b s qStop P Q a pPrev pCurr qPrev qCurr : Nat) :
    pqaOne b s qStop (.step P Q a pPrev pCurr qPrev qCurr) =
      (if P <= a * Q && Q > 0 then
        let P' := a * Q - P
        if P' * P' < b && (b - P' * P') % Q == 0 then
          let Q' := (b - P' * P') / Q
          if Q' == qStop then .done pCurr qCurr true
          else if Q' > qStop then
            let a' := (P' + s) / Q'
            if a' >= 1 then
              .step P' Q' a' pCurr (a' * pCurr + pPrev) qCurr (a' * qCurr + qPrev)
            else .done pCurr qCurr false
          else .done pCurr qCurr false
        else .done pCurr qCurr false
      else .done pCurr qCurr false) := by
  simp only [pqaOne, withNat_eq]

/-- Binary-tree PQA stepper executing up to `2 ^ d` steps at recursion depth `d`. -/
@[expose] def pqaTree (b s qStop : Nat) : Nat → PQARes → PQARes
  | 0, st => pqaOne b s qStop st
  | d + 1, st =>
    match pqaTree b s qStop d st with
    | .done p q ok => .done p q ok
    | st' => pqaTree b s qStop d st'

theorem pqaTree_succ (b s qStop d : Nat) (st : PQARes) :
    pqaTree b s qStop (d + 1) st =
      (match pqaTree b s qStop d st with
      | .done p q ok => .done p q ok
      | st' => pqaTree b s qStop d st') := rfl

/-- Result of computing `(minPellFourM b, minPellFourN b)` via PQA. -/
structure MinPellRes where
  /-- Minimal `M` solving `M^2 - b N^2 = ±4`. -/
  M : Nat
  /-- Minimal `N` solving `M^2 - b N^2 = ±4`. -/
  N : Nat
  /-- Validity flag certifying PQA termination at `Q' = qStop`. -/
  ok : Bool

/-- Compute `(minPellFourM b, minPellFourN b)` in `≤ 256` PQA steps (`d = 8`). -/
@[expose] def pqaMinPellFour (b s : Nat) : MinPellRes :=
  if b % 4 <= 1 then
    let P0 := b % 2
    let a0 := (P0 + s) >>> 1
    match pqaTree b s 2 8 (.step P0 2 a0 1 a0 0 1) with
    | .done p q ok =>
      { M := 2 * p - P0 * q, N := q, ok := ok && (P0 * q <= 2 * p) }
    | .step _ _ _ _ p _ q =>
      { M := 2 * p - P0 * q, N := q, ok := false }
  else
    match pqaTree b s 1 8 (.step 0 1 s 1 s 0 1) with
    | .done p q ok => { M := 2 * p, N := 2 * q, ok := ok }
    | .step _ _ _ _ p _ q => { M := 2 * p, N := 2 * q, ok := false }

theorem pqaMinPellFour_def (b s : Nat) :
    pqaMinPellFour b s =
      (if b % 4 <= 1 then
        let P0 := b % 2
        let a0 := (P0 + s) >>> 1
        match pqaTree b s 2 8 (.step P0 2 a0 1 a0 0 1) with
        | .done p q ok =>
          { M := 2 * p - P0 * q, N := q, ok := ok && (P0 * q <= 2 * p) }
        | .step _ _ _ _ p _ q =>
          { M := 2 * p - P0 * q, N := q, ok := false }
      else
        match pqaTree b s 1 8 (.step 0 1 s 1 s 0 1) with
        | .done p q ok => { M := 2 * p, N := 2 * q, ok := ok }
        | .step _ _ _ _ p _ q => { M := 2 * p, N := 2 * q, ok := false }) := rfl

/-- Unsigned absolute difference `|x - y|` on `Nat`. -/
@[expose] def natAbsDiff (x y : Nat) : Nat :=
  if x >= y then x - y else y - x

theorem natAbsDiff_def (x y : Nat) :
    natAbsDiff x y = (if x >= y then x - y else y - x) := rfl

/-- Unpack a variable-width convergent denominator `q` from the packed bitstream. -/
@[expose] def popQ (stream : Nat) : Nat × Nat :=
  if (stream &&& 1) == 0 then
    ((stream >>> 1) &&& ((1 <<< 79) - 1), stream >>> 80)
  else
    ((stream >>> 1) &&& ((1 <<< 143) - 1), stream >>> 144)

/-- Unpack `bits` low-order bits from the packed bitstream. -/
@[expose] def popBits (stream bits : Nat) : Nat × Nat :=
  (stream &&& ((1 <<< bits) - 1), stream >>> bits)

/-- Tail-recursive helper for the Chebyshev polynomial `T_l(u)` (`l ≤ 41`). -/
@[expose] def chebTLoop : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, t1 => t1
  | k + 1, u, t0, t1 => chebTLoop k u t1 (2 * u * t1 - t0)

theorem chebTLoop_zero (u t0 t1 : Nat) : chebTLoop 0 u t0 t1 = t1 := rfl

theorem chebTLoop_succ (k u t0 t1 : Nat) :
    chebTLoop (k + 1) u t0 t1 = chebTLoop k u t1 (2 * u * t1 - t0) := rfl

/-- Chebyshev polynomial of the first kind `T_l(u)` on `Nat`. -/
@[expose] def chebT (l u : Nat) : Nat :=
  if l == 0 then 1 else chebTLoop (l - 1) u 1 u

theorem chebT_zero (u : Nat) : chebT 0 u = 1 := rfl

theorem chebT_succ (k u : Nat) : chebT (k + 1) u = chebTLoop k u 1 u := rfl

/-- Depth-bounded binary exponentiation in `ℤ[(M + N √b)/2]`: returns `(ru, rv)` for `k < 2 ^ d`. -/
@[expose] def pellPowAux (b : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, ru, rv => (ru, rv)
  | d + 1, k, bu, bv, ru, rv =>
    withNat ((bu * bu + b * bv * bv) >>> 1) fun bu2 =>
    withNat (bu * bv) fun bv2 =>
    withNat (k >>> 1) fun k' =>
    if (k &&& 1) == 1 then
      withNat ((ru * bu + b * rv * bv) >>> 1) fun ru' =>
      withNat ((ru * bv + rv * bu) >>> 1) fun rv' =>
      pellPowAux b d k' bu2 bv2 ru' rv'
    else
      pellPowAux b d k' bu2 bv2 ru rv

theorem pellPowAux_zero (b k bu bv ru rv : Nat) :
    pellPowAux b 0 k bu bv ru rv = (ru, rv) := rfl

theorem pellPowAux_succ (b d k bu bv ru rv : Nat) :
    pellPowAux b (d + 1) k bu bv ru rv =
      (let bu2 := (bu * bu + b * bv * bv) >>> 1
      let bv2 := bu * bv
      if (k &&& 1) == 1 then
        pellPowAux b d (k >>> 1) bu2 bv2
          ((ru * bu + b * rv * bv) >>> 1) ((ru * bv + rv * bu) >>> 1)
      else
        pellPowAux b d (k >>> 1) bu2 bv2 ru rv) := by
  simp only [pellPowAux, withNat_eq]

/-- Compute the `u_k` coordinate of `((M + N √b) / 2) ^ k = (u_k + v_k √b) / 2` for `k < 128`. -/
@[expose] def pellUkFast (b M N k : Nat) : Nat :=
  (pellPowAux b 7 k M N 2 0).1

/-- Refute `x = T_p(u₀)` for an odd prime `p ≤ cl` using a witness `u` with `T_p(u) < x < T_p(u+1)`.
-/
@[expose] def checkOddPrime (x cl p bits stream : Nat) : Nat × Bool :=
  if p <= cl then
    let (u, st') := popBits stream bits
    (st', u >= 1 && chebT p u < x && x < chebT p (u + 1))
  else
    (stream, true)

theorem checkOddPrime_def (x cl p bits stream : Nat) :
    checkOddPrime x cl p bits stream =
      (if p <= cl then
        let (u, st') := popBits stream bits
        (st', u >= 1 && chebT p u < x && x < chebT p (u + 1))
      else (stream, true)) := rfl

/-- Refute all odd prime divisors `p ≤ cl` (`cl ≤ 40`) of the exponent `l`. -/
@[expose] def checkOddPrimesAll (x cl stream : Nat) : Nat × Bool :=
  let (s1, ok1) := checkOddPrime x cl 3 24 stream
  let (s2, ok2) := checkOddPrime x cl 5 15 s1
  let (s3, ok3) := checkOddPrime x cl 7 11 s2
  let (s4, ok4) := checkOddPrime x cl 11 11 s3
  let (s5, ok5) := checkOddPrime x cl 13 11 s4
  let (s6, ok6) := checkOddPrime x cl 17 11 s5
  let (s7, ok7) := checkOddPrime x cl 19 11 s6
  let (s8, ok8) := checkOddPrime x cl 23 11 s7
  let (s9, ok9) := checkOddPrime x cl 29 11 s8
  let (s10, ok10) := checkOddPrime x cl 31 11 s9
  let (s11, ok11) := checkOddPrime x cl 37 11 s10
  (s11, ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 && ok9 && ok10 && ok11 && cl <= 40)

theorem checkOddPrimesAll_def (x cl stream : Nat) :
    checkOddPrimesAll x cl stream =
      (let (s1, ok1) := checkOddPrime x cl 3 24 stream
      let (s2, ok2) := checkOddPrime x cl 5 15 s1
      let (s3, ok3) := checkOddPrime x cl 7 11 s2
      let (s4, ok4) := checkOddPrime x cl 11 11 s3
      let (s5, ok5) := checkOddPrime x cl 13 11 s4
      let (s6, ok6) := checkOddPrime x cl 17 11 s5
      let (s7, ok7) := checkOddPrime x cl 19 11 s6
      let (s8, ok8) := checkOddPrime x cl 23 11 s7
      let (s9, ok9) := checkOddPrime x cl 29 11 s8
      let (s10, ok10) := checkOddPrime x cl 31 11 s9
      let (s11, ok11) := checkOddPrime x cl 37 11 s10
      (s11, ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 && ok9 &&
        ok10 && ok11 && cl <= 40)) := rfl

/-- Baker–Davenport reduction certificate for `(b, n, l)` proving `n₂ ≤ cn2`. -/
@[expose] def verifyBDPower (b M N l qNext cn2 lGamLo muNLo muNHi tauLo tauHi nBd : Nat) : Bool :=
  let muMid := (muNLo + muNHi) >>> 1
  let pMu := (qNext * muMid + (1 <<< 223)) >>> 224
  let pShift := pMu <<< 224
  let dLo := natAbsDiff (qNext * muNLo) pShift
  let dHi := natAbsDiff (qNext * muNHi) pShift
  let dMuHi := if dLo >= dHi then dLo else dHi
  let kTau := (qNext * tauLo) >>> 224
  let sameFloor := ((qNext * tauHi) >>> 224) == kTau
  let remLo := qNext * tauLo - (kTau <<< 224)
  let remHi := ((kTau + 1) <<< 224) - qNext * tauHi
  let dTauLo := if remLo <= remHi then remLo else remHi
  if qNext >= 1 && cn2 < 120 && muNLo <= muNHi && tauLo <= tauHi &&
      sameFloor && dTauLo > 0 && 3 * nBd * dMuHi < dTauLo then
    let ukp := pellUkFast b M N (cn2 + 1)
    let rhsBd := 3 * oneFP * qNext * l * (4 * b + 2) * oneFP
    ukp >= 2 && (ukp - 1) * (ukp - 1) * dTauLo * lGamLo >= rhsBd
  else false

theorem verifyBDPower_def (b M N l qNext cn2 lGamLo muNLo muNHi tauLo tauHi nBd : Nat) :
    verifyBDPower b M N l qNext cn2 lGamLo muNLo muNHi tauLo tauHi nBd =
      (let muMid := (muNLo + muNHi) >>> 1
      let pMu := (qNext * muMid + (1 <<< 223)) >>> 224
      let pShift := pMu <<< 224
      let dLo := natAbsDiff (qNext * muNLo) pShift
      let dHi := natAbsDiff (qNext * muNHi) pShift
      let dMuHi := if dLo >= dHi then dLo else dHi
      let kTau := (qNext * tauLo) >>> 224
      let sameFloor := ((qNext * tauHi) >>> 224) == kTau
      let remLo := qNext * tauLo - (kTau <<< 224)
      let remHi := ((kTau + 1) <<< 224) - qNext * tauHi
      let dTauLo := if remLo <= remHi then remLo else remHi
      if qNext >= 1 && cn2 < 120 && muNLo <= muNHi && tauLo <= tauHi &&
          sameFloor && dTauLo > 0 && 3 * nBd * dMuHi < dTauLo then
        let ukp := pellUkFast b M N (cn2 + 1)
        let rhsBd := 3 * oneFP * qNext * l * (4 * b + 2) * oneFP
        ukp >= 2 && (ukp - 1) * (ukp - 1) * dTauLo * lGamLo >= rhsBd
      else false) := rfl

/-- State of the inner loop checking `(x_{n'}^2 - 1) / (x_n^2 - 1)` is not a rational square. -/
inductive Loop2State where
  /-- Active inner-loop state `(idx, uk, vk)`. -/
  | run : Nat → Nat → Nat → Loop2State
  /-- Terminated inner-loop state `ok`. -/
  | stop : Bool → Loop2State

/-- Single step of the inner square-ratio elimination loop over `1 ≤ idx ≤ maxN2`. -/
@[expose] def step2One (b M N n x maxN2 : Nat) (st : Loop2State) : Loop2State :=
  match st with
  | .stop ok => .stop ok
  | .run idx uk vk =>
    if idx > maxN2 then .stop true
    else
      withNat ((uk * M + b * vk * N) >>> 1) fun uk' =>
      withNat ((uk * N + vk * M) >>> 1) fun vk' =>
      let okHere :=
        if idx > n && (uk' &&& 1) == 0 && (vk' &&& 1) == 0 then
          let z2 := uk' >>> 1
          let x2 := vk' >>> 1
          if z2 * z2 == b * x2 * x2 + 1 && x2 > x then
            let numSq := x2 * x2 - 1
            let denSq := x * x - 1
            let g := Nat.gcd numSq denSq
            let rn := numSq / g
            let rd := denSq / g
            let srn := isqrt70 rn
            let srd := isqrt70 rd
            srn * srn <= rn && rn < (srn + 1) * (srn + 1) &&
            srd * srd <= rd && rd < (srd + 1) * (srd + 1) &&
            !(srn * srn == rn && srd * srd == rd)
          else true
        else true
      if okHere then
        withNat (idx + 1) fun idx' => .run idx' uk' vk'
      else .stop false

theorem step2One_run (b M N n x maxN2 idx uk vk : Nat) :
    step2One b M N n x maxN2 (.run idx uk vk) =
      (if idx > maxN2 then .stop true
      else
        let uk' := (uk * M + b * vk * N) >>> 1
        let vk' := (uk * N + vk * M) >>> 1
        let okHere :=
          if idx > n && (uk' &&& 1) == 0 && (vk' &&& 1) == 0 then
            let z2 := uk' >>> 1
            let x2 := vk' >>> 1
            if z2 * z2 == b * x2 * x2 + 1 && x2 > x then
              let numSq := x2 * x2 - 1
              let denSq := x * x - 1
              let g := Nat.gcd numSq denSq
              let rn := numSq / g
              let rd := denSq / g
              let srn := isqrt70 rn
              let srd := isqrt70 rd
              srn * srn <= rn && rn < (srn + 1) * (srn + 1) &&
              srd * srd <= rd && rd < (srd + 1) * (srd + 1) &&
              !(srn * srn == rn && srd * srd == rd)
            else true
          else true
        if okHere then .run (idx + 1) uk' vk' else .stop false) := by
  simp only [step2One, withNat_eq]

/-- Binary-tree stepper for `step2One` executing up to `2 ^ d` steps. -/
@[expose] def step2Tree (b M N n x maxN2 : Nat) : Nat → Loop2State → Loop2State
  | 0, st => step2One b M N n x maxN2 st
  | d + 1, st =>
    match step2Tree b M N n x maxN2 d st with
    | .stop ok => .stop ok
    | st' => step2Tree b M N n x maxN2 d st'

theorem step2Tree_succ (b M N n x maxN2 d : Nat) (st : Loop2State) :
    step2Tree b M N n x maxN2 (d + 1) st =
      (match step2Tree b M N n x maxN2 d st with
      | .stop ok => .stop ok
      | st' => step2Tree b M N n x maxN2 d st') := rfl

/-- Execute `step2Tree` (`d = 7`, up to `128` steps) to refute all `n < n' ≤ maxN2`. -/
@[expose] def checkSecondLoop (b M N n x maxN2 : Nat) : Bool :=
  if maxN2 <= n then true
  else
    match step2Tree b M N n x maxN2 7 (.run 1 2 0) with
    | .stop ok => ok
    | .run _ _ _ => false

theorem checkSecondLoop_def (b M N n x maxN2 : Nat) :
    checkSecondLoop b M N n x maxN2 =
      (if maxN2 <= n then true
      else
        match step2Tree b M N n x maxN2 7 (.run 1 2 0) with
        | .stop ok => ok
        | .run _ _ _ => false) := rfl

/-- Certify a single candidate `x = x_n` (`x^2 > 1 + b`) via Chebyshev prime-exponent refutation,
Baker–Davenport reduction, and rational square-ratio elimination. -/
@[expose] def checkCandidateX (b M N uMin n x lEpsLo lEpsHi lSbLo lSbHi l2sbHi stream : Nat) : Nat × Bool :=
  let sf := fpSqrtPredSq x
  let nPred := (x * x - 1) <<< 448
  let okSf := sf * sf <= nPred && nPred < (sf + 1) * (sf + 1)
  let gamLo := (x <<< 224) + sf
  let gLn := fpLnBounds gamLo
  let lGamLo := gLn.lo
  let lGamHi := gLn.hi + 2
  let muNLo := (lEpsLo <<< 224) / lGamHi
  let muNHi := ((lEpsHi <<< 224) + lGamLo - 1) / lGamLo
  let (cl, s1) := popBits stream 6
  let okCl := cl >= 1 && chebT (cl + 1) uMin > x
  let (s2, okOdd) := checkOddPrimesAll x cl s1
  let w2 := isqrt70 ((x + 1) >>> 1)
  let okW2 := w2 * w2 <= ((x + 1) >>> 1) && ((x + 1) >>> 1) < (w2 + 1) * (w2 + 1)
  let isT2 := 2 * w2 * w2 == x + 1
  let (q1, s3) := popQ s2
  let (cn2_1, s4) := popBits s3 7
  let nBd1 := (cmMax * lGamHi + l2sbHi) / lEpsLo + 1
  let tauLo1 := (lSbLo <<< 224) / lGamHi
  let tauHi1 := ((lSbHi <<< 224) + lGamLo - 1) / lGamLo
  let okBd1 := verifyBDPower b M N 1 q1 cn2_1 lGamLo muNLo muNHi tauLo1 tauHi1 nBd1
  if cl >= 2 && isT2 then
    let w4 := isqrt70 ((w2 + 1) >>> 1)
    let okNo4 := w4 * w4 <= ((w2 + 1) >>> 1) && ((w2 + 1) >>> 1) < (w4 + 1) * (w4 + 1) &&
      !(2 * w4 * w4 == w2 + 1)
    let (q2, s5) := popQ s4
    let (cn2_2, s6) := popBits s5 7
    let nBd2 := (cmMax * lGamHi + 2 * l2sbHi) / lEpsLo + 1
    let tauLo2 := ((2 * lSbLo) <<< 224) / lGamHi
    let tauHi2 := (((2 * lSbHi) <<< 224) + lGamLo - 1) / lGamLo
    let okBd2 := verifyBDPower b M N 2 q2 cn2_2 lGamLo muNLo muNHi tauLo2 tauHi2 nBd2
    let maxN2 := if cn2_2 > cn2_1 then cn2_2 else cn2_1
    let ok2Loop := checkSecondLoop b M N n x maxN2
    (s6, okSf && gLn.ok && lGamLo > 0 && okCl && okOdd && okW2 &&
      okBd1 && okNo4 && okBd2 && ok2Loop)
  else
    let ok2Loop := checkSecondLoop b M N n x cn2_1
    (s4, okSf && gLn.ok && lGamLo > 0 && okCl && okOdd && okW2 && okBd1 && ok2Loop)

theorem checkCandidateX_def (b M N uMin n x lEpsLo lEpsHi lSbLo lSbHi l2sbHi stream : Nat) :
    checkCandidateX b M N uMin n x lEpsLo lEpsHi lSbLo lSbHi l2sbHi stream =
      (let sf := fpSqrtPredSq x
      let nPred := (x * x - 1) <<< 448
      let okSf := sf * sf <= nPred && nPred < (sf + 1) * (sf + 1)
      let gamLo := (x <<< 224) + sf
      let gLn := fpLnBounds gamLo
      let lGamLo := gLn.lo
      let lGamHi := gLn.hi + 2
      let muNLo := (lEpsLo <<< 224) / lGamHi
      let muNHi := ((lEpsHi <<< 224) + lGamLo - 1) / lGamLo
      let (cl, s1) := popBits stream 6
      let okCl := cl >= 1 && chebT (cl + 1) uMin > x
      let (s2, okOdd) := checkOddPrimesAll x cl s1
      let w2 := isqrt70 ((x + 1) >>> 1)
      let okW2 := w2 * w2 <= ((x + 1) >>> 1) && ((x + 1) >>> 1) < (w2 + 1) * (w2 + 1)
      let isT2 := 2 * w2 * w2 == x + 1
      let (q1, s3) := popQ s2
      let (cn2_1, s4) := popBits s3 7
      let nBd1 := (cmMax * lGamHi + l2sbHi) / lEpsLo + 1
      let tauLo1 := (lSbLo <<< 224) / lGamHi
      let tauHi1 := ((lSbHi <<< 224) + lGamLo - 1) / lGamLo
      let okBd1 := verifyBDPower b M N 1 q1 cn2_1 lGamLo muNLo muNHi tauLo1 tauHi1 nBd1
      if cl >= 2 && isT2 then
        let w4 := isqrt70 ((w2 + 1) >>> 1)
        let okNo4 := w4 * w4 <= ((w2 + 1) >>> 1) && ((w2 + 1) >>> 1) < (w4 + 1) * (w4 + 1) &&
          !(2 * w4 * w4 == w2 + 1)
        let (q2, s5) := popQ s4
        let (cn2_2, s6) := popBits s5 7
        let nBd2 := (cmMax * lGamHi + 2 * l2sbHi) / lEpsLo + 1
        let tauLo2 := ((2 * lSbLo) <<< 224) / lGamHi
        let tauHi2 := (((2 * lSbHi) <<< 224) + lGamLo - 1) / lGamLo
        let okBd2 := verifyBDPower b M N 2 q2 cn2_2 lGamLo muNLo muNHi tauLo2 tauHi2 nBd2
        let maxN2 := if cn2_2 > cn2_1 then cn2_2 else cn2_1
        let ok2Loop := checkSecondLoop b M N n x maxN2
        (s6, okSf && gLn.ok && lGamLo > 0 && okCl && okOdd && okW2 &&
          okBd1 && okNo4 && okBd2 && ok2Loop)
      else
        let ok2Loop := checkSecondLoop b M N n x cn2_1
        (s4, okSf && gLn.ok && lGamLo > 0 && okCl && okOdd && okW2 && okBd1 && ok2Loop)) := rfl

/-- State of the outer candidate enumeration loop `1 ≤ n ≤ cn1`. -/
inductive CandState where
  /-- Active outer-loop state `(n, uk, vk, stream)`. -/
  | run : Nat → Nat → Nat → Nat → CandState
  /-- Terminated outer-loop state `ok`. -/
  | stop : Bool → CandState

/-- Single step of the outer candidate enumeration loop over `1 ≤ n ≤ cn1`. -/
@[expose] def candOne (b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 : Nat)
    (st : CandState) : CandState :=
  match st with
  | .stop ok => .stop ok
  | .run n uk vk strm =>
    if n > cn1 then .stop true
    else
      withNat ((uk * M + b * vk * N) >>> 1) fun uk' =>
      withNat ((uk * N + vk * M) >>> 1) fun vk' =>
      withNat (n + 1) fun n' =>
      if (uk' &&& 1) == 0 && (vk' &&& 1) == 0 then
        let z := uk' >>> 1
        let x := vk' >>> 1
        if z * z == b * x * x + 1 && x * x > 1 + b then
          let (strm', okX) :=
            checkCandidateX b M N uMin n x lEpsLo lEpsHi lSbLo lSbHi l2sbHi strm
          if okX then
            withNat strm' fun strm'' => .run n' uk' vk' strm''
          else .stop false
        else .run n' uk' vk' strm
      else .run n' uk' vk' strm

theorem candOne_run (b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 n uk vk strm : Nat) :
    candOne b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 (.run n uk vk strm) =
      (if n > cn1 then .stop true
      else
        let uk' := (uk * M + b * vk * N) >>> 1
        let vk' := (uk * N + vk * M) >>> 1
        if (uk' &&& 1) == 0 && (vk' &&& 1) == 0 then
          let z := uk' >>> 1
          let x := vk' >>> 1
          if z * z == b * x * x + 1 && x * x > 1 + b then
            let (strm', okX) :=
              checkCandidateX b M N uMin n x lEpsLo lEpsHi lSbLo lSbHi l2sbHi strm
            if okX then .run (n + 1) uk' vk' strm' else .stop false
          else .run (n + 1) uk' vk' strm
        else .run (n + 1) uk' vk' strm) := by
  simp only [candOne, withNat_eq]

/-- Binary-tree stepper for `candOne` executing up to `2 ^ d` steps. -/
@[expose] def candTree (b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 : Nat) :
    Nat → CandState → CandState
  | 0, st => candOne b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 st
  | d + 1, st =>
    match candTree b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 d st with
    | .stop ok => .stop ok
    | st' => candTree b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 d st'

theorem candTree_succ (b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 d : Nat)
    (st : CandState) :
    candTree b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 (d + 1) st =
      (match candTree b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 d st with
      | .stop ok => .stop ok
      | st' => candTree b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 d st') := rfl

/-- Execute `candTree` (`d = 7`, up to `128` steps) over `1 ≤ n ≤ cn1`. -/
@[expose] def runCandLoop (b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 s2 : Nat) : Bool :=
  match candTree b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 7 (.run 1 2 0 s2) with
  | .stop ok => ok
  | .run _ _ _ _ => false

theorem runCandLoop_def (b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 s2 : Nat) :
    runCandLoop b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 s2 =
      (match candTree b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 7 (.run 1 2 0 s2) with
      | .stop ok => ok
      | .run _ _ _ _ => false) := rfl

/-- Complete Algorithm 1 certificate check for a single parameter `b ≥ 2`. -/
@[expose] def checkSingleB (b stream0 : Nat) : Bool :=
  let s := isqrtSmall b
  if s * s == b then true
  else
    let okSq := s * s < b && b < (s + 1) * (s + 1)
    let mp := pqaMinPellFour b s
    withNat mp.M fun M =>
    withNat mp.N fun N =>
    let okMN := M >= 1 && N >= 1 && M < (1 <<< 350) && N < (1 <<< 350) &&
      !(b == 5 && M == 3) &&
      (M * M == b * N * N + 4 || M * M + 4 == b * N * N)
    let sbLo := fpSqrtB b s
    let bShift := b <<< 448
    let okSb := sbLo * sbLo <= bShift && bShift < (sbLo + 1) * (sbLo + 1)
    let epsLo := (M * oneFP + N * sbLo) >>> 1
    let epsHi := ((M * oneFP + N * (sbLo + 1)) >>> 1) + 1
    let okEps := oneFP <= epsLo && epsLo <= epsHi && (epsHi - epsLo) * oneFP <= 4 * epsLo
    let eLn := fpLnBounds epsLo
    let lEpsLo := eLn.lo
    let lEpsHi := eLn.hi + 4
    let bLn := fpLnBounds (b <<< 224)
    let lSbLo := bLn.lo >>> 1
    let lSbHi := (bLn.hi + 1) >>> 1
    let muLo := (lSbLo <<< 224) / lEpsHi
    let muHi := ((lSbHi <<< 224) + lEpsLo - 1) / lEpsLo
    let muMid := (muLo + muHi) >>> 1
    let (qStep1, s1) := popQ stream0
    let (cn1, s2) := popBits s1 7
    let pStep1 := (qStep1 * muMid + (1 <<< 223)) >>> 224
    let pShift := pStep1 <<< 224
    let errLo := natAbsDiff (qStep1 * muLo) pShift
    let errHi := natAbsDiff (qStep1 * muHi) pShift
    let errMax := if errLo >= errHi then errLo else errHi
    let okQ1 := muLo <= muHi && qStep1 >= cmMax &&
      errMax * 2 * cmMax < oneFP && Nat.gcd pStep1 qStep1 == 1
    let ukCn1 := pellUkFast b M N (cn1 + 1)
    let okCn1 := cn1 < 120 && ukCn1 >= 2 &&
      (ukCn1 - 1) * (ukCn1 - 1) * lEpsLo >= 2 * qStep1 * cmMax * (4 * b + 2) * oneFP
    let sB1 := isqrtSmall (b + 1)
    let okSB1 := sB1 * sB1 <= b + 1 && b + 1 < (sB1 + 1) * (sB1 + 1)
    let uMin := sB1 + 1
    let l2sbHi := cLn2Hi + lSbHi
    let okHeader := okSq && mp.ok && okMN && okSb && okEps && eLn.ok && bLn.ok &&
      okQ1 && okCn1 && okSB1 && lEpsLo > 0
    okHeader && runCandLoop b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 s2

theorem checkSingleB_def (b stream0 : Nat) :
    checkSingleB b stream0 =
      (let s := isqrtSmall b
      if s * s == b then true
      else
        let okSq := s * s < b && b < (s + 1) * (s + 1)
        let mp := pqaMinPellFour b s
        let M := mp.M
        let N := mp.N
        let okMN := M >= 1 && N >= 1 && M < (1 <<< 350) && N < (1 <<< 350) &&
          !(b == 5 && M == 3) &&
          (M * M == b * N * N + 4 || M * M + 4 == b * N * N)
        let sbLo := fpSqrtB b s
        let bShift := b <<< 448
        let okSb := sbLo * sbLo <= bShift && bShift < (sbLo + 1) * (sbLo + 1)
        let epsLo := (M * oneFP + N * sbLo) >>> 1
        let epsHi := ((M * oneFP + N * (sbLo + 1)) >>> 1) + 1
        let okEps := oneFP <= epsLo && epsLo <= epsHi && (epsHi - epsLo) * oneFP <= 4 * epsLo
        let eLn := fpLnBounds epsLo
        let lEpsLo := eLn.lo
        let lEpsHi := eLn.hi + 4
        let bLn := fpLnBounds (b <<< 224)
        let lSbLo := bLn.lo >>> 1
        let lSbHi := (bLn.hi + 1) >>> 1
        let muLo := (lSbLo <<< 224) / lEpsHi
        let muHi := ((lSbHi <<< 224) + lEpsLo - 1) / lEpsLo
        let muMid := (muLo + muHi) >>> 1
        let (qStep1, s1) := popQ stream0
        let (cn1, s2) := popBits s1 7
        let pStep1 := (qStep1 * muMid + (1 <<< 223)) >>> 224
        let pShift := pStep1 <<< 224
        let errLo := natAbsDiff (qStep1 * muLo) pShift
        let errHi := natAbsDiff (qStep1 * muHi) pShift
        let errMax := if errLo >= errHi then errLo else errHi
        let okQ1 := muLo <= muHi && qStep1 >= cmMax &&
          errMax * 2 * cmMax < oneFP && Nat.gcd pStep1 qStep1 == 1
        let ukCn1 := pellUkFast b M N (cn1 + 1)
        let okCn1 := cn1 < 120 && ukCn1 >= 2 &&
          (ukCn1 - 1) * (ukCn1 - 1) * lEpsLo >= 2 * qStep1 * cmMax * (4 * b + 2) * oneFP
        let sB1 := isqrtSmall (b + 1)
        let okSB1 := sB1 * sB1 <= b + 1 && b + 1 < (sB1 + 1) * (sB1 + 1)
        let uMin := sB1 + 1
        let l2sbHi := cLn2Hi + lSbHi
        let okHeader := okSq && mp.ok && okMN && okSb && okEps && eLn.ok && bLn.ok &&
          okQ1 && okCn1 && okSB1 && lEpsLo > 0
        okHeader && runCandLoop b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 s2) := by
  simp only [checkSingleB, withNat_eq]

/-- Pack 192-bit limbs (most-significant limb first) into a single `Nat` certificate stream. -/
@[expose] def packHex : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, x :: xs => withNat ((acc <<< 192) ||| x) fun acc' => packHex acc' xs

/-- Balanced binary certificate tree over an integer subrange `[lo, hi]` of `b`-values. -/
inductive CertNode where
  /-- Single-`b` leaf `(b, packedStream)`. -/
  | leaf : Nat → Nat → CertNode
  /-- Internal binary split `(left, right)`. -/
  | node : CertNode → CertNode → CertNode

/-- Recursively verify a `CertNode` over `[lo, hi]` at logarithmic (`≤ 7`) stack depth. -/
@[expose] def verifyNode : CertNode → Nat → Nat → Bool
  | .leaf b w, lo, hi => lo == b && hi == b && checkSingleB b w
  | .node l r, lo, hi =>
    let mid := (lo + hi) >>> 1
    lo <= mid && mid < hi && verifyNode l lo mid && verifyNode r (mid + 1) hi

theorem verifyNode_leaf (b w lo hi : Nat) :
    verifyNode (.leaf b w) lo hi = (lo == b && hi == b && checkSingleB b w) := rfl

theorem verifyNode_node (l r : CertNode) (lo hi : Nat) :
    verifyNode (.node l r) lo hi =
      (let mid := (lo + hi) >>> 1
      lo <= mid && mid < hi && verifyNode l lo mid && verifyNode r (mid + 1) hi) := rfl

end Papers.arxiv_2406_06191
