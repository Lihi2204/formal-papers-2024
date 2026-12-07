module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marc Sac-Épée, "Small degree Salem
   numbers with trace -3", arXiv:2404.03288, https://arxiv.org/abs/2404.03288. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Fast Integer-Pair Definitions for Flammang Certificates

Kernel-reducible integer-pair (`QVal := Int × Nat`) arithmetic, scaled polynomial Taylor shifting,
and chunked interval checks used by `decide` in the certified Flammang auxiliary-function modules.
-/

public section

namespace Papers.arxiv_2404_03288

/-- Rational number represented as an integer numerator and natural denominator `(n, d)`. -/
abbrev QVal := Int × Nat

/-- Check that a `QVal` has a strictly positive denominator. -/
@[expose] def qPos (a : QVal) : Bool := decide (0 < a.2)

/-- Zero as a `QVal`. -/
@[expose] def qZero : QVal := (0, 1)

/-- Rational equality check on `QVal` pairs with positive denominators. -/
@[expose] def qEq (a b : QVal) : Bool := decide (a.1 * (b.2 : Int) == b.1 * (a.2 : Int))

/-- Rational `≤` check on `QVal` pairs with positive denominators. -/
@[expose] def qLe (a b : QVal) : Bool := decide (a.1 * (b.2 : Int) ≤ b.1 * (a.2 : Int))

/-- Rational `<` check on `QVal` pairs with positive denominators. -/
@[expose] def qLt (a b : QVal) : Bool := decide (a.1 * (b.2 : Int) < b.1 * (a.2 : Int))

/-- Maximum of two `QVal` values with positive denominators. -/
@[expose] def qMax (a b : QVal) : QVal := if qLe a b then b else a

/-- Reduce `(n, d)` by `Nat.gcd n.natAbs d`. -/
@[expose] def qNorm (n : Int) (d : Nat) : QVal :=
  if d == 0 then (0, 1)
  else
    let g := Nat.gcd n.natAbs d
    (n / (g : Int), d / g)

/-- Reduced addition of two `QVal` values. -/
@[expose] def qAddN (a b : QVal) : QVal :=
  if a.2 == b.2 then (a.1 + b.1, a.2)
  else qNorm (a.1 * (b.2 : Int) + b.1 * (a.2 : Int)) (a.2 * b.2)

/-- Reduced subtraction of two `QVal` values. -/
@[expose] def qSubN (a b : QVal) : QVal :=
  if a.2 == b.2 then (a.1 - b.1, a.2)
  else qNorm (a.1 * (b.2 : Int) - b.1 * (a.2 : Int)) (a.2 * b.2)

/-- Reduced multiplication of two `QVal` values. -/
@[expose] def qMulN (a b : QVal) : QVal := qNorm (a.1 * b.1) (a.2 * b.2)

/-- Reduced division of two `QVal` values. -/
@[expose] def qDivN (a b : QVal) : QVal :=
  if b.1 == 0 then (0, 1)
  else if b.1 < 0 then qNorm (-a.1 * (b.2 : Int)) (a.2 * b.1.natAbs)
  else qNorm (a.1 * (b.2 : Int)) (a.2 * b.1.natAbs)

/-- Integer linear-shift helper representing `prev + (p + u) * B(u)`. -/
@[expose] def addLinInt (prev p : Int) : List Int → List Int
  | [] => [prev]
  | a :: as => (p * a + prev) :: addLinInt a p as

/-- Integer Horner step `c + (p + u) * B(u)`. -/
@[expose] def polyShiftConsInt (c p : Int) : List Int → List Int
  | [] => [c]
  | a :: as => (c + p * a) :: addLinInt a p as

/-- Compute `(B, q^(deg))` such that `q^deg * P((p + u) / q) = B(u)`. -/
@[expose] def shiftPolyIntAux : List Int → Int → Int → List Int × Int
  | [], _, _ => ([], 1)
  | [c], _, _ => ([c], 1)
  | c :: cs, p, q =>
    let r := shiftPolyIntAux cs p q
    let qPow := r.2 * q
    (polyShiftConsInt (c * qPow) p r.1, qPow)

/-- Integer Horner evaluation for `taylorL1Q` scaled by `u = uN / uD`. -/
@[expose] def taylorL1Int (b : List Int) (uN uD : Nat) : Nat × Nat :=
  (b.drop 1).foldr (fun bi acc ↦ (bi.natAbs * acc.2 + uN * acc.1, acc.2 * uD)) (0, 1)

/-- Integer Horner evaluation for `taylorL2Q` scaled by `u = uN / uD`. -/
@[expose] def taylorL2Int (b : List Int) (uN uD : Nat) : Nat × Nat :=
  ((b.drop 2).zipIdx 2).foldr
    (fun p acc ↦ (p.1.natAbs * p.2 * (p.2 - 1) * acc.2 + uN * acc.1, acc.2 * uD)) (0, 1)

/-- Integer-cleared version of `logUpperOk`. -/
@[expose] def logUpperOkZ (u : QVal) (nzl : Nat × QVal × QVal) : Bool :=
  let n := nzl.1
  let z := nzl.2.1
  let lo := nzl.2.2
  let a := z.1
  let b := (z.2 : Int)
  let aa := (z.1.natAbs : Int)
  let b2 := b * b
  let b3 := b2 * b
  let b4 := b2 * b2
  let b5 := b4 * b
  let b6 := b3 * b3
  let b7 := b4 * b3
  let b8 := b4 * b4
  let b9 := b5 * b4
  let b10 := b5 * b5
  let a2 := a * a
  let a3 := a2 * a
  let a4 := a2 * a2
  let a5 := a4 * a
  let a6 := a3 * a3
  let a7 := a4 * a3
  let a8 := a4 * a4
  let a9 := a5 * a4
  let aa2 := aa * aa
  let aa4 := aa2 * aa2
  let aa5 := aa4 * aa
  let aa10 := aa5 * aa5
  let lhs := lo.1 * (36288000 * b10)
  let rhs := (lo.2 : Int) * (
    36288000 * b10 + 36288000 * a * b9 + 18144000 * a2 * b8 + 6048000 * a3 * b7 +
    1512000 * a4 * b6 + 302400 * a5 * b5 + 50400 * a6 * b4 + 7200 * a7 * b3 +
    900 * a8 * b2 + 100 * a9 * b - 11 * aa10)
  decide (0 < n) && decide (0 < u.1) && decide (0 < u.2) && decide (0 < z.2) &&
    decide (aa ≤ b) && decide (0 < lo.1) && decide (0 < lo.2) &&
    decide (lhs ≤ rhs) &&
    decide (u.1 * ((lo.2 ^ n : Nat) : Int) ≤ (u.2 : Int) * (lo.1 ^ n))

/-- Integer-cleared version of `tailSlopeOk` operating on `shiftPolyIntAux` coefficients. -/
@[expose] def tailSlopeOkZ (b : List Int) (bDen : Int) (s : QVal) : Bool :=
  decide (0 < s.2) &&
  decide (0 < b.length) &&
  b.all (fun bi ↦ decide (0 < bi)) &&
  ((b.zipIdx 0).all fun p ↦
    let i := p.2
    let bi := p.1
    let bi1 := b.getD (i + 1) 0
    decide (0 ≤ s.1 * bi - ((i : Int) + 1) * (s.2 : Int) * bDen * bi1))

/-- Interval certificate on `[u, v]` stored with `QVal` pairs for fast `decide` checking. -/
structure CertZ where
  /-- Left endpoint of the interval. -/
  u : QVal
  /-- Right endpoint of the interval. -/
  v : QVal
  /-- Taylor expansion point inside `[u, v]`. -/
  x0 : QVal
  /-- Log upper-bound triples `(n, z, lo)` for each polynomial. -/
  logs : List (Nat × QVal × QVal)

/-- Check that consecutive intervals inside a chunk share matching endpoints. -/
@[expose] def chunkChainOk (ch : List CertZ) : Bool :=
  match ch with
  | [] => false
  | _ => (ch.zip ch.tail).all (fun p ↦ qEq p.1.v p.2.u)

/-- Check that a list of chunks covers `[0, B]` seamlessly. -/
@[expose] def chunksLinkOk (chunks : List (List CertZ)) (B : QVal) : Bool :=
  match chunks with
  | [] => false
  | ch0 :: _ =>
    match ch0.head?, chunks.getLast?.bind List.getLast? with
    | some cFirst, some cLast =>
      decide (cFirst.u.1 == 0) && qPos cFirst.u &&
      qPos cLast.v && qPos B && qEq cLast.v B &&
      (chunks.zip chunks.tail).all (fun p ↦
        match p.1.getLast?, p.2.head? with
        | some c1, some c2 => qEq c1.v c2.u
        | _, _ => false)
    | _, _ => false

/-- Fast integer-cleared header verifier corresponding to the global checks of `auxCertOk`. -/
@[expose] def auxHeaderOkZ (d : Nat) (m T B : QVal) (polys : List (List Int))
    (weights : List QVal) (tailLogs : List (Nat × QVal × QVal))
    (tailSlopes : List QVal) : Bool :=
  let k := polys.length
  qPos m && qPos T && qPos B && decide (0 < B.2) &&
  decide (0 < k) &&
  (weights.length == k) &&
  (tailLogs.length == k) &&
  (tailSlopes.length == k) &&
  weights.all (fun w ↦ qPos w && decide (0 ≤ w.1)) &&
  polys.all (fun q ↦ decide (0 < q.length) && decide (q.getLastD 0 ≠ 0) &&
    decide (q.length - 1 < d)) &&
  (((polys.zip tailLogs).zip tailSlopes).all fun item ↦
    let sh := shiftPolyIntAux item.1.1 B.1 (B.2 : Int)
    let evB := sh.1.getD 0 0
    tailSlopeOkZ sh.1 (B.2 : Int) item.2 &&
      logUpperOkZ ((evB.natAbs : Int), sh.2.natAbs) item.1.2) &&
  (let slopeB := (weights.zip tailSlopes).foldl (fun acc ws ↦ qAddN acc (qMulN ws.1 ws.2)) qZero
   let logSumB := (weights.zip tailLogs).foldl
     (fun acc wnzl ↦
       qAddN acc (qMulN wnzl.1 (wnzl.2.2.1.1 * (wnzl.2.1 : Int), wnzl.2.2.1.2))) qZero
   qLe slopeB (1, 1) &&
   qLe m (qSubN B logSumB) &&
   qLt T (qAddN (qMulN (((d : Int) - 1), 1) m) (qSubN B logSumB)))

/-- Fast integer-cleared per-interval polynomial aggregator. -/
@[expose] def intervalAggZ (polys : List (List Int)) (weights : List QVal)
    (logs : List (Nat × QVal × QVal)) (x0 hw : QVal) : Bool × QVal × QVal × QVal :=
  let uN := x0.2 * hw.1.natAbs
  let uD := hw.2
  ((polys.zip weights).zip logs).foldl (fun acc item ↦
    let q := item.1.1
    let w := item.1.2
    let nzl := item.2
    let sh := shiftPolyIntAux q x0.1 (x0.2 : Int)
    let qn := sh.2.natAbs
    let ev0Z := sh.1.getD 0 0
    let dev0Z := sh.1.getD 1 0
    let l1 := taylorL1Int sh.1 uN uD
    let absEv0N := (ev0Z.natAbs : Int)
    let hwL1N := (uN : Int) * (l1.1 : Int)
    let pMinN := absEv0N * (l1.2 : Int) - hwL1N
    let pMinD := qn * l1.2
    if 0 < pMinN then
      let l2 := taylorL2Int sh.1 uN uD
      let ok := logUpperOkZ (absEv0N, qn) nzl
      let slopeTerm := qDivN (dev0Z * (x0.2 : Int), 1) (ev0Z, 1)
      let errNum : Int := ((uN * uN * l2.1 * l1.2 : Nat) : Int)
      let errDen : Nat := 2 * pMinN.natAbs * uD * l2.2
      (acc.1 && ok,
       qAddN acc.2.1 (qMulN w (nzl.2.1.1 * (nzl.1 : Int), nzl.2.1.2)),
       qAddN acc.2.2.1 (qMulN w slopeTerm),
       qAddN acc.2.2.2 (qMulN w (qNorm errNum errDen)))
    else
      let ok := logUpperOkZ (absEv0N * (l1.2 : Int) + hwL1N, pMinD) nzl
      (acc.1 && ok,
       qAddN acc.2.1 (qMulN w (nzl.2.1.1 * (nzl.1 : Int), nzl.2.1.2)),
       acc.2.2.1,
       acc.2.2.2)) (true, qZero, qZero, qZero)

/-- Fast integer-cleared per-interval certificate check. -/
@[expose] def intervalOkZ (polys : List (List Int)) (weights : List QVal)
    (m : QVal) (ic : CertZ) : Bool :=
  qPos ic.u && qPos ic.v && qPos ic.x0 &&
  decide (0 ≤ ic.u.1) && qLt ic.u ic.v &&
  qLe ic.u ic.x0 && qLe ic.x0 ic.v &&
  (ic.logs.length == polys.length) &&
  (let hw := qMax (qSubN ic.v ic.x0) (qSubN ic.x0 ic.u)
   let agg := intervalAggZ polys weights ic.logs ic.x0 hw
   agg.1 &&
   qLe m (qSubN (qSubN (qSubN ic.u agg.2.1) (qMulN agg.2.2.1 (qSubN ic.u ic.x0))) agg.2.2.2) &&
   qLe m (qSubN (qSubN (qSubN ic.v agg.2.1) (qMulN agg.2.2.1 (qSubN ic.v ic.x0))) agg.2.2.2))

/-- Definitional expansion of `qPos`. -/
theorem qPos_def (a : QVal) : qPos a = decide (0 < a.2) := by rfl

/-- Definitional expansion of `qZero`. -/
theorem qZero_def : qZero = (0, 1) := by rfl

/-- Definitional expansion of `qEq`. -/
theorem qEq_def (a b : QVal) :
    qEq a b = decide (a.1 * (b.2 : Int) == b.1 * (a.2 : Int)) := by rfl

/-- Definitional expansion of `qLe`. -/
theorem qLe_def (a b : QVal) :
    qLe a b = decide (a.1 * (b.2 : Int) ≤ b.1 * (a.2 : Int)) := by rfl

/-- Definitional expansion of `qLt`. -/
theorem qLt_def (a b : QVal) :
    qLt a b = decide (a.1 * (b.2 : Int) < b.1 * (a.2 : Int)) := by rfl

/-- Definitional expansion of `qMax`. -/
theorem qMax_def (a b : QVal) : qMax a b = (if qLe a b then b else a) := by rfl

/-- Definitional expansion of `qNorm`. -/
theorem qNorm_def (n : Int) (d : Nat) :
    qNorm n d =
      if d == 0 then (0, 1)
      else let g := Nat.gcd n.natAbs d; (n / (g : Int), d / g) := by rfl

/-- Definitional expansion of `qAddN`. -/
theorem qAddN_def (a b : QVal) :
    qAddN a b =
      if a.2 == b.2 then (a.1 + b.1, a.2)
      else qNorm (a.1 * (b.2 : Int) + b.1 * (a.2 : Int)) (a.2 * b.2) := by rfl

/-- Definitional expansion of `qSubN`. -/
theorem qSubN_def (a b : QVal) :
    qSubN a b =
      if a.2 == b.2 then (a.1 - b.1, a.2)
      else qNorm (a.1 * (b.2 : Int) - b.1 * (a.2 : Int)) (a.2 * b.2) := by rfl

/-- Definitional expansion of `qMulN`. -/
theorem qMulN_def (a b : QVal) : qMulN a b = qNorm (a.1 * b.1) (a.2 * b.2) := by rfl

/-- Definitional expansion of `qDivN`. -/
theorem qDivN_def (a b : QVal) :
    qDivN a b =
      if b.1 == 0 then (0, 1)
      else if b.1 < 0 then qNorm (-a.1 * (b.2 : Int)) (a.2 * b.1.natAbs)
      else qNorm (a.1 * (b.2 : Int)) (a.2 * b.1.natAbs) := by rfl

/-- Definitional equation for `addLinInt` on the empty list. -/
theorem addLinInt_nil (prev p : Int) : addLinInt prev p [] = [prev] := by rfl

/-- Definitional equation for `addLinInt` on a nonempty list. -/
theorem addLinInt_cons (prev p a : Int) (as : List Int) :
    addLinInt prev p (a :: as) = (p * a + prev) :: addLinInt a p as := by rfl

/-- Definitional equation for `polyShiftConsInt` on the empty list. -/
theorem polyShiftConsInt_nil (c p : Int) : polyShiftConsInt c p [] = [c] := by rfl

/-- Definitional equation for `polyShiftConsInt` on a nonempty list. -/
theorem polyShiftConsInt_cons (c p a : Int) (as : List Int) :
    polyShiftConsInt c p (a :: as) = (c + p * a) :: addLinInt a p as := by rfl

/-- Definitional equation for `shiftPolyIntAux` on the empty list. -/
theorem shiftPolyIntAux_nil (p q : Int) : shiftPolyIntAux [] p q = ([], 1) := by rfl

/-- Definitional equation for `shiftPolyIntAux` on a singleton list. -/
theorem shiftPolyIntAux_singleton (c p q : Int) :
    shiftPolyIntAux [c] p q = ([c], 1) := by rfl

/-- Definitional equation for `shiftPolyIntAux` on a list of length at least two. -/
theorem shiftPolyIntAux_cons_cons (c d : Int) (ds : List Int) (p q : Int) :
    shiftPolyIntAux (c :: d :: ds) p q =
      let r := shiftPolyIntAux (d :: ds) p q
      let qPow := r.2 * q
      (polyShiftConsInt (c * qPow) p r.1, qPow) := by rfl

/-- Definitional expansion of `taylorL1Int`. -/
theorem taylorL1Int_def (b : List Int) (uN uD : Nat) :
    taylorL1Int b uN uD =
      (b.drop 1).foldr (fun bi acc ↦ (bi.natAbs * acc.2 + uN * acc.1, acc.2 * uD))
        (0, 1) := by rfl

/-- Definitional expansion of `logUpperOkZ`. -/
theorem logUpperOkZ_def (u : QVal) (nzl : Nat × QVal × QVal) :
    logUpperOkZ u nzl =
      let n := nzl.1
      let z := nzl.2.1
      let lo := nzl.2.2
      let a := z.1
      let b := (z.2 : Int)
      let aa := (z.1.natAbs : Int)
      let b2 := b * b
      let b3 := b2 * b
      let b4 := b2 * b2
      let b5 := b4 * b
      let b6 := b3 * b3
      let b7 := b4 * b3
      let b8 := b4 * b4
      let b9 := b5 * b4
      let b10 := b5 * b5
      let a2 := a * a
      let a3 := a2 * a
      let a4 := a2 * a2
      let a5 := a4 * a
      let a6 := a3 * a3
      let a7 := a4 * a3
      let a8 := a4 * a4
      let a9 := a5 * a4
      let aa2 := aa * aa
      let aa4 := aa2 * aa2
      let aa5 := aa4 * aa
      let aa10 := aa5 * aa5
      let lhs := lo.1 * (36288000 * b10)
      let rhs := (lo.2 : Int) * (
        36288000 * b10 + 36288000 * a * b9 + 18144000 * a2 * b8 + 6048000 * a3 * b7 +
        1512000 * a4 * b6 + 302400 * a5 * b5 + 50400 * a6 * b4 + 7200 * a7 * b3 +
        900 * a8 * b2 + 100 * a9 * b - 11 * aa10)
      decide (0 < n) && decide (0 < u.1) && decide (0 < u.2) && decide (0 < z.2) &&
        decide (aa ≤ b) && decide (0 < lo.1) && decide (0 < lo.2) &&
        decide (lhs ≤ rhs) &&
        decide (u.1 * ((lo.2 ^ n : Nat) : Int) ≤ (u.2 : Int) * (lo.1 ^ n)) := by rfl

/-- Definitional expansion of `tailSlopeOkZ`. -/
theorem tailSlopeOkZ_def (b : List Int) (bDen : Int) (s : QVal) :
    tailSlopeOkZ b bDen s =
      (decide (0 < s.2) &&
       decide (0 < b.length) &&
       b.all (fun bi ↦ decide (0 < bi)) &&
       ((b.zipIdx 0).all fun p ↦
         let i := p.2
         let bi := p.1
         let bi1 := b.getD (i + 1) 0
         decide (0 ≤ s.1 * bi - ((i : Int) + 1) * (s.2 : Int) * bDen * bi1))) := by rfl

/-- Definitional equation for `chunkChainOk` on the empty list. -/
theorem chunkChainOk_nil : chunkChainOk [] = false := by rfl

/-- Definitional equation for `chunkChainOk` on a nonempty list. -/
theorem chunkChainOk_cons (c : CertZ) (cs : List CertZ) :
    chunkChainOk (c :: cs) = ((c :: cs).zip cs).all (fun p ↦ qEq p.1.v p.2.u) := by rfl

/-- Definitional equation for `chunksLinkOk` on the empty list. -/
theorem chunksLinkOk_nil (B : QVal) : chunksLinkOk [] B = false := by rfl

/-- Definitional equation for `chunksLinkOk` on a nonempty list. -/
theorem chunksLinkOk_cons (ch0 : List CertZ) (cht : List (List CertZ)) (B : QVal) :
    chunksLinkOk (ch0 :: cht) B =
      match ch0.head?, (ch0 :: cht).getLast?.bind List.getLast? with
      | some cFirst, some cLast =>
        decide (cFirst.u.1 == 0) && qPos cFirst.u &&
        qPos cLast.v && qPos B && qEq cLast.v B &&
        ((ch0 :: cht).zip cht).all (fun p ↦
          match p.1.getLast?, p.2.head? with
          | some c1, some c2 => qEq c1.v c2.u
          | _, _ => false)
      | _, _ => false := by rfl

/-- Definitional expansion of `auxHeaderOkZ`. -/
theorem auxHeaderOkZ_def (d : Nat) (m T B : QVal) (polys : List (List Int))
    (weights : List QVal) (tailLogs : List (Nat × QVal × QVal))
    (tailSlopes : List QVal) :
    auxHeaderOkZ d m T B polys weights tailLogs tailSlopes =
      let k := polys.length
      qPos m && qPos T && qPos B && decide (0 < B.2) &&
      decide (0 < k) &&
      (weights.length == k) &&
      (tailLogs.length == k) &&
      (tailSlopes.length == k) &&
      weights.all (fun w ↦ qPos w && decide (0 ≤ w.1)) &&
      polys.all (fun q ↦ decide (0 < q.length) && decide (q.getLastD 0 ≠ 0) &&
        decide (q.length - 1 < d)) &&
      (((polys.zip tailLogs).zip tailSlopes).all fun item ↦
        let sh := shiftPolyIntAux item.1.1 B.1 (B.2 : Int)
        let evB := sh.1.getD 0 0
        tailSlopeOkZ sh.1 (B.2 : Int) item.2 &&
          logUpperOkZ ((evB.natAbs : Int), sh.2.natAbs) item.1.2) &&
      (let slopeB := (weights.zip tailSlopes).foldl
         (fun acc ws ↦ qAddN acc (qMulN ws.1 ws.2)) qZero
       let logSumB := (weights.zip tailLogs).foldl
         (fun acc wnzl ↦
           qAddN acc (qMulN wnzl.1 (wnzl.2.2.1.1 * (wnzl.2.1 : Int), wnzl.2.2.1.2))) qZero
       qLe slopeB (1, 1) &&
       qLe m (qSubN B logSumB) &&
       qLt T (qAddN (qMulN (((d : Int) - 1), 1) m) (qSubN B logSumB))) := by rfl

/-- Definitional expansion of `intervalOkZ`. -/
theorem intervalOkZ_def (polys : List (List Int)) (weights : List QVal)
    (m : QVal) (ic : CertZ) :
    intervalOkZ polys weights m ic =
      (qPos ic.u && qPos ic.v && qPos ic.x0 &&
       decide (0 ≤ ic.u.1) && qLt ic.u ic.v &&
       qLe ic.u ic.x0 && qLe ic.x0 ic.v &&
       (ic.logs.length == polys.length) &&
       (let hw := qMax (qSubN ic.v ic.x0) (qSubN ic.x0 ic.u)
        let agg := intervalAggZ polys weights ic.logs ic.x0 hw
        agg.1 &&
        qLe m (qSubN (qSubN (qSubN ic.u agg.2.1)
          (qMulN agg.2.2.1 (qSubN ic.u ic.x0))) agg.2.2.2) &&
        qLe m (qSubN (qSubN (qSubN ic.v agg.2.1)
          (qMulN agg.2.2.1 (qSubN ic.v ic.x0))) agg.2.2.2))) := by rfl

end Papers.arxiv_2404_03288

end
