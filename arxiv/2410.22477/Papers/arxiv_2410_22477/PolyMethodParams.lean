module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.PolyMethodFill
public import Papers.arxiv_2410_22477.PolyMethodScan
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Runtime Parameter Computation and Table Allocation for the Polynomial-Method Engine

This module defines the encoded parameter records (`CoreSizes`, `PolyRunParams`, `TablesInfo`,
`MatBufInfo`, `LoopState`) and realizes the first half of Phase A initialization:

1. `computeCoreSizesProg`: computes `q = 2 * (⌊log₂ n⌋ / K_q)`, `s = 2 ^ (⌊log₂ n⌋ / K_s)`,
   `N = n / s`, and `budget = (N * n) / 2 ^ (⌊log₂ n⌋ / K_b) + 1`.
2. `computePolyParamsProg`: computes the OV (`false`) or CP (`true`) parameters `(D, aNat, bNat,
   thresh2, S_param)`.
3. `allocMetaProg`: allocates and initializes the 8 metadata cells `(foundFlag, bestDist, bestI,
   bestJ, remPtr)`.
4. `allocTablesProg`: allocates and populates the Newton-coefficient and binomial-offset tables.

## Main definitions

* `CoreSizes`, `PolyRunParams`, `TablesInfo`, `MatBufInfo`, `LoopState`, `ovEstShift`.
* `computeCoreSizesProg`, `computePolyParamsProg`, `allocMetaProg`, `allocTablesProg`.

## Main results

* `computeCoreSizesProg_realizes`, `computeCoreSizesProg_spec`.
* `computePolyParamsProg_realizes`, `computePolyParamsProg_spec`.
* `allocMetaProg_realizes`, `allocMetaProg_spec`.
* `allocTablesProg_realizes`, `allocTablesProg_spec`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### 1. Encoded Parameter and State Records -/

/-- Core runtime sizes computed from `n` and the constant divisors `(K_q, K_s, K_b)`. -/
structure CoreSizes where
  /-- Polynomial degree `q`. -/ q : ℕ
  /-- Group size `s`. -/ s : ℕ
  /-- Number of groups `N = n / s`. -/ N : ℕ
  /-- Hit verification budget. -/ budget : ℕ

/-- Word encoding of `CoreSizes`. -/
word_enc_structure encCoreSizes : CoreSizes where
  q : wordWords, s : wordWords, N : wordWords, budget : wordWords

/-- Full polynomial-method run parameters derived from `(n, d, sX)`. -/
structure PolyRunParams where
  /-- Polynomial degree `q`. -/ q : ℕ
  /-- Group size `s`. -/ s : ℕ
  /-- Number of groups `N = n / s`. -/ N : ℕ
  /-- Hit verification budget. -/ budget : ℕ
  /-- Feature dimension `D`. -/ D : ℕ
  /-- Constant shift `aNat` of the polynomial. -/ aNat : ℕ
  /-- Linear slope `bNat` of the polynomial. -/ bNat : ℕ
  /-- Encoded hit threshold `2 * thresh`. -/ thresh2 : ℕ
  /-- Dynamic memory-window size parameter `S_param`. -/ S_param : ℕ

/-- Word encoding of `PolyRunParams`. -/
word_enc_structure encPolyRunParams : PolyRunParams where
  q : wordWords, s : wordWords, N : wordWords, budget : wordWords, D : wordWords,
  aNat : wordWords, bNat : wordWords, thresh2 : wordWords, S_param : wordWords

/-- Base pointers and total monomial count produced by `allocTablesProg`. -/
structure TablesInfo where
  /-- Base address of the Newton coefficient array. -/ coeffBase : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the prefix offset table. -/ offBase : ℕ
  /-- Total monomial count `M_tot`. -/ M_tot : ℕ

/-- Word encoding of `TablesInfo`. -/
word_enc_structure encTablesInfo : TablesInfo where
  coeffBase : wordWords, lenBase : wordWords, offBase : wordWords, M_tot : wordWords

/-- Scratch buffers and Schönhage matrix buffer metadata produced by `allocMatBufProg`. -/
structure MatBufInfo where
  /-- Base address of the Pascal DP buffer. -/ bufBase : ℕ
  /-- Base address of the group-sum accumulator. -/ uAccBase : ℕ
  /-- Padding exponent `m = clog 4 M_tot`. -/ m : ℕ
  /-- Padded inner dimension `d4 = 4 ^ m`. -/ d4 : ℕ
  /-- Base address of the matrix-multiplication window. -/ b : ℕ

/-- Word encoding of `MatBufInfo`. -/
word_enc_structure encMatBufInfo : MatBufInfo where
  bufBase : wordWords, uAccBase : wordWords, m : wordWords, d4 : wordWords, b : wordWords

/-- Complete 15-word loop state handed from Phase A initialization into the `s`-block loop. -/
structure LoopState where
  /-- Number of input vectors `n`. -/ n : ℕ
  /-- Ambient vector dimension `d`. -/ d : ℕ
  /-- Feature dimension `D`. -/ D : ℕ
  /-- Polynomial degree `q`. -/ q : ℕ
  /-- Total monomial count `M_tot`. -/ M_tot : ℕ
  /-- Padded inner dimension `d4 = 4 ^ m`. -/ d4 : ℕ
  /-- Number of groups `N = n / s`. -/ N : ℕ
  /-- Group size `s`. -/ s : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the prefix offset table. -/ offBase : ℕ
  /-- Base address of the Pascal DP buffer. -/ bufBase : ℕ
  /-- Base address of the matrix-multiplication window. -/ b : ℕ
  /-- Dynamic memory-window size parameter `S_param`. -/ S_param : ℕ
  /-- Encoded hit threshold `2 * thresh`. -/ thresh2 : ℕ
  /-- Base address of the 5-word metadata block. -/ metaBase : ℕ

/-- Word encoding of `LoopState`. -/
word_enc_structure encLoopState : LoopState where
  n : wordWords, d : wordWords, D : wordWords, q : wordWords, M_tot : wordWords,
  d4 : wordWords, N : wordWords, s : wordWords, lenBase : wordWords, offBase : wordWords,
  bufBase : wordWords, b : wordWords, S_param : wordWords, thresh2 : wordWords,
  metaBase : wordWords

/-- Exact OV shift parameter `r̂ = ⌊(2 * sX² - n² d) / (2 n² d)⌋` (guarded against underflow /
division by zero). -/
def ovEstShift (n d sX : ℕ) : ℕ :=
  let nd2 := n * n * d
  let denom := 2 * nd2
  let num := 2 * sX * sX
  if 0 < denom then (if nd2 ≤ num then (num - nd2) / denom else 0) else 0

/-- Explicit formula for `ovEstShift`. -/
theorem ovEstShift_eq (n d sX : ℕ) :
    ovEstShift n d sX =
      if 0 < 2 * (n * n * d) then
        if n * n * d ≤ 2 * sX * sX then (2 * sX * sX - n * n * d) / (2 * (n * n * d)) else 0
      else 0 := by rfl

/-! ### 2. Realized `computeCoreSizesProg` -/

/-- Computes `(q, s, N, budget)` from `n` and fixed positive divisors `(K_q, K_s, K_b)`. -/
def computeCoreSizesProg (K_q K_s K_b : ℕ) (n : ℕ) : Memory.Prog CoreSizes := do
  let L ← log2Prog n
  let q := 2 * (L / K_q)
  let s ← powProg (2, L / K_s)
  let bDiv ← powProg (2, L / K_b)
  let N := n / s
  let budget := (N * n) / bDiv + 1
  pure ⟨q, s, N, budget⟩

/-- Safety predicate for `computeCoreSizesProg`. -/
abbrev CoreSizesSafe (K_q K_s K_b w n : ℕ) (st : Memory.State) : Prop :=
  let L := (Memory.spec 0).clientResult st (log2Prog n)
  let s1 := (Memory.spec 0).clientState st (log2Prog n)
  let s := (Memory.spec 0).clientResult s1 (powProg (2, L / K_s))
  let s2 := (Memory.spec 0).clientState s1 (powProg (2, L / K_s))
  let bDiv := (Memory.spec 0).clientResult s2 (powProg (2, L / K_b))
  Fits w 2 ∧ Fits w K_q ∧ Fits w K_s ∧ Fits w K_b ∧
  K_q ≠ 0 ∧ K_s ≠ 0 ∧ K_b ≠ 0 ∧ s ≠ 0 ∧ bDiv ≠ 0 ∧
  Fits w (2 * (L / K_q)) ∧ Fits w ((n / s) * n) ∧ Fits w (((n / s) * n) / bDiv + 1) ∧
  Log2Safe w n st ∧ PowSafe w (2, L / K_s) s1 ∧ PowSafe w (2, L / K_b) s2

/-- Work function for `computeCoreSizesProg`. -/
def coreSizesWork (K_s K_b n : ℕ) (st : Memory.State) : ℕ :=
  let L := (Memory.spec 0).clientResult st (log2Prog n)
  n + L / K_s + L / K_b

theorem computeCoreSizesProg_realizes (K_q K_s K_b : ℕ) :
    Realizes .exact (computeCoreSizesProg K_q K_s K_b) wordWords encCoreSizes
      (CoreSizesSafe K_q K_s K_b) (coreSizesWork K_s K_b) := by
  unfold computeCoreSizesProg
  realize [log2Prog_realizes, powProg_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    | (dsimp only [coreSizesWork]; omega)

/-- Exact specification of `computeCoreSizesProg`. -/
theorem computeCoreSizesProg_spec {w K_q K_s K_b n : ℕ} (st : Memory.State)
    (hKq : 0 < K_q) (hKs : 0 < K_s) (hKb : 0 < K_b)
    (hfit : Fits w (n * n + 2 * n + K_q + K_s + K_b + 8)) :
    let L := Nat.log 2 n
    let q := 2 * (L / K_q)
    let s := 2 ^ (L / K_s)
    let N := n / s
    let budget := (N * n) / 2 ^ (L / K_b) + 1
    CoreSizesSafe K_q K_s K_b w n st ∧
    (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st (computeCoreSizesProg K_q K_s K_b n)) ∧
    memoryCost (computeCoreSizesProg K_q K_s K_b n) st = 0 ∧
    coreSizesWork K_s K_b n st ≤ 3 * n ∧
    (Memory.spec 0).clientState st (computeCoreSizesProg K_q K_s K_b n) = st ∧
    (Memory.spec 0).clientResult st (computeCoreSizesProg K_q K_s K_b n) = ⟨q, s, N, budget⟩ := by
  dsimp only
  have hL_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hpow_le : ∀ K, 2 ^ (Nat.log 2 n / K) ≤ n + 1 := by
    intro K
    have hdiv : Nat.log 2 n / K ≤ Nat.log 2 n := Nat.div_le_self _ _
    by_cases hn0 : n = 0
    · subst hn0; simp
    · calc 2 ^ (Nat.log 2 n / K) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hdiv
        _ ≤ n := Nat.pow_log_le_self 2 hn0
        _ ≤ n + 1 := Nat.le_succ n
  have hlog := log2Prog_spec (w := w) n st (hfit.of_le (by omega))
  have hs_pow := powProg_spec (w := w) 2 (Nat.log 2 n / K_s) st
    (hfit.of_le (by have := hpow_le K_s; simp only [show max 1 2 = 2 by decide]; omega))
  have hb_pow := powProg_spec (w := w) 2 (Nat.log 2 n / K_b) st
    (hfit.of_le (by have := hpow_le K_b; simp only [show max 1 2 = 2 by decide]; omega))
  have hLq : Nat.log 2 n / K_q ≤ n := (Nat.div_le_self _ _).trans hL_le
  have hLs : Nat.log 2 n / K_s ≤ n := (Nat.div_le_self _ _).trans hL_le
  have hLb : Nat.log 2 n / K_b ≤ n := (Nat.div_le_self _ _).trans hL_le
  have hN_le : n / 2 ^ (Nat.log 2 n / K_s) ≤ n := Nat.div_le_self _ _
  have hNn_le : (n / 2 ^ (Nat.log 2 n / K_s)) * n ≤ n * n := Nat.mul_le_mul_right n hN_le
  have hbud_le : ((n / 2 ^ (Nat.log 2 n / K_s)) * n) / 2 ^ (Nat.log 2 n / K_b) ≤ n * n :=
    (Nat.div_le_self _ _).trans hNn_le
  have hprog_eq : computeCoreSizesProg K_q K_s K_b n =
      (log2Prog n >>= fun L' =>
        powProg (2, L' / K_s) >>= fun s' =>
        powProg (2, L' / K_b) >>= fun bDiv' =>
        pure ⟨2 * (L' / K_q), s', n / s', ((n / s') * n) / bDiv' + 1⟩) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [CoreSizesSafe]
    rw [hlog.2.2.2.1, hlog.2.2.2.2, hs_pow.2.2.2.1, hs_pow.2.2.2.2, hb_pow.2.2.2.2]
    exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), by omega, by omega, by omega,
      (Nat.two_pow_pos _).ne', (Nat.two_pow_pos _).ne',
      hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hlog.1, hs_pow.1, hb_pow.1⟩
  · rw [hprog_eq]
    refine validHistory_bind_step hlog.2.1 ?_
    rw [clientState_width, clientResult_width, hlog.2.2.2.1, hlog.2.2.2.2]
    refine validHistory_bind_step hs_pow.2.1 ?_
    rw [clientState_width, clientResult_width, hs_pow.2.2.2.1, hs_pow.2.2.2.2]
    refine validHistory_bind_step hb_pow.2.1 ?_
    rw [clientState_width, clientResult_width, hb_pow.2.2.2.1, hb_pow.2.2.2.2]
    exact validHistory_pure w _ _
  · rw [hprog_eq, memoryCost_bind', hlog.2.2.1, clientState_width 0, hlog.2.2.2.1, hlog.2.2.2.2,
      memoryCost_bind', hs_pow.2.2.1, clientState_width 0, hs_pow.2.2.2.1, hs_pow.2.2.2.2,
      memoryCost_bind', hb_pow.2.2.1, clientState_width 0, hb_pow.2.2.2.1, hb_pow.2.2.2.2,
      memoryCost_pure]
  · dsimp only [coreSizesWork]
    rw [hlog.2.2.2.2]; omega
  · rw [hprog_eq, StateTransitionSpec.clientState_bind, hlog.2.2.2.1, hlog.2.2.2.2,
      StateTransitionSpec.clientState_bind, hs_pow.2.2.2.1, hs_pow.2.2.2.2,
      StateTransitionSpec.clientState_bind, hb_pow.2.2.2.1, hb_pow.2.2.2.2,
      StateTransitionSpec.clientState_pure]
  · rw [hprog_eq, StateTransitionSpec.clientResult_bind, hlog.2.2.2.1, hlog.2.2.2.2,
      StateTransitionSpec.clientResult_bind, hs_pow.2.2.2.1, hs_pow.2.2.2.2,
      StateTransitionSpec.clientResult_bind, hb_pow.2.2.2.1, hb_pow.2.2.2.2,
      StateTransitionSpec.clientResult_pure]

/-! ### 3. Realized `computePolyParamsProg` -/

/-- Computes the complete OV (`false`) or CP (`true`) `PolyRunParams` from `(n, (d, sX))`. -/
def computePolyParamsProg (K_q K_s K_b tNum tDen : ℕ) :
    Bool → (ℕ × (ℕ × ℕ)) → Memory.Prog PolyRunParams
  | false, inp => do
    let n := Prod.fst inp
    let d := Prod.fst (Prod.snd inp)
    let sX := Prod.snd (Prod.snd inp)
    let cs ← computeCoreSizesProg K_q K_s K_b n
    let nd2 := n * n * d
    let denom := 2 * nd2
    let num := 2 * sX * sX
    let bNat := if 0 < denom then (if nd2 ≤ num then (num - nd2) / denom else 0) else 0
    let tPow ← powProg (bNat, cs.q)
    let aPow ← powProg (2 * cs.q + bNat + 1, cs.q)
    let S_param := cs.N + cs.N * cs.N + cs.s * aPow + 3
    pure ⟨cs.q, cs.s, cs.N, cs.budget, d, 1, bNat, 2 * tPow, S_param⟩
  | true, inp => do
    let n := Prod.fst inp
    let d := Prod.fst (Prod.snd inp)
    let cs ← computeCoreSizesProg K_q K_s K_b n
    let tMax := (tNum * d) / tDen
    let tBase := if 2 * tMax ≤ d then d - 2 * tMax else 0
    let tPow ← powProg (tBase, cs.q)
    let aPow ← powProg (4 * cs.q + d + 1, cs.q)
    let S_param := cs.N + cs.N * cs.N + cs.s * aPow + 3
    pure ⟨cs.q, cs.s, cs.N, cs.budget, d + d, 2, d, 2 * tPow, S_param⟩

/-- Safety predicate for `computePolyParamsProg`. -/
abbrev PolyParamsSafe (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (w : ℕ)
    (inp : ℕ × (ℕ × ℕ)) (st : Memory.State) : Prop :=
  let n := Prod.fst inp
  let d := Prod.fst (Prod.snd inp)
  let sX := Prod.snd (Prod.snd inp)
  let cs := (Memory.spec 0).clientResult st (computeCoreSizesProg K_q K_s K_b n)
  let s1 := (Memory.spec 0).clientState st (computeCoreSizesProg K_q K_s K_b n)
  CoreSizesSafe K_q K_s K_b w n st ∧
  if isCP then
    let tMax := (tNum * d) / tDen
    let tBase := if 2 * tMax ≤ d then d - 2 * tMax else 0
    let tPow := (Memory.spec 0).clientResult s1 (powProg (tBase, cs.q))
    let s2 := (Memory.spec 0).clientState s1 (powProg (tBase, cs.q))
    let aPow := (Memory.spec 0).clientResult s2 (powProg (4 * cs.q + d + 1, cs.q))
    Fits w 4 ∧ Fits w tNum ∧ Fits w tDen ∧ tDen ≠ 0 ∧
    Fits w (tNum * d) ∧ Fits w (2 * tMax) ∧ Fits w (4 * cs.q + d + 1) ∧
    Fits w (d + d) ∧ Fits w (2 * tPow) ∧
    Fits w (cs.N + cs.N * cs.N + cs.s * aPow + 3) ∧
    PowSafe w (tBase, cs.q) s1 ∧ PowSafe w (4 * cs.q + d + 1, cs.q) s2
  else
    let nd2 := n * n * d
    let denom := 2 * nd2
    let num := 2 * sX * sX
    let bNat := if 0 < denom then (if nd2 ≤ num then (num - nd2) / denom else 0) else 0
    let tPow := (Memory.spec 0).clientResult s1 (powProg (bNat, cs.q))
    let s2 := (Memory.spec 0).clientState s1 (powProg (bNat, cs.q))
    let aPow := (Memory.spec 0).clientResult s2 (powProg (2 * cs.q + bNat + 1, cs.q))
    Fits w 3 ∧ Fits w (n * n) ∧ Fits w (2 * sX) ∧ Fits w denom ∧ Fits w num ∧
    Fits w (2 * cs.q + bNat + 1) ∧ Fits w (2 * tPow) ∧
    Fits w (cs.N + cs.N * cs.N + cs.s * aPow + 3) ∧
    PowSafe w (bNat, cs.q) s1 ∧ PowSafe w (2 * cs.q + bNat + 1, cs.q) s2

/-- Work function for `computePolyParamsProg`. -/
def polyParamsWork (K_q K_s K_b : ℕ) (inp : ℕ × (ℕ × ℕ)) (st : Memory.State) : ℕ :=
  let n := Prod.fst inp
  let cs := (Memory.spec 0).clientResult st (computeCoreSizesProg K_q K_s K_b n)
  coreSizesWork K_s K_b n st + 2 * cs.q

theorem computePolyParamsProg_realizes (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) :
    Realizes .exact (computePolyParamsProg K_q K_s K_b tNum tDen isCP)
      (appendWords wordWords (appendWords wordWords wordWords)) encPolyRunParams
      (PolyParamsSafe K_q K_s K_b tNum tDen isCP) (polyParamsWork K_q K_s K_b) := by
  cases isCP
  · unfold computePolyParamsProg
    realize [computeCoreSizesProg_realizes K_q K_s K_b, powProg_realizes]
    all_goals first
      | exact h.1
      | exact h.2.2.1
      | exact h.2.2.2.1
      | exact h.2.2.2.2.1
      | exact h.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.2.2
      | exact h.2.1.of_le (by decide)
      | exact h.2.2.2.2.1.of_le (by omega)
      | exact h.2.2.2.2.2.2.1.of_le (by omega)
      | (have h1 := h.2.2.2.2.2.2.1; split_ifs at h1 <;> first | exact h1.of_le (by omega) | omega)
      | omega
      | (dsimp only [polyParamsWork]; omega)
  · unfold computePolyParamsProg
    realize [computeCoreSizesProg_realizes K_q K_s K_b, powProg_realizes]
    all_goals first
      | exact h.1
      | exact h.2.1
      | exact h.2.2.1
      | exact h.2.2.2.1
      | exact h.2.2.2.2.1
      | exact h.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.2.2.2.2
      | exact h.2.1.of_le (by decide)
      | omega
      | (dsimp only [polyParamsWork]; omega)

/-- Expected `PolyRunParams` output of `computePolyParamsProg`. -/
def expectedPolyParams (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX : ℕ) : PolyRunParams :=
  let L := Nat.log 2 n
  let q := 2 * (L / K_q)
  let s := 2 ^ (L / K_s)
  let N := n / s
  let budget := (N * n) / 2 ^ (L / K_b) + 1
  if isCP then
    let tMax := (tNum * d) / tDen
    let tBase := if 2 * tMax ≤ d then d - 2 * tMax else 0
    let aPow := (4 * q + d + 1) ^ q
    ⟨q, s, N, budget, d + d, 2, d, 2 * tBase ^ q, N + N * N + s * aPow + 3⟩
  else
    let bNat := ovEstShift n d sX
    let aPow := (2 * q + bNat + 1) ^ q
    ⟨q, s, N, budget, d, 1, bNat, 2 * bNat ^ q, N + N * N + s * aPow + 3⟩

/-- `q` field of `expectedPolyParams`. -/
theorem expectedPolyParams_q (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX : ℕ) :
    (expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX).q = 2 * (Nat.log 2 n / K_q) := by
  cases isCP <;> rfl

/-- `s` field of `expectedPolyParams`. -/
theorem expectedPolyParams_s (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX : ℕ) :
    (expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX).s = 2 ^ (Nat.log 2 n / K_s) := by
  cases isCP <;> rfl

/-- `N` field of `expectedPolyParams`. -/
theorem expectedPolyParams_N (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX : ℕ) :
    (expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX).N = n / 2 ^ (Nat.log 2 n / K_s) := by
  cases isCP <;> rfl

/-- `budget` field of `expectedPolyParams`. -/
theorem expectedPolyParams_budget (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX : ℕ) :
    (expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX).budget =
      ((n / 2 ^ (Nat.log 2 n / K_s)) * n) / 2 ^ (Nat.log 2 n / K_b) + 1 := by
  cases isCP <;> rfl

/-- `D` field of `expectedPolyParams`. -/
theorem expectedPolyParams_D (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX : ℕ) :
    (expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX).D = if isCP then d + d else d := by
  cases isCP <;> rfl

/-- `aNat` field of `expectedPolyParams`. -/
theorem expectedPolyParams_aNat (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX : ℕ) :
    (expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX).aNat = if isCP then 2 else 1 := by
  cases isCP <;> rfl

/-- `bNat` field of `expectedPolyParams`. -/
theorem expectedPolyParams_bNat (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX : ℕ) :
    (expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX).bNat =
      if isCP then d else ovEstShift n d sX := by
  cases isCP <;> rfl

/-- `thresh2` field of `expectedPolyParams`. -/
theorem expectedPolyParams_thresh2 (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX : ℕ) :
    (expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX).thresh2 =
      if isCP then
        2 * (if 2 * ((tNum * d) / tDen) ≤ d then d - 2 * ((tNum * d) / tDen) else 0) ^
          (2 * (Nat.log 2 n / K_q))
      else 2 * (ovEstShift n d sX) ^ (2 * (Nat.log 2 n / K_q)) := by
  cases isCP <;> rfl

/-- `S_param` field of `expectedPolyParams`. -/
theorem expectedPolyParams_S_param (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX : ℕ) :
    let ep := expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX
    ep.S_param = ep.N + ep.N * ep.N + ep.s * (2 * ep.aNat * ep.q + ep.bNat + 1) ^ ep.q + 3 := by
  cases isCP <;> simp [expectedPolyParams]

/-- Exact specification of `computePolyParamsProg`. -/
theorem computePolyParamsProg_spec {w K_q K_s K_b tNum tDen n d sX : ℕ} (isCP : Bool)
    (st : Memory.State)
    (hKq : 0 < K_q) (hKs : 0 < K_s) (hKb : 0 < K_b) (htDen : 0 < tDen)
    (hfit :
      let ep := expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX
      let B := 2 * ep.aNat * ep.q + ep.bNat + 1
      Fits w (ep.N * ep.N + ep.s * B ^ ep.q + 2 * B ^ ep.q + 2 * sX * sX + 2 * sX +
        2 * (n * n * d) + n * n + 2 * (tNum * d) + tNum + tDen +
        4 * n + 4 * d + 4 * ep.q + K_q + K_s + K_b + 32)) :
    let ep := expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX
    PolyParamsSafe K_q K_s K_b tNum tDen isCP w (n, (d, sX)) st ∧
    (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st
        (computePolyParamsProg K_q K_s K_b tNum tDen isCP (n, (d, sX)))) ∧
    memoryCost (computePolyParamsProg K_q K_s K_b tNum tDen isCP (n, (d, sX))) st = 0 ∧
    polyParamsWork K_q K_s K_b (n, (d, sX)) st ≤ 3 * n + 2 * ep.q ∧
    (Memory.spec 0).clientState st
      (computePolyParamsProg K_q K_s K_b tNum tDen isCP (n, (d, sX))) = st ∧
    (Memory.spec 0).clientResult st
      (computePolyParamsProg K_q K_s K_b tNum tDen isCP (n, (d, sX))) = ep := by
  dsimp only at hfit ⊢
  have hcs := computeCoreSizesProg_spec (w := w) (K_q := K_q) (K_s := K_s) (K_b := K_b) (n := n)
    st hKq hKs hKb (hfit.of_le (by omega))
  set q := 2 * (Nat.log 2 n / K_q) with hq_def
  set s := 2 ^ (Nat.log 2 n / K_s) with hs_def
  set N := n / s with hN_def
  have hN_le : N ≤ n := Nat.div_le_self _ _
  cases isCP
  · set bNat := ovEstShift n d sX with hbNat_def
    set B := 2 * q + bNat + 1 with hB_def
    have hfit' : Fits w (N * N + s * B ^ q + 2 * B ^ q + 2 * sX * sX + 2 * sX +
        2 * (n * n * d) + n * n + 2 * (tNum * d) + tNum + tDen +
        4 * n + 4 * d + 4 * q + K_q + K_s + K_b + 32) := by
      simpa only [expectedPolyParams, Bool.false_eq_true, ↓reduceIte,
        show 2 * 1 * q + bNat + 1 = B by omega, ← hq_def, ← hs_def, ← hN_def, ← hbNat_def]
        using hfit
    have hmax_le : max 1 bNat ^ q ≤ B ^ q := Nat.pow_le_pow_left (by omega) q
    have hb_pow_le : bNat ^ q ≤ B ^ q := Nat.pow_le_pow_left (by omega) q
    have hB_fit : Fits w B := by
      by_cases hq0 : q = 0
      · have hnd2 : bNat ≤ 2 * sX * sX := by
          rw [hbNat_def]; unfold ovEstShift; dsimp only
          split_ifs
          · exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
          · exact Nat.zero_le _
          · exact Nat.zero_le _
        exact hfit'.of_le (by omega)
      · have := Nat.le_self_pow hq0 B
        exact hfit'.of_le (by omega)
    have htPow := powProg_spec (w := w) bNat q st (hfit'.of_le (by omega))
    have haPow := powProg_spec (w := w) B q st
      (hfit'.of_le (by rw [max_eq_right (by omega : 1 ≤ B)]; omega))
    have hprog_eq : computePolyParamsProg K_q K_s K_b tNum tDen false (n, (d, sX)) =
        (computeCoreSizesProg K_q K_s K_b n >>= fun cs =>
          powProg (bNat, cs.q) >>= fun tPow =>
          powProg (2 * cs.q + bNat + 1, cs.q) >>= fun aPow =>
          pure ⟨cs.q, cs.s, cs.N, cs.budget, d, 1, bNat, 2 * tPow,
            cs.N + cs.N * cs.N + cs.s * aPow + 3⟩) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [PolyParamsSafe]
      rw [hcs.2.2.2.2.1, hcs.2.2.2.2.2]
      dsimp only
      rw [← hq_def, ← hs_def, ← hN_def]
      change CoreSizesSafe K_q K_s K_b w n st ∧
        let s2 := (Memory.spec 0).clientState st (powProg (bNat, q))
        let tPow := (Memory.spec 0).clientResult st (powProg (bNat, q))
        let aPow := (Memory.spec 0).clientResult s2 (powProg (B, q))
        Fits w 3 ∧ Fits w (n * n) ∧ Fits w (2 * sX) ∧ Fits w (2 * (n * n * d)) ∧
        Fits w (2 * sX * sX) ∧ Fits w B ∧ Fits w (2 * tPow) ∧
        Fits w (N + N * N + s * aPow + 3) ∧ PowSafe w (bNat, q) st ∧ PowSafe w (B, q) s2
      dsimp only
      rw [htPow.2.2.2.1, htPow.2.2.2.2, haPow.2.2.2.2]
      exact ⟨hcs.1, hfit'.of_le (by omega), hfit'.of_le (by omega), hfit'.of_le (by omega),
        hfit'.of_le (by omega), hfit'.of_le (by omega), hB_fit,
        hfit'.of_le (by omega), hfit'.of_le (by omega), htPow.1, haPow.1⟩
    · rw [hprog_eq]
      refine validHistory_bind_step hcs.2.1 ?_
      rw [clientState_width, clientResult_width, hcs.2.2.2.2.1, hcs.2.2.2.2.2]
      dsimp only; rw [← hq_def]
      refine validHistory_bind_step htPow.2.1 ?_
      rw [clientState_width, clientResult_width, htPow.2.2.2.1, htPow.2.2.2.2]
      refine validHistory_bind_step haPow.2.1 ?_
      rw [clientState_width, clientResult_width, haPow.2.2.2.1, haPow.2.2.2.2]
      exact validHistory_pure w _ _
    · rw [hprog_eq, memoryCost_bind', hcs.2.2.1, clientState_width 0, hcs.2.2.2.2.1,
        hcs.2.2.2.2.2]
      dsimp only; rw [← hq_def]
      rw [memoryCost_bind', htPow.2.2.1, clientState_width 0, htPow.2.2.2.1, htPow.2.2.2.2,
        memoryCost_bind', haPow.2.2.1, clientState_width 0, haPow.2.2.2.1, haPow.2.2.2.2,
        memoryCost_pure]
    · dsimp only [polyParamsWork]
      rw [hcs.2.2.2.2.2]
      have h1 := hcs.2.2.2.1
      simp only [expectedPolyParams, Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [hprog_eq, StateTransitionSpec.clientState_bind, hcs.2.2.2.2.1, hcs.2.2.2.2.2]
      dsimp only; rw [← hq_def]
      rw [StateTransitionSpec.clientState_bind, htPow.2.2.2.1, htPow.2.2.2.2,
        StateTransitionSpec.clientState_bind, haPow.2.2.2.1, haPow.2.2.2.2,
        StateTransitionSpec.clientState_pure]
    · rw [hprog_eq, StateTransitionSpec.clientResult_bind, hcs.2.2.2.2.1, hcs.2.2.2.2.2]
      dsimp only; rw [← hq_def]
      rw [StateTransitionSpec.clientResult_bind, htPow.2.2.2.1, htPow.2.2.2.2,
        StateTransitionSpec.clientResult_bind, haPow.2.2.2.1, haPow.2.2.2.2,
        StateTransitionSpec.clientResult_pure]
      simp only [expectedPolyParams, Bool.false_eq_true, ↓reduceIte, hq_def, hbNat_def, hB_def]
  · set tMax := (tNum * d) / tDen with htMax_def
    set tBase := if 2 * tMax ≤ d then d - 2 * tMax else 0 with htBase_def
    set B := 4 * q + d + 1 with hB_def
    have hfit' : Fits w (N * N + s * B ^ q + 2 * B ^ q + 2 * sX * sX + 2 * sX +
        2 * (n * n * d) + n * n + 2 * (tNum * d) + tNum + tDen +
        4 * n + 4 * d + 4 * q + K_q + K_s + K_b + 32) := by
      simpa only [expectedPolyParams, ↓reduceIte,
        show 2 * 2 * q + d + 1 = B by omega, ← hq_def, ← hs_def, ← hN_def] using hfit
    have htBase_le : tBase ≤ d := by rw [htBase_def]; split_ifs <;> omega
    have hmax_le : max 1 tBase ^ q ≤ B ^ q := Nat.pow_le_pow_left (by omega) q
    have ht_pow_le : tBase ^ q ≤ B ^ q := Nat.pow_le_pow_left (by omega) q
    have htMax_le : tMax ≤ tNum * d := Nat.div_le_self _ _
    have h2tMax_le : 2 * tMax ≤ 2 * (tNum * d) := by omega
    have h2tMax_fit : Fits w (2 * tMax) := hfit'.of_le (by omega)
    have htPow := powProg_spec (w := w) tBase q st (hfit'.of_le (by omega))
    have haPow := powProg_spec (w := w) B q st
      (hfit'.of_le (by rw [max_eq_right (by omega : 1 ≤ B)]; omega))
    have hprog_eq : computePolyParamsProg K_q K_s K_b tNum tDen true (n, (d, sX)) =
        (computeCoreSizesProg K_q K_s K_b n >>= fun cs =>
          powProg (tBase, cs.q) >>= fun tPow =>
          powProg (4 * cs.q + d + 1, cs.q) >>= fun aPow =>
          pure ⟨cs.q, cs.s, cs.N, cs.budget, d + d, 2, d, 2 * tPow,
            cs.N + cs.N * cs.N + cs.s * aPow + 3⟩) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [PolyParamsSafe]
      rw [hcs.2.2.2.2.1, hcs.2.2.2.2.2]
      dsimp only
      rw [← hq_def, ← hs_def, ← hN_def]
      change CoreSizesSafe K_q K_s K_b w n st ∧
        let s2 := (Memory.spec 0).clientState st (powProg (tBase, q))
        let tPow := (Memory.spec 0).clientResult st (powProg (tBase, q))
        let aPow := (Memory.spec 0).clientResult s2 (powProg (B, q))
        Fits w 4 ∧ Fits w tNum ∧ Fits w tDen ∧ tDen ≠ 0 ∧
        Fits w (tNum * d) ∧ Fits w (2 * tMax) ∧ Fits w B ∧
        Fits w (d + d) ∧ Fits w (2 * tPow) ∧
        Fits w (N + N * N + s * aPow + 3) ∧ PowSafe w (tBase, q) st ∧ PowSafe w (B, q) s2
      dsimp only
      rw [htPow.2.2.2.1, htPow.2.2.2.2, haPow.2.2.2.2]
      exact ⟨hcs.1, hfit'.of_le (by omega), hfit'.of_le (by omega), hfit'.of_le (by omega),
        by omega, hfit'.of_le (by omega), h2tMax_fit, hfit'.of_le (by omega),
        hfit'.of_le (by omega), hfit'.of_le (by omega), hfit'.of_le (by omega),
        htPow.1, haPow.1⟩
    · rw [hprog_eq]
      refine validHistory_bind_step hcs.2.1 ?_
      rw [clientState_width, clientResult_width, hcs.2.2.2.2.1, hcs.2.2.2.2.2]
      dsimp only; rw [← hq_def]
      refine validHistory_bind_step htPow.2.1 ?_
      rw [clientState_width, clientResult_width, htPow.2.2.2.1, htPow.2.2.2.2]
      refine validHistory_bind_step haPow.2.1 ?_
      rw [clientState_width, clientResult_width, haPow.2.2.2.1, haPow.2.2.2.2]
      exact validHistory_pure w _ _
    · rw [hprog_eq, memoryCost_bind', hcs.2.2.1, clientState_width 0, hcs.2.2.2.2.1,
        hcs.2.2.2.2.2]
      dsimp only; rw [← hq_def]
      rw [memoryCost_bind', htPow.2.2.1, clientState_width 0, htPow.2.2.2.1, htPow.2.2.2.2,
        memoryCost_bind', haPow.2.2.1, clientState_width 0, haPow.2.2.2.1, haPow.2.2.2.2,
        memoryCost_pure]
    · dsimp only [polyParamsWork]
      rw [hcs.2.2.2.2.2]
      have h1 := hcs.2.2.2.1
      simp only [expectedPolyParams, ↓reduceIte]
      omega
    · rw [hprog_eq, StateTransitionSpec.clientState_bind, hcs.2.2.2.2.1, hcs.2.2.2.2.2]
      dsimp only; rw [← hq_def]
      rw [StateTransitionSpec.clientState_bind, htPow.2.2.2.1, htPow.2.2.2.2,
        StateTransitionSpec.clientState_bind, haPow.2.2.2.1, haPow.2.2.2.2,
        StateTransitionSpec.clientState_pure]
    · rw [hprog_eq, StateTransitionSpec.clientResult_bind, hcs.2.2.2.2.1, hcs.2.2.2.2.2]
      dsimp only; rw [← hq_def]
      rw [StateTransitionSpec.clientResult_bind, htPow.2.2.2.1, htPow.2.2.2.2,
        StateTransitionSpec.clientResult_bind, haPow.2.2.2.1, haPow.2.2.2.2,
        StateTransitionSpec.clientResult_pure]
      simp only [expectedPolyParams, ↓reduceIte, hq_def, htMax_def, htBase_def, hB_def]

/-! ### 4. Realized `allocMetaProg` and `allocTablesProg` -/

/-- Allocates 8 metadata words at `metaBase` and initializes `(foundFlag, bestDist, bestI, bestJ,
remPtr)` to `(0, d + 1, 0, 0, budget)`. -/
def allocMetaProg (p : ℕ × ℕ) : Memory.Prog ℕ := do
  let d := Prod.fst p
  let budget := Prod.snd p
  let metaBase ← Memory.allocDirty 8
  Memory.write metaBase 0
  Memory.write (metaBase + 1) (d + 1)
  Memory.write (metaBase + 2) 0
  Memory.write (metaBase + 3) 0
  Memory.write (metaBase + 4) budget
  pure metaBase

/-- Safety predicate for `allocMetaProg`. -/
abbrev AllocMetaSafe (w : ℕ) (p : ℕ × ℕ) (s : Memory.State) : Prop :=
  Fits w 8 ∧ Fits w (Prod.fst p + 1) ∧ Fits w (s.frontier + 8)

theorem allocMetaProg_realizes :
    Realizes .exact allocMetaProg (appendWords wordWords wordWords) wordWords
      AllocMetaSafe (fun _ _ => 0) := by
  unfold allocMetaProg
  realize
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.of_le (by omega)

/-- Exact specification of `allocMetaProg`. -/
theorem allocMetaProg_spec {w d budget : ℕ} (s₀ : Memory.State)
    (hfit : Fits w (s₀.frontier + d + budget + 16)) :
    let metaBase := s₀.frontier
    AllocMetaSafe w (d, budget) s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (allocMetaProg (d, budget))) ∧
    memoryCost (allocMetaProg (d, budget)) s₀ = 6 ∧
    (Memory.spec 0).clientResult s₀ (allocMetaProg (d, budget)) = metaBase ∧
    let s' := (Memory.spec 0).clientState s₀ (allocMetaProg (d, budget))
    s'.frontier = metaBase + 8 ∧
    s'.mem metaBase = 0 ∧ s'.mem (metaBase + 1) = d + 1 ∧ s'.mem (metaBase + 2) = 0 ∧
    s'.mem (metaBase + 3) = 0 ∧ s'.mem (metaBase + 4) = budget ∧
    (∀ a < metaBase, s'.mem a = s₀.mem a) := by
  dsimp only
  let metaBase := s₀.frontier
  let s1 := (Memory.spec 0).clientState s₀ (Memory.allocDirty 8)
  have hs1_eq : s1 = ⟨s₀.mem, metaBase + 8⟩ := clientState_allocDirty 0 s₀ 8
  have hs1_fr : s1.frontier = metaBase + 8 := congrArg Memory.State.frontier hs1_eq
  have hs1_mem : ∀ a, s1.mem a = s₀.mem a := fun a => congrFun (congrArg Memory.State.mem hs1_eq) a
  have hw5 := mem_write_five_spec (w := w) s1 metaBase 0 (d + 1) 0 0 budget
    (by rw [hs1_fr]; omega) (fits_zero w) (hfit.of_le (by omega)) (fits_zero w) (fits_zero w)
    (hfit.of_le (by omega))
  let write5 : Memory.Prog Unit :=
    Memory.write metaBase 0 >>= fun _ =>
      Memory.write (metaBase + 1) (d + 1) >>= fun _ =>
      Memory.write (metaBase + 2) 0 >>= fun _ =>
      Memory.write (metaBase + 3) 0 >>= fun _ =>
      Memory.write (metaBase + 4) budget
  have hprog_eq : allocMetaProg (d, budget) =
      (Memory.allocDirty 8 >>= fun mb =>
        (Memory.write mb 0 >>= fun _ =>
          Memory.write (mb + 1) (d + 1) >>= fun _ =>
          Memory.write (mb + 2) 0 >>= fun _ =>
          Memory.write (mb + 3) 0 >>= fun _ =>
          Memory.write (mb + 4) budget) >>= fun _ => pure mb) := rfl
  have hst_eq : (Memory.spec 0).clientState s₀ (allocMetaProg (d, budget)) =
      (Memory.spec 0).clientState s1 write5 := by
    rw [hprog_eq, StateTransitionSpec.clientState_bind, clientResult_allocDirty]
    change (Memory.spec 0).clientState s1 (write5 >>= fun _ => pure metaBase) = _
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hprog_eq]
    refine validHistory_allocDirty_bind (hfit.of_le (by omega)) ?_
    exact validHistory_bind_step hw5.1 (validHistory_pure w _ _)
  · rw [hprog_eq, memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty]
    change 1 + memoryCost (write5 >>= fun _ => pure metaBase) s1 = 6
    rw [memoryCost_bind', hw5.2.1, memoryCost_pure]
  · rw [hprog_eq, StateTransitionSpec.clientResult_bind, clientResult_allocDirty]
    change (Memory.spec 0).clientResult s1 (write5 >>= fun _ => pure metaBase) = metaBase
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  · rw [hst_eq]; exact hw5.2.2.1.trans hs1_fr
  · rw [hst_eq]; exact hw5.2.2.2.1
  · rw [hst_eq]; exact hw5.2.2.2.2.1
  · rw [hst_eq]; exact hw5.2.2.2.2.2.1
  · rw [hst_eq]; exact hw5.2.2.2.2.2.2.1
  · rw [hst_eq]; exact hw5.2.2.2.2.2.2.2.1
  · intro a ha; rw [hst_eq]; exact (hw5.2.2.2.2.2.2.2.2 a (Or.inl ha)).trans (hs1_mem a)

/-- Allocates and populates `coeffBase` (`newtonCoeffProg`), `lenBase`, and `offBase`
(`chooseTableProg`), returning `(coeffBase, lenBase, offBase, M_tot)`. -/
def allocTablesProg (x : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog TablesInfo := do
  let D := Prod.fst (Prod.fst x)
  let q := Prod.snd (Prod.fst x)
  let aNat := Prod.fst (Prod.snd x)
  let bNat := Prod.snd (Prod.snd x)
  let coeffBase ← Memory.allocDirty (q + 1)
  let lenBase ← Memory.allocDirty (q + 1)
  let offBase ← Memory.allocDirty (q + 1)
  let _ ← newtonCoeffProg ⟨aNat, bNat, q, coeffBase⟩
  let M_tot ← chooseTableProg ⟨D, q, lenBase, offBase⟩
  pure ⟨coeffBase, lenBase, offBase, M_tot⟩

/-- Safety predicate for `allocTablesProg`. -/
abbrev AllocTablesSafe (w : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let D := Prod.fst (Prod.fst x)
  let q := Prod.snd (Prod.fst x)
  let aNat := Prod.fst (Prod.snd x)
  let bNat := Prod.snd (Prod.snd x)
  let coeffBase := s.frontier
  let s1 := (Memory.spec 0).clientState s (Memory.allocDirty (q + 1))
  let lenBase := s1.frontier
  let s2 := (Memory.spec 0).clientState s1 (Memory.allocDirty (q + 1))
  let offBase := s2.frontier
  let s3 := (Memory.spec 0).clientState s2 (Memory.allocDirty (q + 1))
  let s4 := (Memory.spec 0).clientState s3 (newtonCoeffProg ⟨aNat, bNat, q, coeffBase⟩)
  Fits w (q + 1) ∧
  NewtonCoeffSafe w ⟨aNat, bNat, q, coeffBase⟩ s3 ∧
  ChooseTableSafe w ⟨D, q, lenBase, offBase⟩ s4

theorem allocTablesProg_realizes :
    Realizes .exact allocTablesProg
      (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords))
      encTablesInfo AllocTablesSafe
      (fun x _ =>
        let D := Prod.fst (Prod.fst x)
        let q := Prod.snd (Prod.fst x)
        (q + 1 + q * (q + 1)) + ((q + 1) + D * (q + 1) + (q + 1))) := by
  unfold allocTablesProg
  realize [newtonCoeffProg_realizes, chooseTableProg_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2

/-- Exact specification of `allocTablesProg`. -/
theorem allocTablesProg_spec {w D q aNat bNat : ℕ} (s₀ : Memory.State)
    (hfit : Fits w (s₀.frontier + 3 * (q + 1) + 4 * (2 * aNat * q + bNat + 1) ^ (q + 1) +
      pascalTotalLen D q + D + 24)) :
    let coeffBase := s₀.frontier
    let lenBase := coeffBase + (q + 1)
    let offBase := lenBase + (q + 1)
    let M_tot := pascalTotalLen D q
    AllocTablesSafe w ((D, q), (aNat, bNat)) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (allocTablesProg ((D, q), (aNat, bNat)))) ∧
    memoryCost (allocTablesProg ((D, q), (aNat, bNat))) s₀ ≤
      3 + ((q + 1) + q * (3 * q + 2) + 1) + ((q + 1) + 1 + D * (3 * q) + 2 * (q + 1)) ∧
    (Memory.spec 0).clientResult s₀ (allocTablesProg ((D, q), (aNat, bNat))) =
      ⟨coeffBase, lenBase, offBase, M_tot⟩ ∧
    let s' := (Memory.spec 0).clientState s₀ (allocTablesProg ((D, q), (aNat, bNat)))
    s'.frontier = offBase + (q + 1) ∧
    (∀ a < coeffBase, s'.mem a = s₀.mem a) ∧
    (∀ t ≤ q, s'.mem (coeffBase + t) = Signed.encode (newtonCoeff (aNat : ℤ) (bNat : ℤ) q t)) ∧
    (∀ t ≤ q, s'.mem (lenBase + t) = D.choose t) ∧
    (∀ t ≤ q, s'.mem (offBase + t) = pascalPrefixLen D t) := by
  dsimp only
  set coeffBase := s₀.frontier
  set lenBase := coeffBase + (q + 1)
  set offBase := lenBase + (q + 1)
  let s1 := (Memory.spec 0).clientState s₀ (Memory.allocDirty (q + 1))
  have hs1 : s1 = ⟨s₀.mem, lenBase⟩ := clientState_allocDirty 0 s₀ (q + 1)
  have hs1_fr : s1.frontier = lenBase := congrArg Memory.State.frontier hs1
  let s2 := (Memory.spec 0).clientState s1 (Memory.allocDirty (q + 1))
  have hs2 : s2 = ⟨s₀.mem, offBase⟩ := by
    change (Memory.spec 0).clientState s1 (Memory.allocDirty (q + 1)) = _
    rw [clientState_allocDirty, hs1]
  have hs2_fr : s2.frontier = offBase := congrArg Memory.State.frontier hs2
  let s3 := (Memory.spec 0).clientState s2 (Memory.allocDirty (q + 1))
  have hs3 : s3 = ⟨s₀.mem, offBase + (q + 1)⟩ := by
    change (Memory.spec 0).clientState s2 (Memory.allocDirty (q + 1)) = _
    rw [clientState_allocDirty, hs2]
  have hs3_fr : s3.frontier = offBase + (q + 1) := congrArg Memory.State.frontier hs3
  have hs3_mem : ∀ a, s3.mem a = s₀.mem a := fun a => congrFun (congrArg Memory.State.mem hs3) a
  have hnc := newtonCoeffProg_spec (w := w) aNat bNat q coeffBase s3
    (by rw [hs3_fr]; omega) (hfit.of_le (by omega))
  let s4 := (Memory.spec 0).clientState s3 (newtonCoeffProg ⟨aNat, bNat, q, coeffBase⟩)
  have hs4_fr : s4.frontier = offBase + (q + 1) := hnc.2.2.2.1.trans hs3_fr
  have hct := chooseTableProg_spec (w := w) D q lenBase offBase s4
    (by omega) (by rw [hs4_fr]; omega) (hfit.of_le (by omega))
  have hprog_eq : allocTablesProg ((D, q), (aNat, bNat)) =
      (Memory.allocDirty (q + 1) >>= fun cb =>
        Memory.allocDirty (q + 1) >>= fun lb =>
        Memory.allocDirty (q + 1) >>= fun ob =>
        newtonCoeffProg ⟨aNat, bNat, q, cb⟩ >>= fun _ =>
        chooseTableProg ⟨D, q, lb, ob⟩ >>= fun mt =>
        pure (TablesInfo.mk cb lb ob mt)) := rfl
  have hst_eq : (Memory.spec 0).clientState s₀ (allocTablesProg ((D, q), (aNat, bNat))) =
      (Memory.spec 0).clientState s4 (chooseTableProg ⟨D, q, lenBase, offBase⟩) := by
    rw [hprog_eq, StateTransitionSpec.clientState_bind, clientResult_allocDirty]
    change (Memory.spec 0).clientState s1 _ = _
    rw [StateTransitionSpec.clientState_bind, clientResult_allocDirty, hs1_fr]
    change (Memory.spec 0).clientState s2 _ = _
    rw [StateTransitionSpec.clientState_bind, clientResult_allocDirty, hs2_fr]
    change (Memory.spec 0).clientState s3 _ = _
    rw [StateTransitionSpec.clientState_bind]
    change (Memory.spec 0).clientState s4
      (chooseTableProg ⟨D, q, lenBase, offBase⟩ >>= fun mt =>
        pure (TablesInfo.mk coeffBase lenBase offBase mt)) = _
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [AllocTablesSafe]
    change Fits w (q + 1) ∧ NewtonCoeffSafe w ⟨aNat, bNat, q, coeffBase⟩ s3 ∧
      ChooseTableSafe w ⟨D, q, s1.frontier, s2.frontier⟩ s4
    rw [hs1_fr, hs2_fr]
    exact ⟨hfit.of_le (by omega), hnc.1, hct.1⟩
  · rw [hprog_eq]
    refine validHistory_allocDirty_bind (hfit.of_le (by omega)) ?_
    change (Memory.spec w).ValidHistory s1 _
    refine validHistory_allocDirty_bind (by rw [hs1_fr]; exact hfit.of_le (by omega)) ?_
    rw [hs1_fr]
    change (Memory.spec w).ValidHistory s2 _
    refine validHistory_allocDirty_bind (by rw [hs2_fr]; exact hfit.of_le (by omega)) ?_
    rw [hs2_fr]
    change (Memory.spec w).ValidHistory s3 _
    refine validHistory_bind_step hnc.2.1 ?_
    rw [clientState_width]
    exact validHistory_bind_step hct.2.1 (validHistory_pure w _ _)
  · rw [hprog_eq, memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty]
    change 1 + memoryCost _ s1 ≤ _
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, hs1_fr]
    change 1 + (1 + memoryCost _ s2) ≤ _
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, hs2_fr]
    change 1 + (1 + (1 + memoryCost _ s3)) ≤ _
    rw [memoryCost_bind', clientState_width 0]
    change 1 + (1 + (1 + (memoryCost (newtonCoeffProg ⟨aNat, bNat, q, coeffBase⟩) s3 +
      memoryCost (chooseTableProg ⟨D, q, lenBase, offBase⟩ >>= fun mt =>
        pure (TablesInfo.mk coeffBase lenBase offBase mt)) s4))) ≤ _
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have h1 := hnc.2.2.1; have h2 := hct.2.2.1; omega
  · rw [hprog_eq, StateTransitionSpec.clientResult_bind, clientResult_allocDirty]
    change (Memory.spec 0).clientResult s1 _ = _
    rw [StateTransitionSpec.clientResult_bind, clientResult_allocDirty, hs1_fr]
    change (Memory.spec 0).clientResult s2 _ = _
    rw [StateTransitionSpec.clientResult_bind, clientResult_allocDirty, hs2_fr]
    change (Memory.spec 0).clientResult s3 _ = _
    rw [StateTransitionSpec.clientResult_bind]
    change (Memory.spec 0).clientResult s4
      (chooseTableProg ⟨D, q, lenBase, offBase⟩ >>= fun mt =>
        pure (TablesInfo.mk coeffBase lenBase offBase mt)) = _
    rw [StateTransitionSpec.clientResult_bind, hct.2.2.2.1, StateTransitionSpec.clientResult_pure]
  · rw [hst_eq]; exact hct.2.2.2.2.1.trans hs4_fr
  · intro a ha; rw [hst_eq, hct.2.2.2.2.2.1 a (Or.inl (by omega)), hnc.2.2.2.2.1 a (Or.inl ha),
      hs3_mem]
  · intro t ht; rw [hst_eq, hct.2.2.2.2.2.1 _ (Or.inl (by omega))]; exact hnc.2.2.2.2.2 t ht
  · intro t ht; rw [hst_eq]; exact hct.2.2.2.2.2.2.1 t ht
  · intro t ht; rw [hst_eq]; exact hct.2.2.2.2.2.2.2 t ht

end Papers.arxiv_2410_22477
