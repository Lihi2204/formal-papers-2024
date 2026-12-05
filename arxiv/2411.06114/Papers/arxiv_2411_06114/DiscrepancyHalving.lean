module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06114.Defs
public import Papers.arxiv_2411_06114.RealRAM

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Real-RAM Paired Multiplicative-Weights Discrepancy Halver

Self-contained deterministic `RealRAM` implementation of paired multiplicative-weights discrepancy
halving (`rHalvePairsAuto`) and affine hyperplane functionals (`AffineFunc d`), proved
unconditionally under standard Lean axioms to power Theorem `\label{thm:HDDAlg}`
(`main.tex:294-318`).

## Main definitions

- `AffineFunc d`: affine functional `x ↦ ⟪normal, x⟫ - offset` on `ℝ^d`.
- `strictlyCrosses`, `crossCount`: strict segment-crossing predicate and count.
- `pairDelta`: signed pair discrepancy contribution `∈ {-1, 0, 1}`.
- `rHalvePairsAuto`: paired multiplicative-weights deterministic discrepancy halver (`O(k S)` ops).
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Affine Hyperplane Functionals and Segment Crossing -/

/-- An affine hyperplane functional `x ↦ ⟪normal, x⟫ - offset` on `Point d`. -/
@[ext]
public structure AffineFunc (d : ℕ) : Type where
  /-- Normal vector `w` of the affine functional `x ↦ ⟪w, x⟫ - b`. -/
  normal : Point d
  /-- Constant offset `b` of the affine functional `x ↦ ⟪w, x⟫ - b`. -/
  offset : ℝ

/-- Evaluate `f : AffineFunc d` at `x : Point d`. -/
public noncomputable def AffineFunc.eval {d : ℕ} (f : AffineFunc d) (x : Point d) : ℝ :=
  inner ℝ f.normal x - f.offset

public theorem AffineFunc.eval_eq {d : ℕ} (f : AffineFunc d) (x : Point d) :
    f.eval x = inner ℝ f.normal x - f.offset := by
  rfl

/-- Embed a unit-normal `HyperplaneRep d` into `AffineFunc d`. -/
public def HyperplaneRep.toAffineFunc {d : ℕ} (h : HyperplaneRep d) : AffineFunc d :=
  ⟨h.normal, h.offset⟩

public theorem HyperplaneRep.toAffineFunc_eval {d : ℕ} (h : HyperplaneRep d) (x : Point d) :
    h.toAffineFunc.eval x = h.signedDist x := by
  rw [AffineFunc.eval_eq, HyperplaneRep.signedDist_eq]
  rfl

/-- Evaluate `f.eval x` in `RealRAM` in `2 d + 1` steps. -/
public def rEvalAffine {d : ℕ} (f : AffineFunc d) (x : Point d) : RealRAM ℝ := do
  let dot ← rDot f.normal x
  rSub dot f.offset

public theorem ramEval_rEvalAffine {d : ℕ} (f : AffineFunc d) (x : Point d) :
    ramEval (rEvalAffine f x) = f.eval x := by
  simp only [rEvalAffine, ramEval_bind, ramEval_rDot_inner, ramEval_rSub, AffineFunc.eval_eq]

public theorem ramSteps_rEvalAffine {d : ℕ} (f : AffineFunc d) (x : Point d) :
    ramSteps (rEvalAffine f x) = 2 * d + 1 := by
  simp only [rEvalAffine, ramSteps_bind, ramSteps_rDot, ramSteps_rSub]

/-- `f` strictly separates `p` and `q` (crosses the open segment `pq`). -/
public def strictlyCrosses {d : ℕ} (f : AffineFunc d) (p q : Point d) : Prop :=
  f.eval p * f.eval q < 0

public theorem strictlyCrosses_iff {d : ℕ} (f : AffineFunc d) (p q : Point d) :
    strictlyCrosses f p q ↔ f.eval p * f.eval q < 0 :=
  by rfl

/-- Test `strictlyCrosses f p q` in `RealRAM` in `4 d + 4` steps. -/
public def rStrictlyCrosses {d : ℕ} (f : AffineFunc d) (p q : Point d) : RealRAM Bool := do
  let vp ← rEvalAffine f p
  let vq ← rEvalAffine f q
  let prod ← rMul vp vq
  let nonneg ← rLe 0 prod
  pure (!nonneg)

public theorem ramEval_rStrictlyCrosses {d : ℕ} (f : AffineFunc d) (p q : Point d) :
    ramEval (rStrictlyCrosses f p q) = true ↔ strictlyCrosses f p q := by
  simp only [rStrictlyCrosses, ramEval_bind, ramEval_pure, ramEval_rEvalAffine, ramEval_rMul,
    Bool.not_eq_true', ramEval_rLe_eq_false, strictlyCrosses_iff]

public theorem ramSteps_rStrictlyCrosses {d : ℕ} (f : AffineFunc d) (p q : Point d) :
    ramSteps (rStrictlyCrosses f p q) = 4 * d + 4 := by
  simp only [rStrictlyCrosses, ramSteps_bind, ramSteps_pure, ramSteps_rEvalAffine, ramSteps_rMul,
    ramSteps_rLe]
  omega

/-- Number of functionals in `H` that strictly cross segment `pq`. -/
public noncomputable def crossCount {d : ℕ} (H : List (AffineFunc d)) (p q : Point d) : ℕ :=
  (H.filter (fun f => by classical exact decide (strictlyCrosses f p q))).length

public theorem crossCount_nil {d : ℕ} (p q : Point d) :
    crossCount ([] : List (AffineFunc d)) p q = 0 := by
  simp [crossCount]

public theorem crossCount_cons {d : ℕ} (f : AffineFunc d) (H : List (AffineFunc d))
    (p q : Point d) :
    crossCount (f :: H) p q =
      (by classical exact if strictlyCrosses f p q then 1 else 0) +
        crossCount H p q := by
  classical
  unfold crossCount
  simp only [List.filter_cons]
  by_cases h : strictlyCrosses f p q
  · simp [h]; omega
  · simp [h]

public theorem crossCount_append {d : ℕ} (H₁ H₂ : List (AffineFunc d)) (p q : Point d) :
    crossCount (H₁ ++ H₂) p q = crossCount H₁ p q + crossCount H₂ p q := by
  classical
  unfold crossCount
  rw [List.filter_append, List.length_append]

public theorem crossCount_le_length {d : ℕ} (H : List (AffineFunc d)) (p q : Point d) :
    crossCount H p q ≤ H.length := by
  unfold crossCount
  exact List.length_filter_le _ _

public theorem crossCount_eq_zero_iff {d : ℕ} (H : List (AffineFunc d)) (p q : Point d) :
    crossCount H p q = 0 ↔ ∀ f ∈ H, ¬ strictlyCrosses f p q := by
  classical
  unfold crossCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simp only [decide_eq_true_eq]

/-! ### Part A: Paired Multiplicative-Weights Deterministic Discrepancy Halver -/

/-- Pair discrepancy contribution `δ(b₁, b₂) ∈ {-1, 0, 1}` for keeping one element of a pair. -/
public def pairDelta (b : Bool × Bool) : ℝ :=
  (if b.1 then 1 else 0) - (if b.2 then 1 else 0)

public theorem pairDelta_eq (b : Bool × Bool) :
    pairDelta b = (if b.1 then 1 else 0) - (if b.2 then 1 else 0) := by
  rfl

private lemma pairDelta_cases (b : Bool × Bool) :
    pairDelta b = 1 ∨ pairDelta b = -1 ∨ pairDelta b = 0 := by
  rcases b with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> simp [pairDelta]

/-- Key exponential inequality: `exp(lam * u - 2 * lam^2) ≤ 1 + lam * u` for `0 ≤ lam ≤ 1/2` and
`u ∈ {-1, 0, 1}`. -/
private lemma exp_sub_two_sq_le_one_add {lam u : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2)
    (hu : u = 1 ∨ u = -1 ∨ u = 0) :
    Real.exp (lam * u - 2 * lam ^ 2) ≤ 1 + lam * u := by
  rcases hu with rfl | rfl | rfl
  · -- `u = 1`: `(1 + lam) * (1 - lam + 2 lam^2) ≥ 1`, and `exp(x) ≤ 1 / (1 - x)`.
    have hpos : 0 < 1 - (lam - 2 * lam ^ 2) := by nlinarith
    have hexp_neg : 1 - (lam - 2 * lam ^ 2) ≤ Real.exp (-(lam - 2 * lam ^ 2)) := by
      have := Real.add_one_le_exp (-(lam - 2 * lam ^ 2))
      linarith
    have hprod : 1 ≤ (1 + lam) * (1 - (lam - 2 * lam ^ 2)) := by nlinarith [sq_nonneg lam]
    have hinv : Real.exp (lam * 1 - 2 * lam ^ 2) * Real.exp (-(lam - 2 * lam ^ 2)) = 1 := by
      rw [← Real.exp_add, mul_one, add_neg_cancel, Real.exp_zero]
    have hge : Real.exp (lam * 1 - 2 * lam ^ 2) * (1 - (lam - 2 * lam ^ 2)) ≤ 1 := by
      calc
        Real.exp (lam * 1 - 2 * lam ^ 2) * (1 - (lam - 2 * lam ^ 2))
            ≤ Real.exp (lam * 1 - 2 * lam ^ 2) * Real.exp (-(lam - 2 * lam ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp_neg (le_of_lt (Real.exp_pos _))
        _ = 1 := hinv
    nlinarith
  · -- `u = -1`: `(1 - lam) * (1 + lam + 2 lam^2) = 1 + lam^2 (1 - 2 lam) ≥ 1`.
    have hpos : 0 < 1 - lam := by linarith
    have hexp_pos : 1 + (lam + 2 * lam ^ 2) ≤ Real.exp (lam + 2 * lam ^ 2) := by
      have := Real.add_one_le_exp (lam + 2 * lam ^ 2)
      linarith
    have hprod : 1 ≤ (1 - lam) * (1 + (lam + 2 * lam ^ 2)) := by nlinarith [sq_nonneg lam]
    have hinv : Real.exp (lam * (-1) - 2 * lam ^ 2) * Real.exp (lam + 2 * lam ^ 2) = 1 := by
      rw [← Real.exp_add]
      have : lam * (-1) - 2 * lam ^ 2 + (lam + 2 * lam ^ 2) = 0 := by ring
      rw [this, Real.exp_zero]
    have hge : Real.exp (lam * (-1) - 2 * lam ^ 2) * (1 + (lam + 2 * lam ^ 2)) ≤ 1 := by
      calc
        Real.exp (lam * (-1) - 2 * lam ^ 2) * (1 + (lam + 2 * lam ^ 2))
            ≤ Real.exp (lam * (-1) - 2 * lam ^ 2) * Real.exp (lam + 2 * lam ^ 2) :=
              mul_le_mul_of_nonneg_left hexp_pos (le_of_lt (Real.exp_pos _))
        _ = 1 := hinv
    nlinarith
  · -- `u = 0`: `exp(-2 lam^2) ≤ exp 0 = 1`.
    simp only [mul_zero, zero_sub, add_zero]
    calc
      Real.exp (-(2 * lam ^ 2)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam])
      _ = 1 := Real.exp_zero

/-- Compute the potential gradient `∑_r δ(R_r j) * (w⁺_r - w⁻_r)` in `RealRAM`. -/
private def rPairScore {k : ℕ} (j : Fin k) :
    List ((Fin k → Bool × Bool) × ℝ × ℝ) → RealRAM ℝ
  | [] => pure 0
  | (r, wp, wn) :: rest => do
    let s ← rPairScore j rest
    match r j with
    | (true, false) =>
      let diff ← rSub wp wn
      rAdd s diff
    | (false, true) =>
      let diff ← rSub wn wp
      rAdd s diff
    | _ => pure s

private lemma ramEval_rPairScore {k : ℕ} (j : Fin k) :
    ∀ ls : List ((Fin k → Bool × Bool) × ℝ × ℝ),
      ramEval (rPairScore j ls) =
        (ls.map (fun e => pairDelta (e.1 j) * (e.2.1 - e.2.2))).sum
  | [] => by simp [rPairScore]
  | (r, wp, wn) :: rest => by
      simp only [rPairScore, ramEval_bind, List.map_cons, List.sum_cons]
      rw [ramEval_rPairScore j rest]
      rcases h : r j with ⟨b1, b2⟩
      cases b1 <;> cases b2 <;>
        simp [pairDelta, ramEval_rSub, ramEval_rAdd] <;> ring

private lemma ramSteps_rPairScore_le {k : ℕ} (j : Fin k) :
    ∀ ls : List ((Fin k → Bool × Bool) × ℝ × ℝ),
      ramSteps (rPairScore j ls) ≤ ls.length * 2
  | [] => by simp [rPairScore]
  | (r, wp, wn) :: rest => by
      simp only [rPairScore, ramSteps_bind, List.length_cons]
      have ih := ramSteps_rPairScore_le j rest
      rcases r j with ⟨b1, b2⟩
      cases b1 <;> cases b2 <;>
        simp only [ramSteps_bind, ramSteps_pure, ramSteps_rSub, ramSteps_rAdd] <;> omega

/-- Update `(w⁺, w⁻)` for all ranges at pair `j` according to chosen bit `chooseFirst`. -/
private def rPairUpdate {k : ℕ} (lam : ℝ) (j : Fin k) (chooseFirst : Bool) :
    List ((Fin k → Bool × Bool) × ℝ × ℝ) → RealRAM (List ((Fin k → Bool × Bool) × ℝ × ℝ))
  | [] => pure []
  | (r, wp, wn) :: rest => do
    let rest' ← rPairUpdate lam j chooseFirst rest
    match r j with
    | (true, false) =>
      let fPos ← if chooseFirst then rAdd 1 lam else rSub 1 lam
      let fNeg ← if chooseFirst then rSub 1 lam else rAdd 1 lam
      let wp' ← rMul wp fPos
      let wn' ← rMul wn fNeg
      pure ((r, wp', wn') :: rest')
    | (false, true) =>
      let fPos ← if chooseFirst then rSub 1 lam else rAdd 1 lam
      let fNeg ← if chooseFirst then rAdd 1 lam else rSub 1 lam
      let wp' ← rMul wp fPos
      let wn' ← rMul wn fNeg
      pure ((r, wp', wn') :: rest')
    | _ => pure ((r, wp, wn) :: rest')

private lemma ramEval_rPairUpdate {k : ℕ} (lam : ℝ) (j : Fin k) (chooseFirst : Bool) :
    ∀ ls : List ((Fin k → Bool × Bool) × ℝ × ℝ),
      ramEval (rPairUpdate lam j chooseFirst ls) =
        ls.map (fun e =>
          let sgn : ℝ := if chooseFirst then 1 else -1
          (e.1, e.2.1 * (1 + lam * (sgn * pairDelta (e.1 j))),
            e.2.2 * (1 - lam * (sgn * pairDelta (e.1 j)))))
  | [] => by simp [rPairUpdate]
  | (r, wp, wn) :: rest => by
      simp only [rPairUpdate, ramEval_bind, List.map_cons]
      rw [ramEval_rPairUpdate lam j chooseFirst rest]
      rcases h : r j with ⟨b1, b2⟩
      cases b1 <;> cases b2 <;> cases chooseFirst <;>
        simp [pairDelta, ramEval_rAdd, ramEval_rSub, ramEval_rMul, sub_eq_add_neg]

private lemma ramSteps_rPairUpdate_le {k : ℕ} (lam : ℝ) (j : Fin k) (chooseFirst : Bool) :
    ∀ ls : List ((Fin k → Bool × Bool) × ℝ × ℝ),
      ramSteps (rPairUpdate lam j chooseFirst ls) ≤ ls.length * 4
  | [] => by simp [rPairUpdate]
  | (r, wp, wn) :: rest => by
      simp only [rPairUpdate, ramSteps_bind, List.length_cons]
      have ih := ramSteps_rPairUpdate_le lam j chooseFirst rest
      rcases r j with ⟨b1, b2⟩
      cases b1 <;> cases b2 <;> cases chooseFirst <;>
        simp only [↓reduceIte, Bool.false_eq_true, ramSteps_bind, ramSteps_pure, ramSteps_rAdd,
          ramSteps_rSub, ramSteps_rMul] <;>
        omega

/-- Loop of `rHalvePairs` over the first `t ≤ k` pairs, returning `(choices, weights)`. -/
private def rHalvePairsAux {k : ℕ} (lam : ℝ)
    (init : List ((Fin k → Bool × Bool) × ℝ × ℝ)) :
    (t : ℕ) → (ht : t ≤ k) → RealRAM ((Fin t → Bool) × List ((Fin k → Bool × Bool) × ℝ × ℝ))
  | 0, _ => pure (Fin.elim0, init)
  | t + 1, ht => do
    let (ch, st) ← rHalvePairsAux lam init t (Nat.le_of_succ_le ht)
    let score ← rPairScore ⟨t, ht⟩ st
    let chooseFirst ← rLe score 0
    let st' ← rPairUpdate lam ⟨t, ht⟩ chooseFirst st
    pure (Fin.snoc ch chooseFirst, st')

private lemma ramEval_rHalvePairsAux_length {k : ℕ} (lam : ℝ)
    (init : List ((Fin k → Bool × Bool) × ℝ × ℝ)) :
    ∀ (t : ℕ) (ht : t ≤ k), (ramEval (rHalvePairsAux lam init t ht)).2.length = init.length
  | 0, _ => by simp [rHalvePairsAux]
  | t + 1, ht => by
      simp only [rHalvePairsAux, ramEval_bind, ramEval_pure, ramEval_rPairUpdate, List.length_map]
      exact ramEval_rHalvePairsAux_length lam init t (Nat.le_of_succ_le ht)

private lemma ramSteps_rHalvePairsAux_le {k : ℕ} (lam : ℝ)
    (init : List ((Fin k → Bool × Bool) × ℝ × ℝ)) :
    ∀ (t : ℕ) (ht : t ≤ k),
      ramSteps (rHalvePairsAux lam init t ht) ≤ t * (6 * init.length + 1)
  | 0, _ => by simp [rHalvePairsAux]
  | t + 1, ht => by
      simp only [rHalvePairsAux, ramSteps_bind, ramSteps_pure, add_zero, ramSteps_rLe]
      have h1 := ramSteps_rHalvePairsAux_le lam init t (Nat.le_of_succ_le ht)
      set prev := ramEval (rHalvePairsAux lam init t (Nat.le_of_succ_le ht))
      have hlen : prev.2.length = init.length :=
        ramEval_rHalvePairsAux_length lam init t (Nat.le_of_succ_le ht)
      have h2 := ramSteps_rPairScore_le ⟨t, ht⟩ prev.2
      have h3 := ramSteps_rPairUpdate_le lam ⟨t, ht⟩
        (ramEval (rLe (ramEval (rPairScore ⟨t, ht⟩ prev.2)) 0)) prev.2
      rw [hlen] at h2 h3
      have hcalc : t * (6 * init.length + 1) + (6 * init.length + 1) =
          (t + 1) * (6 * init.length + 1) := by ring
      omega

/-- Exact invariant of `rHalvePairsAux` at step `t ≤ k`. -/
private lemma ramEval_rHalvePairsAux_inv {k : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2)
    (ranges : List (Fin k → Bool × Bool)) :
    ∀ (t : ℕ) (ht : t ≤ k),
      let res := ramEval (rHalvePairsAux lam (ranges.map (fun r => (r, (1 : ℝ), (1 : ℝ)))) t ht)
      (res.2.map (fun e => e.2.1 + e.2.2)).sum ≤ 2 * (ranges.length : ℝ) ∧
      res.2 = ranges.map (fun r =>
        (r,
          ∏ j : Fin t, (1 + lam * ((if res.1 j then (1 : ℝ) else -1) *
            pairDelta (r ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩))),
          ∏ j : Fin t, (1 - lam * ((if res.1 j then (1 : ℝ) else -1) *
            pairDelta (r ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩)))))
  | 0, _ => by
      simp only [rHalvePairsAux, ramEval_pure, List.map_map, Finset.univ_eq_empty,
        Finset.prod_empty]
      constructor
      · have : (List.map ((fun e : (Fin k → Bool × Bool) × ℝ × ℝ => e.2.1 + e.2.2) ∘
            fun r => (r, (1 : ℝ), (1 : ℝ))) ranges).sum = 2 * (ranges.length : ℝ) := by
          induction ranges with
          | nil => simp
          | cons _ rest ih =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons,
              Nat.cast_add, Nat.cast_one]
            linarith
        exact le_of_eq this
      · trivial
  | t + 1, ht => by
      have ih := ramEval_rHalvePairsAux_inv h0 h1 ranges t (Nat.le_of_succ_le ht)
      set prev := ramEval (rHalvePairsAux lam
        (ranges.map (fun r => (r, (1 : ℝ), (1 : ℝ)))) t (Nat.le_of_succ_le ht))
      set score := ramEval (rPairScore ⟨t, ht⟩ prev.2)
      set chooseFirst := ramEval (rLe score 0)
      have hscore : score = (prev.2.map (fun e => pairDelta (e.1 ⟨t, ht⟩) * (e.2.1 - e.2.2))).sum :=
        ramEval_rPairScore ⟨t, ht⟩ prev.2
      have hstep_sum :
          ((ramEval (rPairUpdate lam ⟨t, ht⟩ chooseFirst prev.2)).map
            (fun e => e.2.1 + e.2.2)).sum =
          (prev.2.map (fun e => e.2.1 + e.2.2)).sum +
            lam * (if chooseFirst then (1 : ℝ) else -1) * score := by
        rw [ramEval_rPairUpdate, List.map_map, hscore]
        generalize prev.2 = ls
        induction ls with
        | nil => simp
        | cons e rest ihr =>
          simp only [List.map_cons, Function.comp_apply, List.sum_cons]
          linarith
      have hdec : lam * (if chooseFirst then (1 : ℝ) else -1) * score ≤ 0 := by
        cases hcf : chooseFirst with
        | true =>
          have hle : score ≤ 0 := (ramEval_rLe_eq_true score 0).mp hcf
          simp only [↓reduceIte, mul_one]
          exact mul_nonpos_of_nonneg_of_nonpos h0 hle
        | false =>
          have hgt : 0 < score := (ramEval_rLe_eq_false score 0).mp hcf
          simp only [Bool.false_eq_true, ↓reduceIte]
          nlinarith
      have hpot : ((ramEval (rPairUpdate lam ⟨t, ht⟩ chooseFirst prev.2)).map
          (fun e => e.2.1 + e.2.2)).sum ≤ 2 * (ranges.length : ℝ) :=
        le_trans (by linarith) ih.1
      have hform : ramEval (rPairUpdate lam ⟨t, ht⟩ chooseFirst prev.2) =
          ranges.map (fun r =>
            (r,
              ∏ j : Fin (t + 1),
                (1 + lam * ((if Fin.snoc (α := fun _ => Bool) prev.1 chooseFirst j = true then
                  (1 : ℝ) else -1) *
                pairDelta (r ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩))),
              ∏ j : Fin (t + 1),
                (1 - lam * ((if Fin.snoc (α := fun _ => Bool) prev.1 chooseFirst j = true then
                  (1 : ℝ) else -1) *
                pairDelta (r ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩))))) := by
        rw [ramEval_rPairUpdate, ih.2, List.map_map]
        apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply]
        congr 1
        congr 1
        · rw [Fin.prod_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        · rw [Fin.prod_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      simp only [rHalvePairsAux, ramEval_bind, ramEval_pure]
      exact ⟨hpot, hform⟩

/-- Automatic paired multiplicative-weights discrepancy halver: chooses `lam = √(L / (2 k))` when
`2 L ≤ k` and defaults to `fun _ => true` otherwise. -/
public def rHalvePairsAuto {k : ℕ} (ranges : List (Fin k → Bool × Bool)) : RealRAM (Fin k → Bool) :=
  let L : ℕ := Nat.clog 2 (2 * ranges.length + 1) + 1
  if 2 * L ≤ k then do
    let num ← rSqrt (L : ℝ)
    let den ← rSqrt ((2 * k : ℕ) : ℝ)
    let lam ← rDiv num den
    let res ← rHalvePairsAux lam (ranges.map (fun r => (r, (1 : ℝ), (1 : ℝ)))) k le_rfl
    pure res.1
  else
    pure (fun _ => true)

public theorem ramSteps_rHalvePairsAuto_le {k : ℕ} (ranges : List (Fin k → Bool × Bool)) :
    ramSteps (rHalvePairsAuto ranges) ≤ k * (6 * ranges.length + 1) + 3 := by
  unfold rHalvePairsAuto
  dsimp only
  split_ifs
  · simp only [ramSteps_bind, ramSteps_pure, add_zero, ramSteps_rSqrt, ramSteps_rDiv]
    have h := ramSteps_rHalvePairsAux_le
      (ramEval (rDiv (ramEval (rSqrt ((Nat.clog 2 (2 * ranges.length + 1) + 1 : ℕ) : ℝ)))
        (ramEval (rSqrt ((2 * k : ℕ) : ℝ)))))
      (ranges.map (fun r => (r, (1 : ℝ), (1 : ℝ)))) k le_rfl
    rw [List.length_map] at h
    omega
  · simp

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc
    (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2e n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

/-- Discrepancy guarantee of `rHalvePairsAuto`: every range `r ∈ ranges` has signed discrepancy
`|∑_j (±1) * δ(r j)| ≤ 3 * √(k * L)` where `L = Nat.clog 2 (2 * ranges.length + 1) + 1`. -/
public theorem ramEval_rHalvePairsAuto_spec {k : ℕ} (ranges : List (Fin k → Bool × Bool))
    {r : Fin k → Bool × Bool} (hr : r ∈ ranges) :
    let ch := ramEval (rHalvePairsAuto ranges)
    let L : ℕ := Nat.clog 2 (2 * ranges.length + 1) + 1
    |∑ j : Fin k, (if ch j then (1 : ℝ) else -1) * pairDelta (r j)| ≤
      3 * Real.sqrt ((k : ℝ) * (L : ℝ)) := by
  dsimp only
  set L : ℕ := Nat.clog 2 (2 * ranges.length + 1) + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  unfold rHalvePairsAuto
  dsimp only
  split_ifs with h2L
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := by omega
      exact Nat.cast_pos.mpr this
    have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    set lam : ℝ := Real.sqrt (L : ℝ) / Real.sqrt ((2 * k : ℕ) : ℝ)
    have hlam_pos : 0 < lam :=
      div_pos (Real.sqrt_pos.mpr hL_pos) (Real.sqrt_pos.mpr h2k_pos)
    have hlam_le : lam ≤ 1 / 2 := by
      have hsq : (L : ℝ) / ((2 * k : ℕ) : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ h2k_pos (by norm_num)]
        have : (2 * L : ℕ) ≤ k := h2L
        have hcast : (2 * L : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        push_cast
        linarith
      have hsqrt_le : Real.sqrt ((L : ℝ) / ((2 * k : ℕ) : ℝ)) ≤ Real.sqrt (1 / 4) :=
        Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_div (le_of_lt hL_pos)] at hsqrt_le
      have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hinv := ramEval_rHalvePairsAux_inv (le_of_lt hlam_pos) hlam_le ranges k le_rfl
    set res := ramEval (rHalvePairsAux lam
      (ranges.map (fun r => (r, (1 : ℝ), (1 : ℝ)))) k le_rfl)
    have hch_eq : ramEval (do
        let num ← rSqrt ((Nat.clog 2 (2 * ranges.length + 1) + 1 : ℕ) : ℝ)
        let den ← rSqrt ((2 * k : ℕ) : ℝ)
        let lam' ← rDiv num den
        let res' ← rHalvePairsAux lam' (ranges.map (fun r => (r, (1 : ℝ), (1 : ℝ)))) k le_rfl
        pure res'.1) = res.1 := by
      simp only [ramEval_bind, ramEval_pure, ramEval_rSqrt, ramEval_rDiv]
      rfl
    rw [hch_eq]
    set D : ℝ := ∑ j : Fin k, (if res.1 j then (1 : ℝ) else -1) * pairDelta (r j)
    -- Every entry of `res.2` has nonnegative weights `w⁺, w⁻ ≥ 0`.
    have hw_nonneg : ∀ e ∈ res.2, 0 ≤ e.2.1 + e.2.2 := by
      intro e he
      rw [hinv.2, List.mem_map] at he
      obtain ⟨r', _, rfl⟩ := he
      have hp1 : 0 ≤ ∏ j : Fin k, (1 + lam * ((if res.1 j then (1 : ℝ) else -1) *
          pairDelta (r' j))) := by
        apply Finset.prod_nonneg
        intro j _
        rcases pairDelta_cases (r' j) with h | h | h <;> cases res.1 j <;> simp [h] <;> linarith
      have hp2 : 0 ≤ ∏ j : Fin k, (1 - lam * ((if res.1 j then (1 : ℝ) else -1) *
          pairDelta (r' j))) := by
        apply Finset.prod_nonneg
        intro j _
        rcases pairDelta_cases (r' j) with h | h | h <;> cases res.1 j <;> simp [h] <;> linarith
      linarith
    -- Extract the weight pair for our specific `r ∈ ranges`.
    let wPos := ∏ j : Fin k, (1 + lam * ((if res.1 j then (1 : ℝ) else -1) * pairDelta (r j)))
    let wNeg := ∏ j : Fin k, (1 - lam * ((if res.1 j then (1 : ℝ) else -1) * pairDelta (r j)))
    have hmem_res : (r, wPos, wNeg) ∈ res.2 := by
      rw [hinv.2, List.mem_map]
      exact ⟨r, hr, rfl⟩
    have hw_le_sum : wPos + wNeg ≤ (res.2.map (fun e => e.2.1 + e.2.2)).sum :=
      List.single_le_sum
        (fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨e, he, rfl⟩ := hx; exact hw_nonneg e he)
        (wPos + wNeg)
        (List.mem_map.mpr ⟨(r, wPos, wNeg), hmem_res, rfl⟩)
    have hprod_le : ∀ (s : Finset (Fin k)) (f g : Fin k → ℝ),
        (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) → ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
      intro s f g hf hfg
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s' ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (hfg a (Finset.mem_cons_self ..))
          (ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))
            (fun j hj => hfg j (Finset.mem_cons_of_mem hj)))
          (Finset.prod_nonneg (fun j hj => hf j (Finset.mem_cons_of_mem hj)))
          (le_trans (hf a (Finset.mem_cons_self ..)) (hfg a (Finset.mem_cons_self ..)))
    have hexpL : (2 * ranges.length : ℝ) ≤ Real.exp (L : ℝ) := by
      have h1 : 2 * ranges.length ≤ 2 ^ L := by
        have hclog := Nat.le_pow_clog (b := 2) (by norm_num) (2 * ranges.length + 1)
        have hmono : 2 ^ Nat.clog 2 (2 * ranges.length + 1) ≤ 2 ^ L :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
        omega
      calc
        (2 * ranges.length : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h1
        _ = (2 : ℝ) ^ L := by push_cast; rfl
        _ ≤ Real.exp (L : ℝ) := two_pow_le_exp L
    have hexp_pos : Real.exp (lam * D - 2 * (k : ℝ) * lam ^ 2) ≤ wPos := by
      have hsum : lam * D - 2 * (k : ℝ) * lam ^ 2 =
          ∑ j : Fin k, (lam * ((if res.1 j then (1 : ℝ) else -1) * pairDelta (r j)) -
            2 * lam ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, D]
        ring
      rw [hsum, Real.exp_sum]
      exact hprod_le Finset.univ _ _ (fun j _ => le_of_lt (Real.exp_pos _)) (fun j _ =>
        exp_sub_two_sq_le_one_add (le_of_lt hlam_pos) hlam_le
          (by rcases pairDelta_cases (r j) with h | h | h <;> cases res.1 j <;> simp [h]))
    have hexp_neg : Real.exp (-(lam * D) - 2 * (k : ℝ) * lam ^ 2) ≤ wNeg := by
      have hsum : -(lam * D) - 2 * (k : ℝ) * lam ^ 2 =
          ∑ j : Fin k, (lam * (-((if res.1 j then (1 : ℝ) else -1) * pairDelta (r j))) -
            2 * lam ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum, D]
        ring
      rw [hsum, Real.exp_sum]
      exact hprod_le Finset.univ _ _ (fun j _ => le_of_lt (Real.exp_pos _)) (fun j _ => by
        have hstep := exp_sub_two_sq_le_one_add (lam := lam)
          (u := -((if res.1 j then (1 : ℝ) else -1) * pairDelta (r j)))
          (le_of_lt hlam_pos) hlam_le
          (by rcases pairDelta_cases (r j) with h | h | h <;> cases res.1 j <;> simp [h])
        simpa [mul_neg, sub_eq_add_neg] using hstep)
    have hwPos_nonneg : 0 ≤ wPos := le_trans (le_of_lt (Real.exp_pos _)) hexp_pos
    have hwNeg_nonneg : 0 ≤ wNeg := le_trans (le_of_lt (Real.exp_pos _)) hexp_neg
    have hD_pos : lam * D - 2 * (k : ℝ) * lam ^ 2 ≤ (L : ℝ) := by
      rw [← Real.exp_le_exp]
      linarith [hinv.1]
    have hD_neg : -(lam * D) - 2 * (k : ℝ) * lam ^ 2 ≤ (L : ℝ) := by
      rw [← Real.exp_le_exp]
      linarith [hinv.1]
    have hD_abs : |D| ≤ (L : ℝ) / lam + 2 * (k : ℝ) * lam := by
      rw [abs_le]
      constructor
      · have : -lam * D ≤ (L : ℝ) + 2 * (k : ℝ) * lam ^ 2 := by linarith
        have hmul : -((L : ℝ) / lam + 2 * (k : ℝ) * lam) * lam ≤ D * lam := by
          field_simp [ne_of_gt hlam_pos]
          nlinarith
        exact le_of_mul_le_mul_right hmul hlam_pos
      · have hmul : D * lam ≤ ((L : ℝ) / lam + 2 * (k : ℝ) * lam) * lam := by
          field_simp [ne_of_gt hlam_pos]
          nlinarith
        exact le_of_mul_le_mul_right hmul hlam_pos
    -- Evaluate `L / lam + 2 k lam = 2 √(2 k L) ≤ 3 √(k L)`.
    have hlam_eval : (L : ℝ) / lam + 2 * (k : ℝ) * lam = 2 * Real.sqrt (2 * (k : ℝ) * (L : ℝ)) := by
      dsimp [lam]
      have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
      have hsqL : Real.sqrt (L : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL_pos)
      have hsq2k : Real.sqrt ((2 * k : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2k_pos)
      have hL_eq : (L : ℝ) = Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) :=
        (Real.mul_self_sqrt (le_of_lt hL_pos)).symm
      have h2k_eq : 2 * (k : ℝ) = Real.sqrt ((2 * k : ℕ) : ℝ) * Real.sqrt ((2 * k : ℕ) : ℝ) := by
        rw [Real.mul_self_sqrt (le_of_lt h2k_pos)]; push_cast; ring
      have hmul_sq : Real.sqrt (2 * (k : ℝ) * (L : ℝ)) =
          Real.sqrt ((2 * k : ℕ) : ℝ) * Real.sqrt (L : ℝ) := by
        rw [← Real.sqrt_mul (le_of_lt h2k_pos)]; push_cast; ring_nf
      rw [hmul_sq]
      field_simp [hsqL, hsq2k]
      nlinarith [Real.sq_sqrt (le_of_lt hL_pos), Real.sq_sqrt (le_of_lt h2k_pos),
        show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; ring]
    have h2sq2 : 2 * Real.sqrt (2 * (k : ℝ) * (L : ℝ)) ≤ 3 * Real.sqrt ((k : ℝ) * (L : ℝ)) := by
      rw [show 2 * (k : ℝ) * (L : ℝ) = 2 * ((k : ℝ) * (L : ℝ)) by ring,
        Real.sqrt_mul (by norm_num)]
      have hsq2 : 2 * Real.sqrt 2 ≤ 3 := by
        have : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hkl : 0 ≤ Real.sqrt ((k : ℝ) * (L : ℝ)) := Real.sqrt_nonneg _
      nlinarith
    linarith
  · -- Small case `k < 2 L`: `|D| ≤ k ≤ √(2 k L) ≤ 3 √(k L)`.
    simp only [ramEval_pure, ↓reduceIte, one_mul]
    have hle_k : |∑ j : Fin k, pairDelta (r j)| ≤ (k : ℝ) := by
      calc
        |∑ j : Fin k, pairDelta (r j)| ≤ ∑ j : Fin k, |pairDelta (r j)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          rcases pairDelta_cases (r j) with h | h | h <;> simp [h]
        _ = (k : ℝ) := by simp
    have hk_lt : (k : ℝ) ≤ 2 * (L : ℝ) := by
      have : k ≤ 2 * L := by omega
      exact_mod_cast this
    have hk_sq : (k : ℝ) ^ 2 ≤ (3 * Real.sqrt ((k : ℝ) * (L : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_le : (k : ℝ) ≤ 3 * Real.sqrt ((k : ℝ) * (L : ℝ)) := by
      nlinarith [Real.sqrt_nonneg ((k : ℝ) * (L : ℝ)), Nat.cast_nonneg (α := ℝ) k]
    exact le_trans hle_k hk_le

end Papers.arxiv_2411_06114
