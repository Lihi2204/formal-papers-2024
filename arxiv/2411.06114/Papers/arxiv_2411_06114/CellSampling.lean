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
public import Papers.arxiv_2411_06114.DiscrepancyHalving

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Open-Cell Sampling for Hyperplane Arrangements in `RealRAM`

Self-contained recursive open-cell hitting set `rCellSamples d H` producing at most
`(2 |H| + 1)^d` points in `O_d((2 |H| + 1)^{d+1})` real-RAM steps, representing every open cell
and every strict segment-crossing subset of `H`.

## Main definitions

- `rCellSamples`: recursive open-cell hitting set in `ℝ^d`.
- `cellSamplesConst`: explicit dimension-dependent step constant `20 (d + 1)`.

## Main results

- `ramEval_rCellSamples_length_le`: output size `≤ (2 |H| + 1)^d`.
- `ramSteps_rCellSamples_le`: step bound `≤ cellSamplesConst d * (2 |H| + 1)^{d + 1}`.
- `ramEval_rCellSamples_hits`: every open cell of `A(H)` contains a sample point.
- `ramEval_rCellSamples_segments`: every segment `pq` in `ℝ^d` has exact crossing witness `(x, y)`
  among pairs of sample points.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Part B: Recursive Open-Cell Hitting Set `rCellSamples` -/

/-- Find the first coordinate `p : Fin d` where `v p ≠ 0`, in `O(d)` real-RAM steps. -/
private def rFindNonzeroCoordAux {d : ℕ} (v : Point d) :
    (i : ℕ) → (hi : i ≤ d) → RealRAM (Option (Fin d))
  | 0, _ => pure none
  | i + 1, hi => do
    let prev ← rFindNonzeroCoordAux v i (Nat.le_of_succ_le hi)
    match prev with
    | some p => pure (some p)
    | none =>
      let eq0 ← rEq (v ⟨i, hi⟩) 0
      if eq0 then pure none else pure (some ⟨i, hi⟩)

private def rFindNonzeroCoord {d : ℕ} (v : Point d) : RealRAM (Option (Fin d)) :=
  rFindNonzeroCoordAux v d le_rfl

private lemma ramSteps_rFindNonzeroCoordAux_le {d : ℕ} (v : Point d) :
    ∀ (i : ℕ) (hi : i ≤ d), ramSteps (rFindNonzeroCoordAux v i hi) ≤ 2 * i
  | 0, _ => by simp [rFindNonzeroCoordAux]
  | i + 1, hi => by
      simp only [rFindNonzeroCoordAux, ramSteps_bind]
      have ih := ramSteps_rFindNonzeroCoordAux_le v i (Nat.le_of_succ_le hi)
      cases ramEval (rFindNonzeroCoordAux v i (Nat.le_of_succ_le hi)) with
      | some p => simp; omega
      | none =>
        simp only [ramSteps_bind, ramSteps_rEq]
        split_ifs <;> simp <;> omega

private lemma ramEval_rFindNonzeroCoordAux_spec {d : ℕ} (v : Point d) :
    ∀ (i : ℕ) (hi : i ≤ d),
      match ramEval (rFindNonzeroCoordAux v i hi) with
      | some p => v p ≠ 0
      | none => ∀ j : Fin d, j.1 < i → v j = 0
  | 0, _ => by simp [rFindNonzeroCoordAux]
  | i + 1, hi => by
      have ih := ramEval_rFindNonzeroCoordAux_spec v i (Nat.le_of_succ_le hi)
      simp only [rFindNonzeroCoordAux, ramEval_bind]
      cases hprev : ramEval (rFindNonzeroCoordAux v i (Nat.le_of_succ_le hi)) with
      | some p =>
        rw [hprev] at ih
        simpa only [ramEval_pure] using ih
      | none =>
        rw [hprev] at ih
        simp only [ramEval_bind]
        split_ifs with heq
        · simp only [ramEval_pure]
          have h0 : v ⟨i, hi⟩ = 0 := (ramEval_rEq_eq_true _ _).mp heq
          intro j hj
          by_cases hlt : j.1 < i
          · exact ih j hlt
          · have : j = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
            rwa [this]
        · simp only [ramEval_pure]
          exact (ramEval_rEq_eq_false _ _).mp (Bool.eq_false_iff.mpr heq)

/-- Project `g : AffineFunc (d + 1)` onto the hyperplane `{h = 0}` by eliminating coordinate `p`. -/
private def rProjectAffine {d : ℕ} (h : AffineFunc (d + 1)) (p : Fin (d + 1))
    (g : AffineFunc (d + 1)) : RealRAM (AffineFunc d) := do
  let ratio ← rDiv (g.normal p) (h.normal p)
  let newNormal ← rTabulate d (fun j => do
    let prod ← rMul ratio (h.normal (p.succAbove j))
    rSub (g.normal (p.succAbove j)) prod)
  let offProd ← rMul ratio h.offset
  let newOffset ← rSub g.offset offProd
  pure ⟨WithLp.toLp 2 newNormal, newOffset⟩

private lemma ramSteps_rProjectAffine {d : ℕ} (h : AffineFunc (d + 1)) (p : Fin (d + 1))
    (g : AffineFunc (d + 1)) :
    ramSteps (rProjectAffine h p g) ≤ 2 * d + 3 := by
  unfold rProjectAffine
  simp only [ramSteps_bind, ramSteps_pure, add_zero, ramSteps_rDiv, ramSteps_rMul, ramSteps_rSub]
  have ht : ramSteps (rTabulate d (fun j => do
      let prod ← rMul (ramEval (rDiv (g.normal p) (h.normal p))) (h.normal (p.succAbove j))
      rSub (g.normal (p.succAbove j)) prod)) ≤ d * 2 := by
    apply ramSteps_rTabulate_le (c := 2)
    intro _; simp [ramSteps_rMul, ramSteps_rSub]
  omega

/-- Embed `u : Point d` onto `{h = 0}` by solving for coordinate `p`. -/
private def rEmbedOnHyperplane {d : ℕ} (h : AffineFunc (d + 1)) (p : Fin (d + 1))
    (u : Point d) : RealRAM (Point (d + 1)) := do
  let dot ← rDot (fun j : Fin d => h.normal (p.succAbove j)) u
  let num ← rSub h.offset dot
  let xp ← rDiv num (h.normal p)
  pure (WithLp.toLp 2 (p.insertNth xp (fun j : Fin d => u j)))

private lemma ramSteps_rEmbedOnHyperplane {d : ℕ} (h : AffineFunc (d + 1)) (p : Fin (d + 1))
    (u : Point d) :
    ramSteps (rEmbedOnHyperplane h p u) = 2 * d + 2 := by
  simp only [rEmbedOnHyperplane, ramSteps_bind, ramSteps_pure, add_zero, ramSteps_rDot,
    ramSteps_rSub, ramSteps_rDiv]

private lemma eval_embedOnHyperplane_self {d : ℕ} (h : AffineFunc (d + 1)) (p : Fin (d + 1))
    (hp : h.normal p ≠ 0) (u : Point d) :
    h.eval (ramEval (rEmbedOnHyperplane h p u)) = 0 := by
  simp only [rEmbedOnHyperplane, ramEval_bind, ramEval_pure, ramEval_rDot, ramEval_rSub,
    ramEval_rDiv, AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_succAbove _ p]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hcomm : ∑ j : Fin d, u j * h.normal (p.succAbove j) =
      ∑ j : Fin d, h.normal (p.succAbove j) * u j := by
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hcomm]
  field_simp [hp]
  ring

private lemma eval_projectAffine_eq {d : ℕ} (h : AffineFunc (d + 1)) (p : Fin (d + 1))
    (hp : h.normal p ≠ 0) (g : AffineFunc (d + 1)) (u : Point d) :
    (ramEval (rProjectAffine h p g)).eval u =
      g.eval (ramEval (rEmbedOnHyperplane h p u)) := by
  simp only [rProjectAffine, rEmbedOnHyperplane, ramEval_bind, ramEval_pure, ramEval_rDiv,
    ramEval_rTabulate, ramEval_rMul, ramEval_rSub, ramEval_rDot, AffineFunc.eval_eq,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_succAbove _ p]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hlhs : ∑ j : Fin d, u j *
      (g.normal (p.succAbove j) - g.normal p / h.normal p * h.normal (p.succAbove j)) =
      (∑ j : Fin d, u j * g.normal (p.succAbove j)) -
        (g.normal p / h.normal p) * (∑ j : Fin d, h.normal (p.succAbove j) * u j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hlhs]
  field_simp [hp]
  ring

private lemma embedOnHyperplane_surj {d : ℕ} (h : AffineFunc (d + 1)) (p : Fin (d + 1))
    (hp : h.normal p ≠ 0) {x : Point (d + 1)} (hx : h.eval x = 0) :
    ramEval (rEmbedOnHyperplane h p (WithLp.toLp 2 (fun j : Fin d => x (p.succAbove j)))) = x := by
  simp only [AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hx
  rw [Fin.sum_univ_succAbove _ p] at hx
  have hxp : x p = (h.offset - ∑ j : Fin d, h.normal (p.succAbove j) * x (p.succAbove j)) /
      h.normal p := by
    have hcomm : ∑ j : Fin d, x (p.succAbove j) * h.normal (p.succAbove j) =
        ∑ j : Fin d, h.normal (p.succAbove j) * x (p.succAbove j) := by
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hcomm] at hx
    field_simp [hp]
    linarith
  ext i
  simp only [rEmbedOnHyperplane, ramEval_bind, ramEval_pure, ramEval_rDot, ramEval_rSub,
    ramEval_rDiv, WithLp.ofLp_toLp]
  by_cases hip : i = p
  · subst hip; rw [Fin.insertNth_apply_same, hxp]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hip
    rw [Fin.insertNth_apply_succAbove]

/-- Compute safe perturbation step `ε > 0` at `x` along coordinate `p` avoiding all `g ∈ rest`. -/
private def rSafeStep {d : ℕ} (p : Fin (d + 1)) (x : Point (d + 1))
    (rest : List (AffineFunc (d + 1))) : RealRAM ℝ :=
  rFoldl (fun eps g => do
    let val ← rEvalAffine g x
    let aval ← rAbs val
    let slope ← rAbs (g.normal p)
    let valZero ← rEq aval 0
    let slopeZero ← rEq slope 0
    if valZero || slopeZero then
      pure eps
    else do
      let twoS ← rMul 2 slope
      let ratio ← rDiv aval twoS
      let lt ← rLe ratio eps
      if lt then pure ratio else pure eps) 1 rest

private lemma ramSteps_rSafeStep_le {d : ℕ} (p : Fin (d + 1)) (x : Point (d + 1))
    (rest : List (AffineFunc (d + 1))) :
    ramSteps (rSafeStep p x rest) ≤ rest.length * (2 * d + 15) := by
  unfold rSafeStep
  apply ramSteps_rFoldl_le
  intro eps g
  simp only [ramSteps_bind, ramSteps_rEvalAffine, ramSteps_rEq]
  have h1 := ramSteps_rAbs_le (ramEval (rEvalAffine g x))
  have h2 := ramSteps_rAbs_le (g.normal p)
  split_ifs
  · simp only [ramSteps_pure]; omega
  · simp only [ramSteps_bind, ramSteps_rMul, ramSteps_rDiv, ramSteps_rLe]
    split_ifs <;> simp only [ramSteps_pure] <;> omega

private lemma ramEval_rSafeStep_spec {d : ℕ} (p : Fin (d + 1)) (x : Point (d + 1))
    (rest : List (AffineFunc (d + 1))) :
    0 < ramEval (rSafeStep p x rest) ∧
    ∀ g ∈ rest, g.eval x ≠ 0 →
      ramEval (rSafeStep p x rest) * |g.normal p| ≤ |g.eval x| / 2 := by
  unfold rSafeStep
  rw [ramEval_rFoldl]
  have hgen : ∀ (init : ℝ) (ls : List (AffineFunc (d + 1))), 0 < init →
      let eps := ls.foldl (fun eps g => ramEval (do
        let val ← rEvalAffine g x
        let aval ← rAbs val
        let slope ← rAbs (g.normal p)
        let valZero ← rEq aval 0
        let slopeZero ← rEq slope 0
        if valZero || slopeZero then pure eps
        else do
          let twoS ← rMul 2 slope
          let ratio ← rDiv aval twoS
          let lt ← rLe ratio eps
          if lt then pure ratio else pure eps)) init
      0 < eps ∧ eps ≤ init ∧
        ∀ g ∈ ls, g.eval x ≠ 0 → eps * |g.normal p| ≤ |g.eval x| / 2 := by
    intro init ls hinit
    induction ls generalizing init with
    | nil => simp [hinit]
    | cons g rs ih =>
      simp only [List.foldl_cons]
      set stepEps := ramEval (do
        let val ← rEvalAffine g x
        let aval ← rAbs val
        let slope ← rAbs (g.normal p)
        let valZero ← rEq aval 0
        let slopeZero ← rEq slope 0
        if valZero || slopeZero then pure init
        else do
          let twoS ← rMul 2 slope
          let ratio ← rDiv aval twoS
          let lt ← rLe ratio init
          if lt then pure ratio else pure init)
      have hstep : 0 < stepEps ∧ stepEps ≤ init ∧
          (g.eval x ≠ 0 → stepEps * |g.normal p| ≤ |g.eval x| / 2) := by
        dsimp only [stepEps]
        simp only [ramEval_bind, ramEval_rEvalAffine, ramEval_rAbs]
        split_ifs with hor
        · simp only [ramEval_pure]
          refine ⟨hinit, le_rfl, ?_⟩
          intro hne
          rw [Bool.or_eq_true] at hor
          rcases hor with hv | hs
          · have : |g.eval x| = 0 := (ramEval_rEq_eq_true _ _).mp hv
            exact absurd (abs_eq_zero.mp this) hne
          · have : |g.normal p| = 0 := (ramEval_rEq_eq_true _ _).mp hs
            rw [this, mul_zero]
            positivity
        · simp only [ramEval_bind, ramEval_rMul, ramEval_rDiv]
          have hor' : ramEval (rEq |g.eval x| 0) = false ∧
              ramEval (rEq |g.normal p| 0) = false := by
            have := Bool.eq_false_iff.mpr hor
            rwa [Bool.or_eq_false_iff] at this
          have hv_pos : 0 < |g.eval x| :=
            lt_of_le_of_ne (abs_nonneg _) (Ne.symm ((ramEval_rEq_eq_false _ _).mp hor'.1))
          have hs_pos : 0 < |g.normal p| :=
            lt_of_le_of_ne (abs_nonneg _) (Ne.symm ((ramEval_rEq_eq_false _ _).mp hor'.2))
          have hrat_pos : 0 < |g.eval x| / (2 * |g.normal p|) := by positivity
          split_ifs with hlt
          · simp only [ramEval_pure]
            have hle := (ramEval_rLe_eq_true _ _).mp hlt
            refine ⟨hrat_pos, hle, fun _ => ?_⟩
            have : |g.eval x| / (2 * |g.normal p|) * |g.normal p| = |g.eval x| / 2 := by
              field_simp [ne_of_gt hs_pos]
            linarith
          · simp only [ramEval_pure]
            have hgt := (ramEval_rLe_eq_false _ _).mp (Bool.eq_false_iff.mpr hlt)
            refine ⟨hinit, le_rfl, fun _ => ?_⟩
            have h1 : init * |g.normal p| ≤ |g.eval x| / (2 * |g.normal p|) * |g.normal p| :=
              mul_le_mul_of_nonneg_right (le_of_lt hgt) (le_of_lt hs_pos)
            have h2 : |g.eval x| / (2 * |g.normal p|) * |g.normal p| = |g.eval x| / 2 := by
              field_simp [ne_of_gt hs_pos]
            linarith
      obtain ⟨hpos, hle, hrest⟩ := ih stepEps hstep.1
      refine ⟨hpos, le_trans hle hstep.2.1, ?_⟩
      intro g' hg' hne
      rw [List.mem_cons] at hg'
      rcases hg' with rfl | hmem
      · exact le_trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) (hstep.2.2 hne)
      · exact hrest g' hmem hne
  obtain ⟨hpos, _, hall⟩ := hgen 1 rest one_pos
  exact ⟨hpos, hall⟩

/-- Shift coordinate `p` of `x` by `+ε` and `-ε` in `RealRAM` (`2` ops). -/
private def rShiftPair {d : ℕ} (p : Fin (d + 1)) (x : Point (d + 1)) (eps : ℝ) :
    RealRAM (List (Point (d + 1))) := do
  let xpPos ← rAdd (x p) eps
  let xpNeg ← rSub (x p) eps
  let xPos : Point (d + 1) := WithLp.toLp 2 (fun i => if i = p then xpPos else x i)
  let xNeg : Point (d + 1) := WithLp.toLp 2 (fun i => if i = p then xpNeg else x i)
  pure [xPos, xNeg]

/-- Deterministic open-cell hitting set `rCellSamples d H` producing `≤ (2 |H| + 1)^d` points
hitting every open cell of the arrangement of `H` in `O_d((2 |H| + 1)^{d+1})` steps. -/
public def rCellSamples : (d : ℕ) → List (AffineFunc d) → RealRAM (List (Point d))
  | 0, _ => pure [0]
  | _ + 1, [] => pure [0]
  | d + 1, h :: rest => do
    let ptsRest ← rCellSamples (d + 1) rest
    let pivOpt ← rFindNonzeroCoord h.normal
    match pivOpt with
    | none => pure ptsRest
    | some p =>
      let projRest ← rMap (rProjectAffine h p) rest
      let ptsSub ← rCellSamples d projRest
      let shiftedLists ← rMap (fun u => do
        let x ← rEmbedOnHyperplane h p u
        let eps ← rSafeStep p x rest
        rShiftPair p x eps) ptsSub
      pure (ptsRest ++ shiftedLists.flatten)

public theorem ramEval_rCellSamples_length_le :
    ∀ (d : ℕ) (H : List (AffineFunc d)),
      (ramEval (rCellSamples d H)).length ≤ (2 * H.length + 1) ^ d
  | 0, _ => by simp [rCellSamples]
  | _ + 1, [] => by simp [rCellSamples]
  | d + 1, h :: rest => by
      simp only [rCellSamples, ramEval_bind, List.length_cons]
      have ih1 := ramEval_rCellSamples_length_le (d + 1) rest
      cases ramEval (rFindNonzeroCoord h.normal) with
      | none =>
        simp only [ramEval_pure]
        exact le_trans ih1 (Nat.pow_le_pow_left (by omega) (d + 1))
      | some p =>
        simp only [ramEval_bind, ramEval_pure, List.length_append, ramEval_rMap]
        set projRest := rest.map (fun g => ramEval (rProjectAffine h p g))
        have ih2 := ramEval_rCellSamples_length_le d projRest
        rw [List.length_map] at ih2
        have hflat_gen : ∀ (l : List (Point d)) (f : Point d → List (Point (d + 1))),
            (∀ u, (f u).length = 2) → (l.map f).flatten.length = 2 * l.length := by
          intro l f hf
          induction l with
          | nil => simp
          | cons u us' ihu =>
            simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
              hf u, ihu]
            omega
        rw [hflat_gen _ _ (fun u => by
          simp only [rShiftPair, ramEval_bind, ramEval_pure, List.length_cons, List.length_nil])]
        have hbin : (2 * rest.length + 1) ^ (d + 1) + 2 * (2 * rest.length + 1) ^ d ≤
            (2 * (rest.length + 1) + 1) ^ (d + 1) := by
          have hstep : ∀ (a k : ℕ), a ^ (k + 1) + 2 * a ^ k ≤ (a + 2) ^ (k + 1) := by
            intro a k
            induction k with
            | zero => simp
            | succ k' ihk =>
              calc
                a ^ (k' + 2) + 2 * a ^ (k' + 1) = a * (a ^ (k' + 1) + 2 * a ^ k') := by ring
                _ ≤ a * (a + 2) ^ (k' + 1) := Nat.mul_le_mul_left a ihk
                _ ≤ (a + 2) * (a + 2) ^ (k' + 1) := Nat.mul_le_mul_right _ (by omega)
                _ = (a + 2) ^ (k' + 2) := by ring
          have := hstep (2 * rest.length + 1) d
          rwa [show 2 * rest.length + 1 + 2 = 2 * (rest.length + 1) + 1 by omega] at this
        omega

/-- Helper step bound constant for `rCellSamples d H`. -/
public def cellSamplesConst (d : ℕ) : ℕ :=
  20 * (d + 1)

public theorem ramSteps_rCellSamples_le :
    ∀ (d : ℕ) (H : List (AffineFunc d)),
      ramSteps (rCellSamples d H) ≤ cellSamplesConst d * (2 * H.length + 1) ^ (d + 1)
  | 0, _ => by simp [rCellSamples, cellSamplesConst]
  | d + 1, [] => by simp [rCellSamples, cellSamplesConst]
  | d + 1, h :: rest => by
      simp only [rCellSamples, ramSteps_bind, List.length_cons]
      have ih1 := ramSteps_rCellSamples_le (d + 1) rest
      have hpiv : ramSteps (rFindNonzeroCoord h.normal) ≤ 2 * (d + 1) :=
        ramSteps_rFindNonzeroCoordAux_le h.normal (d + 1) le_rfl
      set a := 2 * rest.length + 1
      have ha_pos : 1 ≤ a := by omega
      cases ramEval (rFindNonzeroCoord h.normal) with
      | none =>
        simp only [ramSteps_pure, add_zero]
        have hpow_diff : a ^ (d + 2) + 1 ≤ (a + 2) ^ (d + 2) := by
          have h1 : a ^ (d + 2) + 2 * a ^ (d + 1) ≤ (a + 2) ^ (d + 2) := by
            have hgen : ∀ (x k : ℕ), x ^ (k + 1) + 2 * x ^ k ≤ (x + 2) ^ (k + 1) := by
              intro x k; induction k with
              | zero => simp
              | succ k' ihk =>
                calc
                  x ^ (k' + 2) + 2 * x ^ (k' + 1) = x * (x ^ (k' + 1) + 2 * x ^ k') := by ring
                  _ ≤ x * (x + 2) ^ (k' + 1) := Nat.mul_le_mul_left x ihk
                  _ ≤ (x + 2) * (x + 2) ^ (k' + 1) := Nat.mul_le_mul_right _ (by omega)
                  _ = (x + 2) ^ (k' + 2) := by ring
            exact hgen a (d + 1)
          have h2 : 1 ≤ a ^ (d + 1) := Nat.one_le_pow _ _ ha_pos
          omega
        have hc : 2 * (d + 1) ≤ cellSamplesConst (d + 1) := by simp [cellSamplesConst]; omega
        have heq : 2 * (rest.length + 1) + 1 = a + 2 := by dsimp [a]; omega
        rw [heq]
        calc
          ramSteps (rCellSamples (d + 1) rest) + ramSteps (rFindNonzeroCoord h.normal)
              ≤ cellSamplesConst (d + 1) * a ^ (d + 2) + cellSamplesConst (d + 1) * 1 := by
                rw [mul_one]; exact Nat.add_le_add ih1 (le_trans hpiv hc)
          _ = cellSamplesConst (d + 1) * (a ^ (d + 2) + 1) := by ring
          _ ≤ cellSamplesConst (d + 1) * (a + 2) ^ (d + 2) :=
                Nat.mul_le_mul_left _ hpow_diff
      | some p =>
        simp only [ramSteps_bind, ramSteps_pure, add_zero]
        have hproj : ramSteps (rMap (rProjectAffine h p) rest) ≤ rest.length * (2 * d + 3) :=
          ramSteps_rMap_le (fun g => ramSteps_rProjectAffine h p g) rest
        set projRest := ramEval (rMap (rProjectAffine h p) rest)
        have hproj_len : projRest.length = rest.length := by
          dsimp [projRest]; rw [ramEval_rMap, List.length_map]
        have ih2 : ramSteps (rCellSamples d projRest) ≤ cellSamplesConst d * a ^ (d + 1) := by
          simpa [a, hproj_len] using ramSteps_rCellSamples_le d projRest
        set ptsSub := ramEval (rCellSamples d projRest)
        have hpts_len : ptsSub.length ≤ a ^ d := by
          simpa [a, hproj_len] using ramEval_rCellSamples_length_le d projRest
        have hshift : ramSteps (rMap (fun u => do
            let x ← rEmbedOnHyperplane h p u
            let eps ← rSafeStep p x rest
            rShiftPair p x eps) ptsSub) ≤
            ptsSub.length * (2 * d + 4 + rest.length * (2 * d + 15)) := by
          apply ramSteps_rMap_le
          intro u
          simp only [ramSteps_bind, ramSteps_rEmbedOnHyperplane, rShiftPair, ramSteps_rAdd,
            ramSteps_rSub, ramSteps_pure, add_zero]
          have hs := ramSteps_rSafeStep_le p (ramEval (rEmbedOnHyperplane h p u)) rest
          omega
        have hbin2 : a ^ (d + 2) + 2 * a ^ (d + 1) ≤ (a + 2) ^ (d + 2) := by
          have hgen : ∀ (x k : ℕ), x ^ (k + 1) + 2 * x ^ k ≤ (x + 2) ^ (k + 1) := by
            intro x k; induction k with
            | zero => simp
            | succ k' ihk =>
              calc
                x ^ (k' + 2) + 2 * x ^ (k' + 1) = x * (x ^ (k' + 1) + 2 * x ^ k') := by ring
                _ ≤ x * (x + 2) ^ (k' + 1) := Nat.mul_le_mul_left x ihk
                _ ≤ (x + 2) * (x + 2) ^ (k' + 1) := Nat.mul_le_mul_right _ (by omega)
                _ = (x + 2) ^ (k' + 2) := by ring
          exact hgen a (d + 1)
        have h1_le_ad : 1 ≤ a ^ d := Nat.one_le_pow _ _ ha_pos
        have h1_le_ad1 : 1 ≤ a ^ (d + 1) := Nat.one_le_pow _ _ ha_pos
        have hrest_le_ad1 : rest.length ≤ a ^ (d + 1) := by
          calc
            rest.length ≤ a := by omega
            _ = a * 1 := (mul_one a).symm
            _ ≤ a * a ^ d := Nat.mul_le_mul_left a h1_le_ad
            _ = a ^ (d + 1) := by ring
        have hshift_bound : ptsSub.length * (2 * d + 4 + rest.length * (2 * d + 15)) ≤
            (2 * d + 15) * a ^ (d + 1) := by
          have hinner : 2 * d + 4 + rest.length * (2 * d + 15) ≤ (2 * d + 15) * a := by
            have : rest.length + 1 ≤ a := by dsimp [a]; omega
            calc
              2 * d + 4 + rest.length * (2 * d + 15)
                  ≤ (2 * d + 15) + rest.length * (2 * d + 15) := by omega
              _ = (2 * d + 15) * (rest.length + 1) := by ring
              _ ≤ (2 * d + 15) * a := Nat.mul_le_mul_left _ this
          calc
            ptsSub.length * (2 * d + 4 + rest.length * (2 * d + 15))
                ≤ a ^ d * ((2 * d + 15) * a) := Nat.mul_le_mul hpts_len hinner
            _ = (2 * d + 15) * (a ^ d * a) := by ring
            _ = (2 * d + 15) * a ^ (d + 1) := by rw [← pow_succ]
        have hproj_bound : rest.length * (2 * d + 3) ≤ (2 * d + 3) * a ^ (d + 1) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ hrest_le_ad1
        have hpiv_bound : 2 * (d + 1) ≤ (2 * d + 2) * a ^ (d + 1) := by
          calc
            2 * (d + 1) = (2 * d + 2) * 1 := by ring
            _ ≤ (2 * d + 2) * a ^ (d + 1) := Nat.mul_le_mul_left _ h1_le_ad1
        have hsub_total :
            ramSteps (rFindNonzeroCoord h.normal) +
            (ramSteps (rMap (rProjectAffine h p) rest) +
              (ramSteps (rCellSamples d projRest) +
                ramSteps (rMap (fun u => do
                  let x ← rEmbedOnHyperplane h p u
                  let eps ← rSafeStep p x rest
                  rShiftPair p x eps) ptsSub))) ≤
            2 * cellSamplesConst (d + 1) * a ^ (d + 1) := by
          have hcoeff : (2 * d + 2) + (2 * d + 3) + cellSamplesConst d + (2 * d + 15) ≤
              2 * cellSamplesConst (d + 1) := by
            simp only [cellSamplesConst]; omega
          calc
            ramSteps (rFindNonzeroCoord h.normal) +
              (ramSteps (rMap (rProjectAffine h p) rest) +
                (ramSteps (rCellSamples d projRest) +
                  ramSteps (rMap (fun u => do
                    let x ← rEmbedOnHyperplane h p u
                    let eps ← rSafeStep p x rest
                    rShiftPair p x eps) ptsSub)))
                ≤ (2 * d + 2) * a ^ (d + 1) +
                    ((2 * d + 3) * a ^ (d + 1) +
                      (cellSamplesConst d * a ^ (d + 1) + (2 * d + 15) * a ^ (d + 1))) :=
                  Nat.add_le_add (le_trans hpiv hpiv_bound)
                    (Nat.add_le_add (le_trans hproj hproj_bound)
                      (Nat.add_le_add ih2 (le_trans hshift hshift_bound)))
            _ = ((2 * d + 2) + (2 * d + 3) + cellSamplesConst d + (2 * d + 15)) *
                  a ^ (d + 1) := by ring
            _ ≤ 2 * cellSamplesConst (d + 1) * a ^ (d + 1) :=
                  Nat.mul_le_mul_right _ hcoeff
        have heq : 2 * (rest.length + 1) + 1 = a + 2 := by dsimp [a]; omega
        rw [heq]
        calc
          ramSteps (rCellSamples (d + 1) rest) + _
              ≤ cellSamplesConst (d + 1) * a ^ (d + 2) +
                  2 * cellSamplesConst (d + 1) * a ^ (d + 1) := Nat.add_le_add ih1 hsub_total
          _ = cellSamplesConst (d + 1) * (a ^ (d + 2) + 2 * a ^ (d + 1)) := by ring
          _ ≤ cellSamplesConst (d + 1) * (a + 2) ^ (d + 2) := Nat.mul_le_mul_left _ hbin2

/-- Open-cell hitting theorem: for every point `y` off all non-degenerate hyperplanes of `H`,
some `x ∈ ramEval (rCellSamples d H)` has the exact same strict sign on every non-degenerate
hyperplane of `H`. -/
public theorem ramEval_rCellSamples_hits :
    ∀ (d : ℕ) (H : List (AffineFunc d)) (y : Point d),
      (∀ h ∈ H, h.normal ≠ 0 → h.eval y ≠ 0) →
      ∃ x ∈ ramEval (rCellSamples d H),
        ∀ h ∈ H, h.normal ≠ 0 → 0 < h.eval x * h.eval y
  | 0, H, _, _ => by
      refine ⟨0, by simp [rCellSamples], fun h _ hne => ?_⟩
      exact absurd (Subsingleton.elim h.normal 0) hne
  | _ + 1, [], _, _ => ⟨0, by simp [rCellSamples], fun _ h => absurd h (List.not_mem_nil)⟩
  | d + 1, h :: rest, y, hy => by
      have hy_rest : ∀ g ∈ rest, g.normal ≠ 0 → g.eval y ≠ 0 :=
        fun g hg => hy g (List.mem_cons_of_mem _ hg)
      obtain ⟨z, hz_mem, hz_signs⟩ := ramEval_rCellSamples_hits (d + 1) rest y hy_rest
      simp only [rCellSamples, ramEval_bind]
      have hpiv_spec := ramEval_rFindNonzeroCoordAux_spec h.normal (d + 1) le_rfl
      cases hpiv : ramEval (rFindNonzeroCoord h.normal) with
      | none =>
        unfold rFindNonzeroCoord at hpiv
        rw [hpiv] at hpiv_spec
        have hzero : h.normal = 0 := by ext i; exact hpiv_spec i i.2
        simp only [ramEval_pure]
        refine ⟨z, hz_mem, fun g hg hgne => ?_⟩
        rw [List.mem_cons] at hg
        rcases hg with rfl | hgr
        · exact absurd hzero hgne
        · exact hz_signs g hgr hgne
      | some p =>
        unfold rFindNonzeroCoord at hpiv
        rw [hpiv] at hpiv_spec
        have hp_ne : h.normal p ≠ 0 := hpiv_spec
        have hh_ne : h.normal ≠ 0 := fun h0 => hp_ne (by simp [h0])
        have hy_h : h.eval y ≠ 0 := hy h (List.mem_cons_self ..) hh_ne
        simp only [ramEval_bind, ramEval_pure, List.mem_append]
        by_cases hzh : 0 < h.eval z * h.eval y
        · -- Case 1: `z` already lies on the same side of `h` as `y`.
          refine ⟨z, Or.inl hz_mem, fun g hg hgne => ?_⟩
          rw [List.mem_cons] at hg
          rcases hg with rfl | hgr
          · exact hzh
          · exact hz_signs g hgr hgne
        · -- Case 2: segment `yz` hits `{h = 0}` at `w = (1 - t₀) • y + t₀ • z`.
          push Not at hzh
          have hdenom_pos : 0 < h.eval y * (h.eval y - h.eval z) := by
            have hy2 : 0 < h.eval y * h.eval y := mul_self_pos.mpr hy_h
            linarith
          have hdenom_ne : h.eval y - h.eval z ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hdenom_pos; exact lt_irrefl _ hdenom_pos
          set t₀ : ℝ := h.eval y / (h.eval y - h.eval z)
          have ht₀_pos : 0 < t₀ := by
            dsimp [t₀]
            have hsign : (h.eval y / (h.eval y - h.eval z)) * (h.eval y - h.eval z) ^ 2 =
                h.eval y * (h.eval y - h.eval z) := by field_simp [hdenom_ne]
            have hsq_pos : 0 < (h.eval y - h.eval z) ^ 2 := sq_pos_of_ne_zero hdenom_ne
            nlinarith
          have ht₀_le : t₀ ≤ 1 := by
            dsimp [t₀]
            have h1 : (1 - h.eval y / (h.eval y - h.eval z)) * (h.eval y - h.eval z) ^ 2 =
                (-h.eval z) * (h.eval y - h.eval z) := by field_simp [hdenom_ne]; ring
            have hnum_nonneg : 0 ≤ (-h.eval z) * (h.eval y - h.eval z) := by
              nlinarith [sq_nonneg (h.eval z)]
            have hsq_pos : 0 < (h.eval y - h.eval z) ^ 2 := sq_pos_of_ne_zero hdenom_ne
            nlinarith
          set w : Point (d + 1) := (1 - t₀) • y + t₀ • z
          have haff : ∀ f : AffineFunc (d + 1),
              f.eval w = (1 - t₀) * f.eval y + t₀ * f.eval z := by
            intro f
            simp only [AffineFunc.eval_eq, w, inner_add_right, inner_smul_right]
            ring
          have hw_h : h.eval w = 0 := by
            rw [haff h]
            dsimp [t₀]
            field_simp [hdenom_ne]
            ring
          have hw_signs : ∀ g ∈ rest, g.normal ≠ 0 → 0 < g.eval w * g.eval y := by
            intro g hg hgne
            rw [haff g]
            have hgy2 : 0 < g.eval y * g.eval y := mul_self_pos.mpr (hy_rest g hg hgne)
            have hgz : 0 < g.eval z * g.eval y := hz_signs g hg hgne
            have h1 : 0 ≤ (1 - t₀) * (g.eval y * g.eval y) := by nlinarith
            have h2 : 0 < t₀ * (g.eval z * g.eval y) := mul_pos ht₀_pos hgz
            linarith
          set projRest := ramEval (rMap (rProjectAffine h p) rest)
          set u₀ : Point d := WithLp.toLp 2 (fun j : Fin d => w (p.succAbove j))
          have hw_eq : ramEval (rEmbedOnHyperplane h p u₀) = w :=
            embedOnHyperplane_surj h p hp_ne hw_h
          have hu₀_nz : ∀ g' ∈ projRest, g'.normal ≠ 0 → g'.eval u₀ ≠ 0 := by
            intro g' hg' hg'ne
            dsimp [projRest] at hg'
            rw [ramEval_rMap, List.mem_map] at hg'
            obtain ⟨g, hg_mem, rfl⟩ := hg'
            rw [eval_projectAffine_eq h p hp_ne g u₀, hw_eq]
            have hg_ne : g.normal ≠ 0 := by
              intro h0
              apply hg'ne
              ext j
              simp only [rProjectAffine, ramEval_bind, ramEval_pure, ramEval_rDiv,
                ramEval_rTabulate, ramEval_rMul, ramEval_rSub, h0, PiLp.zero_apply, zero_div,
                zero_mul, sub_zero]
            intro hzero
            have := hw_signs g hg_mem hg_ne
            rw [hzero, zero_mul] at this
            exact lt_irrefl _ this
          obtain ⟨u, hu_mem, hu_signs⟩ := ramEval_rCellSamples_hits d projRest u₀ hu₀_nz
          set x₀ := ramEval (rEmbedOnHyperplane h p u)
          set eps := ramEval (rSafeStep p x₀ rest)
          have heps := ramEval_rSafeStep_spec p x₀ rest
          -- Every `g ∈ rest` with `g.normal ≠ 0` keeps the same strict sign at `x₀` as at `y`!
          have hx₀_signs : ∀ g ∈ rest, g.normal ≠ 0 → 0 < g.eval x₀ * g.eval y := by
            intro g hg hgne
            set g' := ramEval (rProjectAffine h p g)
            have hg'_eval_u : g'.eval u = g.eval x₀ := eval_projectAffine_eq h p hp_ne g u
            have hg'_eval_u₀ : g'.eval u₀ = g.eval w := by
              rw [eval_projectAffine_eq h p hp_ne g u₀, hw_eq]
            have hw_g_sign : 0 < g.eval w * g.eval y := hw_signs g hg hgne
            have hgw_ne : g.eval w ≠ 0 := fun h0 => by
              rw [h0, zero_mul] at hw_g_sign; exact lt_irrefl _ hw_g_sign
            have hx₀_w : 0 < g.eval x₀ * g.eval w := by
              by_cases hg'0 : g'.normal = 0
              · -- Parallel to `h`: `g'` is constant, so `g.eval x₀ = g.eval w`.
                have hconst : g'.eval u = g'.eval u₀ := by
                  simp [AffineFunc.eval_eq, hg'0]
                rw [← hg'_eval_u, hconst, hg'_eval_u₀]
                exact mul_self_pos.mpr hgw_ne
              · have hg'_mem : g' ∈ projRest := by
                  dsimp [projRest]; rw [ramEval_rMap]; exact List.mem_map_of_mem hg
                have := hu_signs g' hg'_mem hg'0
                rwa [hg'_eval_u, hg'_eval_u₀] at this
            -- Combine `0 < g.eval x₀ * g.eval w` and `0 < g.eval w * g.eval y`.
            have hprod : 0 < (g.eval x₀ * g.eval y) * (g.eval w * g.eval w) := by
              have : (g.eval x₀ * g.eval y) * (g.eval w * g.eval w) =
                  (g.eval x₀ * g.eval w) * (g.eval w * g.eval y) := by ring
              rw [this]; exact mul_pos hx₀_w hw_g_sign
            have hw2 : 0 < g.eval w * g.eval w := mul_self_pos.mpr hgw_ne
            nlinarith
          -- Define the two shifted points `xPos`, `xNeg`.
          set xPos : Point (d + 1) := WithLp.toLp 2 (fun i => if i = p then x₀ p + eps else x₀ i)
          set xNeg : Point (d + 1) := WithLp.toLp 2 (fun i => if i = p then x₀ p - eps else x₀ i)
          have heval_shift : ∀ (f : AffineFunc (d + 1)) (delta : ℝ),
              f.eval (WithLp.toLp 2 (fun i => if i = p then x₀ p + delta else x₀ i)) =
                f.eval x₀ + delta * f.normal p := by
            intro f delta
            simp only [AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
            rw [Fin.sum_univ_succAbove _ p, Fin.sum_univ_succAbove _ p]
            simp only [↓reduceIte, Fin.succAbove_ne, add_mul]
            ring
          have hxPos_mem : xPos ∈ (ramEval (rMap (fun u' => do
              let x ← rEmbedOnHyperplane h p u'
              let eps' ← rSafeStep p x rest
              rShiftPair p x eps') (ramEval (rCellSamples d projRest)))).flatten := by
            rw [ramEval_rMap, List.mem_flatten]
            refine ⟨[xPos, xNeg], List.mem_map.mpr ⟨u, hu_mem, ?_⟩, by simp⟩
            simp only [rShiftPair, ramEval_bind, ramEval_pure, ramEval_rAdd, ramEval_rSub]
            rfl
          have hxNeg_mem : xNeg ∈ (ramEval (rMap (fun u' => do
              let x ← rEmbedOnHyperplane h p u'
              let eps' ← rSafeStep p x rest
              rShiftPair p x eps') (ramEval (rCellSamples d projRest)))).flatten := by
            rw [ramEval_rMap, List.mem_flatten]
            refine ⟨[xPos, xNeg], List.mem_map.mpr ⟨u, hu_mem, ?_⟩, by simp⟩
            simp only [rShiftPair, ramEval_bind, ramEval_pure, ramEval_rAdd, ramEval_rSub]
            rfl
          have hx₀_h : h.eval x₀ = 0 := eval_embedOnHyperplane_self h p hp_ne u
          have hrest_pres : ∀ (delta : ℝ), |delta| = eps →
              ∀ g ∈ rest, g.normal ≠ 0 →
                0 < g.eval (WithLp.toLp 2 (fun i => if i = p then x₀ p + delta else x₀ i)) *
                  g.eval y := by
            intro delta hdel g hg hgne
            rw [heval_shift g delta]
            have hsign := hx₀_signs g hg hgne
            have hgx₀_ne : g.eval x₀ ≠ 0 := fun h0 => by
              rw [h0, zero_mul] at hsign; exact lt_irrefl _ hsign
            have hbd : |delta * g.normal p| ≤ |g.eval x₀| / 2 := by
              rw [abs_mul, hdel]; exact heps.2 g hg hgx₀_ne
            have hsame : 0 < (g.eval x₀ + delta * g.normal p) * g.eval x₀ := by
              rcases lt_or_gt_of_ne hgx₀_ne with hlt | hgt
              · have habs : |g.eval x₀| = -g.eval x₀ := abs_of_neg hlt
                have hupper : delta * g.normal p ≤ -g.eval x₀ / 2 := by
                  linarith [(abs_le.mp hbd).2]
                nlinarith
              · have habs : |g.eval x₀| = g.eval x₀ := abs_of_pos hgt
                have hlower : -(g.eval x₀ / 2) ≤ delta * g.normal p := by
                  linarith [(abs_le.mp hbd).1]
                nlinarith
            have hgx₀_sq : 0 < g.eval x₀ * g.eval x₀ := mul_self_pos.mpr hgx₀_ne
            have hprod : 0 < ((g.eval x₀ + delta * g.normal p) * g.eval y) *
                (g.eval x₀ * g.eval x₀) := by
              have : ((g.eval x₀ + delta * g.normal p) * g.eval y) * (g.eval x₀ * g.eval x₀) =
                  ((g.eval x₀ + delta * g.normal p) * g.eval x₀) * (g.eval x₀ * g.eval y) := by
                ring
              rw [this]; exact mul_pos hsame hsign
            nlinarith
          -- Pick whichever of `xPos, xNeg` has `0 < h.eval x * h.eval y`.
          have hprod_ne : eps * h.normal p * h.eval y ≠ 0 :=
            mul_ne_zero (mul_ne_zero (ne_of_gt heps.1) hp_ne) hy_h
          rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
          · refine ⟨xNeg, Or.inr hxNeg_mem, fun g hg hgne => ?_⟩
            have hxNeg_eq :
                xNeg = WithLp.toLp 2 (fun i => if i = p then x₀ p + (-eps) else x₀ i) := by
              ext i; simp [xNeg, sub_eq_add_neg]
            rw [hxNeg_eq]
            rw [List.mem_cons] at hg
            rcases hg with hgh | hgr
            · rw [hgh, heval_shift h (-eps), hx₀_h, zero_add]; nlinarith
            · exact hrest_pres (-eps) (by rw [abs_neg, abs_of_pos heps.1]) g hgr hgne
          · refine ⟨xPos, Or.inr hxPos_mem, fun g hg hgne => ?_⟩
            rw [List.mem_cons] at hg
            rcases hg with hgh | hgr
            · rw [hgh, heval_shift h eps, hx₀_h, zero_add]; exact hgt
            · exact hrest_pres eps (abs_of_pos heps.1) g hgr hgne

/-- Existence of a direction `v` not orthogonal to any nonzero normal in `H`. -/
private lemma exists_dir_nonorth {d : ℕ} (H : List (AffineFunc d)) :
    ∃ v : Point d, ∀ h ∈ H, h.normal ≠ 0 → inner ℝ h.normal v ≠ 0 := by
  classical
  have hcoeff_sum : ∀ (s : Finset (Fin d)) (f : Fin d → Polynomial ℝ) (k : ℕ),
      (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
    intro s f k
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have heval_sum : ∀ (s : Finset (Fin d)) (f : Fin d → Polynomial ℝ) (x : ℝ),
      (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
    intro s f x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
  let poly : AffineFunc d → Polynomial ℝ := fun h =>
    ∑ j : Fin d, Polynomial.C (h.normal j) * Polynomial.X ^ j.1
  let bad : Finset ℝ := H.toFinset.biUnion (fun h => (poly h).roots.toFinset)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨WithLp.toLp 2 (fun j : Fin d => t ^ j.1), fun h hh hne => ?_⟩
  have hpoly_ne : poly h ≠ 0 := by
    intro h0
    apply hne
    ext j
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff j.1) h0
    dsimp only [poly] at hc
    rw [hcoeff_sum] at hc
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero, mul_ite,
      mul_one, mul_zero] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa using hc
    · intro i _ hij
      have : j.1 ≠ i.1 := fun hval => hij (Fin.ext hval.symm)
      simp [this]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hnot_root : t ∉ (poly h).roots.toFinset := by
    intro hmem
    exact ht (Finset.mem_biUnion.mpr ⟨h, List.mem_toFinset.mpr hh, hmem⟩)
  have heval_ne : (poly h).eval t ≠ 0 := by
    intro h0
    exact hnot_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly_ne).mpr h0))
  have heq : inner ℝ h.normal (WithLp.toLp 2 (fun j : Fin d => t ^ j.1)) = (poly h).eval t := by
    dsimp only [poly]
    rw [heval_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl; intro j _; ring
  rwa [heq]

/-- Segment representability: for EVERY pair `(p, q) ∈ ℝ^d × ℝ^d`, there exist two sample points
`x, y ∈ ramEval (rCellSamples d H)` with the EXACT same strict-crossing subset of `H` as `pq`! -/
public theorem ramEval_rCellSamples_segments {d : ℕ} (H : List (AffineFunc d)) (p q : Point d) :
    ∃ x ∈ ramEval (rCellSamples d H), ∃ y ∈ ramEval (rCellSamples d H),
      ∀ h ∈ H, strictlyCrosses h x y ↔ strictlyCrosses h p q := by
  classical
  -- Step 1: shrink `(p, q)` slightly inward so `h(p)=0 ∧ h(q)≠0` becomes same strict sign.
  have hdelta_ex : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ h ∈ H,
        (h.eval p ≠ 0 → δ * |h.eval q - h.eval p| < |h.eval p|) ∧
        (h.eval q ≠ 0 → δ * |h.eval p - h.eval q| < |h.eval q|) := by
    let vals : List ℝ := H.flatMap (fun h =>
      (if h.eval p ≠ 0 then [|h.eval p| / (|h.eval q - h.eval p| + 1)] else []) ++
      (if h.eval q ≠ 0 then [|h.eval q| / (|h.eval p - h.eval q| + 1)] else []))
    have hpos : ∀ r ∈ (1 / 2 : ℝ) :: vals, 0 < r := by
      intro r hr
      rw [List.mem_cons] at hr
      rcases hr with rfl | hr
      · norm_num
      · simp only [vals, List.mem_flatMap, List.mem_append] at hr
        obtain ⟨h, _, h1 | h2⟩ := hr
        · split_ifs at h1 with hne
          · simp only [List.mem_singleton] at h1; subst h1
            have : 0 < |h.eval p| := abs_pos.mpr hne; positivity
          · simp at h1
        · split_ifs at h2 with hne
          · simp only [List.mem_singleton] at h2; subst h2
            have : 0 < |h.eval q| := abs_pos.mpr hne; positivity
          · simp at h2
    -- Minimum of a nonempty list of positive reals divided by 2.
    have hmin_ex : ∀ (l : List ℝ), (∀ r ∈ l, 0 < r) → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ l, δ < r := by
      intro l
      induction l with
      | nil => intro _; exact ⟨1, one_pos, fun _ h => absurd h (List.not_mem_nil)⟩
      | cons a rest ih =>
        intro hall
        obtain ⟨δ', hδ', hrest⟩ := ih (fun r hr => hall r (List.mem_cons_of_mem _ hr))
        refine ⟨min (a / 2) δ', lt_min (half_pos (hall a (List.mem_cons_self ..))) hδ', ?_⟩
        intro r hr
        rw [List.mem_cons] at hr
        rcases hr with rfl | hmem
        · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hall r (List.mem_cons_self ..)))
        · exact lt_of_le_of_lt (min_le_right _ _) (hrest r hmem)
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := hmin_ex ((1 / 2 : ℝ) :: vals) hpos
    refine ⟨δ, hδ_pos, hδ_lt (1 / 2) (List.mem_cons_self ..), fun h hh => ⟨?_, ?_⟩⟩
    · intro hne
      have hmem : |h.eval p| / (|h.eval q - h.eval p| + 1) ∈ (1 / 2 : ℝ) :: vals := by
        apply List.mem_cons_of_mem
        simp only [vals, List.mem_flatMap, List.mem_append]
        exact ⟨h, hh, Or.inl (by simp [hne])⟩
      have hlt := hδ_lt _ hmem
      have hden : 0 < |h.eval q - h.eval p| + 1 := by positivity
      have h1 : δ * (|h.eval q - h.eval p| + 1) < |h.eval p| := (lt_div_iff₀ hden).mp hlt
      nlinarith
    · intro hne
      have hmem : |h.eval q| / (|h.eval p - h.eval q| + 1) ∈ (1 / 2 : ℝ) :: vals := by
        apply List.mem_cons_of_mem
        simp only [vals, List.mem_flatMap, List.mem_append]
        exact ⟨h, hh, Or.inr (by simp [hne])⟩
      have hlt := hδ_lt _ hmem
      have hden : 0 < |h.eval p - h.eval q| + 1 := by positivity
      have h1 : δ * (|h.eval p - h.eval q| + 1) < |h.eval q| := (lt_div_iff₀ hden).mp hlt
      nlinarith
  obtain ⟨δ, hδ_pos, hδ_half, hδ_bd⟩ := hdelta_ex
  set p₁ : Point d := (1 - δ) • p + δ • q
  set q₁ : Point d := δ • p + (1 - δ) • q
  -- Step 2: translate both `p₁, q₁` by `+ε • v` along a non-orthogonal direction `v`.
  obtain ⟨v, hv⟩ := exists_dir_nonorth H
  have heps_ex : ∃ ε : ℝ, 0 < ε ∧
      ∀ h ∈ H,
        (h.eval p₁ ≠ 0 → ε * |inner ℝ h.normal v| < |h.eval p₁|) ∧
        (h.eval q₁ ≠ 0 → ε * |inner ℝ h.normal v| < |h.eval q₁|) := by
    let vals : List ℝ := H.flatMap (fun h =>
      (if h.eval p₁ ≠ 0 then [|h.eval p₁| / (|inner ℝ h.normal v| + 1)] else []) ++
      (if h.eval q₁ ≠ 0 then [|h.eval q₁| / (|inner ℝ h.normal v| + 1)] else []))
    have hmin_ex : ∀ (l : List ℝ), (∀ r ∈ l, 0 < r) → ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ l, ε < r := by
      intro l; induction l with
      | nil => intro _; exact ⟨1, one_pos, fun _ h => absurd h (List.not_mem_nil)⟩
      | cons a rest ih =>
        intro hall
        obtain ⟨ε', hε', hrest⟩ := ih (fun r hr => hall r (List.mem_cons_of_mem _ hr))
        refine ⟨min (a / 2) ε', lt_min (half_pos (hall a (List.mem_cons_self ..))) hε', ?_⟩
        intro r hr; rw [List.mem_cons] at hr
        rcases hr with rfl | hmem
        · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hall r (List.mem_cons_self ..)))
        · exact lt_of_le_of_lt (min_le_right _ _) (hrest r hmem)
    obtain ⟨ε, hε_pos, hε_lt⟩ := hmin_ex vals (by
      intro r hr
      simp only [vals, List.mem_flatMap, List.mem_append] at hr
      obtain ⟨h, _, h1 | h2⟩ := hr
      · split_ifs at h1 with hne
        · simp only [List.mem_singleton] at h1; subst h1
          have : 0 < |h.eval p₁| := abs_pos.mpr hne; positivity
        · simp at h1
      · split_ifs at h2 with hne
        · simp only [List.mem_singleton] at h2; subst h2
          have : 0 < |h.eval q₁| := abs_pos.mpr hne; positivity
        · simp at h2)
    refine ⟨ε, hε_pos, fun h hh => ⟨?_, ?_⟩⟩
    · intro hne
      have hmem : |h.eval p₁| / (|inner ℝ h.normal v| + 1) ∈ vals := by
        simp only [vals, List.mem_flatMap, List.mem_append]
        exact ⟨h, hh, Or.inl (by simp [hne])⟩
      have hlt := hε_lt _ hmem
      have hden : 0 < |inner ℝ h.normal v| + 1 := by positivity
      have h1 : ε * (|inner ℝ h.normal v| + 1) < |h.eval p₁| := (lt_div_iff₀ hden).mp hlt
      nlinarith
    · intro hne
      have hmem : |h.eval q₁| / (|inner ℝ h.normal v| + 1) ∈ vals := by
        simp only [vals, List.mem_flatMap, List.mem_append]
        exact ⟨h, hh, Or.inr (by simp [hne])⟩
      have hlt := hε_lt _ hmem
      have hden : 0 < |inner ℝ h.normal v| + 1 := by positivity
      have h1 : ε * (|inner ℝ h.normal v| + 1) < |h.eval q₁| := (lt_div_iff₀ hden).mp hlt
      nlinarith
  obtain ⟨ε, hε_pos, hε_bd⟩ := heps_ex
  set p' : Point d := p₁ + ε • v
  set q' : Point d := q₁ + ε • v
  have hp'_eval : ∀ h : AffineFunc d, h.eval p' = h.eval p₁ + ε * inner ℝ h.normal v := by
    intro h; simp only [AffineFunc.eval_eq, p', inner_add_right, inner_smul_right]; ring
  have hq'_eval : ∀ h : AffineFunc d, h.eval q' = h.eval q₁ + ε * inner ℝ h.normal v := by
    intro h; simp only [AffineFunc.eval_eq, q', inner_add_right, inner_smul_right]; ring
  have hp₁_eval : ∀ h : AffineFunc d, h.eval p₁ = h.eval p + δ * (h.eval q - h.eval p) := by
    intro h; simp only [AffineFunc.eval_eq, p₁, inner_add_right, inner_smul_right]; ring
  have hq₁_eval : ∀ h : AffineFunc d, h.eval q₁ = h.eval q + δ * (h.eval p - h.eval q) := by
    intro h; simp only [AffineFunc.eval_eq, q₁, inner_add_right, inner_smul_right]; ring
  have hperturb_sign : ∀ (a b : ℝ), a ≠ 0 → |b| < |a| → 0 < (a + b) * a := by
    intro a b ha hlt
    rcases lt_or_gt_of_ne ha with h1 | h1
    · rw [abs_of_neg h1] at hlt
      have h2 := (abs_lt.mp hlt).2
      nlinarith
    · rw [abs_of_pos h1] at hlt
      have h2 := (abs_lt.mp hlt).1
      nlinarith
  have hp'_nz : ∀ h ∈ H, h.normal ≠ 0 → h.eval p' ≠ 0 := by
    intro h hh hne
    rw [hp'_eval]
    by_cases hp1 : h.eval p₁ = 0
    · rw [hp1, zero_add]; exact mul_ne_zero (ne_of_gt hε_pos) (hv h hh hne)
    · have hbd := (hε_bd h hh).1 hp1
      have hlt : |ε * inner ℝ h.normal v| < |h.eval p₁| := by
        rwa [abs_mul, abs_of_pos hε_pos]
      have hpos := hperturb_sign _ _ hp1 hlt
      intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hq'_nz : ∀ h ∈ H, h.normal ≠ 0 → h.eval q' ≠ 0 := by
    intro h hh hne
    rw [hq'_eval]
    by_cases hq1 : h.eval q₁ = 0
    · rw [hq1, zero_add]; exact mul_ne_zero (ne_of_gt hε_pos) (hv h hh hne)
    · have hbd := (hε_bd h hh).2 hq1
      have hlt : |ε * inner ℝ h.normal v| < |h.eval q₁| := by
        rwa [abs_mul, abs_of_pos hε_pos]
      have hpos := hperturb_sign _ _ hq1 hlt
      intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  obtain ⟨x, hx_mem, hx_signs⟩ := ramEval_rCellSamples_hits d H p' hp'_nz
  obtain ⟨y, hy_mem, hy_signs⟩ := ramEval_rCellSamples_hits d H q' hq'_nz
  refine ⟨x, hx_mem, y, hy_mem, fun h hh => ?_⟩
  simp only [strictlyCrosses_iff]
  by_cases h0 : h.normal = 0
  · -- Constant functional never strictly crosses any segment.
    have hev : ∀ u : Point d, h.eval u = -h.offset := fun u => by simp [AffineFunc.eval_eq, h0]
    simp only [hev]
  · -- First show `h.eval x * h.eval y < 0 ↔ h.eval p' * h.eval q' < 0`.
    have hxy_pq' : h.eval x * h.eval y < 0 ↔ h.eval p' * h.eval q' < 0 := by
      have h1 := hx_signs h hh h0
      have h2 := hy_signs h hh h0
      have hprod : 0 < (h.eval x * h.eval y) * (h.eval p' * h.eval q') := by
        have : (h.eval x * h.eval y) * (h.eval p' * h.eval q') =
            (h.eval x * h.eval p') * (h.eval y * h.eval q') := by ring
        rw [this]; exact mul_pos h1 h2
      constructor <;> intro hlt <;> nlinarith
    rw [hxy_pq']
    -- Now show `h.eval p' * h.eval q' < 0 ↔ h.eval p * h.eval q < 0`.
    have hp1_same : h.eval p ≠ 0 → 0 < h.eval p₁ * h.eval p := by
      intro hne
      rw [hp₁_eval]
      exact hperturb_sign _ _ hne (by
        rw [abs_mul, abs_of_pos hδ_pos]; exact (hδ_bd h hh).1 hne)
    have hq1_same : h.eval q ≠ 0 → 0 < h.eval q₁ * h.eval q := by
      intro hne
      rw [hq₁_eval]
      exact hperturb_sign _ _ hne (by
        rw [abs_mul, abs_of_pos hδ_pos]; exact (hδ_bd h hh).2 hne)
    have hp'_same : h.eval p₁ ≠ 0 → 0 < h.eval p' * h.eval p₁ := by
      intro hne
      rw [hp'_eval]
      exact hperturb_sign _ _ hne (by
        rw [abs_mul, abs_of_pos hε_pos]; exact (hε_bd h hh).1 hne)
    have hq'_same : h.eval q₁ ≠ 0 → 0 < h.eval q' * h.eval q₁ := by
      intro hne
      rw [hq'_eval]
      exact hperturb_sign _ _ hne (by
        rw [abs_mul, abs_of_pos hε_pos]; exact (hε_bd h hh).2 hne)
    by_cases hp0 : h.eval p = 0
    · by_cases hq0 : h.eval q = 0
      · have hp10 : h.eval p₁ = 0 := by rw [hp₁_eval, hp0, hq0]; ring
        have hq10 : h.eval q₁ = 0 := by rw [hq₁_eval, hp0, hq0]; ring
        rw [hp0, zero_mul, hp'_eval, hq'_eval, hp10, hq10, zero_add]
        exact iff_of_false (not_lt.mpr (mul_self_nonneg _)) (lt_irrefl _)
      · have hp1_eq : h.eval p₁ = δ * h.eval q := by rw [hp₁_eval, hp0]; ring
        have hq1_eq : h.eval q₁ = (1 - δ) * h.eval q := by rw [hq₁_eval, hp0]; ring
        have hp1_ne : h.eval p₁ ≠ 0 := by rw [hp1_eq]; exact mul_ne_zero (ne_of_gt hδ_pos) hq0
        have hq1_ne : h.eval q₁ ≠ 0 := by rw [hq1_eq]; exact mul_ne_zero (by linarith) hq0
        have h1 : 0 < h.eval p₁ * h.eval q₁ := by
          rw [hp1_eq, hq1_eq]
          have hq2 : 0 < h.eval q * h.eval q := mul_self_pos.mpr hq0
          have heq : δ * h.eval q * ((1 - δ) * h.eval q) =
              (δ * (1 - δ)) * (h.eval q * h.eval q) := by ring
          rw [heq]
          exact mul_pos (mul_pos hδ_pos (by linarith)) hq2
        have h2 := hp'_same hp1_ne
        have h3 := hq'_same hq1_ne
        have hpos : 0 < h.eval p' * h.eval q' := by
          have : (h.eval p' * h.eval q') * (h.eval p₁ * h.eval q₁) =
              (h.eval p' * h.eval p₁) * (h.eval q' * h.eval q₁) := by ring
          nlinarith [mul_pos h2 h3]
        rw [hp0, zero_mul]
        exact iff_of_false (not_lt.mpr (le_of_lt hpos)) (lt_irrefl _)
    · by_cases hq0 : h.eval q = 0
      · have hp1_eq : h.eval p₁ = (1 - δ) * h.eval p := by rw [hp₁_eval, hq0]; ring
        have hq1_eq : h.eval q₁ = δ * h.eval p := by rw [hq₁_eval, hq0]; ring
        have hp1_ne : h.eval p₁ ≠ 0 := by rw [hp1_eq]; exact mul_ne_zero (by linarith) hp0
        have hq1_ne : h.eval q₁ ≠ 0 := by rw [hq1_eq]; exact mul_ne_zero (ne_of_gt hδ_pos) hp0
        have h1 : 0 < h.eval p₁ * h.eval q₁ := by
          rw [hp1_eq, hq1_eq]
          have hp2 : 0 < h.eval p * h.eval p := mul_self_pos.mpr hp0
          have heq : (1 - δ) * h.eval p * (δ * h.eval p) =
              ((1 - δ) * δ) * (h.eval p * h.eval p) := by ring
          rw [heq]
          exact mul_pos (mul_pos (by linarith) hδ_pos) hp2
        have h2 := hp'_same hp1_ne
        have h3 := hq'_same hq1_ne
        have hpos : 0 < h.eval p' * h.eval q' := by
          have : (h.eval p' * h.eval q') * (h.eval p₁ * h.eval q₁) =
              (h.eval p' * h.eval p₁) * (h.eval q' * h.eval q₁) := by ring
          nlinarith [mul_pos h2 h3]
        rw [hq0, mul_zero]
        exact iff_of_false (not_lt.mpr (le_of_lt hpos)) (lt_irrefl _)
      · have hp1_s := hp1_same hp0
        have hq1_s := hq1_same hq0
        have hp1_ne : h.eval p₁ ≠ 0 := fun h' => by
          rw [h', zero_mul] at hp1_s; exact lt_irrefl _ hp1_s
        have hq1_ne : h.eval q₁ ≠ 0 := fun h' => by
          rw [h', zero_mul] at hq1_s; exact lt_irrefl _ hq1_s
        have hp'_s := hp'_same hp1_ne
        have hq'_s := hq'_same hq1_ne
        have h1 : 0 < (h.eval p' * h.eval q') * (h.eval p₁ * h.eval q₁) := by
          have : (h.eval p' * h.eval q') * (h.eval p₁ * h.eval q₁) =
              (h.eval p' * h.eval p₁) * (h.eval q' * h.eval q₁) := by ring
          rw [this]; exact mul_pos hp'_s hq'_s
        have h2 : 0 < (h.eval p₁ * h.eval q₁) * (h.eval p * h.eval q) := by
          have : (h.eval p₁ * h.eval q₁) * (h.eval p * h.eval q) =
              (h.eval p₁ * h.eval p) * (h.eval q₁ * h.eval q) := by ring
          rw [this]; exact mul_pos hp1_s hq1_s
        have h3 : 0 < (h.eval p' * h.eval q') * (h.eval p * h.eval q) := by
          have hsq : 0 < (h.eval p₁ * h.eval q₁) ^ 2 :=
            sq_pos_of_ne_zero (mul_ne_zero hp1_ne hq1_ne)
          nlinarith [mul_pos h1 h2]
        constructor <;> intro hlt <;> nlinarith

end Papers.arxiv_2411_06114
