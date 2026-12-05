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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_06114.Defs
public import Papers.arxiv_2411_06114.Properties
public import Papers.arxiv_2411_06114.MedianIntersections
public import Papers.arxiv_2411_06114.ConvexHullRefutation
public import Papers.arxiv_2411_06114.RealRAM
public import Papers.arxiv_2411_06114.ExactMedian

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate HDD Median in `ℝ^2` in `O(m n^2 log n)` Real-RAM Time

Formalizes Theorem `\label{thm:medianApproximate2D}` (`main.tex:337-358`) from
*Hyperplane Distance Depth* (Amirhossein Mashghdoust and Stephane Durocher, `arXiv:2411.06114`).

Since Theorem `\label{MedianInCH}` is false in `ℝ^2` (`ConvexHullRefutation.lean`), the initial
enclosure uses the unconditionally proved `6a × 6a` square around an arbitrary input point
(`hddMedian_mem_sixDiamSquare_2D`), and each half-plane elimination step uses exact 1D
piecewise-linear directional-derivative minimization (`rMinLinearAbsSum1D`) so multi-line
degeneracies at `i_min` are handled cleanly without assumptions. Running `m + 3` axis-aligned
halving rounds produces a point `x'` satisfying both the proof's sharper error bound
`dist x' x ≤ a √2 / 2^(m + 1)` and the theorem's stated error bound
`dist x' x ≤ a √2 / 2^(m / 2 + 1)` in `O(m n^2 log n)` real-RAM operations.

## Main definitions

- `rDiam2D`: `O(n^2)` real-RAM computation of `pointSetDiam P`.
- `rElimAxis2D`: `O(n^2 log n)` exact half-plane elimination across an axis-aligned line in `ℝ^2`.
- `rFindApproxHddMedian2D`: `O(m n^2 log n)` approximation algorithm in `ℝ^2`.

## Main results

- `ramEval_rFindApproxHddMedian2D_sharp`: error bound `dist x' x ≤ a √2 / 2^(m + 1)`.
- `ramEval_rFindApproxHddMedian2D_spec`: Theorem `\label{thm:medianApproximate2D}` error bound
  `dist x' x ≤ a √2 / 2^(m / 2 + 1)`.
- `ramSteps_rFindApproxHddMedian2D_le`: Theorem `\label{thm:medianApproximate2D}` time complexity
  bound `≤ 2500 * m * n^2 * (Nat.clog 2 n + 1)`.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### `O(n^2)` Diameter Computation in `ℝ^2` -/

/-- Real-RAM Euclidean distance between two points in `ℝ^2` (`7` operations). -/
private def rDist2D (p q : Point 2) : RealRAM ℝ := do
  let dx ← rSub (p 0) (q 0)
  let dy ← rSub (p 1) (q 1)
  let dx2 ← rMul dx dx
  let dy2 ← rMul dy dy
  let s ← rAdd dx2 dy2
  rSqrt s

private lemma ramEval_rDist2D (p q : Point 2) : ramEval (rDist2D p q) = dist p q := by
  simp only [rDist2D, ramEval_bind, ramEval_rSub, ramEval_rMul, ramEval_rAdd, ramEval_rSqrt,
    dist_pt2_eq_sqrt, sq]

private lemma ramSteps_rDist2D (p q : Point 2) : ramSteps (rDist2D p q) = 6 := by
  simp [rDist2D, ramSteps_rSub, ramSteps_rMul, ramSteps_rAdd, ramSteps_rSqrt]

/-- Compute `pointSetDiam P.toFinset` in `O(n^2)` real-RAM steps. -/
public def rDiam2D (P : List (Point 2)) : RealRAM ℝ :=
  rFoldl (fun acc p =>
    rFoldl (fun acc' q => do
      let d ← rDist2D p q
      let le ← rLe acc' d
      if le then pure d else pure acc') acc P) 0 P

public theorem ramSteps_rDiam2D_le (P : List (Point 2)) :
    ramSteps (rDiam2D P) ≤ 7 * P.length ^ 2 := by
  unfold rDiam2D
  have h1 : ramSteps (rFoldl (fun acc p =>
      rFoldl (fun acc' q => do
        let d ← rDist2D p q
        let le ← rLe acc' d
        if le then pure d else pure acc') acc P) 0 P) ≤ P.length * (P.length * 7) := by
    apply ramSteps_rFoldl_le
    intro acc p
    apply ramSteps_rFoldl_le
    intro acc' q
    simp only [ramSteps_bind, ramSteps_ite, ramSteps_pure, ramSteps_rDist2D, ramSteps_rLe]
    split_ifs <;> omega
  have heq : P.length * (P.length * 7) = 7 * P.length ^ 2 := by ring
  omega

public theorem ramEval_rDiam2D (P : List (Point 2)) :
    ramEval (rDiam2D P) = pointSetDiam (d := 2) (by classical exact P.toFinset) := by
  classical
  have hinner : ∀ (acc : ℝ) (p : Point 2) (ls : List (Point 2)),
      ramEval (rFoldl (fun a q => do
        let d ← rDist2D p q
        let le ← rLe a d
        if le then pure d else pure a) acc ls) =
      ls.foldl (fun a q => max a (dist p q)) acc := by
    intro acc p ls
    rw [ramEval_rFoldl]
    congr 1
    funext a q
    simp only [ramEval_bind, ramEval_ite, ramEval_pure, ramEval_rDist2D, ramEval_rLe]
    split_ifs with h
    · exact (max_eq_right (of_decide_eq_true h)).symm
    · exact (max_eq_left (le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h)))).symm
  have houter : ∀ (acc : ℝ) (ls : List (Point 2)),
      ramEval (rFoldl (fun a p =>
        rFoldl (fun a' q => do
          let d ← rDist2D p q
          let le ← rLe a' d
          if le then pure d else pure a') a P) acc ls) =
      ls.foldl (fun a p => P.foldl (fun a' q => max a' (dist p q)) a) acc := by
    intro acc ls
    rw [ramEval_rFoldl]
    congr 1
    funext a p
    exact hinner a p P
  have hfold_max_le : ∀ {α : Type} (f : α → ℝ) (acc : ℝ) (ls : List α) (M : ℝ),
      acc ≤ M → (∀ x ∈ ls, f x ≤ M) → ls.foldl (fun a x => max a (f x)) acc ≤ M := by
    intro α f acc ls M hacc hls
    induction ls generalizing acc with
    | nil => exact hacc
    | cons x rest ih =>
      simp only [List.foldl_cons]
      exact ih (max acc (f x)) (max_le hacc (hls x List.mem_cons_self))
        (fun y hy => hls y (List.mem_cons_of_mem _ hy))
  have hfold_le_max : ∀ {α : Type} (f : α → ℝ) (acc : ℝ) (ls : List α),
      acc ≤ ls.foldl (fun a x => max a (f x)) acc ∧
      ∀ x ∈ ls, f x ≤ ls.foldl (fun a x => max a (f x)) acc := by
    intro α f acc ls
    induction ls generalizing acc with
    | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons x rest ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max acc (f x))
      refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
      intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact le_trans (le_max_right _ _) h1
      · exact h2 y hy
  unfold rDiam2D
  rw [houter 0 P]
  apply le_antisymm
  · apply hfold_max_le (fun p => P.foldl (fun a' q => max a' (dist p q)) 0) |> fun _ => ?_
    have hstep : ∀ (acc : ℝ) (ls : List (Point 2)),
        acc ≤ pointSetDiam P.toFinset →
        (∀ p ∈ ls, p ∈ P) →
        ls.foldl (fun a p => P.foldl (fun a' q => max a' (dist p q)) a) acc ≤
          pointSetDiam P.toFinset := by
      intro acc ls
      induction ls generalizing acc with
      | nil => intro h _; exact h
      | cons p rest ih =>
        intro hacc hls
        simp only [List.foldl_cons]
        apply ih
        · exact hfold_max_le (fun q => dist p q) acc P (pointSetDiam P.toFinset) hacc
            (fun q hq => dist_le_pointSetDiam (List.mem_toFinset.mpr (hls p List.mem_cons_self))
              (List.mem_toFinset.mpr hq))
        · intro x hx; exact hls x (List.mem_cons_of_mem _ hx)
    exact hstep 0 P (pointSetDiam_nonneg P.toFinset) (fun _ h => h)
  · rw [pointSetDiam_le_iff]
    have hmono : ∀ (acc : ℝ) (ls : List (Point 2)),
        acc ≤ ls.foldl (fun a x => P.foldl (fun a' y => max a' (dist x y)) a) acc := by
      intro acc ls
      induction ls generalizing acc with
      | nil => exact le_rfl
      | cons x rest ih =>
        simp only [List.foldl_cons]
        exact le_trans (hfold_le_max (fun y => dist x y) acc P).1 (ih _)
    refine ⟨hmono 0 P, fun p hp q hq => ?_⟩
    rw [List.mem_toFinset] at hp hq
    have hmem_ge : ∀ (acc : ℝ) (ls : List (Point 2)), p ∈ ls →
        dist p q ≤ ls.foldl (fun a x => P.foldl (fun a' y => max a' (dist x y)) a) acc := by
      intro acc ls hp_ls
      induction ls generalizing acc with
      | nil => simp at hp_ls
      | cons x rest ih =>
        simp only [List.foldl_cons]
        rw [List.mem_cons] at hp_ls
        rcases hp_ls with rfl | hrest
        · exact le_trans ((hfold_le_max (fun y => dist p y) acc P).2 q hq) (hmono _ rest)
        · exact ih _ hrest
    exact hmem_ge 0 P hp

/-! ### Exact 1D Objective Evaluation and Directional-Derivative Half-Plane Elimination -/

/-- Direct real-RAM evaluation of `linearAbsEval c₀ c₁ terms t` in `O(|terms|)` steps. -/
private def rEvalLinearAbs (c₀ c₁ : ℝ) (terms : List (ℝ × ℝ)) (t : ℝ) : RealRAM ℝ := do
  let ct ← rMul c₁ t
  let init ← rAdd c₀ ct
  rFoldl (fun acc ab => do
    let atVal ← rMul ab.1 t
    let lin ← rAdd atVal ab.2
    let av ← rAbs lin
    rAdd acc av) init terms

private lemma ramSteps_rEvalLinearAbs_le (c₀ c₁ : ℝ) (terms : List (ℝ × ℝ)) (t : ℝ) :
    ramSteps (rEvalLinearAbs c₀ c₁ terms t) ≤ 5 * terms.length + 2 := by
  simp only [rEvalLinearAbs, ramSteps_bind, ramSteps_rMul, ramSteps_rAdd, ramEval_rMul,
    ramEval_rAdd]
  have hf : ramSteps (rFoldl (fun acc (ab : ℝ × ℝ) => do
      let atVal ← rMul ab.1 t
      let lin ← rAdd atVal ab.2
      let av ← rAbs lin
      rAdd acc av) (c₀ + c₁ * t) terms) ≤ terms.length * 5 := by
    apply ramSteps_rFoldl_le
    intro acc ab
    simp only [ramSteps_bind, ramSteps_rMul, ramSteps_rAdd, ramEval_rMul, ramEval_rAdd]
    have habs := ramSteps_rAbs_le (ab.1 * t + ab.2)
    omega
  omega

private lemma ramEval_rEvalLinearAbs (c₀ c₁ : ℝ) (terms : List (ℝ × ℝ)) (t : ℝ) :
    ramEval (rEvalLinearAbs c₀ c₁ terms t) = linearAbsEval c₀ c₁ terms t := by
  simp only [rEvalLinearAbs, ramEval_bind, ramEval_rMul, ramEval_rAdd, linearAbsEval_eq]
  rw [ramEval_rFoldl]
  have hfn : (fun a (ab : ℝ × ℝ) => ramEval (do
      let atVal ← rMul ab.1 t
      let lin ← rAdd atVal ab.2
      let av ← rAbs lin
      rAdd a av)) = (fun a ab => a + |ab.1 * t + ab.2|) := by
    funext a ab
    simp only [ramEval_bind, ramEval_rMul, ramEval_rAdd, ramEval_rAbs]
  rw [hfn]
  have hgen : ∀ (acc : ℝ) (ls : List (ℝ × ℝ)),
      ls.foldl (fun a ab => a + |ab.1 * t + ab.2|) acc =
        acc + (ls.map (fun ab => |ab.1 * t + ab.2|)).sum := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp
    | cons ab rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      ring
  exact hgen (c₀ + c₁ * t) terms

/-- Exact one-sided directional derivative of `∑_{h ∈ H} |h.signedDist q|` at `iMin` in direction
`v(s) = sgn • e_axis + s • e_other`. -/
private noncomputable def dirDeriv2D (H : List (HyperplaneRep 2)) (iMin : Point 2)
    (axis : Fin 2) (sgn s : ℝ) : ℝ :=
  let other : Fin 2 := if axis = 0 then 1 else 0
  (H.map fun h =>
    let d := h.signedDist iMin
    let dv := sgn * h.normal axis + s * h.normal other
    if d = 0 then |dv| else if 0 < d then dv else -dv).sum

/-- Real-RAM test returning `true` iff `∃ s : ℝ, dirDeriv2D H iMin axis sgn s < 0`, in
`O(|H| log |H|)` steps. -/
private def rCheckDescentSide (H : List (HyperplaneRep 2)) (iMin : Point 2)
    (axis : Fin 2) (sgn : ℝ) : RealRAM Bool := do
  let other : Fin 2 := if axis = 0 then 1 else 0
  let st ← rFoldl (fun (st : ℝ × ℝ × List (ℝ × ℝ)) (h : HyperplaneRep 2) => do
    let dot ← rDot h.normal iMin
    let d ← rSub dot h.offset
    let ax ← rMul sgn (h.normal axis)
    let ay := h.normal other
    let isZ ← rEq d 0
    if isZ then
      pure (st.1, st.2.1, (ay, ax) :: st.2.2)
    else do
      let isPos ← rLe 0 d
      if isPos then do
        let c0' ← rAdd st.1 ax
        let c1' ← rAdd st.2.1 ay
        pure (c0', c1', st.2.2)
      else do
        let c0' ← rSub st.1 ax
        let c1' ← rSub st.2.1 ay
        pure (c0', c1', st.2.2)) (0, 0, []) H
  let res ← rMinLinearAbsSum1D st.1 st.2.1 st.2.2
  match res with
  | .unboundedPos => pure true
  | .unboundedNeg => pure true
  | .minAt sStar =>
    let val ← rEvalLinearAbs st.1 st.2.1 st.2.2 sStar
    let ge0 ← rLe 0 val
    pure (!ge0)

private lemma ramSteps_rCheckDescentSide_le (H : List (HyperplaneRep 2)) (iMin : Point 2)
    (axis : Fin 2) (sgn : ℝ) :
    ramSteps (rCheckDescentSide H iMin axis sgn) ≤
      H.length * Nat.clog 2 H.length + 30 * H.length + 15 := by
  let other : Fin 2 := if axis = 0 then 1 else 0
  let body : (ℝ × ℝ × List (ℝ × ℝ)) → HyperplaneRep 2 → RealRAM (ℝ × ℝ × List (ℝ × ℝ)) :=
    fun st h => do
      let dot ← rDot h.normal iMin
      let d ← rSub dot h.offset
      let ax ← rMul sgn (h.normal axis)
      let ay := h.normal other
      let isZ ← rEq d 0
      if isZ then pure (st.1, st.2.1, (ay, ax) :: st.2.2)
      else do
        let isPos ← rLe 0 d
        if isPos then do
          let c0' ← rAdd st.1 ax
          let c1' ← rAdd st.2.1 ay
          pure (c0', c1', st.2.2)
        else do
          let c0' ← rSub st.1 ax
          let c1' ← rSub st.2.1 ay
          pure (c0', c1', st.2.2)
  have hfold_steps : ramSteps (rFoldl body (0, 0, []) H) ≤ H.length * 11 := by
    apply ramSteps_rFoldl_le
    intro st h
    simp only [body, ramSteps_bind, ramSteps_ite, ramSteps_pure, ramSteps_rDot, ramSteps_rSub,
      ramSteps_rMul, ramSteps_rEq, ramSteps_rLe, ramSteps_rAdd]
    split_ifs <;> omega
  have hlen_le : ∀ (init : ℝ × ℝ × List (ℝ × ℝ)) (ls : List (HyperplaneRep 2)),
      (ramEval (rFoldl body init ls)).2.2.length ≤ init.2.2.length + ls.length := by
    intro init ls
    rw [ramEval_rFoldl]
    induction ls generalizing init with
    | nil => simp
    | cons h rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 : (ramEval (body init h)).2.2.length ≤ init.2.2.length + 1 := by
        simp only [body, ramEval_bind, ramEval_ite, ramEval_pure]
        split_ifs <;> simp
      have h2 := ih (ramEval (body init h))
      omega
  have hact_le : (ramEval (rFoldl body (0, 0, []) H)).2.2.length ≤ H.length := by
    simpa using hlen_le (0, 0, []) H
  set st := ramEval (rFoldl body (0, 0, []) H)
  have hmin : ramSteps (rMinLinearAbsSum1D st.1 st.2.1 st.2.2) ≤
      H.length * Nat.clog 2 H.length + 10 * H.length + 10 := by
    have hm := ramSteps_rMinLinearAbsSum1D_le st.1 st.2.1 st.2.2
    have hclog := Nat.mul_le_mul hact_le (Nat.clog_mono_right 2 hact_le)
    omega
  change ramSteps (do
    let st' ← rFoldl body (0, 0, []) H
    let res ← rMinLinearAbsSum1D st'.1 st'.2.1 st'.2.2
    match res with
    | .unboundedPos => pure true
    | .unboundedNeg => pure true
    | .minAt sStar =>
      let val ← rEvalLinearAbs st'.1 st'.2.1 st'.2.2 sStar
      let ge0 ← rLe 0 val
      pure (!ge0)) ≤ _
  simp only [ramSteps_bind]
  dsimp only [st] at hmin hact_le
  cases ramEval (rMinLinearAbsSum1D (ramEval (rFoldl body (0, 0, []) H)).1
      (ramEval (rFoldl body (0, 0, []) H)).2.1 (ramEval (rFoldl body (0, 0, []) H)).2.2) with
  | unboundedPos => simp only [ramSteps_pure, add_zero]; omega
  | unboundedNeg => simp only [ramSteps_pure, add_zero]; omega
  | minAt sStar =>
    simp only [ramSteps_bind, ramSteps_pure, ramSteps_rLe]
    have hev := ramSteps_rEvalLinearAbs_le (ramEval (rFoldl body (0, 0, []) H)).1
      (ramEval (rFoldl body (0, 0, []) H)).2.1 (ramEval (rFoldl body (0, 0, []) H)).2.2 sStar
    omega

private lemma ramEval_rCheckDescentSide_iff (H : List (HyperplaneRep 2)) (iMin : Point 2)
    (axis : Fin 2) (sgn : ℝ) :
    ramEval (rCheckDescentSide H iMin axis sgn) = true ↔
      ∃ s : ℝ, dirDeriv2D H iMin axis sgn s < 0 := by
  classical
  let other : Fin 2 := if axis = 0 then 1 else 0
  let body : (ℝ × ℝ × List (ℝ × ℝ)) → HyperplaneRep 2 → RealRAM (ℝ × ℝ × List (ℝ × ℝ)) :=
    fun st h => do
      let dot ← rDot h.normal iMin
      let d ← rSub dot h.offset
      let ax ← rMul sgn (h.normal axis)
      let ay := h.normal other
      let isZ ← rEq d 0
      if isZ then pure (st.1, st.2.1, (ay, ax) :: st.2.2)
      else do
        let isPos ← rLe 0 d
        if isPos then do
          let c0' ← rAdd st.1 ax
          let c1' ← rAdd st.2.1 ay
          pure (c0', c1', st.2.2)
        else do
          let c0' ← rSub st.1 ax
          let c1' ← rSub st.2.1 ay
          pure (c0', c1', st.2.2)
  have hfold_obj : ∀ (init : ℝ × ℝ × List (ℝ × ℝ)) (ls : List (HyperplaneRep 2)) (s : ℝ),
      let st := ramEval (rFoldl body init ls)
      linearAbsEval st.1 st.2.1 st.2.2 s =
        linearAbsEval init.1 init.2.1 init.2.2 s + dirDeriv2D ls iMin axis sgn s := by
    intro init ls s
    dsimp only
    rw [ramEval_rFoldl]
    induction ls generalizing init with
    | nil => simp [dirDeriv2D]
    | cons h rest ih =>
      simp only [List.foldl_cons, dirDeriv2D, List.map_cons, List.sum_cons]
      rw [ih (ramEval (body init h))]
      have hstep : linearAbsEval (ramEval (body init h)).1 (ramEval (body init h)).2.1
          (ramEval (body init h)).2.2 s =
          linearAbsEval init.1 init.2.1 init.2.2 s +
            (let d := h.signedDist iMin
             let dv := sgn * h.normal axis + s * h.normal other
             if d = 0 then |dv| else if 0 < d then dv else -dv) := by
        simp only [body, ramEval_bind, ramEval_ite, ramEval_pure, ramEval_rDot_inner, ramEval_rSub,
          ramEval_rMul, ramEval_rAdd, HyperplaneRep.signedDist_eq]
        by_cases hz : inner ℝ h.normal iMin - h.offset = 0
        · have heq : ramEval (rEq (inner ℝ h.normal iMin - h.offset) 0) = true :=
            (ramEval_rEq_eq_true _ _).mpr hz
          rw [heq]
          simp only [↓reduceIte, hz, linearAbsEval_eq, List.map_cons, List.sum_cons]
          have : h.normal other * s + sgn * h.normal axis =
              sgn * h.normal axis + s * h.normal other := by ring
          rw [this]; ring
        · have hne : ramEval (rEq (inner ℝ h.normal iMin - h.offset) 0) = false :=
            (ramEval_rEq_eq_false _ _).mpr hz
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hz]
          by_cases hpos : 0 ≤ inner ℝ h.normal iMin - h.offset
          · have hgt : 0 < inner ℝ h.normal iMin - h.offset :=
              lt_of_le_of_ne hpos (Ne.symm hz)
            have hle : ramEval (rLe 0 (inner ℝ h.normal iMin - h.offset)) = true :=
              (ramEval_rLe_eq_true _ _).mpr hpos
            simp only [hle, ↓reduceIte, hgt, linearAbsEval_eq]
            ring
          · have hneg : ¬ 0 < inner ℝ h.normal iMin - h.offset := by linarith
            have hle : ramEval (rLe 0 (inner ℝ h.normal iMin - h.offset)) = false :=
              (ramEval_rLe_eq_false _ _).mpr (not_le.mp hpos)
            simp only [hle, Bool.false_eq_true, ↓reduceIte, hneg, linearAbsEval_eq]
            ring
      dsimp only [dirDeriv2D] at hstep ⊢
      linarith
  set st := ramEval (rFoldl body (0, 0, []) H)
  have hobj_eq : ∀ s : ℝ, linearAbsEval st.1 st.2.1 st.2.2 s = dirDeriv2D H iMin axis sgn s := by
    intro s
    have h := hfold_obj (0, 0, []) H s
    simpa [linearAbsEval_eq, st] using h
  have hspec := ramEval_rMinLinearAbsSum1D_spec st.1 st.2.1 st.2.2
  change ramEval (do
    let st' ← rFoldl body (0, 0, []) H
    let res ← rMinLinearAbsSum1D st'.1 st'.2.1 st'.2.2
    match res with
    | .unboundedPos => pure true
    | .unboundedNeg => pure true
    | .minAt sStar =>
      let val ← rEvalLinearAbs st'.1 st'.2.1 st'.2.2 sStar
      let ge0 ← rLe 0 val
      pure (!ge0)) = true ↔ _
  simp only [ramEval_bind]
  dsimp only [st] at hobj_eq hspec
  cases hres : ramEval (rMinLinearAbsSum1D (ramEval (rFoldl body (0, 0, []) H)).1
      (ramEval (rFoldl body (0, 0, []) H)).2.1 (ramEval (rFoldl body (0, 0, []) H)).2.2) with
  | unboundedPos =>
    rw [hres] at hspec
    simp only [ramEval_pure, true_iff]
    obtain ⟨s, hs⟩ := hspec 0
    exact ⟨s, by rwa [← hobj_eq s]⟩
  | unboundedNeg =>
    rw [hres] at hspec
    simp only [ramEval_pure, true_iff]
    obtain ⟨s, hs⟩ := hspec 0
    exact ⟨s, by rwa [← hobj_eq s]⟩
  | minAt sStar =>
    rw [hres] at hspec
    simp only [ramEval_bind, ramEval_pure, ramEval_rEvalLinearAbs, hobj_eq,
      Bool.not_eq_true', ramEval_rLe_eq_false]
    constructor
    · intro hlt; exact ⟨sStar, hlt⟩
    · rintro ⟨s, hs⟩
      have hle := hspec s
      rw [hobj_eq sStar, hobj_eq s] at hle
      linarith

/-- Pointwise algebraic lower bound: moving from `iMin` by `δ > 0` in direction
`v(s) = sgn • e_axis + s • e_other` increases `∑ |h.signedDist|` by at least
`δ * dirDeriv2D H iMin axis sgn s`. -/
private lemma sum_abs_sub_ge_mul_dirDeriv2D (H : List (HyperplaneRep 2)) (iMin : Point 2)
    (axis : Fin 2) (sgn s δ : ℝ) (hδ : 0 < δ) :
    let v : Point 2 := if axis = 0 then pt2 sgn s else pt2 s sgn
    let q : Point 2 := iMin + δ • v
    δ * dirDeriv2D H iMin axis sgn s ≤
      (H.map (fun h => |h.signedDist q|)).sum - (H.map (fun h => |h.signedDist iMin|)).sum := by
  intro v q
  let other : Fin 2 := if axis = 0 then 1 else 0
  have hsd_q : ∀ h : HyperplaneRep 2,
      h.signedDist q = h.signedDist iMin + δ * (sgn * h.normal axis + s * h.normal other) := by
    intro h
    simp only [q, HyperplaneRep.signedDist_eq, inner_add_right, inner_smul_right,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    fin_cases axis
    · simp only [Fin.zero_eta, ↓reduceIte, pt2_zero, pt2_one, v, other]
      ring
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, pt2_zero, pt2_one,
        v, other]
      ring
  induction H with
  | nil => simp [dirDeriv2D]
  | cons h rest ih =>
    simp only [dirDeriv2D, List.map_cons, List.sum_cons] at ih ⊢
    have hterm : δ * (if h.signedDist iMin = 0 then
          |sgn * h.normal axis + s * h.normal other|
        else if 0 < h.signedDist iMin then
          sgn * h.normal axis + s * h.normal other
        else -(sgn * h.normal axis + s * h.normal other)) ≤
        |h.signedDist q| - |h.signedDist iMin| := by
      rw [hsd_q h]
      set d := h.signedDist iMin
      set dv := sgn * h.normal axis + s * h.normal other
      split_ifs with h0 hpos
      · rw [h0, zero_add, abs_zero, sub_zero, abs_mul, abs_of_pos hδ]
      · rw [abs_of_pos hpos]
        have := le_abs_self (d + δ * dv)
        linarith
      · have hneg : d < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
        rw [abs_of_neg hneg]
        have := neg_le_abs (d + δ * dv)
        linarith
    linarith

/-- Strict descent witness: if `dirDeriv2D H iMin axis sgn s < 0`, there exists `δ > 0` such that
`w = iMin + δ • v(s)` strictly decreases `∑ |h.signedDist|`. -/
private lemma exists_strict_descent_2D (H : List (HyperplaneRep 2)) (iMin : Point 2)
    (axis : Fin 2) (sgn s : ℝ) (hlt : dirDeriv2D H iMin axis sgn s < 0) :
    let v : Point 2 := if axis = 0 then pt2 sgn s else pt2 s sgn
    ∃ δ : ℝ, 0 < δ ∧
      (H.map (fun h => |h.signedDist (iMin + δ • v)|)).sum <
      (H.map (fun h => |h.signedDist iMin|)).sum := by
  intro v
  let other : Fin 2 := if axis = 0 then 1 else 0
  -- Find a positive `δ` so small that every `h ∈ H` with `h.signedDist iMin ≠ 0` keeps its sign.
  have hδ_ex : ∀ ls : List (HyperplaneRep 2),
      ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ ls, h.signedDist iMin ≠ 0 →
        δ * |sgn * h.normal axis + s * h.normal other| < |h.signedDist iMin| := by
    intro ls
    induction ls with
    | nil => exact ⟨1, zero_lt_one, fun _ h => by simp at h⟩
    | cons h rest ih =>
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih
      by_cases hz : h.signedDist iMin = 0
      · refine ⟨δ₁, hδ₁_pos, fun h' hh' hne => ?_⟩
        rw [List.mem_cons] at hh'
        rcases hh' with rfl | hrest
        · exact (hne hz).elim
        · exact hδ₁ h' hrest hne
      · set dv := sgn * h.normal axis + s * h.normal other
        let δ₂ : ℝ := |h.signedDist iMin| / (|dv| + 1)
        have hδ₂_pos : 0 < δ₂ := div_pos (abs_pos.mpr hz) (by positivity)
        let δ := min δ₁ δ₂
        refine ⟨δ, lt_min hδ₁_pos hδ₂_pos, fun h' hh' hne => ?_⟩
        rw [List.mem_cons] at hh'
        rcases hh' with rfl | hrest
        · have hle : δ ≤ δ₂ := min_le_right _ _
          have h1 : δ * |dv| ≤ δ₂ * |dv| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          have h2 : δ₂ * |dv| < |h'.signedDist iMin| := by
            dsimp [δ₂]
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            have hpos : 0 < |h'.signedDist iMin| := abs_pos.mpr hz
            nlinarith
          exact lt_of_le_of_lt h1 h2
        · exact lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
            (hδ₁ h' hrest hne)
  obtain ⟨δ, hδ_pos, hδ_small⟩ := hδ_ex H
  refine ⟨δ, hδ_pos, ?_⟩
  have hsd_w : ∀ h : HyperplaneRep 2,
      h.signedDist (iMin + δ • v) =
        h.signedDist iMin + δ * (sgn * h.normal axis + s * h.normal other) := by
    intro h
    simp only [HyperplaneRep.signedDist_eq, inner_add_right, inner_smul_right,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    fin_cases axis
    · simp only [Fin.zero_eta, ↓reduceIte, pt2_zero, pt2_one, v, other]; ring
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, pt2_zero, pt2_one,
        v, other]; ring
  have hexact : ∀ ls : List (HyperplaneRep 2),
      (∀ h ∈ ls, h.signedDist iMin ≠ 0 →
        δ * |sgn * h.normal axis + s * h.normal other| < |h.signedDist iMin|) →
      (ls.map (fun h => |h.signedDist (iMin + δ • v)|)).sum -
        (ls.map (fun h => |h.signedDist iMin|)).sum =
      δ * dirDeriv2D ls iMin axis sgn s := by
    intro ls hsm
    induction ls with
    | nil => simp [dirDeriv2D]
    | cons h rest ih =>
      simp only [dirDeriv2D, List.map_cons, List.sum_cons] at ih ⊢
      have h1 : |h.signedDist (iMin + δ • v)| - |h.signedDist iMin| =
          δ * (if h.signedDist iMin = 0 then |sgn * h.normal axis + s * h.normal other|
            else if 0 < h.signedDist iMin then sgn * h.normal axis + s * h.normal other
            else -(sgn * h.normal axis + s * h.normal other)) := by
        rw [hsd_w h]
        set d := h.signedDist iMin
        set dv := sgn * h.normal axis + s * h.normal other
        split_ifs with h0 hpos
        · rw [h0, zero_add, abs_zero, sub_zero, abs_mul, abs_of_pos hδ_pos]
        · have hb := hsm h List.mem_cons_self h0
          rw [abs_of_pos hpos] at hb ⊢
          have h1' : -(δ * |dv|) ≤ δ * dv := by
            have := neg_abs_le dv; nlinarith
          rw [abs_of_pos (by linarith)]
          ring
        · have hneg : d < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
          have hb := hsm h List.mem_cons_self h0
          rw [abs_of_neg hneg] at hb ⊢
          have h1' : δ * dv ≤ δ * |dv| := by
            have := le_abs_self dv; nlinarith
          rw [abs_of_neg (by linarith)]
          ring
      have h2 := ih (fun h' hh' => hsm h' (List.mem_cons_of_mem _ hh'))
      linarith
  have heq := hexact H hδ_small
  nlinarith

/-- Result of exact axis-aligned half-plane elimination in `ℝ^2`. -/
public inductive HalfPlaneChoice : Type
  | exactMedian (q : Point 2)
  | keepGreaterEq
  | keepLessEq

/-- `O(|H| log |H|)` exact half-plane elimination across `{q : Point 2 | q axis = c}` in `ℝ^2`. -/
public def rElimAxis2D (H : List (HyperplaneRep 2)) (axis : Fin 2) (c : ℝ) :
    RealRAM HalfPlaneChoice := do
  let other : Fin 2 := if axis = 0 then 1 else 0
  let terms ← rMap (fun h : HyperplaneRep 2 => do
    let ax ← rMul (h.normal axis) c
    let b ← rSub ax h.offset
    pure (h.normal other, b)) H
  let minRes ← rMinLinearAbsSum1D 0 0 terms
  let tStar : ℝ := match minRes with
    | .minAt t => t
    | _ => 0
  let iMin : Point 2 := if axis = 0 then pt2 c tStar else pt2 tStar c
  let goPos ← rCheckDescentSide H iMin axis 1
  if goPos then
    pure .keepGreaterEq
  else do
    let goNeg ← rCheckDescentSide H iMin axis (-1)
    if goNeg then
      pure .keepLessEq
    else
      pure (.exactMedian iMin)

public theorem ramSteps_rElimAxis2D_le (H : List (HyperplaneRep 2)) (axis : Fin 2) (c : ℝ) :
    ramSteps (rElimAxis2D H axis c) ≤
      3 * H.length * Nat.clog 2 H.length + 80 * H.length + 45 := by
  let other : Fin 2 := if axis = 0 then 1 else 0
  have hmap : ramSteps (rMap (fun h : HyperplaneRep 2 => do
      let ax ← rMul (h.normal axis) c
      let b ← rSub ax h.offset
      pure (h.normal other, b)) H) ≤ H.length * 2 :=
    ramSteps_rMap_le (fun _ => by simp [ramSteps_rMul, ramSteps_rSub]) H
  set terms := ramEval (rMap (fun h : HyperplaneRep 2 => do
    let ax ← rMul (h.normal axis) c
    let b ← rSub ax h.offset
    pure (h.normal other, b)) H)
  have hlen : terms.length = H.length := by dsimp [terms]; rw [ramEval_rMap, List.length_map]
  have hmin := ramSteps_rMinLinearAbsSum1D_le 0 0 terms
  rw [hlen] at hmin
  simp only [rElimAxis2D, ramSteps_bind, ramSteps_ite, ramSteps_pure]
  let iMin : Point 2 := if axis = 0 then pt2 c (match ramEval (rMinLinearAbsSum1D 0 0 terms) with
      | .minAt t => t
      | _ => 0)
    else pt2 (match ramEval (rMinLinearAbsSum1D 0 0 terms) with
      | .minAt t => t
      | _ => 0) c
  have hpos := ramSteps_rCheckDescentSide_le H iMin axis 1
  have hneg := ramSteps_rCheckDescentSide_le H iMin axis (-1)
  have hif0 : ∀ (b : Bool), (if b = true then 0 else 0) = 0 := fun b => by cases b <;> rfl
  have hif_le : ∀ (b : Bool) (x : ℕ), (if b = true then 0 else x) ≤ x := fun b x => by
    cases b <;> simp
  rw [hif0, add_zero]
  have hbr := hif_le (ramEval (rCheckDescentSide H iMin axis 1))
    (ramSteps (rCheckDescentSide H iMin axis (-1)))
  dsimp only [terms, other, iMin] at hmap hmin hpos hneg hbr
  have h3 : 3 * H.length * Nat.clog 2 H.length = 3 * (H.length * Nat.clog 2 H.length) := by ring
  omega

/-- Exact soundness of `rElimAxis2D`:
- `.exactMedian q` is a genuine global HDD median of `Pfin`,
- `.keepGreaterEq` implies **every** HDD median `m` satisfies `c ≤ m axis`,
- `.keepLessEq` implies **every** HDD median `m` satisfies `m axis ≤ c`. -/
public theorem ramEval_rElimAxis2D_spec {Pfin : Finset (Point 2)} {H : List (HyperplaneRep 2)}
    (hH_hdd : ∀ q : Point 2, hdd Pfin q = (H.map (fun h => |h.signedDist q|)).sum)
    (axis : Fin 2) (c : ℝ) :
    match ramEval (rElimAxis2D H axis c) with
    | .exactMedian q => IsHddMedian Pfin q
    | .keepGreaterEq => ∀ m, IsHddMedian Pfin m → c ≤ m axis
    | .keepLessEq => ∀ m, IsHddMedian Pfin m → m axis ≤ c := by
  let other : Fin 2 := if axis = 0 then 1 else 0
  let terms := ramEval (rMap (fun h : HyperplaneRep 2 => do
    let ax ← rMul (h.normal axis) c
    let b ← rSub ax h.offset
    pure (h.normal other, b)) H)
  obtain ⟨tStar, hmin_eq, hmin_opt⟩ := ramEval_rMinLinearAbsSum1D_zero terms
  let iMin : Point 2 := if axis = 0 then pt2 c tStar else pt2 tStar c
  have hiMin_axis : iMin axis = c := by
    fin_cases axis <;> simp [iMin, pt2_zero, pt2_one]
  have hiMin_other : iMin other = tStar := by
    fin_cases axis <;> simp [iMin, other, pt2_zero, pt2_one]
  -- `iMin` minimizes `hdd Pfin` over the entire axis-aligned line `{q | q axis = c}`.
  have hiMin_line_opt : ∀ q : Point 2, q axis = c → hdd Pfin iMin ≤ hdd Pfin q := by
    intro q hqc
    have hterms_eq : ∀ t : ℝ,
        (terms.map (fun ab => |ab.1 * t + ab.2|)).sum =
        hdd Pfin (if axis = 0 then pt2 c t else pt2 t c) := by
      intro t
      rw [hH_hdd]
      dsimp [terms]
      rw [ramEval_rMap, List.map_map]
      congr 1
      apply List.map_congr_left
      intro h _
      simp only [Function.comp_apply, ramEval_bind, ramEval_pure, ramEval_rMul, ramEval_rSub,
        HyperplaneRep.signedDist_eq, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial]
      fin_cases axis
      · simp only [Fin.zero_eta, ↓reduceIte, pt2_zero, pt2_one, other]; congr 1; ring
      · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, pt2_zero,
          pt2_one, other]; congr 1; ring
    have hq_eq : q = if axis = 0 then pt2 c (q other) else pt2 (q other) c := by
      fin_cases axis
      · exact pt2_ext (by simpa [pt2_zero] using hqc) (by simp [other, pt2_one])
      · exact pt2_ext (by simp [other, pt2_zero]) (by simpa [pt2_one] using hqc)
    rw [hq_eq, ← hterms_eq (q other)]
    have hi_eq : hdd Pfin iMin = (terms.map (fun ab => |ab.1 * tStar + ab.2|)).sum :=
      (hterms_eq tStar).symm
    rw [hi_eq]
    exact hmin_opt (q other)
  -- Helper: if there is a descent point `w` with `sgn * (w axis - c) > 0` and `hdd w < hdd iMin`,
  -- then no point `m` with `sgn * (m axis - c) < 0` can be an HDD median.
  have helim : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      (∃ s : ℝ, dirDeriv2D H iMin axis sgn s < 0) →
      ∀ m, IsHddMedian Pfin m → 0 ≤ sgn * (m axis - c) := by
    intro sgn hsgn ⟨s, hs⟩ m hm
    obtain ⟨δ, hδ_pos, hdec⟩ := exists_strict_descent_2D H iMin axis sgn s hs
    let v : Point 2 := if axis = 0 then pt2 sgn s else pt2 s sgn
    let w : Point 2 := iMin + δ • v
    have hw_hdd : hdd Pfin w < hdd Pfin iMin := by
      rw [hH_hdd w, hH_hdd iMin]; exact hdec
    have hv_axis : v axis = sgn := by fin_cases axis <;> simp [v, pt2_zero, pt2_one]
    have hw_axis : w axis = c + δ * sgn := by
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hiMin_axis, hv_axis]
    by_contra hlt
    push Not at hlt
    have hsg2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hnum_pos : 0 < sgn * (c - m axis) := by linarith
    have hden_pos : 0 < sgn * (w axis - m axis) := by
      have : sgn * (w axis - m axis) = sgn * (c - m axis) + δ * (sgn * sgn) := by
        rw [hw_axis]; ring
      rw [this, hsg2]; linarith
    let lam : ℝ := (sgn * (c - m axis)) / (sgn * (w axis - m axis))
    have hlam_pos : 0 < lam := div_pos hnum_pos hden_pos
    have hlam_lt1 : lam < 1 := by
      dsimp [lam]
      rw [div_lt_one hden_pos]
      have : sgn * (w axis - m axis) = sgn * (c - m axis) + δ * (sgn * sgn) := by
        rw [hw_axis]; ring
      rw [this, hsg2]; linarith
    let B : Point 2 := (1 - lam) • m + lam • w
    have hB_axis : B axis = c := by
      simp only [B, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam]
      have hne : sgn * (w axis - m axis) ≠ 0 := ne_of_gt hden_pos
      have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
      have hwm : w axis - m axis ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      field_simp [hne, hsgn_ne, hwm]
      ring
    have hB_ge : hdd Pfin iMin ≤ hdd Pfin B := hiMin_line_opt B hB_axis
    have hB_conv : hdd Pfin B ≤ (1 - lam) * hdd Pfin m + lam * hdd Pfin w := by
      simpa only [smul_eq_mul] using (convexOn_hdd Pfin).2 (Set.mem_univ m) (Set.mem_univ w)
        (by linarith) (le_of_lt hlam_pos) (by ring)
    have hm_le : hdd Pfin m ≤ hdd Pfin iMin := (isHddMedian_iff.mp hm) iMin
    nlinarith
  -- Evaluate `rElimAxis2D`.
  have heval : ramEval (rElimAxis2D H axis c) =
      if ramEval (rCheckDescentSide H iMin axis 1) then HalfPlaneChoice.keepGreaterEq
      else if ramEval (rCheckDescentSide H iMin axis (-1)) then HalfPlaneChoice.keepLessEq
      else HalfPlaneChoice.exactMedian iMin := by
    simp only [rElimAxis2D, ramEval_bind, ramEval_ite, ramEval_pure]
    dsimp only [terms, other] at hmin_eq
    rw [hmin_eq]
  rw [heval]
  split_ifs with hpos hneg
  · intro m hm
    have h0 := helim 1 (Or.inl rfl) ((ramEval_rCheckDescentSide_iff H iMin axis 1).mp hpos) m hm
    linarith
  · intro m hm
    have h0 := helim (-1) (Or.inr rfl) ((ramEval_rCheckDescentSide_iff H iMin axis (-1)).mp hneg)
      m hm
    linarith
  · -- Neither side has a descent direction: `iMin` is an exact global HDD median!
    have hge_pos : ∀ s : ℝ, 0 ≤ dirDeriv2D H iMin axis 1 s := by
      intro s
      by_contra hlt
      push Not at hlt
      exact hpos ((ramEval_rCheckDescentSide_iff H iMin axis 1).mpr ⟨s, hlt⟩)
    have hge_neg : ∀ s : ℝ, 0 ≤ dirDeriv2D H iMin axis (-1) s := by
      intro s
      by_contra hlt
      push Not at hlt
      exact hneg ((ramEval_rCheckDescentSide_iff H iMin axis (-1)).mpr ⟨s, hlt⟩)
    dsimp only
    rw [isHddMedian_iff]
    intro q
    rcases lt_trichotomy (q axis) c with hlt | heq | hgt
    · -- `q axis < c`: write `q = iMin + δ • ((-1) e_axis + s e_other)` with `δ = c - q axis`.
      let δ : ℝ := c - q axis
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      let s : ℝ := (q other - tStar) / δ
      have hq_eq : q = iMin + δ • (if axis = 0 then pt2 (-1) s else pt2 s (-1)) := by
        fin_cases axis
        · apply pt2_ext
          · simp only [Fin.zero_eta, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              iMin, pt2_zero, δ]
            ring
          · simp only [Fin.zero_eta, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              iMin, pt2_one, s, other]
            field_simp [ne_of_gt hδ_pos]; ring
        · apply pt2_ext
          · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, iMin, pt2_zero, s, other]
            field_simp [ne_of_gt hδ_pos]; ring
          · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, iMin, pt2_one, δ]
            ring
      have hlb := sum_abs_sub_ge_mul_dirDeriv2D H iMin axis (-1) s δ hδ_pos
      dsimp only at hlb
      rw [← hq_eq, ← hH_hdd q, ← hH_hdd iMin] at hlb
      have hnn : 0 ≤ δ * dirDeriv2D H iMin axis (-1) s :=
        mul_nonneg (le_of_lt hδ_pos) (hge_neg s)
      linarith
    · exact hiMin_line_opt q heq
    · -- `c < q axis`: write `q = iMin + δ • (1 • e_axis + s • e_other)` with `δ = q axis - c > 0`.
      let δ : ℝ := q axis - c
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      let s : ℝ := (q other - tStar) / δ
      have hq_eq : q = iMin + δ • (if axis = 0 then pt2 1 s else pt2 s 1) := by
        fin_cases axis
        · apply pt2_ext
          · simp only [Fin.zero_eta, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              iMin, pt2_zero, δ]
            ring
          · simp only [Fin.zero_eta, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              iMin, pt2_one, s, other]
            field_simp [ne_of_gt hδ_pos]; ring
        · apply pt2_ext
          · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, iMin, pt2_zero, s, other]
            field_simp [ne_of_gt hδ_pos]; ring
          · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, iMin, pt2_one, δ]
            ring
      have hlb := sum_abs_sub_ge_mul_dirDeriv2D H iMin axis 1 s δ hδ_pos
      dsimp only at hlb
      rw [← hq_eq, ← hH_hdd q, ← hH_hdd iMin] at hlb
      have hnn : 0 ≤ δ * dirDeriv2D H iMin axis 1 s :=
        mul_nonneg (le_of_lt hδ_pos) (hge_pos s)
      linarith

/-! ### `O(m n^2 log n)` Box-Bisection Approximation (`\label{thm:medianApproximate2D}`) -/

private def rBisectBox2D (H : List (HyperplaneRep 2)) :
    ℕ → ℝ → ℝ → ℝ → ℝ → RealRAM (Point 2)
  | 0, xLo, xHi, yLo, yHi => do
    let sx ← rAdd xLo xHi
    let cx ← rDiv sx 2
    let sy ← rAdd yLo yHi
    let cy ← rDiv sy 2
    pure (pt2 cx cy)
  | k + 1, xLo, xHi, yLo, yHi => do
    let sx ← rAdd xLo xHi
    let mx ← rDiv sx 2
    let cx ← rElimAxis2D H 0 mx
    match cx with
    | .exactMedian q => pure q
    | .keepGreaterEq =>
      let sy ← rAdd yLo yHi
      let my ← rDiv sy 2
      let cy ← rElimAxis2D H 1 my
      match cy with
      | .exactMedian q => pure q
      | .keepGreaterEq => rBisectBox2D H k mx xHi my yHi
      | .keepLessEq => rBisectBox2D H k mx xHi yLo my
    | .keepLessEq =>
      let sy ← rAdd yLo yHi
      let my ← rDiv sy 2
      let cy ← rElimAxis2D H 1 my
      match cy with
      | .exactMedian q => pure q
      | .keepGreaterEq => rBisectBox2D H k xLo mx my yHi
      | .keepLessEq => rBisectBox2D H k xLo mx yLo my

private lemma ramSteps_rBisectBox2D_le (H : List (HyperplaneRep 2)) :
    ∀ (k : ℕ) (xLo xHi yLo yHi : ℝ),
      ramSteps (rBisectBox2D H k xLo xHi yLo yHi) ≤
        k * (6 * H.length * Nat.clog 2 H.length + 160 * H.length + 94) + 4
  | 0, xLo, xHi, yLo, yHi => by
      simp [rBisectBox2D, ramSteps_rAdd, ramSteps_rDiv]
  | k + 1, xLo, xHi, yLo, yHi => by
      simp only [rBisectBox2D, ramSteps_bind, ramSteps_rAdd, ramSteps_rDiv,
        ramEval_rAdd, ramEval_rDiv]
      have hx := ramSteps_rElimAxis2D_le H 0 ((xLo + xHi) / 2)
      have hy := ramSteps_rElimAxis2D_le H 1 ((yLo + yHi) / 2)
      cases ramEval (rElimAxis2D H 0 ((xLo + xHi) / 2)) with
      | exactMedian q => simp only [ramSteps_pure]; nlinarith
      | keepGreaterEq =>
        simp only [ramSteps_bind, ramSteps_rAdd, ramSteps_rDiv, ramEval_rAdd, ramEval_rDiv]
        cases ramEval (rElimAxis2D H 1 ((yLo + yHi) / 2)) with
        | exactMedian q => simp only [ramSteps_pure]; nlinarith
        | keepGreaterEq =>
          have ih := ramSteps_rBisectBox2D_le H k ((xLo + xHi) / 2) xHi ((yLo + yHi) / 2) yHi
          nlinarith
        | keepLessEq =>
          have ih := ramSteps_rBisectBox2D_le H k ((xLo + xHi) / 2) xHi yLo ((yLo + yHi) / 2)
          nlinarith
      | keepLessEq =>
        simp only [ramSteps_bind, ramSteps_rAdd, ramSteps_rDiv, ramEval_rAdd, ramEval_rDiv]
        cases ramEval (rElimAxis2D H 1 ((yLo + yHi) / 2)) with
        | exactMedian q => simp only [ramSteps_pure]; nlinarith
        | keepGreaterEq =>
          have ih := ramSteps_rBisectBox2D_le H k xLo ((xLo + xHi) / 2) ((yLo + yHi) / 2) yHi
          nlinarith
        | keepLessEq =>
          have ih := ramSteps_rBisectBox2D_le H k xLo ((xLo + xHi) / 2) yLo ((yLo + yHi) / 2)
          nlinarith

private lemma ramEval_rBisectBox2D_dist {Pfin : Finset (Point 2)} {H : List (HyperplaneRep 2)}
    (hH_hdd : ∀ q : Point 2, hdd Pfin q = (H.map (fun h => |h.signedDist q|)).sum)
    (hmed_ex : ∃ m, IsHddMedian Pfin m) :
    ∀ (k : ℕ) (xLo xHi yLo yHi s : ℝ),
      0 ≤ s →
      xHi - xLo = s → yHi - yLo = s →
      (∀ m, IsHddMedian Pfin m → xLo ≤ m 0 ∧ m 0 ≤ xHi ∧ yLo ≤ m 1 ∧ m 1 ≤ yHi) →
      ∃ x : Point 2, IsHddMedian Pfin x ∧
        dist (ramEval (rBisectBox2D H k xLo xHi yLo yHi)) x ≤
          s * Real.sqrt 2 / (2 : ℝ) ^ (k + 1)
  | 0, xLo, xHi, yLo, yHi, s, hs0, hxLen, hyLen, hbox => by
      obtain ⟨x, hx_med⟩ := hmed_ex
      obtain ⟨hx1, hx2, hy1, hy2⟩ := hbox x hx_med
      refine ⟨x, hx_med, ?_⟩
      simp only [rBisectBox2D, ramEval_bind, ramEval_pure, ramEval_rAdd, ramEval_rDiv,
        dist_pt2_eq_sqrt, pt2_zero, pt2_one, zero_add, pow_one]
      have hdx : |(xLo + xHi) / 2 - x 0| ≤ s / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hdy : |(yLo + yHi) / 2 - x 1| ≤ s / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : ((xLo + xHi) / 2 - x 0) ^ 2 + ((yLo + yHi) / 2 - x 1) ^ 2 ≤ (s / 2) ^ 2 * 2 := by
        have h1 : ((xLo + xHi) / 2 - x 0) ^ 2 ≤ (s / 2) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((xLo + xHi) / 2 - x 0)]) hdx
        have h2 : ((yLo + yHi) / 2 - x 1) ^ 2 ≤ (s / 2) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((yLo + yHi) / 2 - x 1)]) hdy
        linarith
      calc
        Real.sqrt (((xLo + xHi) / 2 - x 0) ^ 2 + ((yLo + yHi) / 2 - x 1) ^ 2)
            ≤ Real.sqrt ((s / 2) ^ 2 * 2) := Real.sqrt_le_sqrt hsq
        _ = (s / 2) * Real.sqrt 2 := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
        _ = s * Real.sqrt 2 / 2 := by ring
  | k + 1, xLo, xHi, yLo, yHi, s, hs0, hxLen, hyLen, hbox => by
      simp only [rBisectBox2D, ramEval_bind, ramEval_rAdd, ramEval_rDiv]
      have hspecX := ramEval_rElimAxis2D_spec hH_hdd 0 ((xLo + xHi) / 2)
      have hspecY := ramEval_rElimAxis2D_spec hH_hdd 1 ((yLo + yHi) / 2)
      have hs2_nn : 0 ≤ s / 2 := by linarith
      have hpow_eq : (s / 2) * Real.sqrt 2 / (2 : ℝ) ^ (k + 1) =
          s * Real.sqrt 2 / (2 : ℝ) ^ (k + 1 + 1) := by
        rw [pow_succ]; ring
      cases hx : ramEval (rElimAxis2D H 0 ((xLo + xHi) / 2)) with
      | exactMedian q =>
        rw [hx] at hspecX
        simp only [ramEval_pure]
        refine ⟨q, hspecX, ?_⟩
        rw [dist_self]
        positivity
      | keepGreaterEq =>
        rw [hx] at hspecX
        simp only [ramEval_bind, ramEval_rAdd, ramEval_rDiv]
        cases hy : ramEval (rElimAxis2D H 1 ((yLo + yHi) / 2)) with
        | exactMedian q =>
          rw [hy] at hspecY
          simp only [ramEval_pure]
          refine ⟨q, hspecY, ?_⟩
          rw [dist_self]; positivity
        | keepGreaterEq =>
          rw [hy] at hspecY
          have ih := ramEval_rBisectBox2D_dist hH_hdd hmed_ex k
            ((xLo + xHi) / 2) xHi ((yLo + yHi) / 2) yHi (s / 2) hs2_nn
            (by linarith) (by linarith)
            (fun m hm => ⟨hspecX m hm, (hbox m hm).2.1, hspecY m hm, (hbox m hm).2.2.2⟩)
          rwa [hpow_eq] at ih
        | keepLessEq =>
          rw [hy] at hspecY
          have ih := ramEval_rBisectBox2D_dist hH_hdd hmed_ex k
            ((xLo + xHi) / 2) xHi yLo ((yLo + yHi) / 2) (s / 2) hs2_nn
            (by linarith) (by linarith)
            (fun m hm => ⟨hspecX m hm, (hbox m hm).2.1, (hbox m hm).2.2.1, hspecY m hm⟩)
          rwa [hpow_eq] at ih
      | keepLessEq =>
        rw [hx] at hspecX
        simp only [ramEval_bind, ramEval_rAdd, ramEval_rDiv]
        cases hy : ramEval (rElimAxis2D H 1 ((yLo + yHi) / 2)) with
        | exactMedian q =>
          rw [hy] at hspecY
          simp only [ramEval_pure]
          refine ⟨q, hspecY, ?_⟩
          rw [dist_self]; positivity
        | keepGreaterEq =>
          rw [hy] at hspecY
          have ih := ramEval_rBisectBox2D_dist hH_hdd hmed_ex k
            xLo ((xLo + xHi) / 2) ((yLo + yHi) / 2) yHi (s / 2) hs2_nn
            (by linarith) (by linarith)
            (fun m hm => ⟨(hbox m hm).1, hspecX m hm, hspecY m hm, (hbox m hm).2.2.2⟩)
          rwa [hpow_eq] at ih
        | keepLessEq =>
          rw [hy] at hspecY
          have ih := ramEval_rBisectBox2D_dist hH_hdd hmed_ex k
            xLo ((xLo + xHi) / 2) yLo ((yLo + yHi) / 2) (s / 2) hs2_nn
            (by linarith) (by linarith)
            (fun m hm => ⟨(hbox m hm).1, hspecX m hm, (hbox m hm).2.2.1, hspecY m hm⟩)
          rwa [hpow_eq] at ih

/-- `O(m n^2 log n)` real-RAM algorithm approximating an HDD median in `ℝ^2`
(Theorem `\label{thm:medianApproximate2D}`, `main.tex:342-358`). -/
public noncomputable def rFindApproxHddMedian2D (P : List (Point 2)) (m : ℕ) :
    RealRAM (Point 2) := do
  let H ← rHyperplanesOfList (by norm_num : 1 ≤ 2) P
  let a ← rDiam2D P
  let p₀ : Point 2 := P.headD 0
  let r ← rMul 3 a
  let xLo ← rSub (p₀ 0) r
  let xHi ← rAdd (p₀ 0) r
  let yLo ← rSub (p₀ 1) r
  let yHi ← rAdd (p₀ 1) r
  rBisectBox2D H (m + 3) xLo xHi yLo yHi

/-- Sharper approximation guarantee matching `main.tex:357`:
`dist x' x ≤ a √2 / 2^(m + 1)`. -/
public theorem ramEval_rFindApproxHddMedian2D_sharp {P : List (Point 2)}
    (hnd : P.Nodup) (hcard : 3 ≤ P.length)
    (hgp : InGeneralPosition (d := 2) (by classical exact P.toFinset)) (m : ℕ) :
    ∃ x : Point 2,
      IsHddMedian (d := 2) (by classical exact P.toFinset) x ∧
      dist (ramEval (rFindApproxHddMedian2D P m)) x ≤
        pointSetDiam (d := 2) (by classical exact P.toFinset) * Real.sqrt 2 /
          (2 : ℝ) ^ (m + 1) := by
  classical
  set Pfin := P.toFinset
  have hPfin_card : 3 ≤ Pfin.card := by rw [List.toFinset_card_of_nodup hnd]; exact hcard
  have hspan : HyperplanesSpanning Pfin :=
    hyperplanesSpanning_of_affineSpan_eq_top (by norm_num)
      (affineSpan_eq_top_of_generalPosition hgp hPfin_card)
  have hmed_ex : ∃ x, IsHddMedian Pfin x := exists_isHddMedian (by norm_num) hspan
  obtain ⟨_, _, _, hH_hdd⟩ := ramEval_rHyperplanesOfList_spec (by norm_num : 1 ≤ 2) hnd hgp
  set H := ramEval (rHyperplanesOfList (by norm_num : 1 ≤ 2) P)
  set a := pointSetDiam Pfin
  have ha_nn : 0 ≤ a := pointSetDiam_nonneg Pfin
  have hp₀_mem : P.headD 0 ∈ Pfin := by
    cases P with
    | nil => simp at hcard
    | cons p rest => simp [Pfin]
  have hbox : ∀ x, IsHddMedian Pfin x →
      P.headD 0 0 - 3 * a ≤ x 0 ∧ x 0 ≤ P.headD 0 0 + 3 * a ∧
      P.headD 0 1 - 3 * a ≤ x 1 ∧ x 1 ≤ P.headD 0 1 + 3 * a := by
    intro x hx
    obtain ⟨h0, h1⟩ := hddMedian_mem_sixDiamSquare_2D hgp hPfin_card hp₀_mem hx
    rw [abs_le] at h0 h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hbis := ramEval_rBisectBox2D_dist hH_hdd hmed_ex (m + 3)
    (P.headD 0 0 - 3 * a) (P.headD 0 0 + 3 * a) (P.headD 0 1 - 3 * a) (P.headD 0 1 + 3 * a)
    (6 * a) (by linarith) (by ring) (by ring) hbox
  obtain ⟨x, hx_med, hdist⟩ := hbis
  refine ⟨x, hx_med, ?_⟩
  have heval : ramEval (rFindApproxHddMedian2D P m) =
      ramEval (rBisectBox2D H (m + 3)
        (P.headD 0 0 - 3 * a) (P.headD 0 0 + 3 * a)
        (P.headD 0 1 - 3 * a) (P.headD 0 1 + 3 * a)) := by
    simp [rFindApproxHddMedian2D, ramEval_rDiam2D, ramEval_rMul, ramEval_rSub, ramEval_rAdd, H, a,
      Pfin]
  rw [heval]
  have htight : 6 * a * Real.sqrt 2 / (2 : ℝ) ^ (m + 3 + 1) ≤
      a * Real.sqrt 2 / (2 : ℝ) ^ (m + 1) := by
    have hpow : (2 : ℝ) ^ (m + 3 + 1) = 8 * (2 : ℝ) ^ (m + 1) := by
      have : m + 3 + 1 = (m + 1) + 3 := by omega
      rw [this, pow_add]; norm_num; ring
    rw [hpow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    rw [div_le_div_iff₀ (by positivity) hpos]
    have hnn : 0 ≤ a * Real.sqrt 2 := by positivity
    nlinarith
  exact le_trans hdist htight

/-- **Approximation accuracy of Theorem `\label{thm:medianApproximate2D}` (`main.tex:342-344`)**:
for any general-position `P ⊂ ℝ^2` with `3 ≤ P.length` and any `m : ℕ`, `rFindApproxHddMedian2D`
returns `x'` satisfying `dist x' x ≤ a √2 / 2^(m / 2 + 1)` for some HDD median `x` of `P`. -/
public theorem ramEval_rFindApproxHddMedian2D_spec {P : List (Point 2)}
    (hnd : P.Nodup) (hcard : 3 ≤ P.length)
    (hgp : InGeneralPosition (d := 2) (by classical exact P.toFinset)) (m : ℕ) :
    ∃ x : Point 2,
      IsHddMedian (d := 2) (by classical exact P.toFinset) x ∧
      dist (ramEval (rFindApproxHddMedian2D P m)) x ≤
        pointSetDiam (d := 2) (by classical exact P.toFinset) * Real.sqrt 2 /
          (2 : ℝ) ^ ((m : ℝ) / 2 + 1) := by
  classical
  obtain ⟨x, hx_med, hsharp⟩ := ramEval_rFindApproxHddMedian2D_sharp hnd hcard hgp m
  refine ⟨x, hx_med, le_trans hsharp ?_⟩
  have hnum_nn : 0 ≤ pointSetDiam P.toFinset * Real.sqrt 2 :=
    mul_nonneg (pointSetDiam_nonneg _) (Real.sqrt_nonneg _)
  have hpow_le : (2 : ℝ) ^ ((m : ℝ) / 2 + 1) ≤ (2 : ℝ) ^ (m + 1) := by
    rw [← Real.rpow_natCast (2 : ℝ) (m + 1)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact div_le_div_of_nonneg_left hnum_nn (Real.rpow_pos_of_pos (by norm_num) _) hpow_le

/-- **Time complexity of Theorem `\label{thm:medianApproximate2D}` (`main.tex:342-344`)**: for any
general-position `P ⊂ ℝ^2` with `3 ≤ P.length` and `1 ≤ m`, `rFindApproxHddMedian2D P m` executes
at most `2500 * m * n^2 * (Nat.clog 2 n + 1)` real-RAM operations. -/
public theorem ramSteps_rFindApproxHddMedian2D_le {P : List (Point 2)}
    (hnd : P.Nodup) (hcard : 3 ≤ P.length)
    (hgp : InGeneralPosition (d := 2) (by classical exact P.toFinset)) {m : ℕ} (hm : 1 ≤ m) :
    ramSteps (rFindApproxHddMedian2D P m) ≤
      2500 * m * P.length ^ 2 * (Nat.clog 2 P.length + 1) := by
  classical
  set n := P.length
  set H := ramEval (rHyperplanesOfList (by norm_num : 1 ≤ 2) P)
  obtain ⟨hH_len, _, _, _⟩ := ramEval_rHyperplanesOfList_spec (by norm_num : 1 ≤ 2) hnd hgp
  have hH_le : H.length ≤ n ^ 2 := by
    rw [hH_len, Nat.choose_two_right]
    have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have h2 : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
    nlinarith
  have hclog_H : Nat.clog 2 H.length ≤ 2 * Nat.clog 2 n := by
    apply le_trans (Nat.clog_mono_right 2 hH_le)
    by_cases hn1 : n ≤ 1
    · omega
    · apply Nat.clog_le_of_le_pow
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by norm_num) n) 2
  have h1 := ramSteps_rHyperplanesOfList_le (by norm_num : 1 ≤ 2) P
  have h2 := ramSteps_rDiam2D_le P
  have h3 := ramSteps_rBisectBox2D_le H (m + 3)
    (P.headD 0 0 - 3 * ramEval (rDiam2D P))
    (P.headD 0 0 + 3 * ramEval (rDiam2D P))
    (P.headD 0 1 - 3 * ramEval (rDiam2D P))
    (P.headD 0 1 + 3 * ramEval (rDiam2D P))
  simp only [rFindApproxHddMedian2D, ramSteps_bind, ramSteps_rMul, ramSteps_rSub, ramSteps_rAdd,
    ramEval_rMul, ramEval_rSub, ramEval_rAdd]
  have hchoose_le : n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    have h1' : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have h2' : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
    nlinarith
  have hm3 : m + 3 ≤ 4 * m := by omega
  have h1' : ramSteps (rHyperplanesOfList (by norm_num : 1 ≤ 2) P) ≤ 65 * n ^ 2 := by
    calc
      _ ≤ n.choose 2 * (2 * (2 * 2 * 2 + 7 * 2 + 8) + 5) := h1
      _ ≤ n ^ 2 * 65 := Nat.mul_le_mul hchoose_le (by norm_num)
      _ = 65 * n ^ 2 := by ring
  set L := Nat.clog 2 n + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hn2_ge9 : 9 ≤ n ^ 2 := by nlinarith
  have hround : 6 * H.length * Nat.clog 2 H.length + 160 * H.length + 94 ≤ 300 * (n ^ 2 * L) := by
    have hA : H.length * Nat.clog 2 H.length ≤ n ^ 2 * (2 * Nat.clog 2 n) :=
      Nat.mul_le_mul hH_le hclog_H
    have hA2 : 6 * H.length * Nat.clog 2 H.length ≤ 12 * (n ^ 2 * L) := by
      have : 6 * (H.length * Nat.clog 2 H.length) ≤ 6 * (n ^ 2 * (2 * Nat.clog 2 n)) :=
        Nat.mul_le_mul_left 6 hA
      have : 6 * (n ^ 2 * (2 * Nat.clog 2 n)) ≤ 12 * (n ^ 2 * L) := by
        have : 6 * (n ^ 2 * (2 * Nat.clog 2 n)) = 12 * (n ^ 2 * Nat.clog 2 n) := by ring
        rw [this]
        exact Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left (n ^ 2) (Nat.le_succ _))
      have : 6 * H.length * Nat.clog 2 H.length = 6 * (H.length * Nat.clog 2 H.length) := by ring
      omega
    have hn2_L : n ^ 2 ≤ n ^ 2 * L := Nat.le_mul_of_pos_right _ hL
    have h160 : 160 * H.length ≤ 160 * (n ^ 2 * L) :=
      Nat.mul_le_mul_left 160 (le_trans hH_le hn2_L)
    have h94 : 94 ≤ 11 * (n ^ 2 * L) := by omega
    omega
  set M := m * n ^ 2 * L
  have hM_ge9 : 9 ≤ M := by
    have h1 : 9 * 1 ≤ n ^ 2 * L := Nat.mul_le_mul hn2_ge9 hL
    have h2 : 1 * (n ^ 2 * L) ≤ m * (n ^ 2 * L) := Nat.mul_le_mul_right _ hm
    have h3 : m * (n ^ 2 * L) = M := by dsimp [M]; ring
    omega
  have hn2_le_M : n ^ 2 ≤ M := by
    have h1 : n ^ 2 * 1 ≤ n ^ 2 * L := Nat.mul_le_mul_left _ hL
    have h2 : 1 * (n ^ 2 * L) ≤ m * (n ^ 2 * L) := Nat.mul_le_mul_right _ hm
    have h3 : m * (n ^ 2 * L) = M := by dsimp [M]; ring
    omega
  have h3' : ramSteps (rBisectBox2D H (m + 3)
      (P.headD 0 0 - 3 * ramEval (rDiam2D P))
      (P.headD 0 0 + 3 * ramEval (rDiam2D P))
      (P.headD 0 1 - 3 * ramEval (rDiam2D P))
      (P.headD 0 1 + 3 * ramEval (rDiam2D P))) ≤ 1200 * M + 4 := by
    calc
      _ ≤ (m + 3) * (6 * H.length * Nat.clog 2 H.length + 160 * H.length + 94) + 4 := h3
      _ ≤ (4 * m) * (300 * (n ^ 2 * L)) + 4 :=
            Nat.add_le_add_right (Nat.mul_le_mul hm3 hround) 4
      _ = 1200 * M + 4 := by dsimp [M]; ring
  dsimp only [H] at h3'
  change ramSteps (rDiam2D P) ≤ 7 * n ^ 2 at h2
  have h2500 : 2500 * m * n ^ 2 * L = 2500 * M := by dsimp [M]; ring
  omega

end Papers.arxiv_2411_06114
