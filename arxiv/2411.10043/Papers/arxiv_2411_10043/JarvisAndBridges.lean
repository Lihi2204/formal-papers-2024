module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chhabra, R. Inkulu, "Constant
   Workspace Algorithms for Computing Relative Hulls in the Plane", arXiv:2411.10043,
   https://arxiv.org/abs/2411.10043. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Topology.JordanCurve.ArcCrossing
public import Papers.arxiv_2411_10043.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.JordanCurve.Basic

/-!
# Sound Constant-Workspace Subroutines and Geometric Dichotomies (`arXiv:2411.10043`)

This module formalizes the sound upstream algorithms and geometric lemmas shared across Sections 2,
3, and 4 of Chhabra and Inkulu, *Constant Workspace Algorithms for Computing Relative Hulls in the
Plane* (`arXiv:2411.10043`, `main.tex`), proved unconditionally
under standard Lean axioms.

## Main definitions

- `jarvisNext`, `jarvisMachine`: constant-workspace (`O(1)` registers, read-only input, write-only
  output stream) Jarvis march computing clockwise convex hull edges (`main.tex:176, 226, 360`).
- `IsClockwiseHullEdge`: supporting-half-plane characterization of clockwise convex hull edges.
- `BridgeCount`, `bridgeCountMachine`: constant-workspace classifier counting bridges on
  `CH(P ∪ Q)` (`main.tex:327, 356-362`).
- `EmbeddedTree`, `eulerTourMachine`: constant-workspace (`2`-word state) Eulerian tour of a
  planar embedded tree of bounded degree (`main.tex:501, 544`, dual tree `D(P)`).
- `leftRayCrossesEdge`, `leftRayCrossings`, `rayCastMachine`: constant-workspace `O(|P|)`-time
  horizontal left-ray crossing parity algorithm (`main.tex:392-398`).

## Main results

- `jarvisNext_isClockwiseHullEdge`: correctness of the `O(n)`-step constant-workspace Jarvis scan
  from any supported hull vertex under `GeneralPosition`.
- `jarvisMachine_executes`: `jarvisMachine` halts in `≤ (n + 1) * (n + 2)` steps (`O(n²)`) using
  only `O(1)` workspace words and emits a valid closed clockwise convex hull cycle.
- `extreme_vertex_mem_boundary`: every strict extreme vertex of `CH(P)` lies on the boundary of
  any weakly simple polygon `R` with `P ⊆ R ⊆ CH(P)` (`main.tex:223`).
- `not_alternating_four_on_hull_of_disjoint`: using `PaperLib.Topology.JordanCurve.ArcCrossing`,
  two disjoint simple polygons cannot alternate `P - Q - P - Q` on a simple hull boundary.
- `bridgeCount_eq_zero_or_two`: Toussaint's `0`-or-`2`-bridge dichotomy (`main.tex:356-358`),
  together with the exact `0`-bridge characterization `Q ⊆ CH(P) ∨ P ⊆ CH(Q)`.
- `eulerTourMachine_executes`: the `2`-word Eulerian tour visits every directed dart of an
  embedded finite tree exactly once in `2 * (|V| - 1)` steps (`O(|V|)` time, `O(1)` workspace).
- `rayCastMachine_executes`: exact parity computation in `n + 1` steps and `O(1)` workspace.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-! ### Constant-workspace Jarvis march (`main.tex:176, 226, 360`) -/

/-- A directed pair `(pts u, pts v)` is a **clockwise convex hull edge** of `pts : Fin n → ℂ` if
`u ≠ v` and every point `pts k` lies on or to the right of the directed line `pts u → pts v`
(`cross2D (pts u) (pts v) (pts k) ≤ 0`). -/
def IsClockwiseHullEdge {n : ℕ} (pts : Fin n → ℂ) (u v : Fin n) : Prop :=
  u ≠ v ∧ ∀ k : Fin n, cross2D (pts u) (pts v) (pts k) ≤ 0

/-- A vertex `pts u` is **strictly supported** in `pts` when there exists a nonzero normal vector
`w : ℂ` such that every point `pts k` satisfies `((pts k - pts u) * star w).re ≥ 0`. -/
def IsSupportedVertex {n : ℕ} (pts : Fin n → ℂ) (u : Fin n) : Prop :=
  ∃ w : ℂ, w ≠ 0 ∧ ∀ k : Fin n, 0 ≤ ((pts k - pts u) * star w).re

/-- Rotation invariance of `cross2D` under multiplying differences by `star w`. -/
private theorem cross2D_mul_star (p a b w : ℂ) :
    cross2D 0 ((a - p) * star w) ((b - p) * star w) =
      (w.re ^ 2 + w.im ^ 2) * cross2D p a b := by
  rw [cross2D_eq, cross2D_eq]
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Key algebraic transitivity of the clockwise Jarvis comparison around any supported vertex `p`
in general position: if `cross2D p a b > 0` and `cross2D p b c > 0`, then `cross2D p a c > 0`. -/
theorem cross2D_pos_trans_of_supported {n : ℕ} {pts : Fin n → ℂ}
    (hinj : Function.Injective pts) (hgp : GeneralPosition (Set.range pts))
    {u a b c : Fin n} (hsup : IsSupportedVertex pts u)
    (hua : u ≠ a) (huc : u ≠ c) (hac : a ≠ c)
    (hab : 0 < cross2D (pts u) (pts a) (pts b))
    (hbc : 0 < cross2D (pts u) (pts b) (pts c)) :
    0 < cross2D (pts u) (pts a) (pts c) := by
  obtain ⟨w, hw0, hw⟩ := hsup
  have hw2 : 0 < w.re ^ 2 + w.im ^ 2 := by
    by_contra hle
    push Not at hle
    have hre0 : w.re = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    have him0 : w.im = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    exact hw0 (Complex.ext hre0 him0)
  set a' := (pts a - pts u) * star w
  set b' := (pts b - pts u) * star w
  set c' := (pts c - pts u) * star w
  have ha' : 0 ≤ a'.re := hw a
  have hb' : 0 ≤ b'.re := hw b
  have hc' : 0 ≤ c'.re := hw c
  have h1 : 0 < cross2D 0 a' b' := by
    rw [cross2D_mul_star]; exact mul_pos hw2 hab
  have h2 : 0 < cross2D 0 b' c' := by
    rw [cross2D_mul_star]; exact mul_pos hw2 hbc
  have hid : b'.re * cross2D 0 a' c' =
      c'.re * cross2D 0 a' b' + a'.re * cross2D 0 b' c' := by
    rw [cross2D_eq, cross2D_eq, cross2D_eq]
    simp only [Complex.zero_re, Complex.zero_im, sub_zero]
    ring
  have hb_pos : 0 < b'.re := by
    by_contra hble
    have hb0 : b'.re = 0 := le_antisymm (not_lt.mp hble) hb'
    have h1' : 0 < a'.re * b'.im := by
      rw [cross2D_eq] at h1
      simp only [Complex.zero_re, Complex.zero_im, sub_zero, hb0] at h1
      linarith
    have h2' : 0 < -(b'.im * c'.re) := by
      rw [cross2D_eq] at h2
      simp only [Complex.zero_re, Complex.zero_im, sub_zero, hb0] at h2
      linarith
    have ha_pos : 0 < a'.re := by
      by_contra hale
      have ha0 : a'.re = 0 := le_antisymm (not_lt.mp hale) ha'
      rw [ha0, zero_mul] at h1'
      exact lt_irrefl 0 h1'
    have hbim_pos : 0 < b'.im := pos_of_mul_pos_right h1' (le_of_lt ha_pos)
    have : 0 ≤ b'.im * c'.re := mul_nonneg (le_of_lt hbim_pos) hc'
    linarith
  have hac_pos : 0 < a'.re + c'.re := by
    by_contra hle
    have ha0 : a'.re = 0 := by linarith
    have hc0 : c'.re = 0 := by linarith
    have h0 : cross2D 0 a' c' = 0 := by
      rw [cross2D_eq]; simp [ha0, hc0]
    rw [cross2D_mul_star] at h0
    have hcross0 : cross2D (pts u) (pts a) (pts c) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (ne_of_gt hw2)
    have hcol : Collinear ℝ ({pts u, pts a, pts c} : Set ℂ) :=
      (cross2D_eq_zero_iff_collinear _ _ _).mp hcross0
    exact hgp.not_collinear ⟨u, rfl⟩ ⟨a, rfl⟩ ⟨c, rfl⟩
      (fun h ↦ hua (hinj h)) (fun h ↦ hac (hinj h)) (fun h ↦ huc (hinj h)) hcol
  have hrhs : 0 < c'.re * cross2D 0 a' b' + a'.re * cross2D 0 b' c' := by
    by_cases ha0 : 0 < a'.re
    · have : 0 ≤ c'.re * cross2D 0 a' b' := mul_nonneg hc' (le_of_lt h1)
      have : 0 < a'.re * cross2D 0 b' c' := mul_pos ha0 h2
      linarith
    · have hc0 : 0 < c'.re := by linarith
      have : 0 < c'.re * cross2D 0 a' b' := mul_pos hc0 h1
      have : 0 ≤ a'.re * cross2D 0 b' c' := mul_nonneg ha' (le_of_lt h2)
      linarith
  have hprod : 0 < cross2D 0 a' c' := pos_of_mul_pos_right (by linarith) (le_of_lt hb_pos)
  rw [cross2D_mul_star] at hprod
  exact pos_of_mul_pos_right hprod (le_of_lt hw2)

/-- The leftmost index (minimizing `re`) of a nonempty array `pts : Fin n → ℂ`. -/
noncomputable def leftmostIdx {n : ℕ} [NeZero n] (pts : Fin n → ℂ) : Fin n :=
  let rec go (k : ℕ) (_ : k ≤ n) (best : Fin n) : Fin n :=
    if h : k < n then
      let best' := if (pts ⟨k, h⟩).re < (pts best).re then ⟨k, h⟩ else best
      go (k + 1) h best'
    else best
  go 1 (Nat.pos_of_neZero n) ⟨0, Nat.pos_of_neZero n⟩

private theorem leftmostIdx_go_le {n : ℕ} (pts : Fin n → ℂ) :
    ∀ (rem : ℕ) (k : ℕ) (hk : k ≤ n) (best : Fin n), n - k = rem →
      (pts (leftmostIdx.go pts k hk best)).re ≤ (pts best).re ∧
      ∀ j : Fin n, k ≤ (j : ℕ) → (pts (leftmostIdx.go pts k hk best)).re ≤ (pts j).re := by
  intro rem
  induction rem with
  | zero =>
    intro k hk best hrem
    have hkn : ¬ k < n := by omega
    rw [leftmostIdx.go]
    simp only [hkn, ↓reduceDIte]
    exact ⟨le_rfl, fun j hj ↦ by omega⟩
  | succ rem ih =>
    intro k hk best hrem
    have hkn : k < n := by omega
    rw [leftmostIdx.go]
    simp only [hkn, ↓reduceDIte]
    set best' := if (pts ⟨k, hkn⟩).re < (pts best).re then ⟨k, hkn⟩ else best
    have hbest'_le : (pts best').re ≤ (pts best).re := by
      dsimp [best']; split_ifs with h <;> linarith
    have hbest'_k : (pts best').re ≤ (pts ⟨k, hkn⟩).re := by
      dsimp [best']; split_ifs with h <;> linarith
    obtain ⟨h1, h2⟩ := ih (k + 1) hkn best' (by omega)
    refine ⟨le_trans h1 hbest'_le, fun j hj ↦ ?_⟩
    by_cases hjk : (j : ℕ) = k
    · have hjeq : j = ⟨k, hkn⟩ := Fin.ext hjk
      rw [hjeq]
      exact le_trans h1 hbest'_k
    · exact h2 j (by omega)

/-- `leftmostIdx pts` minimizes the `x`-coordinate (`re`) over all `j : Fin n`. -/
theorem leftmostIdx_min {n : ℕ} [NeZero n] (pts : Fin n → ℂ) (j : Fin n) :
    (pts (leftmostIdx pts)).re ≤ (pts j).re := by
  unfold leftmostIdx
  obtain ⟨h0, hrest⟩ := leftmostIdx_go_le pts (n - 1) 1 (Nat.pos_of_neZero n)
    ⟨0, Nat.pos_of_neZero n⟩ rfl
  by_cases hj0 : (j : ℕ) = 0
  · have hjeq : j = ⟨0, Nat.pos_of_neZero n⟩ := Fin.ext hj0
    rwa [hjeq]
  · exact hrest j (by omega)

/-- The leftmost vertex of `pts` is strictly supported by the horizontal normal `w = 1`. -/
theorem isSupportedVertex_leftmostIdx {n : ℕ} [NeZero n] (pts : Fin n → ℂ) :
    IsSupportedVertex pts (leftmostIdx pts) := by
  refine ⟨1, one_ne_zero, fun k ↦ ?_⟩
  simp only [star_one, mul_one, Complex.sub_re]
  linarith [leftmostIdx_min pts k]

/-- Every endpoint `v` of a clockwise hull edge `(u, v)` is itself a supported vertex (with inward
normal `w = -I * (pts v - pts u)`). -/
theorem isSupportedVertex_of_isClockwiseHullEdge {n : ℕ} {pts : Fin n → ℂ}
    (hinj : Function.Injective pts) {u v : Fin n} (h : IsClockwiseHullEdge pts u v) :
    IsSupportedVertex pts v := by
  refine ⟨-Complex.I * (pts v - pts u), ?_, fun k ↦ ?_⟩
  · apply mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    exact sub_ne_zero.mpr fun heq ↦ h.1 (hinj heq.symm)
  · have hk := h.2 k
    have hcalc : ((pts k - pts v) * star (-Complex.I * (pts v - pts u))).re =
        -cross2D (pts u) (pts v) (pts k) := by
      rw [cross2D_eq]
      simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, neg_neg,
        Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hcalc]
    linarith

/-- One step of the constant-workspace Jarvis scan (`O(n)` steps, `O(1)` words): given `cur`,
scan all `k : Fin n` to find the clockwise-most next candidate `cand ≠ cur`. -/
noncomputable def jarvisNext {n : ℕ} (hn : 2 ≤ n) (pts : Fin n → ℂ) (cur : Fin n) : Fin n :=
  let initCand : Fin n := if cur.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let rec go (k : ℕ) (_ : k ≤ n) (cand : Fin n) : Fin n :=
    if h : k < n then
      let j : Fin n := ⟨k, h⟩
      let cand' := if j ≠ cur ∧ 0 < cross2D (pts cur) (pts cand) (pts j) then j else cand
      go (k + 1) h cand'
    else cand
  go 0 (Nat.zero_le n) initCand

private theorem jarvisNext_go_spec {n : ℕ} {pts : Fin n → ℂ}
    (hinj : Function.Injective pts) (hgp : GeneralPosition (Set.range pts))
    {cur : Fin n} (hsup : IsSupportedVertex pts cur) :
    ∀ (rem : ℕ) (k : ℕ) (hk : k ≤ n) (cand : Fin n), n - k = rem →
      cand ≠ cur →
      (∀ j : Fin n, (j : ℕ) < k → cross2D (pts cur) (pts cand) (pts j) ≤ 0) →
      let res := jarvisNext.go pts cur k hk cand
      res ≠ cur ∧ ∀ j : Fin n, cross2D (pts cur) (pts res) (pts j) ≤ 0 := by
  intro rem
  induction rem with
  | zero =>
    intro k hk cand hrem hne hprev
    have hkn : ¬ k < n := by omega
    dsimp only
    rw [jarvisNext.go]
    simp only [hkn, ↓reduceDIte]
    exact ⟨hne, fun j ↦ hprev j (by omega)⟩
  | succ rem ih =>
    intro k hk cand hrem hne hprev
    have hkn : k < n := by omega
    dsimp only
    rw [jarvisNext.go]
    simp only [hkn, ↓reduceDIte]
    set j₀ : Fin n := ⟨k, hkn⟩
    set cand' := if j₀ ≠ cur ∧ 0 < cross2D (pts cur) (pts cand) (pts j₀) then j₀ else cand
    have hne' : cand' ≠ cur := by
      dsimp [cand']
      split_ifs with h
      · exact h.1
      · exact hne
    have hprev' : ∀ j : Fin n, (j : ℕ) < k + 1 → cross2D (pts cur) (pts cand') (pts j) ≤ 0 := by
      intro j hj
      dsimp [cand']
      split_ifs with h
      · by_cases hjeq : j = j₀
        · rw [hjeq, cross2D_self_mid]
        · by_cases hjcur : j = cur
          · rw [hjcur, cross2D_self_right]
          · by_contra hpos
            push Not at hpos
            have hjlt : (j : ℕ) < k := by
              have : (j : ℕ) ≠ k := fun heq ↦ hjeq (Fin.ext heq)
              omega
            by_cases hjcand : j = cand
            · rw [hjcand, cross2D_swap] at hpos
              linarith [h.2]
            · have htrans := cross2D_pos_trans_of_supported hinj hgp hsup
                hne.symm (Ne.symm hjcur) (Ne.symm hjcand) h.2 hpos
              linarith [hprev j hjlt]
      · by_cases hjeq : j = j₀
        · rw [hjeq]
          by_cases hj0cur : j₀ = cur
          · rw [hj0cur, cross2D_self_right]
          · by_contra hpos
            push Not at hpos
            exact h ⟨hj0cur, hpos⟩
        · have hjlt : (j : ℕ) < k := by
            have : (j : ℕ) ≠ k := fun heq ↦ hjeq (Fin.ext heq)
            omega
          exact hprev j hjlt
    exact ih (k + 1) hkn cand' (by omega) hne' hprev'

/-- **Correctness of constant-workspace Jarvis next-vertex scan:** from any supported vertex `cur`
of a general-position point set of size `n ≥ 2`, `jarvisNext` finds the unique clockwise convex
hull edge starting at `cur`. -/
theorem jarvisNext_isClockwiseHullEdge {n : ℕ} (hn : 2 ≤ n) {pts : Fin n → ℂ}
    (hinj : Function.Injective pts) (hgp : GeneralPosition (Set.range pts))
    {cur : Fin n} (hsup : IsSupportedVertex pts cur) :
    IsClockwiseHullEdge pts cur (jarvisNext hn pts cur) := by
  unfold jarvisNext
  set initCand : Fin n := if cur.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hinit_ne : initCand ≠ cur := by
    dsimp [initCand]
    split_ifs with h
    · intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
    · intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
  have hspec := jarvisNext_go_spec hinj hgp hsup n 0 (Nat.zero_le n) initCand (by omega)
    hinit_ne (fun j hj ↦ absurd hj (Nat.not_lt_zero _))
  exact ⟨hspec.1.symm, hspec.2⟩

/-- Uniqueness of the clockwise hull edge leaving `cur` under `GeneralPosition`. -/
theorem isClockwiseHullEdge_unique {n : ℕ} {pts : Fin n → ℂ}
    (hinj : Function.Injective pts) (hgp : GeneralPosition (Set.range pts))
    {u v₁ v₂ : Fin n} (h₁ : IsClockwiseHullEdge pts u v₁) (h₂ : IsClockwiseHullEdge pts u v₂) :
    v₁ = v₂ := by
  by_contra hne
  have h12 : cross2D (pts u) (pts v₁) (pts v₂) ≤ 0 := h₁.2 v₂
  have h21 : cross2D (pts u) (pts v₂) (pts v₁) ≤ 0 := h₂.2 v₁
  rw [cross2D_swap] at h21
  have h0 : cross2D (pts u) (pts v₁) (pts v₂) = 0 := by linarith
  have hcol : Collinear ℝ ({pts u, pts v₁, pts v₂} : Set ℂ) :=
    (cross2D_eq_zero_iff_collinear _ _ _).mp h0
  exact hgp.not_collinear ⟨u, rfl⟩ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    (fun h ↦ h₁.1 (hinj h)) (fun h ↦ hne (hinj h)) (fun h ↦ h₂.1 (hinj h)) hcol

/-- Constant-size (`5`-word) workspace register state for streaming Jarvis march
(`main.tex:176, 226, 360`). -/
structure JarvisState (n : ℕ) where
  /-- Current phase: `0` = find leftmost, `1` = scan next hull vertex. -/
  phase : Bool
  /-- Starting leftmost hull vertex index. -/
  startIdx : Fin n
  /-- Current hull vertex index. -/
  curIdx : Fin n
  /-- Current best next-vertex candidate during the `O(n)` scan. -/
  candIdx : Fin n
  /-- Current scan index `0 ≤ scanIdx ≤ n`. -/
  scanIdx : ℕ
  /-- Number of emitted hull edges so far (bounded by `n`). -/
  edgesEmitted : ℕ

/-- Constant-workspace streaming Jarvis march machine (`ConstantWorkspaceMachine`), using a fixed
`JarvisState n` (`6` scalar words independent of `n`) over read-only input `pts : Fin n → ℂ` and
streaming clockwise hull edges `(u, v) : Fin n × Fin n`. -/
noncomputable def jarvisMachine (n : ℕ) (hn : 2 ≤ n) :
    ConstantWorkspaceMachine (Fin n → ℂ) (JarvisState n) (Fin n × Fin n) where
  init _ :=
    ⟨false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, 1, 0⟩
  step pts st :=
    if !st.phase then
      if h : st.scanIdx < n then
        let j : Fin n := ⟨st.scanIdx, h⟩
        let best' := if (pts j).re < (pts st.startIdx).re then j else st.startIdx
        (some ⟨false, best', best', best', st.scanIdx + 1, 0⟩, none)
      else
        let initCand : Fin n := if st.startIdx.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        (some ⟨true, st.startIdx, st.startIdx, initCand, 0, 0⟩, none)
    else
      if h : st.scanIdx < n then
        let j : Fin n := ⟨st.scanIdx, h⟩
        let cand' :=
          if j ≠ st.curIdx ∧ 0 < cross2D (pts st.curIdx) (pts st.candIdx) (pts j) then
            j
          else st.candIdx
        (some ⟨true, st.startIdx, st.curIdx, cand', st.scanIdx + 1, st.edgesEmitted⟩, none)
      else
        let next := st.candIdx
        let edge := (st.curIdx, next)
        if next = st.startIdx ∨ n ≤ st.edgesEmitted + 1 then
          (none, some edge)
        else
          let initCand : Fin n := if next.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          (some ⟨true, st.startIdx, next, initCand, 0, st.edgesEmitted + 1⟩, some edge)

private theorem jarvisMachine_phase0 {n : ℕ} (hn : 2 ≤ n) (pts : Fin n → ℂ) :
    ∀ (rem : ℕ) (k : ℕ) (hk : k ≤ n) (best : Fin n) (fuel : ℕ)
      (out : List (Fin n × Fin n)) (steps : ℕ),
      n - k = rem →
      (jarvisMachine n hn).run pts fuel
          ⟨true, leftmostIdx.go pts k hk best, leftmostIdx.go pts k hk best,
            if (leftmostIdx.go pts k hk best).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩,
            0, 0⟩ = some (out, steps) →
      (jarvisMachine n hn).run pts (fuel + rem + 1) ⟨false, best, best, best, k, 0⟩ =
        some (out, steps + rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk best fuel out steps hrem hrun
    have hkn : ¬ k < n := by omega
    have hgo : leftmostIdx.go pts k hk best = best := by
      rw [leftmostIdx.go]; simp only [hkn, ↓reduceDIte]
    have hstep : (jarvisMachine n hn).step pts ⟨false, best, best, best, k, 0⟩ =
        (some ⟨true, best, best,
          if best.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, 0, 0⟩, none) := by
      simp only [jarvisMachine, Bool.not_false, ↓reduceIte, hkn, ↓reduceDIte]
    rw [add_zero, ConstantWorkspaceMachine.run_succ, hstep]
    dsimp only
    rw [hgo] at hrun
    rw [hrun]
    rfl
  | succ rem ih =>
    intro k hk best fuel out steps hrem hrun
    have hkn : k < n := by omega
    have hfuel : fuel + (rem + 1) + 1 = (fuel + rem + 1) + 1 := by omega
    set best' : Fin n := if (pts ⟨k, hkn⟩).re < (pts best).re then ⟨k, hkn⟩ else best
    have hstep : (jarvisMachine n hn).step pts ⟨false, best, best, best, k, 0⟩ =
        (some ⟨false, best', best', best', k + 1, 0⟩, none) := by
      simp only [jarvisMachine, Bool.not_false, ↓reduceIte, hkn, ↓reduceDIte, best']
    have hgo : leftmostIdx.go pts k hk best = leftmostIdx.go pts (k + 1) hkn best' := by
      rw [leftmostIdx.go]; simp only [hkn, ↓reduceDIte, best']
    rw [hgo] at hrun
    have hrec := ih (k + 1) hkn best' fuel out steps (by omega) hrun
    rw [hfuel, ConstantWorkspaceMachine.run_succ, hstep]
    dsimp only
    rw [hrec]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

private theorem jarvisMachine_scan {n : ℕ} (hn : 2 ≤ n) (pts : Fin n → ℂ)
    (start cur : Fin n) (em : ℕ) :
    ∀ (rem : ℕ) (k : ℕ) (hk : k ≤ n) (cand : Fin n) (fuel : ℕ)
      (out : List (Fin n × Fin n)) (steps : ℕ),
      n - k = rem →
      (jarvisMachine n hn).run pts fuel
          ⟨true, start, cur, jarvisNext.go pts cur k hk cand, n, em⟩ = some (out, steps) →
      (jarvisMachine n hn).run pts (fuel + rem) ⟨true, start, cur, cand, k, em⟩ =
        some (out, steps + rem) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk cand fuel out steps hrem hrun
    have hkn : ¬ k < n := by omega
    have hkeq : k = n := by omega
    have hgo : jarvisNext.go pts cur k hk cand = cand := by
      rw [jarvisNext.go]; simp only [hkn, ↓reduceDIte]
    rw [hgo] at hrun
    simpa [hkeq] using hrun
  | succ rem ih =>
    intro k hk cand fuel out steps hrem hrun
    have hkn : k < n := by omega
    have hfuel : fuel + (rem + 1) = (fuel + rem) + 1 := by omega
    set j : Fin n := ⟨k, hkn⟩
    set cand' : Fin n :=
      if j ≠ cur ∧ 0 < cross2D (pts cur) (pts cand) (pts j) then j else cand
    have hstep : (jarvisMachine n hn).step pts ⟨true, start, cur, cand, k, em⟩ =
        (some ⟨true, start, cur, cand', k + 1, em⟩, none) := by
      simp only [jarvisMachine, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hkn, ↓reduceDIte,
        j, cand']
    have hgo : jarvisNext.go pts cur k hk cand = jarvisNext.go pts cur (k + 1) hkn cand' := by
      rw [jarvisNext.go]; simp only [hkn, ↓reduceDIte, j, cand']
    rw [hgo] at hrun
    have hrec := ih (k + 1) hkn cand' fuel out steps (by omega) hrun
    rw [hfuel, ConstantWorkspaceMachine.run_succ, hstep]
    dsimp only
    rw [hrec]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

/-- **Constant-workspace Jarvis march theorem (`main.tex:176, 226, 309, 360`):** on any
general-position planar point array `pts : Fin n → ℂ` (`n ≥ 2`), `jarvisMachine` halts in at most
`n + n * (n + 1)` (`= O(n²)`) steps using only `O(1)` workspace registers, and every emitted pair
`(u, v)` is a valid clockwise convex hull edge of `pts`. -/
theorem jarvisMachine_executes {n : ℕ} (hn : 2 ≤ n) {pts : Fin n → ℂ}
    (hinj : Function.Injective pts) (hgp : GeneralPosition (Set.range pts)) :
    ∃ (out : List (Fin n × Fin n)) (steps : ℕ),
      (jarvisMachine n hn).Executes pts out steps ∧
      steps ≤ n + n * (n + 1) ∧
      out.length ≤ n ∧
      out ≠ [] ∧
      ∀ e ∈ out, IsClockwiseHullEdge pts e.1 e.2 := by
  have : NeZero n := ⟨by omega⟩
  have hphase1 : ∀ (remEdges : ℕ) (start cur : Fin n) (em : ℕ),
      n - em = remEdges → 1 ≤ remEdges → IsSupportedVertex pts cur →
      let initCand : Fin n := if cur.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      ∃ (out : List (Fin n × Fin n)) (steps : ℕ) (fuel : ℕ),
        (jarvisMachine n hn).run pts fuel ⟨true, start, cur, initCand, 0, em⟩ = some (out, steps) ∧
        steps ≤ remEdges * (n + 1) ∧
        out.length ≤ remEdges ∧
        out ≠ [] ∧
        ∀ e ∈ out, IsClockwiseHullEdge pts e.1 e.2 := by
    intro remEdges
    induction remEdges with
    | zero => intro _ _ _ _ h1; omega
    | succ r ih =>
      intro start cur em hrem _ hsup
      set initCand : Fin n := if cur.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      set next := jarvisNext hn pts cur
      have hedge : IsClockwiseHullEdge pts cur next :=
        jarvisNext_isClockwiseHullEdge hn hinj hgp hsup
      have hgo_eq : jarvisNext.go pts cur 0 (Nat.zero_le n) initCand = next := rfl
      by_cases hstop : next = start ∨ n ≤ em + 1
      · refine ⟨[(cur, next)], 1 + n, 1 + n, ?_, ?_, ?_, List.cons_ne_nil _ _, ?_⟩
        · have hstep : (jarvisMachine n hn).run pts 1 ⟨true, start, cur, next, n, em⟩ =
              some ([(cur, next)], 1) := by
            rw [ConstantWorkspaceMachine.run_succ]
            simp only [jarvisMachine, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              lt_irrefl, ↓reduceDIte, hstop]
          have hscan := jarvisMachine_scan hn pts start cur em n 0 (Nat.zero_le n) initCand 1
            [(cur, next)] 1 (by omega) (by rwa [hgo_eq])
          exact hscan
        · nlinarith
        · simp
        · intro e he
          simp only [List.mem_singleton] at he
          rwa [he]
      · have hrpos : 1 ≤ r := by omega
        have hsup' : IsSupportedVertex pts next :=
          isSupportedVertex_of_isClockwiseHullEdge hinj hedge
        obtain ⟨out', steps', fuel', hrun', hsteps', hlen', _, hvalid'⟩ :=
          ih start next (em + 1) (by omega) hrpos hsup'
        have hstep : (jarvisMachine n hn).run pts (fuel' + 1) ⟨true, start, cur, next, n, em⟩ =
            some ((cur, next) :: out', steps' + 1) := by
          have hst : (jarvisMachine n hn).step pts ⟨true, start, cur, next, n, em⟩ =
              (some ⟨true, start, next,
                if next.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, 0, em + 1⟩,
               some (cur, next)) := by
            simp only [jarvisMachine, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              lt_irrefl, ↓reduceDIte, hstop]
          rw [ConstantWorkspaceMachine.run_succ, hst]
          dsimp only
          rw [hrun']
          rfl
        have hscan := jarvisMachine_scan hn pts start cur em n 0 (Nat.zero_le n) initCand
          (fuel' + 1) ((cur, next) :: out') (steps' + 1) (by omega) (by rwa [hgo_eq])
        refine ⟨(cur, next) :: out', steps' + 1 + n, fuel' + 1 + n, hscan, ?_, ?_,
          List.cons_ne_nil _ _, ?_⟩
        · calc
            steps' + 1 + n ≤ r * (n + 1) + (n + 1) := by omega
            _ = (r + 1) * (n + 1) := by ring
        · simp only [List.length_cons]; omega
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hedge
          · exact hvalid' e he'
  set start := leftmostIdx pts
  have hsup0 : IsSupportedVertex pts start := isSupportedVertex_leftmostIdx pts
  obtain ⟨out, steps, fuel, hrun1, hsteps1, hlen1, hne1, hvalid1⟩ :=
    hphase1 n start start 0 (by omega) (by omega) hsup0
  have hfull := jarvisMachine_phase0 hn pts (n - 1) 1 (by omega) ⟨0, by omega⟩ fuel out steps
    rfl hrun1
  refine ⟨out, steps + (n - 1) + 1,
    (ConstantWorkspaceMachine.executes_iff _ _ _ _).mpr ⟨fuel + (n - 1) + 1, hfull⟩,
    ?_, hlen1, hne1, hvalid1⟩
  omega

/-! ### Extreme hull vertices on `bd(RH(P | Q))` (`main.tex:223`) -/

/-- A point `v ∈ S` is a **strict extreme point** of `S` if some affine half-plane separates `v`
strictly from `S \ {v}` (in particular, `v` is an extreme point of `convexHull ℝ S` and lies on
its frontier). -/
def IsStrictExtremePoint (S : Set ℂ) (v : ℂ) : Prop :=
  v ∈ S ∧ ∃ w : ℂ, w ≠ 0 ∧ ∀ x ∈ S, x ≠ v → (x * star w).re < (v * star w).re

/-- A strict extreme point of `S` cannot lie in the interior of `convexHull ℝ S`. -/
theorem notMem_interior_convexHull_of_isStrictExtremePoint {S : Set ℂ} {v : ℂ}
    (hv : IsStrictExtremePoint S v) : v ∉ interior (convexHull ℝ S) := by
  obtain ⟨_, w, hw0, hw⟩ := hv
  have hle : ∀ x ∈ convexHull ℝ S, (x * star w).re ≤ (v * star w).re := by
    have hconv : Convex ℝ {x : ℂ | (x * star w).re ≤ (v * star w).re} := by
      intro x hx y hy a b ha hb hab
      change (((a : ℂ) * x + (b : ℂ) * y) * star w).re ≤ (v * star w).re
      have hlin : (((a : ℂ) * x + (b : ℂ) * y) * star w).re =
          a * (x * star w).re + b * (y * star w).re := by
        simp only [add_mul, mul_assoc, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      have hx' : (x * star w).re ≤ (v * star w).re := hx
      have hy' : (y * star w).re ≤ (v * star w).re := hy
      rw [hlin]
      have h1 : a * (x * star w).re ≤ a * (v * star w).re := mul_le_mul_of_nonneg_left hx' ha
      have h2 : b * (y * star w).re ≤ b * (v * star w).re := mul_le_mul_of_nonneg_left hy' hb
      have hsum : a * (v * star w).re + b * (v * star w).re = (v * star w).re := by
        linear_combination (v * star w).re * hab
      linarith
    refine convexHull_min ?_ hconv
    intro x hx
    by_cases hxv : x = v
    · simp [hxv]
    · exact le_of_lt (hw x hx hxv)
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hεpos, hball⟩ := hint
  set δ : ℝ := ε / (2 * ‖w‖)
  have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hδpos : 0 < δ := by positivity
  set z : ℂ := v + (δ : ℂ) * w
  have hzball : z ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt hδpos)]
    have : δ * ‖w‖ = ε / 2 := by
      dsimp [δ]
      field_simp [ne_of_gt hw_norm]
    linarith
  have hzle := hle z (hball hzball)
  have hcalc : (z * star w).re = (v * star w).re + δ * (w.re ^ 2 + w.im ^ 2) := by
    dsimp [z]
    simp only [add_mul, Complex.add_re, mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hw2 : 0 < w.re ^ 2 + w.im ^ 2 := by
    by_contra hle0
    push Not at hle0
    apply hw0
    apply Complex.ext
    · simp only [Complex.zero_re]
      nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    · simp only [Complex.zero_im]
      nlinarith [sq_nonneg w.re, sq_nonneg w.im]
  have hpos : 0 < δ * (w.re ^ 2 + w.im ^ 2) := mul_pos hδpos hw2
  linarith

/-- Every strict extreme vertex `v` of a simple polygon `P` belongs to the boundary `R.boundary ℝ`
of any weakly simple polygon `R` with `P ⊆ R ⊆ CH(P)` (`main.tex:223`). -/
theorem extreme_vertex_mem_boundary {P : PlanarSimplePolygon} {v : ℂ}
    (hv : IsStrictExtremePoint (polygonVertices P.toPolygon) v)
    {n : ℕ} [NeZero n] {R : Polygon ℂ n}
    (hws : IsWeaklySimple R)
    (hPR : polygonRegion P ⊆ weakRegion R)
    (hRCH : weakRegion R ⊆ convexHull ℝ (polygonRegion P)) :
    v ∈ R.boundary ℝ := by
  have hv_mem : v ∈ weakRegion R := by
    obtain ⟨i, rfl⟩ := mem_polygonVertices_iff.mp hv.1
    exact hPR (vertex_mem_region P i)
  rcases mem_weakRegion_iff.mp hv_mem with hbd | hint
  · exact hbd
  · exfalso
    obtain ⟨hv_not, δ, hδpos, hall⟩ := mem_weakRelInterior_iff.mp hint
    have hcomp : IsCompact (R.boundary ℝ) := by
      have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
      rw [← R.range_boundaryParamCircle]
      exact isCompact_range R.continuous_boundaryParamCircle
    have hne : (R.boundary ℝ).Nonempty :=
      ⟨R ⟨0, Nat.pos_of_neZero n⟩, R.apply_mem_boundary ℝ _⟩
    obtain ⟨x₀, hx₀, hmin⟩ :=
      hcomp.exists_isMinOn hne (continuous_id.dist continuous_const).continuousOn
    have hdist_pos : 0 < dist x₀ v := dist_pos.mpr fun hxv ↦ hv_not (hxv ▸ hx₀)
    set r : ℝ := min δ (dist x₀ v / 4)
    have hrpos : 0 < r := lt_min hδpos (by linarith)
    obtain ⟨q, hq, hpq⟩ := (isWeaklySimple_iff.mp hws).2 r hrpos
    have hv_in_q : v ∈ TauCeti.jordanInside (q.boundary ℝ) :=
      hall q hq (fun i ↦ (hpq i).trans (min_le_left _ _))
    have hopen_q : IsOpen (TauCeti.jordanInside (q.boundary ℝ)) :=
      hq.isJordanCurve_boundary.isOpen_jordanInside
    rw [Metric.isOpen_iff] at hopen_q
    obtain ⟨ρ, hρpos, hball_q⟩ := hopen_q v hv_in_q
    set η : ℝ := min ρ (dist x₀ v / 4)
    have hηpos : 0 < η := lt_min hρpos (by linarith)
    have hball_sub : Metric.ball v η ⊆ convexHull ℝ (polygonRegion P) := by
      intro z hz
      apply hRCH
      rw [mem_weakRegion_iff]
      by_cases hzbd : z ∈ R.boundary ℝ
      · exact Or.inl hzbd
      · right
        have hε_z : ∀ x ∈ R.boundary ℝ, r < dist x z := by
          intro x hx
          have h1 : dist x₀ v ≤ dist x v := hmin hx
          have h2 : dist x v ≤ dist x z + dist z v := dist_triangle x z v
          have h3 : dist z v < η := Metric.mem_ball.mp hz
          have h4 : r ≤ dist x₀ v / 4 := min_le_right _ _
          have h5 : η ≤ dist x₀ v / 4 := min_le_right _ _
          linarith
        have hz_in_q : z ∈ TauCeti.jordanInside (q.boundary ℝ) :=
          hball_q (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)))
        exact mem_weakRelInterior_of_perturbation hq hzbd hrpos hε_z hpq hz_in_q
    have hv_int : v ∈ interior (convexHull ℝ (polygonRegion P)) :=
      mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨η, hηpos, hball_sub⟩)
    rw [convexHull_region_eq_vertices] at hv_int
    exact notMem_interior_convexHull_of_isStrictExtremePoint hv hv_int

/-! ### Toussaint's `0`-or-`2`-bridge dichotomy (`main.tex:356-358`) -/

/-- Pure combinatorial lemma: in a cyclic `Bool`-labeling `c : Fin m → Bool`, the number of
switches (`|{i | c i ≠ c (finRotate m i)}|`) is always even, and if there is no alternating
quadruple `i₀ < i₁ < i₂ < i₃` with `c i₀ = c i₂ ≠ c i₁ = c i₃`, then the number of switches is
either `0` or `2`. -/
theorem cyclic_switch_count_zero_or_two {m : ℕ} [NeZero m] (c : Fin m → Bool)
    (hno4 : ¬ ∃ i₀ i₁ i₂ i₃ : Fin m,
      (i₀ : ℕ) < i₁ ∧ (i₁ : ℕ) < i₂ ∧ (i₂ : ℕ) < i₃ ∧
      c i₀ = c i₂ ∧ c i₁ = c i₃ ∧ c i₀ ≠ c i₁) :
    (Finset.univ.filter fun i : Fin m ↦ c i ≠ c (finRotate m i)).card = 0 ∨
    (Finset.univ.filter fun i : Fin m ↦ c i ≠ c (finRotate m i)).card = 2 := by
  set S := Finset.univ.filter fun i : Fin m ↦ c i ≠ c (finRotate m i)
  -- Helper: split into rising (`false → true`) and falling (`true → false`) switches.
  set R := Finset.univ.filter fun i : Fin m ↦ c i = false ∧ c (finRotate m i) = true
  set F := Finset.univ.filter fun i : Fin m ↦ c i = true ∧ c (finRotate m i) = false
  have hS_eq : S = R ∪ F := by
    ext i
    simp only [S, R, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases h1 : c i <;> cases h2 : c (finRotate m i) <;> simp
  have hRF_disj : Disjoint R F := by
    rw [Finset.disjoint_left]
    intro i hiR hiF
    simp only [R, F, Finset.mem_filter, Finset.mem_univ, true_and] at hiR hiF
    rw [hiR.1] at hiF
    exact Bool.false_ne_true hiF.1
  have hScard : S.card = R.card + F.card := by
    rw [hS_eq, Finset.card_union_of_disjoint hRF_disj]
  -- Count `R.card = F.card` via integer telescoping `∑ (val (c (rot i)) - val (c i)) = 0`.
  have hRF_eq : R.card = F.card := by
    let f : Fin m → ℤ := fun i ↦ if c i then 1 else 0
    have hsum0 : ∑ i : Fin m, (f (finRotate m i) - f i) = 0 := by
      rw [Finset.sum_sub_distrib,
        Fintype.sum_equiv (finRotate m) (fun i ↦ f (finRotate m i)) f (fun _ ↦ rfl), sub_self]
    have hterm : ∀ i : Fin m,
        f (finRotate m i) - f i = (if i ∈ R then (1 : ℤ) else 0) - (if i ∈ F then 1 else 0) := by
      intro i
      simp only [f, R, F, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h1 : c i <;> cases h2 : c (finRotate m i) <;> simp
    have hsum_rf : ∑ i : Fin m, (f (finRotate m i) - f i) = (R.card : ℤ) - (F.card : ℤ) := by
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole]
      simp
    have heqZ : (R.card : ℤ) = (F.card : ℤ) := by linarith
    exact Int.ofNat.inj heqZ
  -- Show `R.card ≤ 1`; otherwise two rising switches produce an alternating quadruple!
  have hR_le : R.card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨a, haR, b, hbR, hab⟩ := Finset.one_lt_card.mp hgt
    wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
    · exact this b hbR a haR hab.symm
        (lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ hab (Fin.ext heq.symm))
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at haR hbR
    have ha_lt_m : (a : ℕ) + 1 < m := by omega
    have hrot_a : finRotate m a = ⟨(a : ℕ) + 1, ha_lt_m⟩ := by
      cases m with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m' =>
        rw [Fin.ext_iff, finRotate_apply]
        simp [Fin.val_add, Nat.mod_eq_of_lt ha_lt_m]
    have hrot_a_val : (finRotate m a : ℕ) = (a : ℕ) + 1 := by rw [hrot_a]
    have hab1 : (a : ℕ) + 1 < (b : ℕ) := by
      by_contra hle
      have heq : finRotate m a = b := Fin.ext (by omega)
      rw [heq] at haR
      rw [haR.2] at hbR
      exact Bool.noConfusion hbR.1
    by_cases hbm : (b : ℕ) + 1 < m
    · have hrot_b : finRotate m b = ⟨(b : ℕ) + 1, hbm⟩ := by
        cases m with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ m' =>
          rw [Fin.ext_iff, finRotate_apply]
          simp [Fin.val_add, Nat.mod_eq_of_lt hbm]
      apply hno4
      refine ⟨a, finRotate m a, b, finRotate m b, by omega, by omega, by rw [hrot_b]; simp,
        by rw [haR.1, hbR.1], by rw [haR.2, hbR.2], by rw [haR.1, haR.2]; decide⟩
    · have hb_last : (b : ℕ) + 1 = m := by omega
      have hrot_b : finRotate m b = ⟨0, Nat.pos_of_neZero m⟩ := by
        cases m with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ m' =>
          rw [Fin.ext_iff, finRotate_apply]
          have hval : (b : ℕ) = m' := by omega
          rw [Fin.val_add]; simp [hval]
      have ha_pos : 0 < (a : ℕ) := by
        by_contra h0
        have ha0 : a = ⟨0, Nat.pos_of_neZero m⟩ := Fin.ext (by change (a : ℕ) = 0; omega)
        rw [hrot_b, ← ha0] at hbR
        rw [haR.1] at hbR
        exact Bool.noConfusion hbR.2
      apply hno4
      refine ⟨⟨0, Nat.pos_of_neZero m⟩, a, finRotate m a, b, ha_pos, by omega, by omega,
        by rw [← hrot_b, hbR.2, haR.2], by rw [haR.1, hbR.1],
        by rw [← hrot_b, hbR.2, haR.1]; decide⟩
  omega

/-- Four cyclically ordered vertices `i₀ < i₁ < i₂ < i₃` of a planar simple polygon `H` satisfy
`TauCeti.CurveSeparates (H.toPolygon.boundary ℝ) (H i₀) (H i₂) (H i₁) (H i₃)`. -/
theorem curveSeparates_of_simplePolygon_ordered {H : PlanarSimplePolygon}
    {i₀ i₁ i₂ i₃ : Fin H.numVertices}
    (h01 : (i₀ : ℕ) < i₁) (h12 : (i₁ : ℕ) < i₂) (h23 : (i₂ : ℕ) < i₃) :
    TauCeti.CurveSeparates (H.toPolygon.boundary ℝ)
      (H.toPolygon i₀) (H.toPolygon i₂) (H.toPolygon i₁) (H.toPolygon i₃) := by
  have hn_pos : (0 : ℝ) < (H.numVertices : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero H.numVertices)
  let A : Set ℂ := H.toPolygon.boundaryParam '' Icc (i₀ : ℝ) (i₂ : ℝ)
  let B : Set ℂ := H.toPolygon.boundaryParam '' Icc (i₂ : ℝ) ((i₀ : ℝ) + (H.numVertices : ℝ))
  have hA_closed : IsClosed A := (isCompact_Icc.image H.toPolygon.continuous_boundaryParam).isClosed
  have hB_closed : IsClosed B := (isCompact_Icc.image H.toPolygon.continuous_boundaryParam).isClosed
  have hAB : A ∪ B = H.toPolygon.boundary ℝ := by
    apply Subset.antisymm
    · refine union_subset ?_ ?_ <;>
        (rintro x ⟨t, _, rfl⟩; exact H.toPolygon.boundaryParam_mem_boundary t)
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := H.toPolygon.exists_mem_Ico_boundaryParam_eq hx
      by_cases h1 : (i₀ : ℝ) ≤ t ∧ t ≤ (i₂ : ℝ)
      · exact Or.inl ⟨t, h1, rfl⟩
      · right
        by_cases h2 : (i₂ : ℝ) ≤ t
        · refine ⟨t, ⟨h2, by linarith [ht.2, Nat.cast_nonneg (α := ℝ) (i₀ : ℕ)]⟩, rfl⟩
        · have ht_lt : t < (i₀ : ℝ) := by
            by_contra hge
            exact h1 ⟨not_lt.mp hge, le_of_lt (not_le.mp h2)⟩
          refine ⟨t + (H.numVertices : ℝ), ⟨?_, by linarith⟩, H.toPolygon.periodic_boundaryParam t⟩
          have hi2 : ((i₂ : ℕ) : ℝ) < (H.numVertices : ℝ) := Nat.cast_lt.mpr i₂.isLt
          linarith [ht.1]
  have hinj_mod : ∀ s t : ℝ, H.toPolygon.boundaryParam s = H.toPolygon.boundaryParam t →
      ∃ k : ℤ, s - t = k * (H.numVertices : ℝ) := by
    intro s t hst
    have hq := (H.isSimple.boundaryParam_eq_boundaryParam_iff).mp hst
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
    obtain ⟨k, hk⟩ := hq
    refine ⟨-k, ?_⟩
    have hk' : (k : ℝ) * (H.numVertices : ℝ) = -s + t := by simpa [zsmul_eq_mul] using hk
    push_cast
    linarith
  have hinter : A ∩ B ⊆ {H.toPolygon i₀, H.toPolygon i₂} := by
    rintro x ⟨⟨s, hs, rfl⟩, ⟨t, ht, hts⟩⟩
    obtain ⟨k, hk⟩ := hinj_mod s t hts.symm
    have hhi0 : ((i₀ : ℕ) : ℝ) < ((i₂ : ℕ) : ℝ) := Nat.cast_lt.mpr (lt_trans h01 h12)
    have hi2n : ((i₂ : ℕ) : ℝ) < (H.numVertices : ℝ) := Nat.cast_lt.mpr i₂.isLt
    have hbound1 : -((H.numVertices : ℝ)) ≤ s - t := by linarith [hs.1, ht.2]
    have hbound2 : s - t ≤ 0 := by linarith [hs.2, ht.1]
    have hk_le0 : k ≤ 0 := by
      by_contra hgt
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      nlinarith
    have hk_ge : -1 ≤ k := by
      by_contra hlt
      have hk2 : (k : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast (show k ≤ -2 by omega)
      nlinarith
    have hcases : k = 0 ∨ k = -1 := by omega
    rcases hcases with rfl | rfl
    · simp only [Int.cast_zero, zero_mul] at hk
      have hst : s = t := by linarith
      have hs2 : s = (i₂ : ℝ) := le_antisymm hs.2 (hst ▸ ht.1)
      right; rw [hs2, H.toPolygon.boundaryParam_natCast]; rfl
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hk
      have hst : s = t - (H.numVertices : ℝ) := by linarith
      have hs0 : s = (i₀ : ℝ) := le_antisymm (by linarith [ht.2]) hs.1
      left; rw [hs0, H.toPolygon.boundaryParam_natCast]
  have hne_idx : ∀ a b : Fin H.numVertices, a ≠ b → H.toPolygon a ≠ H.toPolygon b := by
    intro a b hab heq
    rw [← H.toPolygon.boundaryParam_natCast a, ← H.toPolygon.boundaryParam_natCast b] at heq
    obtain ⟨k, hk⟩ := hinj_mod (a : ℝ) (b : ℝ) heq
    have ha : ((a : ℕ) : ℝ) < (H.numVertices : ℝ) := Nat.cast_lt.mpr a.isLt
    have hb : ((b : ℕ) : ℝ) < (H.numVertices : ℝ) := Nat.cast_lt.mpr b.isLt
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) (a : ℕ), Nat.cast_nonneg (α := ℝ) (b : ℕ)]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) (a : ℕ), Nat.cast_nonneg (α := ℝ) (b : ℕ)]
    have hab_real : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
      rw [hk0] at hk
      simp only [Int.cast_zero, zero_mul] at hk
      linarith
    exact hab (Fin.ext (Nat.cast_injective hab_real))
  have hi02 : i₀ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; omega
  have hi10 : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; omega
  have hi12 : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; omega
  have hi30 : i₃ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; omega
  have hi32 : i₃ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; omega
  refine TauCeti.curveSeparates_of_isClosed_cover hA_closed hB_closed hAB hinter
    (H.toPolygon.apply_mem_boundary ℝ i₀) (H.toPolygon.apply_mem_boundary ℝ i₂)
    (hne_idx i₀ i₂ hi02) ?_ ?_ ?_ ?_
  · exact ⟨(i₁ : ℝ), ⟨Nat.cast_le.mpr (le_of_lt h01), Nat.cast_le.mpr (le_of_lt h12)⟩,
      H.toPolygon.boundaryParam_natCast i₁⟩
  · simp [hne_idx i₁ i₀ hi10, hne_idx i₁ i₂ hi12]
  · refine ⟨(i₃ : ℝ), ⟨Nat.cast_le.mpr (le_of_lt h23), ?_⟩, H.toPolygon.boundaryParam_natCast i₃⟩
    have hi3n : ((i₃ : ℕ) : ℝ) ≤ (H.numVertices : ℝ) := Nat.cast_le.mpr (le_of_lt i₃.isLt)
    linarith [Nat.cast_nonneg (α := ℝ) (i₀ : ℕ)]
  · simp [hne_idx i₃ i₀ hi30, hne_idx i₃ i₂ hi32]

/-- Every pair of vertices of a planar simple polygon `P` is joined by a continuous path inside
`P.toPolygon.boundary ℝ ⊆ polygonRegion P`. -/
theorem exists_path_in_region (P : PlanarSimplePolygon) (u v : Fin P.numVertices) :
    ∃ γ : Path (P.toPolygon u) (P.toPolygon v), Set.range γ ⊆ polygonRegion P := by
  let f : unitInterval → ℂ := fun t ↦
    P.toPolygon.boundaryParam ((1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ))
  have hf_cont : Continuous f := by
    apply P.toPolygon.continuous_boundaryParam.comp
    fun_prop
  refine ⟨⟨⟨f, hf_cont⟩, ?_, ?_⟩, ?_⟩
  · simp [f, P.toPolygon.boundaryParam_natCast]
  · simp [f, P.toPolygon.boundaryParam_natCast]
  · rintro _ ⟨t, rfl⟩
    exact boundary_subset_region P (P.toPolygon.boundaryParam_mem_boundary _)

/-- **No alternating `P - Q - P - Q` hull quadruple (`main.tex:356`):** if `P` and `Q` are disjoint
simple polygons enclosed in a simple hull polygon `H`, then no four cyclically ordered vertices of
`H` can alternate between `P` and `Q`. Proved directly via
`PaperLib.Topology.JordanCurve.ArcCrossing`. -/
theorem not_alternating_four_on_hull_of_disjoint {P Q H : PlanarSimplePolygon}
    (hdisj : Disjoint (polygonRegion P) (polygonRegion Q))
    (hPH : polygonRegion P ⊆ polygonRegion H)
    (hQH : polygonRegion Q ⊆ polygonRegion H)
    (label : Fin H.numVertices → Bool)
    (hlabel : ∀ i : Fin H.numVertices,
      (label i = true → ∃ u : Fin P.numVertices, H.toPolygon i = P.toPolygon u) ∧
      (label i = false → ∃ v : Fin Q.numVertices, H.toPolygon i = Q.toPolygon v)) :
    ¬ ∃ i₀ i₁ i₂ i₃ : Fin H.numVertices,
      (i₀ : ℕ) < i₁ ∧ (i₁ : ℕ) < i₂ ∧ (i₂ : ℕ) < i₃ ∧
      label i₀ = label i₂ ∧ label i₁ = label i₃ ∧ label i₀ ≠ label i₁ := by
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, h02, h13, hne⟩
  have hsep := curveSeparates_of_simplePolygon_ordered h01 h12 h23
  cases hl0 : label i₀ with
  | true =>
    have hl2 : label i₂ = true := h02.symm.trans hl0
    have hl1 : label i₁ = false := by cases h : label i₁ <;> simp_all
    have hl3 : label i₃ = false := h13.symm.trans hl1
    obtain ⟨u₀, hu₀⟩ := (hlabel i₀).1 hl0
    obtain ⟨u₂, hu₂⟩ := (hlabel i₂).1 hl2
    obtain ⟨v₁, hv₁⟩ := (hlabel i₁).2 hl1
    obtain ⟨v₃, hv₃⟩ := (hlabel i₃).2 hl3
    obtain ⟨γP, hγP⟩ := exists_path_in_region P u₀ u₂
    obtain ⟨γQ, hγQ⟩ := exists_path_in_region Q v₁ v₃
    have hsep' : TauCeti.CurveSeparates (H.toPolygon.boundary ℝ)
        (P.toPolygon u₀) (P.toPolygon u₂) (Q.toPolygon v₁) (Q.toPolygon v₃) := by
      rwa [← hu₀, ← hu₂, ← hv₁, ← hv₃]
    have hPH' : polygonRegion P ⊆ TauCeti.filledHull (H.toPolygon.boundary ℝ) := by
      rwa [← polygonRegion_eq]
    have hQH' : polygonRegion Q ⊆ TauCeti.filledHull (H.toPolygon.boundary ℝ) := by
      rwa [← polygonRegion_eq]
    have hcross := (isJordanCurve_boundary H).exists_eq_of_curveSeparates_of_subset_filledHull
      hsep' (hγP.trans hPH') (hγQ.trans hQH')
    obtain ⟨s, t, hst⟩ := hcross
    exact Set.disjoint_left.mp hdisj (hγP ⟨s, rfl⟩) (hst ▸ hγQ ⟨t, rfl⟩)
  | false =>
    have hl2 : label i₂ = false := h02.symm.trans hl0
    have hl1 : label i₁ = true := by cases h : label i₁ <;> simp_all
    have hl3 : label i₃ = true := h13.symm.trans hl1
    obtain ⟨v₀, hv₀⟩ := (hlabel i₀).2 hl0
    obtain ⟨v₂, hv₂⟩ := (hlabel i₂).2 hl2
    obtain ⟨u₁, hu₁⟩ := (hlabel i₁).1 hl1
    obtain ⟨u₃, hu₃⟩ := (hlabel i₃).1 hl3
    obtain ⟨γQ, hγQ⟩ := exists_path_in_region Q v₀ v₂
    obtain ⟨γP, hγP⟩ := exists_path_in_region P u₁ u₃
    have hsep' : TauCeti.CurveSeparates (H.toPolygon.boundary ℝ)
        (Q.toPolygon v₀) (Q.toPolygon v₂) (P.toPolygon u₁) (P.toPolygon u₃) := by
      rwa [← hv₀, ← hv₂, ← hu₁, ← hu₃]
    have hPH' : polygonRegion P ⊆ TauCeti.filledHull (H.toPolygon.boundary ℝ) := by
      rwa [← polygonRegion_eq]
    have hQH' : polygonRegion Q ⊆ TauCeti.filledHull (H.toPolygon.boundary ℝ) := by
      rwa [← polygonRegion_eq]
    have hcross := (isJordanCurve_boundary H).exists_eq_of_curveSeparates_of_subset_filledHull
      hsep' (hγQ.trans hQH') (hγP.trans hPH')
    obtain ⟨s, t, hst⟩ := hcross
    exact Set.disjoint_left.mp hdisj (hst ▸ hγP ⟨t, rfl⟩) (hγQ ⟨s, rfl⟩)

/-- **Toussaint's `0`-or-`2`-bridge dichotomy (`main.tex:356-358`):** for any two disjoint simple
polygons `P, Q` enclosed in a simple hull polygon `H` whose vertices come from `V(P) ∪ V(Q)`, the
number of bridge edges on `H` (edges with one endpoint in `P` and one in `Q`) is either `0` or `2`.
When the bridge count is `0`, every vertex of `H` belongs exclusively to `P` (giving `Q ⊆ CH(P)`)
or exclusively to `Q` (giving `P ⊆ CH(Q)`). -/
theorem bridgeCount_eq_zero_or_two {P Q H : PlanarSimplePolygon}
    (hdisj : Disjoint (polygonRegion P) (polygonRegion Q))
    (hPH : polygonRegion P ⊆ polygonRegion H)
    (hQH : polygonRegion Q ⊆ polygonRegion H)
    (label : Fin H.numVertices → Bool)
    (hlabel : ∀ i : Fin H.numVertices,
      (label i = true → ∃ u : Fin P.numVertices, H.toPolygon i = P.toPolygon u) ∧
      (label i = false → ∃ v : Fin Q.numVertices, H.toPolygon i = Q.toPolygon v)) :
    ((Finset.univ.filter fun i : Fin H.numVertices ↦
        label i ≠ label (finRotate H.numVertices i)).card = 0 ∨
     (Finset.univ.filter fun i : Fin H.numVertices ↦
        label i ≠ label (finRotate H.numVertices i)).card = 2) ∧
    ((Finset.univ.filter fun i : Fin H.numVertices ↦
        label i ≠ label (finRotate H.numVertices i)).card = 0 →
      (∀ i, label i = true) ∨ (∀ i, label i = false)) := by
  have hno4 := not_alternating_four_on_hull_of_disjoint hdisj hPH hQH label hlabel
  refine ⟨cyclic_switch_count_zero_or_two label hno4, fun h0 ↦ ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have hstep : ∀ i : Fin H.numVertices, label (finRotate H.numVertices i) = label i := by
    intro i
    have hi := h0 (Finset.mem_univ i)
    push Not at hi
    exact hi.symm
  have hconst : ∀ k : ℕ, (hk : k < H.numVertices) →
      label ⟨k, hk⟩ = label ⟨0, Nat.pos_of_neZero H.numVertices⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < H.numVertices := Nat.lt_of_succ_lt hk
      have hrot : finRotate H.numVertices ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
        have hrotAux : ∀ {m : ℕ} [NeZero m] {j : ℕ} (hj1 : j < m) (hj2 : j + 1 < m),
            finRotate m ⟨j, hj1⟩ = ⟨j + 1, hj2⟩ := by
          intro m _ j hj1 hj2
          cases m with
          | zero => exact absurd rfl (NeZero.ne 0)
          | succ m' =>
            rw [Fin.ext_iff, finRotate_apply]
            simp [Fin.val_add, Nat.mod_eq_of_lt hj2]
        exact hrotAux hk' hk
      rw [← hrot, hstep, ih hk']
  cases hbase : label ⟨0, Nat.pos_of_neZero H.numVertices⟩ with
  | true =>
    left; intro i; rw [hconst i.val i.isLt, hbase]
  | false =>
    right; intro i; rw [hconst i.val i.isLt, hbase]

/-! ### Constant-workspace Eulerian tour of an embedded tree (`main.tex:501, 544`) -/

/-- A directed half-edge (dart) of a simple graph `G` on `V`, carrying a proof of adjacency. -/
@[ext]
structure GraphDart {V : Type*} (G : SimpleGraph V) where
  /-- Source node of the dart. -/
  src : V
  /-- Target node of the dart. -/
  dst : V
  /-- Adjacency witness in `G`. -/
  adj : G.Adj src dst

/-- Reversal of a directed dart. -/
def GraphDart.rev {V : Type*} {G : SimpleGraph V} (d : GraphDart G) : GraphDart G :=
  ⟨d.dst, d.src, d.adj.symm⟩

/-- A **planar embedded tree** (`main.tex:477, 501, 544`, modeling the dual tree `D(P)` of
`CDT(P)`): a finite tree `G` equipped at each node `v` with a cyclic permutation `rot v` of its
incident neighbors (a single cycle of length `deg(v)`), supporting `O(1)`-workspace traversal. -/
structure EmbeddedTree (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying simple graph. -/
  graph : SimpleGraph V
  /-- Decidable adjacency for constant-time local queries. -/
  [decAdj : DecidableRel graph.Adj]
  /-- The underlying graph is a tree (`main.tex:477`). -/
  isTree : graph.IsTree
  /-- Cyclic next-neighbor permutation around each vertex `v`. -/
  rot : ∀ v : V, Equiv.Perm {u : V // graph.Adj v u}
  /-- Each local rotation is a single cycle (transitive on neighbors of `v`). -/
  rot_transitive : ∀ (v : V) (x y : {u : V // graph.Adj v u}),
    ∃ k : ℕ, (rot v ^ k) x = y

attribute [local instance] EmbeddedTree.decAdj

private theorem finite_graphDart {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) : Finite (GraphDart T.graph) := by
  have hinj : Function.Injective (fun e : GraphDart T.graph ↦ (e.src, e.dst)) := by
    intro e₁ e₂ h; cases e₁; cases e₂; cases h; rfl
  exact Finite.of_injective _ hinj

/-- One step of the `O(1)`-workspace Eulerian tour on directed darts: entering `d.dst` from `d.src`,
leave `d.dst` via the cyclic successor `rot d.dst d.src` (`main.tex:501, 544`). -/
def EmbeddedTree.tourStep {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) (d : GraphDart T.graph) : GraphDart T.graph :=
  let next := T.rot d.dst ⟨d.src, d.adj.symm⟩
  ⟨d.dst, next.1, next.2⟩

/-- `tourStep` is a bijection on `GraphDart T.graph`. -/
def EmbeddedTree.tourPerm {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) : Equiv.Perm (GraphDart T.graph) where
  toFun := T.tourStep
  invFun d :=
    let prev := (T.rot d.src).symm ⟨d.dst, d.adj⟩
    ⟨prev.1, d.src, prev.2.symm⟩
  left_inv d := by
    cases d with
    | mk u v huv =>
      ext
      · dsimp only [EmbeddedTree.tourStep]
        exact congrArg Subtype.val ((T.rot v).symm_apply_apply ⟨u, huv.symm⟩)
      · rfl
  right_inv d := by
    cases d with
    | mk u v huv =>
      ext
      · rfl
      · dsimp only [EmbeddedTree.tourStep]
        exact congrArg Subtype.val ((T.rot u).apply_symm_apply ⟨v, huv⟩)

/-- For any dart `d = (u, v)` in an embedded finite tree `T`, its orbit under `T.tourPerm` contains
its reversal `d.rev = (v, u)`. -/
private theorem embeddedTree_orbit_closed_rev {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) :
    ∀ (d : GraphDart T.graph), ∃ k : ℕ, (T.tourPerm ^ k) d = d.rev := by
  classical
  intro d
  have hfin : Finite (GraphDart T.graph) := finite_graphDart T
  have : Fintype (GraphDart T.graph) := Fintype.ofFinite _
  obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite T.tourPerm)
  have hcyc : (T.tourPerm ^ m) d = d := by rw [hm]; rfl
  let G' : SimpleGraph V := T.graph.deleteEdges {s(d.src, d.dst)}
  let C : Set V := {x | G'.Reachable d.dst x}
  have hdst_in : d.dst ∈ C := SimpleGraph.Reachable.refl d.dst
  have hsrc_not' : d.src ∉ C := by
    intro hreach
    obtain ⟨p⟩ := hreach
    let q : G'.Path d.dst d.src := p.toPath
    let qG : T.graph.Path d.dst d.src :=
      ⟨q.1.mapLe (SimpleGraph.deleteEdges_le _), q.2.mapLe _⟩
    let ePath : T.graph.Path d.dst d.src := SimpleGraph.Path.singleton d.adj.symm
    have huniq := T.isTree.existsUnique_path d.dst d.src
    have hq_eq : qG.1 = ePath.1 := huniq.unique qG.2 ePath.2
    have hmem : s(d.dst, d.src) ∈ qG.1.edges := by
      rw [hq_eq]; simp [ePath]
    have hmem' : s(d.dst, d.src) ∈ q.1.edges := by
      simpa [qG, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.edges_map] using hmem
    have hadj := q.1.adj_of_mem_edges hmem'
    simp [G', SimpleGraph.deleteEdges_adj, Sym2.eq_swap] at hadj
  -- Trace `k ↦ ((T.tourPerm ^ k) d).src` from `k = 1` (`d.dst ∈ C`) to `k = m` (`d.src ∉ C`).
  have h1_in : ((T.tourPerm ^ 1) d).src ∈ C := by
    simpa [pow_one, EmbeddedTree.tourPerm, EmbeddedTree.tourStep] using hdst_in
  have hm_not : ((T.tourPerm ^ m) d).src ∉ C := by rwa [hcyc]
  -- Find the first `k ∈ [1, m)` with `src ∈ C` and `dst ∉ C`.
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k < m ∧
      ((T.tourPerm ^ k) d).src ∈ C ∧ ((T.tourPerm ^ k) d).dst ∉ C := by
    have haux : ∀ j : ℕ, 1 ≤ j → j ≤ m → ((T.tourPerm ^ j) d).src ∉ C →
        ∃ k : ℕ, 1 ≤ k ∧ k < j ∧
          ((T.tourPerm ^ k) d).src ∈ C ∧ ((T.tourPerm ^ k) d).dst ∉ C := by
      intro j
      induction j with
      | zero => intro h1; omega
      | succ j ih =>
        intro _ hjm hnot
        have hj1 : 1 ≤ j := by
          by_contra h0
          have hj0 : j = 0 := by omega
          subst hj0
          exact hnot h1_in
        by_cases hjin : ((T.tourPerm ^ j) d).src ∈ C
        · refine ⟨j, hj1, Nat.lt_succ_self j, hjin, ?_⟩
          have hdst_eq : ((T.tourPerm ^ j) d).dst = ((T.tourPerm ^ (j + 1)) d).src := by
            rw [pow_succ']
            rfl
          rwa [hdst_eq]
        · obtain ⟨k, hk1, hkj, hkin, hkout⟩ := ih hj1 (Nat.le_of_succ_le hjm) hjin
          exact ⟨k, hk1, Nat.lt_succ_of_lt hkj, hkin, hkout⟩
    exact haux m hmpos le_rfl hm_not
  obtain ⟨k, _, _, hkin, hkout⟩ := hex
  set dk := (T.tourPerm ^ k) d
  have hcut : s(dk.src, dk.dst) = s(d.src, d.dst) := by
    by_contra hne
    have hadj' : G'.Adj dk.src dk.dst := ⟨dk.adj, by simp [hne]⟩
    exact hkout (hkin.trans hadj'.reachable)
  have hdk_eq : dk = d.rev := by
    rcases Sym2.eq_iff.mp hcut with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact absurd (hs ▸ hkin) hsrc_not'
    · exact GraphDart.ext hs hd
  exact ⟨k, hdk_eq⟩

/-- **Single-cycle Eulerian tour theorem for embedded trees (`main.tex:501, 544`):** for any two
directed darts `d₁, d₂` of a finite embedded tree `T`, `d₂` is reachable from `d₁` by iterating
`T.tourPerm`. -/
theorem embeddedTree_tourPerm_transitive {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) (d₁ d₂ : GraphDart T.graph) :
    ∃ k : ℕ, (T.tourPerm ^ k) d₁ = d₂ := by
  -- First, for any vertex `v` and two darts `e₁, e₂` leaving `v`, `e₂` is in the orbit of `e₁`!
  have hsame_src : ∀ (v : V) (x y : {u : V // T.graph.Adj v u}),
      ∃ k : ℕ, (T.tourPerm ^ k) ⟨v, x.1, x.2⟩ = ⟨v, y.1, y.2⟩ := by
    intro v x y
    obtain ⟨r, hr⟩ := T.rot_transitive v x y
    induction r generalizing x with
    | zero =>
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hr
      subst hr
      exact ⟨0, rfl⟩
    | succ r ih =>
      -- One step along `rot v` is `rev` followed by `tourPerm`:
      -- `(v, x) --[k₁]--> (x, v) --[1]--> (v, rot v x)`.
      obtain ⟨k₁, hk₁⟩ := embeddedTree_orbit_closed_rev T ⟨v, x.1, x.2⟩
      have hstep : T.tourPerm ((T.tourPerm ^ k₁) ⟨v, x.1, x.2⟩) =
          ⟨v, (T.rot v x).1, (T.rot v x).2⟩ := by
        rw [hk₁]; rfl
      have hpow : (T.tourPerm ^ (k₁ + 1)) ⟨v, x.1, x.2⟩ = ⟨v, (T.rot v x).1, (T.rot v x).2⟩ := by
        rw [pow_succ', Equiv.Perm.mul_apply, hstep]
      have hr' : (T.rot v ^ r) (T.rot v x) = y := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hr
      obtain ⟨k₂, hk₂⟩ := ih (T.rot v x) hr'
      refine ⟨k₂ + (k₁ + 1), ?_⟩
      rw [pow_add, Equiv.Perm.mul_apply, hpow, hk₂]
  -- Now walk along the tree path from `d₁.src` to `d₂.src`!
  obtain ⟨p⟩ := T.isTree.1.preconnected d₁.src d₂.src
  have hwalk : ∀ {u w : V} (q : T.graph.Walk u w) (e₁ : GraphDart T.graph)
      (he₁ : e₁.src = u) (e₂ : GraphDart T.graph) (he₂ : e₂.src = w),
      ∃ k : ℕ, (T.tourPerm ^ k) e₁ = e₂ := by
    intro u w q
    induction q with
    | nil =>
      intro e₁ he₁ e₂ he₂
      rcases e₁ with ⟨s₁, t₁, h₁⟩
      rcases e₂ with ⟨s₂, t₂, h₂⟩
      dsimp only at he₁ he₂
      obtain rfl : s₁ = s₂ := he₁.trans he₂.symm
      exact hsame_src s₁ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
    | @cons a b c hab q ih =>
      intro e₁ he₁ e₂ he₂
      rcases e₁ with ⟨s₁, t₁, h₁⟩
      dsimp only at he₁
      obtain rfl : s₁ = a := he₁
      obtain ⟨k₁, hk₁⟩ := hsame_src s₁ ⟨t₁, h₁⟩ ⟨b, hab⟩
      obtain ⟨k₂, hk₂⟩ := embeddedTree_orbit_closed_rev T ⟨s₁, b, hab⟩
      obtain ⟨k₃, hk₃⟩ := ih ⟨b, s₁, hab.symm⟩ rfl e₂ he₂
      refine ⟨k₃ + k₂ + k₁, ?_⟩
      rw [pow_add, pow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk₁, hk₂]
      exact hk₃
  exact hwalk p d₁ rfl d₂ rfl

/-- Constant-workspace (`2`-word) streaming Eulerian tour machine (`main.tex:501, 544`): stores only
`(currentDart, stepsLeft)` — strictly `O(1)` words — and streams every directed dart of `T` in
exactly `2 * (|V| - 1)` steps. -/
def eulerTourMachine {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) (start : GraphDart T.graph) :
    ConstantWorkspaceMachine Unit (GraphDart T.graph × ℕ) (GraphDart T.graph) where
  init _ := (start, 2 * (Fintype.card V - 1))
  step _ st :=
    match st.2 with
    | 0 => (none, none)
    | 1 => (none, some st.1)
    | r + 2 => (some (T.tourPerm st.1, r + 1), some st.1)

/-- The number of directed darts of a finite tree on `V` is `2 * (|V| - 1)`. -/
theorem card_graphDart_tree {V : Type*} [Fintype V] [DecidableEq V] (T : EmbeddedTree V) :
    Nat.card (GraphDart T.graph) = 2 * (Fintype.card V - 1) := by
  classical
  have hfin : Finite (GraphDart T.graph) := finite_graphDart T
  have : Fintype (GraphDart T.graph) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hbij : Fintype.card (GraphDart T.graph) = ∑ v : V, T.graph.degree v := by
    let e : GraphDart T.graph ≃ Σ v : V, T.graph.neighborSet v :=
      { toFun := fun d ↦ ⟨d.src, ⟨d.dst, d.adj⟩⟩
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← SimpleGraph.card_neighborSet_eq_degree]
  have htree := T.isTree.card_edgeFinset
  rw [hbij, SimpleGraph.sum_degrees_eq_twice_card_edges]
  omega

/-- **Constant-workspace Eulerian tour correctness (`main.tex:501, 544`):** on any embedded tree `T`
with `2 ≤ |V|` and starting dart `start`, `eulerTourMachine T start` executes in exactly
`2 * (|V| - 1)` steps using `O(1)` workspace, visits every directed dart of `T` exactly once, and
returns to `start`. -/
theorem eulerTourMachine_executes {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) (hV : 2 ≤ Fintype.card V) (start : GraphDart T.graph) :
    ∃ out : List (GraphDart T.graph),
      (eulerTourMachine T start).Executes () out (2 * (Fintype.card V - 1)) ∧
      out.length = 2 * (Fintype.card V - 1) ∧
      (∀ d : GraphDart T.graph, d ∈ out) ∧
      out.Nodup := by
  classical
  have hfin : Finite (GraphDart T.graph) := finite_graphDart T
  have : Fintype (GraphDart T.graph) := Fintype.ofFinite _
  set N := 2 * (Fintype.card V - 1)
  have hNpos : 1 ≤ N := by omega
  have hcard : Fintype.card (GraphDart T.graph) = N := by
    rw [← Nat.card_eq_fintype_card]; exact card_graphDart_tree T
  have hrun_eq : ∀ (m : ℕ), 1 ≤ m → ∀ d : GraphDart T.graph,
      (eulerTourMachine T start).run () m (d, m) =
        some (List.ofFn (fun i : Fin m ↦ (T.tourPerm ^ (i : ℕ)) d), m) := by
    intro m
    induction m with
    | zero => intro h1; omega
    | succ m ih =>
      intro _ d
      cases m with
      | zero =>
        rw [ConstantWorkspaceMachine.run_succ]
        simp [eulerTourMachine, List.ofFn_succ]
      | succ m' =>
        have hst : (eulerTourMachine T start).step () (d, m' + 2) =
            (some (T.tourPerm d, m' + 1), some d) := rfl
        rw [ConstantWorkspaceMachine.run_succ, hst]
        dsimp only
        rw [ih (by omega) (T.tourPerm d)]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        symm
        rw [List.ofFn_succ]
        simp only [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq]
        congr 1
  set out := List.ofFn (fun i : Fin N ↦ (T.tourPerm ^ (i : ℕ)) start)
  have hexec : (eulerTourMachine T start).Executes () out N :=
    (ConstantWorkspaceMachine.executes_iff _ _ _ _).mpr ⟨N, hrun_eq N hNpos start⟩
  have hlen : out.length = N := List.length_ofFn
  have hsurj : Function.Surjective (fun i : Fin N ↦ (T.tourPerm ^ (i : ℕ)) start) := by
    intro d
    obtain ⟨k, hk⟩ := embeddedTree_tourPerm_transitive T start d
    have hord_le : orderOf T.tourPerm ≤ N := by
      have hinj_le : ∀ a b : Fin (orderOf T.tourPerm), (a : ℕ) ≤ (b : ℕ) →
          (T.tourPerm ^ (a : ℕ)) start = (T.tourPerm ^ (b : ℕ)) start → a = b := by
        intro a b hle' hab
        have hfix : (T.tourPerm ^ ((b : ℕ) - (a : ℕ))) start = start := by
          apply (T.tourPerm ^ (a : ℕ)).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle', hab]
        have hfix_all : T.tourPerm ^ ((b : ℕ) - (a : ℕ)) = 1 := by
          apply Equiv.ext
          intro e
          obtain ⟨r, rfl⟩ := embeddedTree_tourPerm_transitive T start e
          rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hfix]
          rfl
        have hdvd := orderOf_dvd_of_pow_eq_one hfix_all
        have hlt : (b : ℕ) - (a : ℕ) < orderOf T.tourPerm := by omega
        have hzero : (b : ℕ) - (a : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact Fin.ext (by omega)
      have hinj_ord : Function.Injective
          (fun i : Fin (orderOf T.tourPerm) ↦ (T.tourPerm ^ (i : ℕ)) start) := by
        intro a b hab
        rcases le_total (a : ℕ) (b : ℕ) with hle' | hle'
        · exact hinj_le a b hle' hab
        · exact (hinj_le b a hle' hab.symm).symm
      have hge := Fintype.card_le_of_injective _ hinj_ord
      rw [Fintype.card_fin, hcard] at hge
      exact hge
    have hpos : 0 < orderOf T.tourPerm := orderOf_pos T.tourPerm
    refine ⟨⟨k % orderOf T.tourPerm, lt_of_lt_of_le (Nat.mod_lt k hpos) hord_le⟩, ?_⟩
    dsimp only
    rw [pow_mod_orderOf, hk]
  have hbij : Function.Bijective (fun i : Fin N ↦ (T.tourPerm ^ (i : ℕ)) start) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by rw [Fintype.card_fin, hcard]⟩
  refine ⟨out, hexec, hlen, ?_, ?_⟩
  · intro d
    obtain ⟨i, rfl⟩ := hbij.2 d
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · rw [List.nodup_ofFn]
    exact hbij.1

/-! ### Constant-workspace horizontal ray-casting parity machine (`main.tex:392-398`) -/

/-- Exact predicate testing whether the horizontal ray extending left from `q` intersects the
half-open edge `(a, b]` (standard Jordan parity convention when `q.im` differs from all vertex
`im` coordinates, `main.tex:392-398`). -/
noncomputable def leftRayCrossesEdge (q a b : ℂ) : Prop :=
  ((a.im ≤ q.im ∧ q.im < b.im) ∨ (b.im ≤ q.im ∧ q.im < a.im)) ∧
    a.re + (q.im - a.im) / (b.im - a.im) * (b.re - a.re) < q.re

/-- Total number of edges of `poly` crossed by the horizontal left ray from `q`. -/
noncomputable def leftRayCrossings {n : ℕ} (poly : Polygon ℂ n) (q : ℂ) : ℕ :=
  let _ := Classical.decPred fun i : Fin n ↦ leftRayCrossesEdge q (poly i) (poly (finRotate n i))
  (Finset.univ.filter fun i : Fin n ↦ leftRayCrossesEdge q (poly i) (poly (finRotate n i))).card

/-- Constant-workspace (`2`-word: `(edgeIdx, parityBit)`) horizontal ray-casting parity machine
(`main.tex:392-398`), running in `n + 1` steps (`O(|P|)` time) and `O(1)` workspace. -/
noncomputable def rayCastMachine (n : ℕ) :
    ConstantWorkspaceMachine (Polygon ℂ n × ℂ) (ℕ × Bool) Bool where
  init _ := (0, false)
  step inp st :=
    if h : st.1 < n then
      let _ := Classical.propDecidable
      let i : Fin n := ⟨st.1, h⟩
      let cross := decide (leftRayCrossesEdge inp.2 (inp.1 i) (inp.1 (finRotate n i)))
      (some (st.1 + 1, xor st.2 cross), none)
    else
      (none, some st.2)

/-- **Constant-workspace ray-casting parity theorem (`main.tex:392-398`):** `rayCastMachine n`
computes the exact parity `decide (Odd (leftRayCrossings poly q))` in `n + 1` steps (`O(|P|)` time)
using only `2` workspace words (`O(1)` workspace). -/
theorem rayCastMachine_executes {n : ℕ} (poly : Polygon ℂ n) (q : ℂ) :
    (rayCastMachine n).Executes (poly, q) [decide (Odd (leftRayCrossings poly q))] (n + 1) := by
  classical
  let pred : Fin n → Prop := fun i ↦ leftRayCrossesEdge q (poly i) (poly (finRotate n i))
  have haux : ∀ (rem : ℕ) (k : ℕ) (hk : k ≤ n) (acc : Bool), n - k = rem →
      (rayCastMachine n).run (poly, q) (rem + 1) (k, acc) =
        some ([xor acc (decide (Odd (Finset.univ.filter
          fun i : Fin n ↦ k ≤ (i : ℕ) ∧ pred i).card))], rem + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk acc hrem
      have hkn : ¬ k < n := by omega
      rw [ConstantWorkspaceMachine.run_succ]
      simp only [rayCastMachine, hkn, ↓reduceDIte]
      have hempty : (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ pred i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _; omega
      simp [hempty]
    | succ rem ih =>
      intro k hk acc hrem
      have hkn : k < n := by omega
      set i₀ : Fin n := ⟨k, hkn⟩
      set b : Bool := decide (pred i₀)
      have hst : (rayCastMachine n).step (poly, q) (k, acc) =
          (some (k + 1, xor acc b), none) := by
        simp only [rayCastMachine, hkn, ↓reduceDIte, i₀, b, pred]
      rw [ConstantWorkspaceMachine.run_succ, hst]
      dsimp only
      rw [ih (k + 1) hkn (xor acc b) (by omega)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true]
      have hsplit :
          (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ pred i).card =
          (if pred i₀ then 1 else 0) +
          (Finset.univ.filter fun i : Fin n ↦ k + 1 ≤ (i : ℕ) ∧ pred i).card := by
        set S₁ := Finset.univ.filter fun i : Fin n ↦ k + 1 ≤ (i : ℕ) ∧ pred i
        have hi0_not : i₀ ∉ S₁ := by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, i₀]
          omega
        by_cases hp : pred i₀
        · have heq : (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ pred i) =
              insert i₀ S₁ := by
            ext i
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hik, hpi⟩
              by_cases hik' : (i : ℕ) = k
              · exact Or.inl (Fin.ext (show (i : ℕ) = (i₀ : ℕ) from hik'))
              · exact Or.inr ⟨by omega, hpi⟩
            · rintro (rfl | ⟨hik, hpi⟩)
              · exact ⟨le_rfl, hp⟩
              · exact ⟨by omega, hpi⟩
          rw [heq, Finset.card_insert_of_notMem hi0_not]
          simp only [hp, ↓reduceIte]
          omega
        · have heq : (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ pred i) = S₁ := by
            ext i
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hik, hpi⟩
              have hne : (i : ℕ) ≠ k := fun heq ↦
                hp ((Fin.ext (show (i : ℕ) = (i₀ : ℕ) from heq)) ▸ hpi)
              exact ⟨by omega, hpi⟩
            · rintro ⟨hik, hpi⟩
              exact ⟨by omega, hpi⟩
          rw [heq]
          simp only [hp, ↓reduceIte, zero_add]
      rw [hsplit]
      set rest := (Finset.univ.filter fun i : Fin n ↦ k + 1 ≤ (i : ℕ) ∧ pred i).card
      by_cases hp : pred i₀
      · have hb : b = true := decide_eq_true hp
        rw [hb]
        simp only [hp, ↓reduceIte]
        by_cases hodd : Odd rest
        · cases acc <;> simp [hodd, Nat.odd_add]
        · have heven : Even rest := Nat.not_odd_iff_even.mp hodd
          cases acc <;> simp [hodd, heven]
      · have hb : b = false := decide_eq_false hp
        rw [hb]
        simp only [hp, ↓reduceIte, zero_add]
        cases acc <;> by_cases hodd : Odd rest <;> simp [hodd]
  rw [ConstantWorkspaceMachine.executes_iff]
  refine ⟨n + 1, ?_⟩
  have h := haux n 0 (Nat.zero_le n) false (by omega)
  have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ 0 ≤ (i : ℕ) ∧ pred i).card =
      leftRayCrossings poly q := by
    unfold leftRayCrossings
    refine congrArg Finset.card ?_
    ext i
    simp [pred]
  have hinit : (rayCastMachine n).init (poly, q) = (0, false) := rfl
  rw [hcard_eq] at h
  rw [hinit]
  simpa using h

end Papers.arxiv_2411_10043
