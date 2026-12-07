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

public import Papers.arxiv_2411_10043.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Workspace Jarvis March (`arXiv:2411.10043`)

This module formalizes the constant-workspace (`O(1)` registers, read-only input, write-only
output stream) Jarvis march computing clockwise convex hull edges (`main.tex:176, 226, 360`),
proved unconditionally under standard Lean axioms.

## Main definitions

- `IsClockwiseHullEdge`: supporting-half-plane characterization of clockwise convex hull edges.
- `IsSupportedVertex`: strict supporting-normal predicate for convex hull vertices.
- `jarvisNext`, `jarvisMachine`: constant-workspace Jarvis march computing clockwise hull edges.

## Main results

- `jarvisNext_isClockwiseHullEdge`: correctness of the `O(n)`-step constant-workspace Jarvis scan
  from any supported hull vertex under `GeneralPosition`.
- `isClockwiseHullEdge_unique`, `isClockwiseHullEdge_unique_left`: uniqueness of clockwise hull
  edges leaving and entering a vertex under `GeneralPosition`.
- `jarvisMachine_executes`: `jarvisMachine` halts in `≤ n + n * (n + 1)` steps (`O(n²)`) using
  only `O(1)` workspace words and emits a closed, duplicate-free clockwise convex hull cycle.
-/

public section

namespace Papers.arxiv_2411_10043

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

/-- Characterization of `IsClockwiseHullEdge`. -/
theorem isClockwiseHullEdge_iff {n : ℕ} {pts : Fin n → ℂ} {u v : Fin n} :
    IsClockwiseHullEdge pts u v ↔
      u ≠ v ∧ ∀ k : Fin n, cross2D (pts u) (pts v) (pts k) ≤ 0 := Iff.rfl

/-- Characterization of `IsSupportedVertex`. -/
theorem isSupportedVertex_iff {n : ℕ} {pts : Fin n → ℂ} {u : Fin n} :
    IsSupportedVertex pts u ↔ ∃ w : ℂ, w ≠ 0 ∧ ∀ k : Fin n, 0 ≤ ((pts k - pts u) * star w).re :=
  Iff.rfl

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
    by_contra hle; push Not at hle
    exact hw0 (Complex.ext (by simp; nlinarith [sq_nonneg w.re, sq_nonneg w.im])
      (by simp; nlinarith [sq_nonneg w.re, sq_nonneg w.im]))
  set a' := (pts a - pts u) * star w
  set b' := (pts b - pts u) * star w
  set c' := (pts c - pts u) * star w
  have ha' : 0 ≤ a'.re := hw a; have hb' : 0 ≤ b'.re := hw b; have hc' : 0 ≤ c'.re := hw c
  have h1 : 0 < cross2D 0 a' b' := by rw [cross2D_mul_star]; exact mul_pos hw2 hab
  have h2 : 0 < cross2D 0 b' c' := by rw [cross2D_mul_star]; exact mul_pos hw2 hbc
  have hid : b'.re * cross2D 0 a' c' = c'.re * cross2D 0 a' b' + a'.re * cross2D 0 b' c' := by
    rw [cross2D_eq, cross2D_eq, cross2D_eq]; simp only [Complex.zero_re, Complex.zero_im, sub_zero]
    ring
  have hb_pos : 0 < b'.re := by
    by_contra hble; have hb0 : b'.re = 0 := le_antisymm (not_lt.mp hble) hb'
    have h1' : 0 < a'.re * b'.im := by
      rw [cross2D_eq] at h1
      simp only [Complex.zero_re, Complex.zero_im, sub_zero, hb0] at h1; linarith
    have h2' : 0 < -(b'.im * c'.re) := by
      rw [cross2D_eq] at h2
      simp only [Complex.zero_re, Complex.zero_im, sub_zero, hb0] at h2; linarith
    have ha_pos : 0 < a'.re := by
      by_contra hale; rw [le_antisymm (not_lt.mp hale) ha', zero_mul] at h1'; exact lt_irrefl 0 h1'
    have hbim_pos : 0 < b'.im := pos_of_mul_pos_right h1' ha_pos.le
    linarith [mul_nonneg hbim_pos.le hc']
  have hac_pos : 0 < a'.re + c'.re := by
    by_contra hle
    have ha0 : a'.re = 0 := by linarith
    have hc0 : c'.re = 0 := by linarith
    have h0 : cross2D 0 a' c' = 0 := by rw [cross2D_eq]; simp [ha0, hc0]
    rw [cross2D_mul_star] at h0
    have hcol := (cross2D_eq_zero_iff_collinear _ _ _).mp
      ((mul_eq_zero.mp h0).resolve_left hw2.ne')
    exact hgp.not_collinear ⟨u, rfl⟩ ⟨a, rfl⟩ ⟨c, rfl⟩
      (fun h ↦ hua (hinj h)) (fun h ↦ hac (hinj h)) (fun h ↦ huc (hinj h)) hcol
  have hrhs : 0 < c'.re * cross2D 0 a' b' + a'.re * cross2D 0 b' c' := by
    by_cases ha0 : 0 < a'.re
    · linarith [mul_nonneg hc' h1.le, mul_pos ha0 h2]
    · linarith [mul_pos (by linarith : 0 < c'.re) h1, mul_nonneg ha' h2.le]
  have hprod : 0 < cross2D 0 a' c' := pos_of_mul_pos_right (by linarith) hb_pos.le
  rw [cross2D_mul_star] at hprod
  exact pos_of_mul_pos_right hprod hw2.le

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
    intro k hk best hrem; have hkn : ¬ k < n := by omega
    rw [leftmostIdx.go]; simp only [hkn, ↓reduceDIte]
    exact ⟨le_rfl, fun j hj ↦ by omega⟩
  | succ rem ih =>
    intro k hk best hrem; have hkn : k < n := by omega
    rw [leftmostIdx.go]; simp only [hkn, ↓reduceDIte]
    set best' := if (pts ⟨k, hkn⟩).re < (pts best).re then ⟨k, hkn⟩ else best
    have hb1 : (pts best').re ≤ (pts best).re := by dsimp [best']; split_ifs <;> linarith
    have hb2 : (pts best').re ≤ (pts ⟨k, hkn⟩).re := by dsimp [best']; split_ifs <;> linarith
    obtain ⟨h1, h2⟩ := ih (k + 1) hkn best' (by omega)
    refine ⟨h1.trans hb1, fun j hj ↦ ?_⟩
    by_cases hjk : (j : ℕ) = k
    · rw [show j = ⟨k, hkn⟩ from Fin.ext hjk]; exact h1.trans hb2
    · exact h2 j (by omega)

/-- `leftmostIdx pts` minimizes the `x`-coordinate (`re`) over all `j : Fin n`. -/
theorem leftmostIdx_min {n : ℕ} [NeZero n] (pts : Fin n → ℂ) (j : Fin n) :
    (pts (leftmostIdx pts)).re ≤ (pts j).re := by
  unfold leftmostIdx
  obtain ⟨h0, hrest⟩ := leftmostIdx_go_le pts (n - 1) 1 (Nat.pos_of_neZero n)
    ⟨0, Nat.pos_of_neZero n⟩ rfl
  by_cases hj0 : (j : ℕ) = 0
  · rwa [show j = ⟨0, Nat.pos_of_neZero n⟩ from Fin.ext hj0]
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

/-- Uniqueness of the clockwise hull edge entering `v` under `GeneralPosition`. -/
theorem isClockwiseHullEdge_unique_left {n : ℕ} {pts : Fin n → ℂ}
    (hinj : Function.Injective pts) (hgp : GeneralPosition (Set.range pts))
    {u₁ u₂ v : Fin n} (h₁ : IsClockwiseHullEdge pts u₁ v) (h₂ : IsClockwiseHullEdge pts u₂ v) :
    u₁ = u₂ := by
  by_contra hne
  have h12 : cross2D (pts u₁) (pts v) (pts u₂) ≤ 0 := h₁.2 u₂
  have h21 : cross2D (pts u₂) (pts v) (pts u₁) ≤ 0 := h₂.2 u₁
  have hswap : cross2D (pts u₂) (pts v) (pts u₁) = -cross2D (pts u₁) (pts v) (pts u₂) := by
    rw [cross2D_eq, cross2D_eq]; ring
  have h0 : cross2D (pts u₁) (pts v) (pts u₂) = 0 := by linarith
  have hcol : Collinear ℝ ({pts u₁, pts v, pts u₂} : Set ℂ) :=
    (cross2D_eq_zero_iff_collinear _ _ _).mp h0
  exact hgp.not_collinear ⟨u₁, rfl⟩ ⟨v, rfl⟩ ⟨u₂, rfl⟩
    (fun h ↦ h₁.1 (hinj h)) (fun h ↦ h₂.1.symm (hinj h)) (fun h ↦ hne (hinj h)) hcol

/-- Constant-size (`6`-word) workspace register state for streaming Jarvis march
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
`n + n * (n + 1)` (`= O(n²)`) steps using only `O(1)` workspace registers, and emits a closed,
duplicate-free clockwise cycle containing every clockwise convex hull edge of `pts`. -/
theorem jarvisMachine_executes {n : ℕ} (hn : 2 ≤ n) {pts : Fin n → ℂ}
    (hinj : Function.Injective pts) (hgp : GeneralPosition (Set.range pts)) :
    ∃ (out : List (Fin n × Fin n)) (steps : ℕ),
      (jarvisMachine n hn).Executes pts out steps ∧
      steps ≤ n + n * (n + 1) ∧
      out.length ≤ n ∧
      out ≠ [] ∧
      (∀ e ∈ out, IsClockwiseHullEdge pts e.1 e.2) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < out.length,
        (out[k]'(Nat.lt_of_succ_lt hk)).2 = out[k + 1].1) ∧
      (∀ hne : out ≠ [], (out.getLast hne).2 = (out.head hne).1) ∧
      (out.map Prod.fst).Nodup ∧
      (∀ u v : Fin n, IsClockwiseHullEdge pts u v → (u, v) ∈ out) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let f : Fin n → Fin n := jarvisNext hn pts
  let start : Fin n := leftmostIdx pts
  let seq : ℕ → Fin n := fun k ↦ f^[k] start
  have hseq_sup : ∀ k : ℕ, IsSupportedVertex pts (seq k) := by
    intro k
    induction k with
    | zero => exact isSupportedVertex_leftmostIdx pts
    | succ k ih =>
      rw [show seq (k + 1) = f (seq k) from Function.iterate_succ_apply' f k start]
      exact isSupportedVertex_of_isClockwiseHullEdge hinj
        (jarvisNext_isClockwiseHullEdge hn hinj hgp ih)
  have hseq_edge : ∀ k : ℕ, IsClockwiseHullEdge pts (seq k) (seq (k + 1)) := fun k ↦ by
    rw [show seq (k + 1) = f (seq k) from Function.iterate_succ_apply' f k start]
    exact jarvisNext_isClockwiseHullEdge hn hinj hgp (hseq_sup k)
  have hseq_shift : ∀ i j : ℕ, i < j → seq i = seq j → seq (j - i) = start := by
    intro i
    induction i with
    | zero =>
      intro j _ heq
      simpa [seq] using heq.symm
    | succ i ih =>
      intro j hij heq
      have hj1 : 1 ≤ j := by omega
      have hij' : i < j - 1 := by omega
      have hprev : seq i = seq (j - 1) := by
        refine isClockwiseHullEdge_unique_left hinj hgp (hseq_edge i) ?_
        rw [heq]
        have hsub : j - 1 + 1 = j := by omega
        rw [← hsub]
        exact hseq_edge (j - 1)
      have hres := ih (j - 1) hij' hprev
      have hsub : j - 1 - i = j - (i + 1) := by omega
      rwa [← hsub]
  have hex_ret : ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ seq k = start := by
    have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦ seq i.val)
      hcard
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨b.val - a.val, by omega, by omega, hseq_shift a.val b.val hlt heq⟩
    · exact ⟨a.val - b.val, by omega, by omega, hseq_shift b.val a.val hgt heq.symm⟩
  obtain ⟨k0, hk0_pos, hk0_le, hk0_eq⟩ := hex_ret
  let P : ℕ → Prop := fun k ↦ 0 < k ∧ seq k = start
  let m : ℕ := Nat.find (⟨k0, hk0_pos, hk0_eq⟩ : ∃ k, P k)
  have hm_spec : 0 < m ∧ seq m = start := Nat.find_spec (⟨k0, hk0_pos, hk0_eq⟩ : ∃ k, P k)
  have hm_pos : 1 ≤ m := hm_spec.1
  have hm_ret : seq m = start := hm_spec.2
  have hm_le : m ≤ n :=
    (Nat.find_min' (⟨k0, hk0_pos, hk0_eq⟩ : ∃ k, P k) ⟨hk0_pos, hk0_eq⟩).trans hk0_le
  have hm_min : ∀ k : ℕ, 0 < k → k < m → seq k ≠ start := fun k hk0 hkm hseq ↦
    Nat.find_min (⟨k0, hk0_pos, hk0_eq⟩ : ∃ k, P k) hkm ⟨hk0, hseq⟩
  have hseq_inj : ∀ i j : ℕ, i < m → j < m → seq i = seq j → i = j := by
    intro i j him hjm heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hm_min (j - i) (by omega) (by omega) (hseq_shift i j hlt heq)
    · exact hm_min (i - j) (by omega) (by omega) (hseq_shift j i hgt heq.symm)
  have hphase1 : ∀ (rem : ℕ) (k : ℕ), m - k = rem → 1 ≤ rem → k < m →
      let cur := seq k
      let initCand : Fin n := if cur.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      ∃ (out : List (Fin n × Fin n)) (steps fuel : ℕ),
        (jarvisMachine n hn).run pts fuel ⟨true, start, cur, initCand, 0, k⟩ = some (out, steps) ∧
        out = List.ofFn (fun j : Fin rem ↦ (seq (k + j.val), seq (k + j.val + 1))) ∧
        steps = rem * (n + 1) := by
    intro rem
    induction rem with
    | zero => intro _ _ h0; omega
    | succ r ih =>
      intro k hrem _ hkm
      set cur : Fin n := seq k
      set initCand : Fin n := if cur.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      set next : Fin n := f cur
      have hnext_eq : next = seq (k + 1) := by
        change f (f^[k] start) = f^[k + 1] start; rw [Function.iterate_succ_apply']
      have hgo_eq : jarvisNext.go pts cur 0 (Nat.zero_le n) initCand = next := rfl
      cases r with
      | zero =>
        have hkm1 : k + 1 = m := by omega
        have hstop : next = start ∨ n ≤ k + 1 := Or.inl (by rw [hnext_eq, hkm1, hm_ret])
        have hstep : (jarvisMachine n hn).run pts 1 ⟨true, start, cur, next, n, k⟩ =
            some ([(cur, next)], 1) := by
          rw [ConstantWorkspaceMachine.run_succ]
          simp only [jarvisMachine, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            lt_irrefl, ↓reduceDIte, hstop]
        have hscan := jarvisMachine_scan hn pts start cur k n 0 (Nat.zero_le n) initCand 1
          [(cur, next)] 1 (by omega) (by rwa [hgo_eq])
        refine ⟨[(cur, next)], 1 + n, 1 + n, hscan, ?_, by ring⟩
        ext i; simp [List.ofFn_succ, cur, hnext_eq]
      | succ r' =>
        have hkm1 : k + 1 < m := by omega
        have hnot_stop : ¬ (next = start ∨ n ≤ k + 1) := by
          rintro (h1 | h2)
          · exact hm_min (k + 1) (by omega) hkm1 (hnext_eq ▸ h1)
          · omega
        obtain ⟨out', steps', fuel', hrun', hout', hsteps'⟩ := ih (k + 1) (by omega) (by omega) hkm1
        have hstep : (jarvisMachine n hn).run pts (fuel' + 1) ⟨true, start, cur, next, n, k⟩ =
            some ((cur, next) :: out', steps' + 1) := by
          have hst : (jarvisMachine n hn).step pts ⟨true, start, cur, next, n, k⟩ =
              (some ⟨true, start, next,
                if next.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, 0, k + 1⟩,
               some (cur, next)) := by
            simp only [jarvisMachine, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              lt_irrefl, ↓reduceDIte, hnot_stop]
          rw [ConstantWorkspaceMachine.run_succ, hst]; dsimp only
          rw [← hnext_eq] at hrun'; rw [hrun']; rfl
        have hscan := jarvisMachine_scan hn pts start cur k n 0 (Nat.zero_le n) initCand
          (fuel' + 1) ((cur, next) :: out') (steps' + 1) (by omega) (by rwa [hgo_eq])
        refine ⟨(cur, next) :: out', steps' + 1 + n, fuel' + 1 + n, hscan, ?_,
          by rw [hsteps']; ring⟩
        rw [hout']
        nth_rw 2 [List.ofFn_succ]
        refine congrArg₂ List.cons ?_ ?_
        · exact Prod.ext rfl (by simpa using hnext_eq)
        · refine congrArg List.ofFn (funext fun j ↦ ?_)
          simp [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val]
  obtain ⟨out, steps, fuel, hrun1, hout_eq, hsteps_eq⟩ :=
    hphase1 m 0 (by omega) hm_pos hm_pos
  have hfull := jarvisMachine_phase0 hn pts (n - 1) 1 (by omega) ⟨0, by omega⟩ fuel out steps
    rfl hrun1
  have hout_len : out.length = m := by rw [hout_eq, List.length_ofFn]
  have hne : out ≠ [] := by rw [← List.length_pos_iff_ne_nil, hout_len]; omega
  have hvalid : ∀ e ∈ out, IsClockwiseHullEdge pts e.1 e.2 := by
    intro e he; rw [hout_eq, List.mem_ofFn] at he; obtain ⟨j, rfl⟩ := he
    simpa using hseq_edge j.val
  have hchain : ∀ k : ℕ, ∀ hk : k + 1 < out.length,
      (out[k]'(Nat.lt_of_succ_lt hk)).2 = out[k + 1].1 := by
    intro k hk; have hkm1 : k + 1 < m := hout_len ▸ hk
    simp only [hout_eq, List.getElem_ofFn, Nat.zero_add]
  have hclosed : ∀ hne' : out ≠ [], (out.getLast hne').2 = (out.head hne').1 := by
    intro hne'; have hm_sub : m - 1 < out.length := by rw [hout_len]; omega
    rw [List.getLast_eq_getElem hne', List.head_eq_getElem hne']
    simp only [hout_eq, List.getElem_ofFn, List.length_ofFn, Nat.zero_add]
    rw [show m - 1 + 1 = m by omega, hm_ret]; rfl
  have hnodup : (out.map Prod.fst).Nodup := by
    have hmap : out.map Prod.fst = List.ofFn (fun j : Fin m ↦ seq j.val) := by
      rw [hout_eq, List.map_ofFn]; simp [Function.comp_def]
    rw [hmap, List.nodup_ofFn]
    exact fun i j heq ↦ Fin.ext (hseq_inj i.val j.val i.isLt j.isLt heq)
  have hcomplete : ∀ u v : Fin n, IsClockwiseHullEdge pts u v → (u, v) ∈ out := by
    intro u v huv
    have hex_seq : ∃ j : Fin m, seq j.val = u := by
      by_cases hn2 : n = 2
      · subst hn2
        have hne01 : seq 0 ≠ seq 1 := (hseq_edge 0).1
        have hm2 : m = 2 := by
          by_contra hm_ne; have hm1 : m = 1 := by omega
          exact hne01 (hm1 ▸ hm_ret).symm
        have huniv : ({seq 0, seq 1} : Finset (Fin 2)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne01, Fintype.card_fin])
        have hu_mem : u ∈ ({seq 0, seq 1} : Finset (Fin 2)) := huniv ▸ Finset.mem_univ u
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl
        · exact ⟨⟨0, by omega⟩, rfl⟩
        · exact ⟨⟨1, by omega⟩, rfl⟩
      · have hm3 : 3 ≤ m := by
          by_contra hlt
          rcases (by omega : m = 1 ∨ m = 2) with hm1 | hm2
          · exact (hseq_edge 0).1 (hm1 ▸ hm_ret).symm
          · have hex3 : ∃ k₀ : Fin n, k₀ ≠ seq 0 ∧ k₀ ≠ seq 1 := by
              by_contra hnone; push Not at hnone
              have hcard := Finset.card_le_card (s := (Finset.univ : Finset (Fin n)))
                (t := {seq 0, seq 1}) fun x _ ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact or_iff_not_imp_left.mpr (hnone x)
              have hle2 : ({seq 0, seq 1} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
              simp only [Finset.card_fin] at hcard; omega
            obtain ⟨k₀, hk0_0, hk0_1⟩ := hex3
            have h01 : cross2D (pts (seq 0)) (pts (seq 1)) (pts k₀) ≤ 0 := (hseq_edge 0).2 k₀
            have hne0 : cross2D (pts (seq 0)) (pts (seq 1)) (pts k₀) ≠ 0 := fun h0 ↦
              hgp.not_collinear ⟨seq 0, rfl⟩ ⟨seq 1, rfl⟩ ⟨k₀, rfl⟩
                (fun h ↦ (hseq_edge 0).1 (hinj h)) (fun h ↦ hk0_1 (hinj h).symm)
                (fun h ↦ hk0_0 (hinj h).symm) ((cross2D_eq_zero_iff_collinear _ _ _).mp h0)
            have h10 : 0 < cross2D (pts (seq 1)) (pts (seq 0)) (pts k₀) := by
              have hsw : cross2D (pts (seq 1)) (pts (seq 0)) (pts k₀) =
                  -cross2D (pts (seq 0)) (pts (seq 1)) (pts k₀) := by
                rw [cross2D_eq, cross2D_eq]; ring
              linarith [lt_of_le_of_ne h01 hne0]
            have h10_edge : IsClockwiseHullEdge pts (seq 1) (seq 0) := by
              have := hseq_edge 1; rwa [show seq 2 = seq 0 from hm2 ▸ hm_ret] at this
            linarith [h10_edge.2 k₀]
        by_contra hno_u; push Not at hno_u
        have hno_v : ∀ j : Fin m, seq j.val ≠ v := by
          intro j hj
          by_cases hj0 : j.val = 0
          · have h0 : start = v := by simpa [seq, hj0] using hj
            have hpe : IsClockwiseHullEdge pts (seq (m - 1)) v := by
              have := hseq_edge (m - 1)
              rwa [show m - 1 + 1 = m by omega, hm_ret, h0] at this
            exact hno_u ⟨m - 1, by omega⟩ (isClockwiseHullEdge_unique_left hinj hgp hpe huv)
          · have hpe : IsClockwiseHullEdge pts (seq (j.val - 1)) v := by
              have := hseq_edge (j.val - 1); rwa [show j.val - 1 + 1 = j.val by omega, hj] at this
            exact hno_u ⟨j.val - 1, by omega⟩ (isClockwiseHullEdge_unique_left hinj hgp hpe huv)
        let z : ℂ := pts u
        have hz_half : ∀ j : ℕ, cross2D (pts (seq j)) (pts (seq (j + 1))) z ≤ 0 :=
          fun j ↦ (hseq_edge j).2 u
        let S : Finset ℕ := (Finset.range m).filter fun k ↦
          1 ≤ k ∧ k ≤ m - 2 ∧ cross2D (pts (seq 0)) (pts (seq k)) z ≤ 0
        have h1S : 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, le_rfl, by omega, hz_half 0⟩
        let k : ℕ := S.max' ⟨1, h1S⟩
        have hkS := Finset.mem_filter.mp (Finset.max'_mem S ⟨1, h1S⟩)
        have hkm : k < m := Finset.mem_range.mp hkS.1
        have hk1 : 1 ≤ k := hkS.2.1
        have hk_le : k ≤ m - 2 := hkS.2.2.1
        have hle_ab : cross2D (pts (seq 0)) (pts (seq k)) z ≤ 0 := hkS.2.2.2
        have hge_ac : 0 ≤ cross2D (pts (seq 0)) (pts (seq (k + 1))) z := by
          by_cases htop : k + 1 = m - 1
          · have hm_sub := hz_half (m - 1)
            rw [show m - 1 + 1 = m by omega, hm_ret] at hm_sub
            change cross2D (pts (seq (m - 1))) (pts (seq 0)) z ≤ 0 at hm_sub
            have hsw : cross2D (pts (seq 0)) (pts (seq (m - 1))) z =
                -cross2D (pts (seq (m - 1))) (pts (seq 0)) z := by
              rw [cross2D_eq, cross2D_eq]; ring
            rw [htop, hsw]; linarith
          · by_contra hlt; push Not at hlt
            have hk1S : k + 1 ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, by omega, by omega, le_of_lt hlt⟩
            exact absurd (Finset.le_max' S (k + 1) hk1S : k + 1 ≤ k) (by omega)
        let a : ℂ := pts (seq 0); let b : ℂ := pts (seq k); let c : ℂ := pts (seq (k + 1))
        have habz : cross2D a b z ≤ 0 := hle_ab
        have hbcz : cross2D b c z ≤ 0 := hz_half k
        have hcaz : cross2D c a z ≤ 0 := by
          have hsw : cross2D c a z = -cross2D a c z := by rw [cross2D_eq, cross2D_eq]; ring
          rw [hsw]; linarith
        have habc_le : cross2D a b c ≤ 0 := by
          have : cross2D a b c = cross2D b c a := by rw [cross2D_eq, cross2D_eq]; ring
          exact this ▸ (hseq_edge k).2 (seq 0)
        have h0k : seq 0 ≠ seq k := (hseq_inj 0 k (by omega) hkm).mt (by omega)
        have hk1_ne : seq k ≠ seq (k + 1) :=
          (hseq_inj k (k + 1) hkm (by omega)).mt (by omega)
        have h0k1 : seq 0 ≠ seq (k + 1) := (hseq_inj 0 (k + 1) (by omega) (by omega)).mt (by omega)
        have habc_ne : cross2D a b c ≠ 0 := fun h0 ↦
          hgp.not_collinear ⟨seq 0, rfl⟩ ⟨seq k, rfl⟩ ⟨seq (k + 1), rfl⟩
            (fun h ↦ h0k (hinj h)) (fun h ↦ hk1_ne (hinj h)) (fun h ↦ h0k1 (hinj h))
            ((cross2D_eq_zero_iff_collinear _ _ _).mp h0)
        have habc_lt : cross2D a b c < 0 := lt_of_le_of_ne habc_le habc_ne
        let D : ℝ := cross2D a b c
        let w₁ : ℝ := cross2D b c z / D
        let w₂ : ℝ := cross2D c a z / D
        let w₃ : ℝ := cross2D a b z / D
        have hw₁ : 0 ≤ w₁ := div_nonneg_of_nonpos hbcz (le_of_lt habc_lt)
        have hw₂ : 0 ≤ w₂ := div_nonneg_of_nonpos hcaz (le_of_lt habc_lt)
        have hw₃ : 0 ≤ w₃ := div_nonneg_of_nonpos habz (le_of_lt habc_lt)
        have hDne : D ≠ 0 := ne_of_lt habc_lt
        have hsum1 : w₁ + w₂ + w₃ = 1 := by
          dsimp [w₁, w₂, w₃, D]; field_simp
          rw [cross2D_eq, cross2D_eq, cross2D_eq, cross2D_eq]; ring
        have hcomb : w₁ • a + w₂ • b + w₃ • c = z := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            dsimp [w₁, w₂, w₃, D]; field_simp
            rw [cross2D_eq, cross2D_eq, cross2D_eq, cross2D_eq]; ring
          · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]
            dsimp [w₁, w₂, w₃, D]; field_simp
            rw [cross2D_eq, cross2D_eq, cross2D_eq, cross2D_eq]; ring
        have hpt_lt : ∀ j : Fin m, cross2D (pts u) (pts v) (pts (seq j.val)) < 0 := fun j ↦
          lt_of_le_of_ne (huv.2 (seq j.val)) fun h0 ↦
            hgp.not_collinear ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨seq j.val, rfl⟩
              (fun h ↦ huv.1 (hinj h)) (fun h ↦ hno_v j (hinj h).symm)
              (fun h ↦ hno_u j (hinj h).symm) ((cross2D_eq_zero_iff_collinear _ _ _).mp h0)
        have ha_lt := hpt_lt ⟨0, by omega⟩
        have hb_lt := hpt_lt ⟨k, hkm⟩
        have hc_lt := hpt_lt ⟨k + 1, by omega⟩
        have hlin : cross2D (pts u) (pts v) z =
            w₁ * cross2D (pts u) (pts v) a + w₂ * cross2D (pts u) (pts v) b +
              w₃ * cross2D (pts u) (pts v) c := by
          rw [← hcomb, cross2D_eq, cross2D_eq, cross2D_eq, cross2D_eq]
          simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          linear_combination ((pts v).re - (pts u).re) * (pts u).im * hsum1 -
            ((pts v).im - (pts u).im) * (pts u).re * hsum1
        rw [show cross2D (pts u) (pts v) z = 0 by dsimp [z]; rw [cross2D_eq]; ring] at hlin
        by_cases h1 : 0 < w₁
        · nlinarith [mul_pos h1 (neg_pos.mpr ha_lt), mul_nonneg hw₂ (neg_nonneg.mpr hb_lt.le),
            mul_nonneg hw₃ (neg_nonneg.mpr hc_lt.le)]
        · by_cases h2 : 0 < w₂
          · nlinarith [mul_nonneg hw₁ (neg_nonneg.mpr ha_lt.le), mul_pos h2 (neg_pos.mpr hb_lt),
              mul_nonneg hw₃ (neg_nonneg.mpr hc_lt.le)]
          · have h3 : 0 < w₃ := by linarith
            nlinarith [mul_nonneg hw₁ (neg_nonneg.mpr ha_lt.le),
              mul_nonneg hw₂ (neg_nonneg.mpr hb_lt.le), mul_pos h3 (neg_pos.mpr hc_lt)]
    obtain ⟨j, hj⟩ := hex_seq
    have hv_eq : v = seq (j.val + 1) :=
      isClockwiseHullEdge_unique hinj hgp huv (hj ▸ hseq_edge j.val)
    rw [hout_eq, List.mem_ofFn]
    exact ⟨⟨j.val, j.isLt⟩, Prod.ext (by simpa using hj) (by simpa using hv_eq.symm)⟩
  refine ⟨out, steps + (n - 1) + 1,
    (ConstantWorkspaceMachine.executes_iff _ _ _ _).mpr ⟨fuel + (n - 1) + 1, hfull⟩,
    ?_, by rw [hout_len]; exact hm_le, hne, hvalid, hchain, hclosed, hnodup, hcomplete⟩
  rw [hsteps_eq, show m * (n + 1) + (n - 1) + 1 = m * (n + 1) + n by omega]
  nlinarith


end Papers.arxiv_2411_10043
