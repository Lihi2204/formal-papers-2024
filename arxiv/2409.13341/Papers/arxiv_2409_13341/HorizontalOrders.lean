module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Bardakov, A. L. Iskra, "Orders of
   products of horizontal class transpositions", arXiv:2409.13341,
   https://arxiv.org/abs/2409.13341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13341.ComponentGraphOrbits
public import Papers.arxiv_2409_13341.CTInfinity

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orders of Products of Horizontal Class Transpositions

This module formalizes Section 5 of V. G. Bardakov and A. L. Iskra, *Orders of products of
horizontal class transpositions* (`arXiv:2409.13341`), under standard Lean axioms:

1. **Ordered horizontal specifications (`IsOrderedHorizSpec`)**: residue-normalized horizontal
   class transpositions $\tau_{r_1(n), r_2(n)}$ with $0 \le r_1 < r_2 < n$ and their block
   monotonicity properties.
2. **Lemma 3 (`\ref{l3}`)**: absence of $8$-vertex zigzag subgraphs
   $a_{k_1} - b_{k_1} = c_{k_2} - d_{k_2} = a_{k_3} - b_{k_3} = c_{k_4} - d_{k_4}$ (and their
   planar reflections) in $\Gamma(\sigma, \eta)$, via the common shift $D = (r_2 - r_1) +
   (r_4 - r_3) > 0$ divisible by $n$ and $m$ and local finiteness of $CT_\infty$.
3. **Lemma 4 (`\ref{l4}`)**: every finite cycle in $\Gamma(\sigma, \eta)$ has length $4$
   ($l = 1$).
4. **Lemma 5 (`\ref{l5}`) and path-length bound ($N \le 10$)**: every $8$-vertex alternating walk
   extends on at least one end (`eight_walk_left_dichotomy` / `eight_walk_right_dichotomy`),
   ruling out $8$-vertex path connected components (`no_eight_path_component_of_orderedHorizSpec`),
   and every finite path connected component has at most $10$ vertices.
5. **Repaired Theorem 2 (`\ref{t2}`) and explicit counterexample**: every connected component of
   $\Gamma(\sigma, \eta)$ is either a $4$-cycle or a finite path on $2$, $4$, $6$, or $10$
   vertices, where $6$-vertex paths split into S-shaped (`IsSPathSix`) and Z-shaped
   (`IsZPathSix`) families; `counterexample_thm2_omitted_six_path` exhibits the Z-shaped
   $6$-vertex path for $\tau_{0(3),1(3)} \cdot \tau_{1(4),3(4)}$ omitted in `main.tex`.
6. **Corollary 1 (`\ref{c1}`)**: `orderOf_horizClassTransposition_mul_mem` proves that the order
   of any product of two horizontal class transpositions belongs to $\{1, 2, 3, 4, 6, 12\}$,
   and `exists_horizClassTransposition_mul_orderOf_eq` realizes each of those six orders.

## Source correspondence & errata notes

- `main.tex`, Section 5: lines 526–800 (`\label{l3}`, `\label{l4}`,
  `\label{l5}`, `\label{t2}`, `\label{c1}`).
- Theorem 5.4 (`\label{t2}`, lines 734–769): Diagram 6 ($b_{k_1} - a_{k_1} = c_{k_2} - d_{k_2} =
  b_{k_3} - a_{k_3}$) already has both outer horizontal edges oriented identically (`IsZPathSix`),
  while the omitted $6$-vertex path is specifically the monotone staircase $6$-path
  $a_{k_1} - b_{k_1} = c_{k_2} - d_{k_2} = a_{k_3} - b_{k_3}$ (and its symmetric images) where all
  three edges share the same orientation, which occurs e.g. for $\sigma = \tau_{0(3),1(3)},
  \eta = \tau_{1(4),3(4)}$; since a $6$-vertex path still induces order $6 / 2 + 1 = 4$,
  Corollary 5.5 (`\ref{c1}`) holds as stated, and in its proof line 798
  $\tau_{0(3),1(3)} \cdot \tau_{2(4),3(4)}$ has order $6$ while
  $\tau_{0(3),1(3)} \cdot \tau_{1(4),3(4)}$ realizes order $12$.
-/

@[expose] public section

namespace Papers.arxiv_2409_13341

open Equiv (Perm)
open Equiv.Perm

open Equiv Function

/-! ### 1. Ordered horizontal specifications and geometric monotonicity -/

/-- A `ClassTranspositionSpec` is an **ordered horizontal specification** if `m₁ = m₂` and its
residues satisfy `0 ≤ r₁ < r₂ < m₁`. -/
def IsOrderedHorizSpec (s : ClassTranspositionSpec) : Prop :=
  s.m₁ = s.m₂ ∧ 0 ≤ s.r₁ ∧ s.r₁ < s.r₂ ∧ s.r₂ < (s.m₁ : ℤ)

theorem isOrderedHorizSpec_def (s : ClassTranspositionSpec) :
    IsOrderedHorizSpec s ↔ s.m₁ = s.m₂ ∧ 0 ≤ s.r₁ ∧ s.r₁ < s.r₂ ∧ s.r₂ < (s.m₁ : ℤ) :=
  Iff.rfl

/-- Canonical `ClassTranspositionSpec.horiz n r₁ r₂` with `r₁ < r₂` satisfies
`IsOrderedHorizSpec`. -/
theorem isOrderedHorizSpec_horiz {n : ℕ} {r₁ r₂ : Fin n} (hlt : r₁ < r₂) :
    IsOrderedHorizSpec (ClassTranspositionSpec.horiz n r₁ r₂ hlt.ne) := by
  rw [isOrderedHorizSpec_def, ClassTranspositionSpec.horiz_def]
  exact ⟨rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr (Fin.lt_def.mp hlt), Int.ofNat_lt.mpr r₂.isLt⟩

theorem IsOrderedHorizSpec.ctVertexMu_a_lt_b {s₁ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (s₂ : ClassTranspositionSpec) (k : ℤ) :
    ctVertexMu s₁ s₂ (.a k) < ctVertexMu s₁ s₂ (.b k) := by
  rcases hs₁ with ⟨hm, _, hr, _⟩
  simp only [ctVertexMu_a, ctVertexMu_b, ← hm]; linarith

theorem IsOrderedHorizSpec.ctVertexMu_b_lt_a_succ {s₁ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (s₂ : ClassTranspositionSpec) (k : ℤ) :
    ctVertexMu s₁ s₂ (.b k) < ctVertexMu s₁ s₂ (.a (k + 1)) := by
  rcases hs₁ with ⟨hm, hr₀, _, hrm⟩
  simp only [ctVertexMu_b, ctVertexMu_a, ← hm]; nlinarith

theorem IsOrderedHorizSpec.ctVertexMu_c_lt_d {s₂ : ClassTranspositionSpec}
    (hs₂ : IsOrderedHorizSpec s₂) (s₁ : ClassTranspositionSpec) (l : ℤ) :
    ctVertexMu s₁ s₂ (.c l) < ctVertexMu s₁ s₂ (.d l) := by
  change ctVertexMu s₁ s₂ (CTVertex.a l).swap < ctVertexMu s₁ s₂ (CTVertex.b l).swap
  rw [← ctVertexMu_swap, ← ctVertexMu_swap]
  exact hs₂.ctVertexMu_a_lt_b s₁ l

theorem IsOrderedHorizSpec.ctVertexMu_d_lt_c_succ {s₂ : ClassTranspositionSpec}
    (hs₂ : IsOrderedHorizSpec s₂) (s₁ : ClassTranspositionSpec) (l : ℤ) :
    ctVertexMu s₁ s₂ (.d l) < ctVertexMu s₁ s₂ (.c (l + 1)) := by
  change ctVertexMu s₁ s₂ (CTVertex.b l).swap < ctVertexMu s₁ s₂ (CTVertex.a (l + 1)).swap
  rw [← ctVertexMu_swap, ← ctVertexMu_swap]
  exact hs₂.ctVertexMu_b_lt_a_succ s₁ l

/-- Block index `k` of a left vertex (`a k` or `b k`), or `0` on the right. -/
def leftIndex : CTVertex → ℤ
  | .a k => k | .b k => k | .c _ => 0 | .d _ => 0

/-- Block index `l` of a right vertex (`c l` or `d l`), or `0` on the left. -/
def rightIndex : CTVertex → ℤ
  | .c l => l | .d l => l | .a _ => 0 | .b _ => 0

@[simp] theorem leftIndex_a (k : ℤ) : leftIndex (.a k) = k := rfl
@[simp] theorem leftIndex_b (k : ℤ) : leftIndex (.b k) = k := rfl
@[simp] theorem rightIndex_c (l : ℤ) : rightIndex (.c l) = l := rfl
@[simp] theorem rightIndex_d (l : ℤ) : rightIndex (.d l) = l := rfl
@[simp] theorem leftIndex_type2Neighbor (v : CTVertex) :
    leftIndex (type2Neighbor v) = leftIndex v := by cases v <;> rfl
@[simp] theorem rightIndex_type2Neighbor (v : CTVertex) :
    rightIndex (type2Neighbor v) = rightIndex v := by cases v <;> rfl
@[simp] theorem leftIndex_swap (v : CTVertex) : leftIndex v.swap = rightIndex v := by
  cases v <;> rfl
@[simp] theorem rightIndex_swap (v : CTVertex) : rightIndex v.swap = leftIndex v := by
  cases v <;> rfl

private lemma leftIndex_lt_imp_ctVertexMu_lt {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) {u v : CTVertex}
    (hu : u.isLeft = true) (hv : v.isLeft = true) (hlt : leftIndex u < leftIndex v) :
    ctVertexMu s₁ s₂ u < ctVertexMu s₁ s₂ v := by
  rcases hs₁ with ⟨hm, hr₀, hr₁₂, hrm⟩
  cases u <;> cases v <;> simp at hu hv hlt ⊢ <;> simp only [← hm] at * <;> nlinarith

private lemma leftIndex_le_of_ctVertexMu_le {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) {u v : CTVertex}
    (hu : u.isLeft = true) (hv : v.isLeft = true) (hle : ctVertexMu s₁ s₂ u ≤ ctVertexMu s₁ s₂ v) :
    leftIndex u ≤ leftIndex v := by
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge hle (leftIndex_lt_imp_ctVertexMu_lt hs₁ hv hu hlt)

private lemma type1Neighbor?_eq_none_of_between_right {s₁ s₂ : ClassTranspositionSpec}
    (hs₂ : IsOrderedHorizSpec s₂) {u : CTVertex} (hu : u.isLeft = true) (l : ℤ)
    (hlo : ctVertexMu s₁ s₂ (.c l) < ctVertexMu s₁ s₂ u)
    (hhi : ctVertexMu s₁ s₂ u < ctVertexMu s₁ s₂ (.d l)) :
    type1Neighbor? s₁ s₂ u = none := by
  cases h : type1Neighbor? s₁ s₂ u with
  | none => rfl
  | some w =>
    exfalso
    have hw : w.isLeft = false := by rw [type1Neighbor?_isLeft h, hu]; rfl
    have hlo' : ctVertexMu s₂ s₁ (.a l) ≤ ctVertexMu s₂ s₁ w.swap := by
      have h1 : ctVertexMu s₂ s₁ (.a l) = ctVertexMu s₁ s₂ (.c l) := rfl
      rw [h1, ctVertexMu_swap, ← type1Neighbor?_ctVertexMu h]; exact hlo.le
    have hhi' : ctVertexMu s₂ s₁ w.swap ≤ ctVertexMu s₂ s₁ (.b l) := by
      have h1 : ctVertexMu s₂ s₁ (.b l) = ctVertexMu s₁ s₂ (.d l) := rfl
      rw [h1, ctVertexMu_swap, ← type1Neighbor?_ctVertexMu h]; exact hhi.le
    have hle₁ := leftIndex_le_of_ctVertexMu_le hs₂ (s₂ := s₁) (u := .a l) (v := w.swap) rfl
      (by simp [hw]) hlo'
    have hle₂ := leftIndex_le_of_ctVertexMu_le hs₂ (s₂ := s₁) (u := w.swap) (v := .b l)
      (by simp [hw]) rfl hhi'
    have hl : rightIndex w = l := by simpa using le_antisymm hle₂ hle₁
    cases w with
    | c l' =>
      simp only [rightIndex_c] at hl; subst hl; exact hlo.ne (type1Neighbor?_ctVertexMu h).symm
    | d l' => simp only [rightIndex_d] at hl; subst hl; exact hhi.ne (type1Neighbor?_ctVertexMu h)
    | a | b => simp at hw

/-! ### 2. Signed type-2 step increments and the 8-walk dichotomy (Lemmas 3 and 5) -/

/-- Signed $\mu$-increment `μ(type2Neighbor v) - μ(v)` along the type-2 edge at `v`. -/
def stepDelta (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) : ℤ :=
  ctVertexMu s₁ s₂ (type2Neighbor v) - ctVertexMu s₁ s₂ v

theorem stepDelta_def (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    stepDelta s₁ s₂ v = ctVertexMu s₁ s₂ (type2Neighbor v) - ctVertexMu s₁ s₂ v := rfl

@[simp] theorem stepDelta_a (s₁ s₂ : ClassTranspositionSpec) (k : ℤ) :
    stepDelta s₁ s₂ (.a k) = (s₁.r₂ + k * (s₁.m₂ : ℤ)) - (s₁.r₁ + k * (s₁.m₁ : ℤ)) := rfl
@[simp] theorem stepDelta_b (s₁ s₂ : ClassTranspositionSpec) (k : ℤ) :
    stepDelta s₁ s₂ (.b k) = (s₁.r₁ + k * (s₁.m₁ : ℤ)) - (s₁.r₂ + k * (s₁.m₂ : ℤ)) := rfl
@[simp] theorem stepDelta_c (s₁ s₂ : ClassTranspositionSpec) (l : ℤ) :
    stepDelta s₁ s₂ (.c l) = (s₂.r₂ + l * (s₂.m₂ : ℤ)) - (s₂.r₁ + l * (s₂.m₁ : ℤ)) := rfl
@[simp] theorem stepDelta_d (s₁ s₂ : ClassTranspositionSpec) (l : ℤ) :
    stepDelta s₁ s₂ (.d l) = (s₂.r₁ + l * (s₂.m₁ : ℤ)) - (s₂.r₂ + l * (s₂.m₂ : ℤ)) := rfl

@[simp] theorem stepDelta_type2Neighbor (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    stepDelta s₁ s₂ (type2Neighbor v) = -stepDelta s₁ s₂ v := by
  simp only [stepDelta_def, type2Neighbor_type2Neighbor]; ring

@[simp] theorem stepDelta_swap (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    stepDelta s₂ s₁ v.swap = stepDelta s₁ s₂ v := by
  simp only [stepDelta_def, type2Neighbor_swap, ctVertexMu_swap]

private def shiftLeft (d : ℤ) : CTVertex → CTVertex
  | .a k => .a (k + d) | .b k => .b (k + d) | .c l => .c l | .d l => .d l

private def shiftRight (d : ℤ) : CTVertex → CTVertex
  | .a k => .a k | .b k => .b k | .c l => .c (l + d) | .d l => .d (l + d)

@[simp] private lemma isLeft_shiftLeft (d : ℤ) (v : CTVertex) :
    (shiftLeft d v).isLeft = v.isLeft := by cases v <;> rfl

@[simp] private lemma isLeft_shiftRight (d : ℤ) (v : CTVertex) :
    (shiftRight d v).isLeft = v.isLeft := by cases v <;> rfl

@[simp] private lemma type2Neighbor_shiftLeft (d : ℤ) (v : CTVertex) :
    type2Neighbor (shiftLeft d v) = shiftLeft d (type2Neighbor v) := by cases v <;> rfl

@[simp] private lemma type2Neighbor_shiftRight (d : ℤ) (v : CTVertex) :
    type2Neighbor (shiftRight d v) = shiftRight d (type2Neighbor v) := by cases v <;> rfl

private lemma ctVertexMu_shiftLeft {s₁ : ClassTranspositionSpec} (hs₁ : IsOrderedHorizSpec s₁)
    (s₂ : ClassTranspositionSpec) {v : CTVertex} (hv : v.isLeft = true) (d : ℤ) :
    ctVertexMu s₁ s₂ (shiftLeft d v) = ctVertexMu s₁ s₂ v + d * (s₁.m₁ : ℤ) := by
  cases v with
  | a k => simp only [shiftLeft, ctVertexMu_a]; ring
  | b k => simp only [shiftLeft, ctVertexMu_b, ← hs₁.1]; ring
  | c | d => simp at hv

private lemma ctVertexMu_shiftRight {s₂ : ClassTranspositionSpec} (hs₂ : IsOrderedHorizSpec s₂)
    (s₁ : ClassTranspositionSpec) {v : CTVertex} (hv : v.isLeft = false) (d : ℤ) :
    ctVertexMu s₁ s₂ (shiftRight d v) = ctVertexMu s₁ s₂ v + d * (s₂.m₁ : ℤ) := by
  cases v with
  | c l => simp only [shiftRight, ctVertexMu_c]; ring
  | d l => simp only [shiftRight, ctVertexMu_d, ← hs₂.1]; ring
  | a | b => simp at hv

private lemma shiftLeft_left_inj {v : CTVertex} (hv : v.isLeft = true) {d₁ d₂ : ℤ}
    (h : shiftLeft d₁ v = shiftLeft d₂ v) : d₁ = d₂ := by
  cases v with
  | a k => simp only [shiftLeft, CTVertex.a.injEq] at h; omega
  | b k => simp only [shiftLeft, CTVertex.b.injEq] at h; omega
  | c | d => simp at hv

private lemma stepDelta_left_cases {s₁ : ClassTranspositionSpec} (hs₁ : IsOrderedHorizSpec s₁)
    (s₂ : ClassTranspositionSpec) {v : CTVertex} (hv : v.isLeft = true) :
    stepDelta s₁ s₂ v = s₁.r₂ - s₁.r₁ ∨ stepDelta s₁ s₂ v = -(s₁.r₂ - s₁.r₁) := by
  cases v with
  | a k => left; simp only [stepDelta_a, ← hs₁.1]; ring
  | b k => right; simp only [stepDelta_b, ← hs₁.1]; ring
  | c | d => simp at hv

private lemma stepDelta_right_cases {s₂ : ClassTranspositionSpec} (hs₂ : IsOrderedHorizSpec s₂)
    (s₁ : ClassTranspositionSpec) {v : CTVertex} (hv : v.isLeft = false) :
    stepDelta s₁ s₂ v = s₂.r₂ - s₂.r₁ ∨ stepDelta s₁ s₂ v = -(s₂.r₂ - s₂.r₁) := by
  simpa only [stepDelta_swap] using stepDelta_left_cases hs₂ s₁ (v := v.swap) (by simp [hv])

private lemma left_same_stepDelta_rel {s₁ : ClassTranspositionSpec} (hs₁ : IsOrderedHorizSpec s₁)
    (s₂ : ClassTranspositionSpec) {u v : CTVertex} (hu : u.isLeft = true) (hv : v.isLeft = true)
    (hdelta : stepDelta s₁ s₂ v = stepDelta s₁ s₂ u) :
    v = shiftLeft (leftIndex v - leftIndex u) u ∧
      ctVertexMu s₁ s₂ v - ctVertexMu s₁ s₂ u = (leftIndex v - leftIndex u) * (s₁.m₁ : ℤ) := by
  rcases hs₁ with ⟨hm, _, hr₁₂, _⟩
  cases u <;> cases v <;>
    simp only [CTVertex.isLeft_a, CTVertex.isLeft_b, CTVertex.isLeft_c, CTVertex.isLeft_d,
      Bool.false_eq_true, stepDelta_a, stepDelta_b,
      leftIndex_a, leftIndex_b, ctVertexMu_a, ctVertexMu_b] at hu hv hdelta ⊢
  · exact ⟨congrArg CTVertex.a (by ring), by ring⟩
  · rw [← hm] at hdelta; omega
  · rw [← hm] at hdelta; omega
  · rw [← hm]; exact ⟨congrArg CTVertex.b (by ring), by ring⟩

private lemma right_same_stepDelta_rel {s₂ : ClassTranspositionSpec} (hs₂ : IsOrderedHorizSpec s₂)
    (s₁ : ClassTranspositionSpec) {u v : CTVertex}
    (hu : u.isLeft = false) (hv : v.isLeft = false)
    (hdelta : stepDelta s₁ s₂ v = stepDelta s₁ s₂ u) :
    v = shiftRight (rightIndex v - rightIndex u) u ∧
      ctVertexMu s₁ s₂ v - ctVertexMu s₁ s₂ u = (rightIndex v - rightIndex u) * (s₂.m₁ : ℤ) := by
  rcases hs₂ with ⟨hm, _, hr₁₂, _⟩
  cases u <;> cases v <;>
    simp only [CTVertex.isLeft_a, CTVertex.isLeft_b, CTVertex.isLeft_c, CTVertex.isLeft_d,
      stepDelta_c, stepDelta_d, rightIndex_c, rightIndex_d,
      ctVertexMu_c, ctVertexMu_d, shiftRight] at hu hv hdelta ⊢ <;>
    (first
      | (cases hu; done)
      | (cases hv; done)
      | exact ⟨congrArg CTVertex.c (by ring), by ring⟩
      | (rw [← hm] at hdelta; omega)
      | (rw [← hm]; refine ⟨?_, by ring⟩; congr 1; ring))

private lemma left_opp_stepDelta_dvd {s₁ : ClassTranspositionSpec} (hs₁ : IsOrderedHorizSpec s₁)
    (s₂ : ClassTranspositionSpec) {u v : CTVertex} (hu : u.isLeft = true) (hv : v.isLeft = true)
    (hdelta : stepDelta s₁ s₂ v = -stepDelta s₁ s₂ u) :
    (s₁.m₁ : ℤ) ∣ (ctVertexMu s₁ s₂ v - ctVertexMu s₁ s₂ u - stepDelta s₁ s₂ u) := by
  have hsame : stepDelta s₁ s₂ v = stepDelta s₁ s₂ (type2Neighbor u) := by
    rw [stepDelta_type2Neighbor, hdelta]
  obtain ⟨_, heq⟩ := left_same_stepDelta_rel hs₁ s₂ (by simp [hu]) hv hsame
  refine ⟨leftIndex v - leftIndex (type2Neighbor u), ?_⟩
  rw [stepDelta_def]
  calc ctVertexMu s₁ s₂ v - ctVertexMu s₁ s₂ u -
        (ctVertexMu s₁ s₂ (type2Neighbor u) - ctVertexMu s₁ s₂ u)
      = ctVertexMu s₁ s₂ v - ctVertexMu s₁ s₂ (type2Neighbor u) := by ring
    _ = (leftIndex v - leftIndex (type2Neighbor u)) * (s₁.m₁ : ℤ) := heq
    _ = (s₁.m₁ : ℤ) * (leftIndex v - leftIndex (type2Neighbor u)) := by ring

private lemma right_opp_stepDelta_dvd {s₂ : ClassTranspositionSpec} (hs₂ : IsOrderedHorizSpec s₂)
    (s₁ : ClassTranspositionSpec) {u v : CTVertex}
    (hu : u.isLeft = false) (hv : v.isLeft = false)
    (hdelta : stepDelta s₁ s₂ v = -stepDelta s₁ s₂ u) :
    (s₂.m₁ : ℤ) ∣ (ctVertexMu s₁ s₂ v - ctVertexMu s₁ s₂ u - stepDelta s₁ s₂ u) := by
  have hsame : stepDelta s₁ s₂ v = stepDelta s₁ s₂ (type2Neighbor u) := by
    rw [stepDelta_type2Neighbor, hdelta]
  obtain ⟨_, heq⟩ := right_same_stepDelta_rel hs₂ s₁ (by simp [hu]) hv hsame
  refine ⟨rightIndex v - rightIndex (type2Neighbor u), ?_⟩
  rw [stepDelta_def]
  calc ctVertexMu s₁ s₂ v - ctVertexMu s₁ s₂ u -
        (ctVertexMu s₁ s₂ (type2Neighbor u) - ctVertexMu s₁ s₂ u)
      = ctVertexMu s₁ s₂ v - ctVertexMu s₁ s₂ (type2Neighbor u) := by ring
    _ = (rightIndex v - rightIndex (type2Neighbor u)) * (s₂.m₁ : ℤ) := heq
    _ = (s₂.m₁ : ℤ) * (rightIndex v - rightIndex (type2Neighbor u)) := by ring

private lemma iterFwd_reachable {s₁ s₂ : ClassTranspositionSpec} {n : ℕ} {u v : CTVertex}
    (h : iterFwd s₁ s₂ n u = some v) : (ctGraph s₁ s₂).Reachable u v := by
  induction n generalizing v with
  | zero => rw [iterFwd_zero] at h; obtain rfl := Option.some.inj h; rfl
  | succ n ih =>
    rw [iterFwd_succ, Option.bind_eq_some_iff] at h; obtain ⟨w, hw, hvw⟩ := h
    exact (ih hw).trans ((SimpleGraph.Adj.reachable (ctGraph_adj_type2Neighbor s₁ s₂ w)).trans
      (SimpleGraph.Adj.reachable (ctGraph_adj_of_type1Neighbor? hvw)))

/-- Every connected component of `ctGraph s₁ s₂` for ordered horizontal specs `s₁, s₂` is finite,
ruling out `biInfinitePath` and `rayPath`. -/
theorem no_infinite_component_of_orderedHorizSpec
    {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    C.supp.Finite ∧ ¬IsBiInfinitePathParam s₁ s₂ C ∧ ¬IsRayPathParam s₁ s₂ C := by
  have to_ctInf : ∀ s : ClassTranspositionSpec, IsOrderedHorizSpec s → s.toPerm ∈ ctInfinity := by
    rintro s ⟨hm, hr₀, hr₁₂, hrm⟩
    let r₁ : Fin s.m₁ := ⟨s.r₁.toNat, by omega⟩
    let r₂ : Fin s.m₁ := ⟨s.r₂.toNat, by omega⟩
    have heq : s.toPerm = horizClassTransposition s.m₁ r₁ r₂ := by
      rw [horizClassTransposition_eq_classTransposition (fun h ↦ by
        have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega)]
      simp only [ClassTranspositionSpec.toPerm_def, r₁, r₂, Int.toNat_of_nonneg hr₀,
        Int.toNat_of_nonneg (by omega : 0 ≤ s.r₂)]
      congr 1; exact hm.symm
    rw [heq]; exact horizClassTransposition_mem_ctInfinity r₁ r₂
  obtain ⟨k, hk0, hpow⟩ := (isOfFinOrder_mul_toPerm_iff_forall_finite s₁ s₂).mp
    (isOfFinOrder_of_mem_ctInfinity (mul_mem (to_ctInf s₁ hs₁) (to_ctInf s₂ hs₂))).1
  have hord_ne : orderOf (componentPermInt s₁ s₂ C) ≠ 0 := by
    intro h0; exact (orderOf_eq_zero_iff.mp h0) (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk0, hpow C⟩)
  have hsum := componentPermInt_orderOf_summary s₁ s₂ C
  have hdeg := component_classification_degree s₁ s₂ C
  generalize hk : componentKind s₁ s₂ C = kind at hsum hdeg
  cases kind with
  | finiteCycle l hl =>
    refine ⟨hdeg.1, fun hbi ↦ ?_, fun hray ↦ ?_⟩
    · have := componentKind_eq_of_matchesKind s₁ s₂ (k := .biInfinitePath) hbi
      rw [hk] at this; cases this
    · have := componentKind_eq_of_matchesKind s₁ s₂ (k := .rayPath) hray
      rw [hk] at this; cases this
  | finitePath n hn =>
    refine ⟨hdeg.1, fun hbi ↦ ?_, fun hray ↦ ?_⟩
    · have := componentKind_eq_of_matchesKind s₁ s₂ (k := .biInfinitePath) hbi
      rw [hk] at this; cases this
    · have := componentKind_eq_of_matchesKind s₁ s₂ (k := .rayPath) hray
      rw [hk] at this; cases this
  | biInfinitePath => exact absurd hsum hord_ne
  | rayPath => exact absurd hsum hord_ne

private lemma zigzag_inf_supp {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    {w₀ w₁ w₂ w₃ w₄ w₆ : CTVertex}
    (hw₀ : w₀.isLeft = true) (hw₁ : w₁ = type2Neighbor w₀)
    (hw₂ : type1Neighbor? s₁ s₂ w₁ = some w₂) (hw₃ : w₃ = type2Neighbor w₂)
    (hw₄ : type1Neighbor? s₁ s₂ w₃ = some w₄)
    (hne₀₄ : w₀ ≠ w₄)
    (hd₂ : stepDelta s₁ s₂ w₄ = stepDelta s₁ s₂ w₀)
    (hd₃ : stepDelta s₁ s₂ w₆ = stepDelta s₁ s₂ w₂)
    (hw₆_left : w₆.isLeft = false)
    (hmu₆ : ctVertexMu s₁ s₂ w₆ - ctVertexMu s₁ s₂ w₂ =
      ctVertexMu s₁ s₂ w₄ - ctVertexMu s₁ s₂ w₀) :
    False := by
  have hw₂_left : w₂.isLeft = false := by
    rw [type1Neighbor?_isLeft hw₂, hw₁, isLeft_type2Neighbor, hw₀]; rfl
  have hw₄_left : w₄.isLeft = true := by
    rw [type1Neighbor?_isLeft hw₄, hw₃, isLeft_type2Neighbor, hw₂_left]; rfl
  obtain ⟨_, hmu₄⟩ := left_same_stepDelta_rel hs₁ s₂ hw₀ hw₄_left hd₂
  obtain ⟨_, hmu₆'⟩ := right_same_stepDelta_rel hs₂ s₁ hw₂_left hw₆_left hd₃
  set q₁ := leftIndex w₄ - leftIndex w₀
  set q₂ := rightIndex w₆ - rightIndex w₂
  have hq₁_ne : q₁ ≠ 0 := by
    intro hq0
    have hmul0 : ctVertexMu s₁ s₂ w₄ - ctVertexMu s₁ s₂ w₀ = 0 := by rw [hmu₄, hq0, zero_mul]
    exact hne₀₄ (ctVertexMu_injOn_left s₁ s₂ (Set.mem_ofPred_eq.mpr hw₀)
      (Set.mem_ofPred_eq.mpr hw₄_left) (by linarith))
  have hq_eq : q₁ * (s₁.m₁ : ℤ) = q₂ * (s₂.m₁ : ℤ) := by linarith
  have hstep_t : ∀ t : ℕ, iterFwd s₁ s₂ (2 * t) w₀ = some (shiftLeft ((t : ℤ) * q₁) w₀) := by
    intro t; induction t with
    | zero => simp [shiftLeft]; cases w₀ <;> rfl
    | succ t ih =>
      have heq : 2 * (t + 1) = 2 * t + 1 + 1 := by ring
      rw [heq, iterFwd_succ, iterFwd_succ, ih, Option.bind_some]
      have h1 : fwd₂ s₁ s₂ (shiftLeft ((t : ℤ) * q₁) w₀) =
          some (shiftRight ((t : ℤ) * q₂) w₂) := by
        rw [fwd₂_def, type2Neighbor_shiftLeft, ← hw₁, type1Neighbor?_eq_some_iff]
        refine ⟨by simp [hw₁, hw₀, hw₂_left], ?_⟩
        rw [ctVertexMu_shiftLeft hs₁ s₂ (by simp [hw₁, hw₀]),
          ctVertexMu_shiftRight hs₂ s₁ hw₂_left, type1Neighbor?_ctVertexMu hw₂]
        have : (t : ℤ) * q₁ * (s₁.m₁ : ℤ) = (t : ℤ) * q₂ * (s₂.m₁ : ℤ) := by
          calc (t : ℤ) * q₁ * (s₁.m₁ : ℤ) = (t : ℤ) * (q₁ * (s₁.m₁ : ℤ)) := by ring
            _ = (t : ℤ) * (q₂ * (s₂.m₁ : ℤ)) := by rw [hq_eq]
            _ = (t : ℤ) * q₂ * (s₂.m₁ : ℤ) := by ring
        linarith
      rw [h1, Option.bind_some, fwd₂_def, type2Neighbor_shiftRight, ← hw₃,
        type1Neighbor?_eq_some_iff]
      refine ⟨by simp [hw₃, hw₂_left, hw₀], ?_⟩
      rw [ctVertexMu_shiftRight hs₂ s₁ (by simp [hw₃, hw₂_left]),
        ctVertexMu_shiftLeft hs₁ s₂ hw₀, type1Neighbor?_ctVertexMu hw₄]
      have : ((t + 1 : ℕ) : ℤ) * q₁ * (s₁.m₁ : ℤ) =
          (t : ℤ) * q₂ * (s₂.m₁ : ℤ) + q₁ * (s₁.m₁ : ℤ) := by
        calc ((t + 1 : ℕ) : ℤ) * q₁ * (s₁.m₁ : ℤ)
            = (t : ℤ) * (q₁ * (s₁.m₁ : ℤ)) + q₁ * (s₁.m₁ : ℤ) := by push_cast; ring
          _ = (t : ℤ) * (q₂ * (s₂.m₁ : ℤ)) + q₁ * (s₁.m₁ : ℤ) := by rw [hq_eq]
          _ = (t : ℤ) * q₂ * (s₂.m₁ : ℤ) + q₁ * (s₁.m₁ : ℤ) := by ring
      linarith
  let C := (ctGraph s₁ s₂).connectedComponentMk w₀
  have hmemC : ∀ t : ℕ, shiftLeft ((t : ℤ) * q₁) w₀ ∈ C.supp := by
    intro t; rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.sound (iterFwd_reachable (hstep_t t))).symm
  have hinj : Function.Injective (fun t : ℕ ↦ shiftLeft ((t : ℤ) * q₁) w₀) := by
    intro t₁ t₂ h
    exact Nat.cast_injective (mul_right_cancel₀ hq₁_ne (shiftLeft_left_inj hw₀ h))
  have hinf : C.supp.Infinite :=
    (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨t, rfl⟩; exact hmemC t)
  exact hinf (no_infinite_component_of_orderedHorizSpec hs₁ hs₂ C).1

private lemma eight_shift_inf_supp {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    {w₀ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₁₀ : CTVertex}
    (hw₀ : w₀.isLeft = true) (hw₁ : w₁ = type2Neighbor w₀)
    (hw₂ : type1Neighbor? s₁ s₂ w₁ = some w₂) (hw₃ : w₃ = type2Neighbor w₂)
    (hw₄ : type1Neighbor? s₁ s₂ w₃ = some w₄) (hw₅ : w₅ = type2Neighbor w₄)
    (hw₆ : type1Neighbor? s₁ s₂ w₅ = some w₆) (hw₇ : w₇ = type2Neighbor w₆)
    (hw₈ : type1Neighbor? s₁ s₂ w₇ = some w₈)
    (hne₀₈ : w₀ ≠ w₈)
    (hd₄ : stepDelta s₁ s₂ w₈ = stepDelta s₁ s₂ w₀)
    (hd₅ : stepDelta s₁ s₂ w₁₀ = stepDelta s₁ s₂ w₂)
    (hw₁₀_left : w₁₀.isLeft = false)
    (hmu₁₀ : ctVertexMu s₁ s₂ w₁₀ - ctVertexMu s₁ s₂ w₂ =
      ctVertexMu s₁ s₂ w₈ - ctVertexMu s₁ s₂ w₀) :
    False := by
  have hw₂_left : w₂.isLeft = false := by
    rw [type1Neighbor?_isLeft hw₂, hw₁, isLeft_type2Neighbor, hw₀]; rfl
  have hw₄_left : w₄.isLeft = true := by
    rw [type1Neighbor?_isLeft hw₄, hw₃, isLeft_type2Neighbor, hw₂_left]; rfl
  have hw₆_left : w₆.isLeft = false := by
    rw [type1Neighbor?_isLeft hw₆, hw₅, isLeft_type2Neighbor, hw₄_left]; rfl
  have hw₈_left : w₈.isLeft = true := by
    rw [type1Neighbor?_isLeft hw₈, hw₇, isLeft_type2Neighbor, hw₆_left]; rfl
  obtain ⟨_, hmu₈⟩ := left_same_stepDelta_rel hs₁ s₂ hw₀ hw₈_left hd₄
  obtain ⟨_, hmu₁₀'⟩ := right_same_stepDelta_rel hs₂ s₁ hw₂_left hw₁₀_left hd₅
  set q₁ := leftIndex w₈ - leftIndex w₀
  set q₂ := rightIndex w₁₀ - rightIndex w₂
  have hq₁_ne : q₁ ≠ 0 := by
    intro hq0
    have hmul0 : ctVertexMu s₁ s₂ w₈ - ctVertexMu s₁ s₂ w₀ = 0 := by rw [hmu₈, hq0, zero_mul]
    exact hne₀₈ (ctVertexMu_injOn_left s₁ s₂ (Set.mem_ofPred_eq.mpr hw₀)
      (Set.mem_ofPred_eq.mpr hw₈_left) (by linarith))
  have hq_eq : q₁ * (s₁.m₁ : ℤ) = q₂ * (s₂.m₁ : ℤ) := by linarith
  have hstep_t : ∀ t : ℕ, iterFwd s₁ s₂ (4 * t) w₀ = some (shiftLeft ((t : ℤ) * q₁) w₀) := by
    intro t; induction t with
    | zero => simp [shiftLeft]; cases w₀ <;> rfl
    | succ t ih =>
      have heq : 4 * (t + 1) = 4 * t + 1 + 1 + 1 + 1 := by ring
      rw [heq, iterFwd_succ, iterFwd_succ, iterFwd_succ, iterFwd_succ, ih, Option.bind_some]
      have htq : (t : ℤ) * q₁ * (s₁.m₁ : ℤ) = (t : ℤ) * q₂ * (s₂.m₁ : ℤ) := by
        calc (t : ℤ) * q₁ * (s₁.m₁ : ℤ) = (t : ℤ) * (q₁ * (s₁.m₁ : ℤ)) := by ring
          _ = (t : ℤ) * (q₂ * (s₂.m₁ : ℤ)) := by rw [hq_eq]
          _ = (t : ℤ) * q₂ * (s₂.m₁ : ℤ) := by ring
      have h1 : fwd₂ s₁ s₂ (shiftLeft ((t : ℤ) * q₁) w₀) =
          some (shiftRight ((t : ℤ) * q₂) w₂) := by
        rw [fwd₂_def, type2Neighbor_shiftLeft, ← hw₁, type1Neighbor?_eq_some_iff]
        refine ⟨by simp [hw₁, hw₀, hw₂_left], ?_⟩
        rw [ctVertexMu_shiftLeft hs₁ s₂ (by simp [hw₁, hw₀]),
          ctVertexMu_shiftRight hs₂ s₁ hw₂_left, type1Neighbor?_ctVertexMu hw₂]
        linarith
      have h2 : fwd₂ s₁ s₂ (shiftRight ((t : ℤ) * q₂) w₂) =
          some (shiftLeft ((t : ℤ) * q₁) w₄) := by
        rw [fwd₂_def, type2Neighbor_shiftRight, ← hw₃, type1Neighbor?_eq_some_iff]
        refine ⟨by simp [hw₃, hw₂_left, hw₄_left], ?_⟩
        rw [ctVertexMu_shiftRight hs₂ s₁ (by simp [hw₃, hw₂_left]),
          ctVertexMu_shiftLeft hs₁ s₂ hw₄_left, type1Neighbor?_ctVertexMu hw₄]
        linarith
      have h3 : fwd₂ s₁ s₂ (shiftLeft ((t : ℤ) * q₁) w₄) =
          some (shiftRight ((t : ℤ) * q₂) w₆) := by
        rw [fwd₂_def, type2Neighbor_shiftLeft, ← hw₅, type1Neighbor?_eq_some_iff]
        refine ⟨by simp [hw₅, hw₄_left, hw₆_left], ?_⟩
        rw [ctVertexMu_shiftLeft hs₁ s₂ (by simp [hw₅, hw₄_left]),
          ctVertexMu_shiftRight hs₂ s₁ hw₆_left, type1Neighbor?_ctVertexMu hw₆]
        linarith
      have h4 : fwd₂ s₁ s₂ (shiftRight ((t : ℤ) * q₂) w₆) =
          some (shiftLeft (((t + 1 : ℕ) : ℤ) * q₁) w₀) := by
        rw [fwd₂_def, type2Neighbor_shiftRight, ← hw₇, type1Neighbor?_eq_some_iff]
        refine ⟨by simp [hw₇, hw₆_left, hw₀], ?_⟩
        rw [ctVertexMu_shiftRight hs₂ s₁ (by simp [hw₇, hw₆_left]),
          ctVertexMu_shiftLeft hs₁ s₂ hw₀, type1Neighbor?_ctVertexMu hw₈]
        have : ((t + 1 : ℕ) : ℤ) * q₁ * (s₁.m₁ : ℤ) =
            (t : ℤ) * q₂ * (s₂.m₁ : ℤ) + q₁ * (s₁.m₁ : ℤ) := by
          calc ((t + 1 : ℕ) : ℤ) * q₁ * (s₁.m₁ : ℤ)
              = (t : ℤ) * (q₁ * (s₁.m₁ : ℤ)) + q₁ * (s₁.m₁ : ℤ) := by push_cast; ring
            _ = (t : ℤ) * (q₂ * (s₂.m₁ : ℤ)) + q₁ * (s₁.m₁ : ℤ) := by rw [hq_eq]
            _ = (t : ℤ) * q₂ * (s₂.m₁ : ℤ) + q₁ * (s₁.m₁ : ℤ) := by ring
        linarith
      rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4]
  let C := (ctGraph s₁ s₂).connectedComponentMk w₀
  have hmemC : ∀ t : ℕ, shiftLeft ((t : ℤ) * q₁) w₀ ∈ C.supp := by
    intro t; rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.sound (iterFwd_reachable (hstep_t t))).symm
  have hinj : Function.Injective (fun t : ℕ ↦ shiftLeft ((t : ℤ) * q₁) w₀) := by
    intro t₁ t₂ h
    exact Nat.cast_injective (mul_right_cancel₀ hq₁_ne (shiftLeft_left_inj hw₀ h))
  have hinf : C.supp.Infinite :=
    (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨t, rfl⟩; exact hmemC t)
  exact hinf (no_infinite_component_of_orderedHorizSpec hs₁ hs₂ C).1

private lemma abs_ge_of_dvd_int {m x : ℤ} (hm : 0 < m) (hx : x ≠ 0) (hdvd : m ∣ x) : m ≤ |x| := by
  obtain ⟨q, rfl⟩ := hdvd
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rw [abs_of_neg (mul_neg_of_pos_of_neg hm hq)]
    nlinarith
  · exact absurd (mul_zero m) hx
  · rw [abs_of_pos (mul_pos hm hq)]
    nlinarith

/-- **Key 8-Walk Dichotomy (Left-Starting)**: in any left-starting 8-vertex alternating walk
`w₀ - w₁ = w₂ - w₃ = w₄ - w₅ = w₆ - w₇` with `w₀ ≠ w₄`, either:
(A) `stepDelta w₄ = -stepDelta w₀`, `stepDelta w₆ = stepDelta w₂`, and
    `type1Neighbor? w₇ ≠ none`, or
(B) `stepDelta w₄ = stepDelta w₀`, `stepDelta w₆ = -stepDelta w₂`, and
    `type1Neighbor? w₀ ≠ none`. -/
private lemma eight_walk_left_dichotomy
    {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    {w₀ w₁ w₂ w₃ w₄ w₅ w₆ w₇ : CTVertex}
    (hw₀ : w₀.isLeft = true) (hw₁ : w₁ = type2Neighbor w₀)
    (hw₂ : type1Neighbor? s₁ s₂ w₁ = some w₂) (hw₃ : w₃ = type2Neighbor w₂)
    (hw₄ : type1Neighbor? s₁ s₂ w₃ = some w₄) (hw₅ : w₅ = type2Neighbor w₄)
    (hw₆ : type1Neighbor? s₁ s₂ w₅ = some w₆) (hw₇ : w₇ = type2Neighbor w₆)
    (hne₀₄ : w₀ ≠ w₄) :
    (stepDelta s₁ s₂ w₄ = -stepDelta s₁ s₂ w₀ ∧
     stepDelta s₁ s₂ w₆ = stepDelta s₁ s₂ w₂ ∧
     type1Neighbor? s₁ s₂ w₇ ≠ none) ∨
    (stepDelta s₁ s₂ w₄ = stepDelta s₁ s₂ w₀ ∧
     stepDelta s₁ s₂ w₆ = -stepDelta s₁ s₂ w₂ ∧
     type1Neighbor? s₁ s₂ w₀ ≠ none) := by
  have hw₂_left : w₂.isLeft = false := by
    rw [type1Neighbor?_isLeft hw₂, hw₁, isLeft_type2Neighbor, hw₀]; rfl
  have hw₄_left : w₄.isLeft = true := by
    rw [type1Neighbor?_isLeft hw₄, hw₃, isLeft_type2Neighbor, hw₂_left]; rfl
  have hw₆_left : w₆.isLeft = false := by
    rw [type1Neighbor?_isLeft hw₆, hw₅, isLeft_type2Neighbor, hw₄_left]; rfl
  have hw₇_left : w₇.isLeft = false := by rw [hw₇, isLeft_type2Neighbor, hw₆_left]
  set Δ₀ := stepDelta s₁ s₂ w₀
  set Δ₁ := stepDelta s₁ s₂ w₂
  set Δ₂ := stepDelta s₁ s₂ w₄
  set Δ₃ := stepDelta s₁ s₂ w₆
  have hstep₀ : ctVertexMu s₁ s₂ w₂ - ctVertexMu s₁ s₂ w₀ = Δ₀ := by
    rw [← type1Neighbor?_ctVertexMu hw₂, hw₁]; rfl
  have hstep₁ : ctVertexMu s₁ s₂ w₄ - ctVertexMu s₁ s₂ w₂ = Δ₁ := by
    rw [← type1Neighbor?_ctVertexMu hw₄, hw₃]; rfl
  have hstep₂ : ctVertexMu s₁ s₂ w₆ - ctVertexMu s₁ s₂ w₄ = Δ₂ := by
    rw [← type1Neighbor?_ctVertexMu hw₆, hw₅]; rfl
  have hstep₃ : ctVertexMu s₁ s₂ w₇ - ctVertexMu s₁ s₂ w₆ = Δ₃ := by rw [hw₇]; rfl
  have hΔ₀_c := stepDelta_left_cases hs₁ s₂ hw₀
  have hΔ₁_c := stepDelta_right_cases hs₂ s₁ hw₂_left
  have hΔ₂_c := stepDelta_left_cases hs₁ s₂ hw₄_left
  have hΔ₃_c := stepDelta_right_cases hs₂ s₁ hw₆_left
  have ⟨hm₁_eq, hr₁₀, hr₁₂, hr₂m⟩ := hs₁
  have ⟨hm₂_eq, hr₃₀, hr₃₄, hr₄m⟩ := hs₂
  have hd₂_or : Δ₂ = Δ₀ ∨ Δ₂ = -Δ₀ := by
    rcases hΔ₀_c with h0 | h0 <;> rcases hΔ₂_c with h2 | h2 <;> [left; right; right; left] <;> omega
  have hd₃_or : Δ₃ = Δ₁ ∨ Δ₃ = -Δ₁ := by
    rcases hΔ₁_c with h1 | h1 <;> rcases hΔ₃_c with h3 | h3 <;> [left; right; right; left] <;> omega
  rcases hd₂_or with hd₂ | hd₂
  · rcases hd₃_or with hd₃ | hd₃
    · exfalso
      exact zigzag_inf_supp hs₁ hs₂ hw₀ hw₁ hw₂ hw₃ hw₄ hne₀₄ hd₂ hd₃ hw₆_left (by linarith)
    · obtain ⟨q, hq⟩ := right_opp_stepDelta_dvd hs₂ s₁ hw₂_left hw₆_left hd₃
      have hq_eq : q * (s₂.m₁ : ℤ) = Δ₀ := by linarith
      have hmu₀ : ctVertexMu s₁ s₂ w₀ = ctVertexMu s₁ s₂ (shiftRight (-q) w₂) := by
        rw [ctVertexMu_shiftRight hs₂ s₁ hw₂_left]
        have : (-q) * (s₂.m₁ : ℤ) = -Δ₀ := by linarith
        linarith
      have ht1 : type1Neighbor? s₁ s₂ w₀ = some (shiftRight (-q) w₂) :=
        type1Neighbor?_eq_some_of_ctVertexMu_eq
          (fun h ↦ by have hL := congrArg CTVertex.isLeft h; simp [hw₀, hw₂_left] at hL) hmu₀
      exact Or.inr ⟨hd₂, hd₃, by rw [ht1]; simp⟩
  · rcases hd₃_or with hd₃ | hd₃
    · obtain ⟨q, hq⟩ := left_opp_stepDelta_dvd hs₁ s₂ hw₀ hw₄_left hd₂
      have hq_eq : q * (s₁.m₁ : ℤ) = Δ₁ := by linarith
      have hmu₇ : ctVertexMu s₁ s₂ w₇ = ctVertexMu s₁ s₂ (shiftLeft (2 * q) w₀) := by
        rw [ctVertexMu_shiftLeft hs₁ s₂ hw₀]
        have : 2 * q * (s₁.m₁ : ℤ) = 2 * Δ₁ := by linarith
        linarith
      have ht1 : type1Neighbor? s₁ s₂ w₇ = some (shiftLeft (2 * q) w₀) :=
        type1Neighbor?_eq_some_of_ctVertexMu_eq
          (fun h ↦ by have hL := congrArg CTVertex.isLeft h; simp [hw₇_left, hw₀] at hL) hmu₇
      exact Or.inl ⟨hd₂, hd₃, by rw [ht1]; simp⟩
    · exfalso
      obtain ⟨q₁, hq₁⟩ := left_opp_stepDelta_dvd hs₁ s₂ hw₀ hw₄_left hd₂
      obtain ⟨q₂, hq₂⟩ := right_opp_stepDelta_dvd hs₂ s₁ hw₂_left hw₆_left hd₃
      have hdiv₁ : (s₁.m₁ : ℤ) ∣ Δ₁ := ⟨q₁, by linarith⟩
      have hdiv₂ : (s₂.m₁ : ℤ) ∣ Δ₂ := ⟨q₂, by linarith⟩
      have hle₁ := abs_ge_of_dvd_int (by omega) (by rcases hΔ₁_c with h | h <;> omega) hdiv₁
      have hle₂ := abs_ge_of_dvd_int (by omega) (by rcases hΔ₂_c with h | h <;> omega) hdiv₂
      dsimp only [Δ₁] at hle₁; dsimp only [Δ₂] at hle₂
      rcases hΔ₁_c with h1 | h1 <;> rw [h1] at hle₁ <;> try simp only [abs_neg] at hle₁
      all_goals
        rw [abs_of_pos (by omega)] at hle₁
        rcases hΔ₂_c with h2 | h2 <;> rw [h2] at hle₂ <;> try simp only [abs_neg] at hle₂
        all_goals rw [abs_of_pos (by omega)] at hle₂; linarith

/-- Dual right-starting 8-walk dichotomy obtained via `CTVertex.swap`. -/
private lemma eight_walk_right_dichotomy
    {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    {w₀ w₁ w₂ w₃ w₄ w₅ w₆ w₇ : CTVertex}
    (hw₀ : w₀.isLeft = false) (hw₁ : w₁ = type2Neighbor w₀)
    (hw₂ : type1Neighbor? s₁ s₂ w₁ = some w₂) (hw₃ : w₃ = type2Neighbor w₂)
    (hw₄ : type1Neighbor? s₁ s₂ w₃ = some w₄) (hw₅ : w₅ = type2Neighbor w₄)
    (hw₆ : type1Neighbor? s₁ s₂ w₅ = some w₆) (hw₇ : w₇ = type2Neighbor w₆)
    (hne₀₄ : w₀ ≠ w₄) :
    (stepDelta s₁ s₂ w₄ = -stepDelta s₁ s₂ w₀ ∧
     stepDelta s₁ s₂ w₆ = stepDelta s₁ s₂ w₂ ∧
     type1Neighbor? s₁ s₂ w₇ ≠ none) ∨
    (stepDelta s₁ s₂ w₄ = stepDelta s₁ s₂ w₀ ∧
     stepDelta s₁ s₂ w₆ = -stepDelta s₁ s₂ w₂ ∧
     type1Neighbor? s₁ s₂ w₀ ≠ none) := by
  have h := eight_walk_left_dichotomy hs₂ hs₁
    (w₀ := w₀.swap) (w₁ := w₁.swap) (w₂ := w₂.swap) (w₃ := w₃.swap)
    (w₄ := w₄.swap) (w₅ := w₅.swap) (w₆ := w₆.swap) (w₇ := w₇.swap)
    (by simp [hw₀])
    (by rw [hw₁, type2Neighbor_swap])
    (by simp [type1Neighbor?_swap, hw₂])
    (by rw [hw₃, type2Neighbor_swap])
    (by simp [type1Neighbor?_swap, hw₄])
    (by rw [hw₅, type2Neighbor_swap])
    (by simp [type1Neighbor?_swap, hw₆])
    (by rw [hw₇, type2Neighbor_swap])
    (fun heq ↦ hne₀₄ (CTVertex.swap_injective heq))
  simpa only [stepDelta_swap, type1Neighbor?_swap, ne_eq, Option.map_eq_none_iff] using h

/-- **Lemma 3 (`\ref{l3}`)**: for ordered horizontal specifications `s₁, s₂`, `ctGraph s₁ s₂`
contains no $8$-vertex zigzag subgraph
`a_{k₁} - b_{k₁} = c_{k₂} - d_{k₂} = a_{k₃} - b_{k₃} = c_{k₄} - d_{k₄}` (or symmetric). -/
theorem no_zigzag_subgraph_of_orderedHorizSpec
    {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    (k₁ k₂ k₃ k₄ : ℤ) :
    ¬ (ctType1Adj s₁ s₂ (.b k₁) (.c k₂) ∧
       ctType1Adj s₁ s₂ (.d k₂) (.a k₃) ∧
       ctType1Adj s₁ s₂ (.b k₃) (.c k₄)) := by
  rintro ⟨h₁, h₂, h₃⟩
  have hne₀₄ : (CTVertex.a k₁) ≠ .a k₃ := by
    intro heq; obtain rfl := CTVertex.a.inj heq
    have hlt₁ := hs₁.ctVertexMu_a_lt_b s₂ k₁
    have hlt₂ := hs₂.ctVertexMu_c_lt_d s₁ k₂
    have h1 := h₁.2; have h2 := h₂.2; linarith
  exact zigzag_inf_supp hs₁ hs₂ (w₀ := .a k₁) (w₁ := .b k₁) (w₂ := .c k₂)
    (w₃ := .d k₂) (w₄ := .a k₃) (w₆ := .c k₄) rfl rfl
    ((type1Neighbor?_eq_some_iff s₁ s₂ (.b k₁) (.c k₂)).mpr h₁)
    rfl ((type1Neighbor?_eq_some_iff s₁ s₂ (.d k₂) (.a k₃)).mpr h₂) hne₀₄
    (by simp only [stepDelta_a, ← hs₁.1]; ring)
    (by simp only [stepDelta_c, ← hs₂.1]; ring) rfl
    (by
      have h1 := h₁.2; have h3 := h₃.2
      simp only [ctVertexMu_a, ctVertexMu_b, ← hs₁.1] at h1 h3 ⊢; linarith)

/-- Symmetric counterpart of Lemma 3 (`\ref{l3}`) under planar reflection. -/
theorem no_zigzag_subgraph_symm_of_orderedHorizSpec
    {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    (k₁ k₂ k₃ k₄ : ℤ) :
    ¬ (ctType1Adj s₁ s₂ (.a k₁) (.d k₂) ∧
       ctType1Adj s₁ s₂ (.c k₂) (.b k₃) ∧
       ctType1Adj s₁ s₂ (.a k₃) (.d k₄)) := by
  rintro ⟨h₁, h₂, h₃⟩
  have hne₀₄ : (CTVertex.b k₁) ≠ .b k₃ := by
    intro heq; obtain rfl := CTVertex.b.inj heq
    have hlt₁ := hs₁.ctVertexMu_a_lt_b s₂ k₁
    have hlt₂ := hs₂.ctVertexMu_c_lt_d s₁ k₂
    have h1 := h₁.2; have h2 := h₂.2; linarith
  exact zigzag_inf_supp hs₁ hs₂ (w₀ := .b k₁) (w₁ := .a k₁) (w₂ := .d k₂)
    (w₃ := .c k₂) (w₄ := .b k₃) (w₆ := .d k₄) rfl rfl
    ((type1Neighbor?_eq_some_iff s₁ s₂ (.a k₁) (.d k₂)).mpr h₁)
    rfl ((type1Neighbor?_eq_some_iff s₁ s₂ (.c k₂) (.b k₃)).mpr h₂) hne₀₄
    (by simp only [stepDelta_b, ← hs₁.1]; ring)
    (by simp only [stepDelta_d, ← hs₂.1]; ring) rfl
    (by
      have h1 := h₁.2; have h3 := h₃.2
      simp only [ctVertexMu_a, ctVertexMu_b, ← hs₁.1] at h1 h3 ⊢; linarith)

/-! ### 3. Lemma 4: Every finite cycle is a 4-cycle (`l = 1`) -/

/-- **Lemma 4 (`\ref{l4}`)**: for ordered horizontal specifications `s₁, s₂`, every finite cycle
in `ctGraph s₁ s₂` has `l = 1` (i.e., has $4$ vertices). -/
theorem finiteCycle_length_eq_one_of_orderedHorizSpec
    {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {l : ℕ} {hl : 0 < l}
    (hcyc : IsFiniteCycleParam s₁ s₂ C l hl) : l = 1 := by
  by_contra hne1
  have hl2 : 2 ≤ l := by omega
  obtain ⟨f, hinj, _, hf0, hstep⟩ := hcyc
  have hev4 : ∀ j : ℕ, Even (4 * j) := fun j ↦ ⟨2 * j, by ring⟩
  have hodd4_1 : ∀ j : ℕ, ¬Even (4 * j + 1) := fun j ⟨r, hr⟩ ↦ by omega
  have hev4_2 : ∀ j : ℕ, Even (4 * j + 2) := fun j ↦ ⟨2 * j + 1, by ring⟩
  have hodd4_3 : ∀ j : ℕ, ¬Even (4 * j + 3) := fun j ⟨r, hr⟩ ↦ by omega
  have hisL4 : ∀ j (hj : 4 * j < 4 * l), (f ⟨4 * j, hj⟩).isLeft = true := by
    intro j hj; induction j with
    | zero => simpa using hf0
    | succ j ih =>
      have s0 := hstep ⟨4 * j, by omega⟩; simp only [hev4 j, ↓reduceIte] at s0
      have s1 := hstep ⟨4 * j + 1, by omega⟩; simp only [hodd4_1 j, ↓reduceIte] at s1
      have s2 := hstep ⟨4 * j + 2, by omega⟩; simp only [hev4_2 j, ↓reduceIte] at s2
      have s3 := hstep ⟨4 * j + 3, by omega⟩; simp only [hodd4_3 j, ↓reduceIte] at s3
      simp only [Nat.mod_eq_of_lt (show 4 * j + 1 < 4 * l by omega)] at s0 s1
      simp only [Nat.mod_eq_of_lt (show 4 * j + 2 < 4 * l by omega)] at s1 s2
      simp only [Nat.mod_eq_of_lt (show 4 * j + 3 < 4 * l by omega)] at s2 s3
      have hm4 : (4 * j + 3 + 1) % (4 * l) = 4 * (j + 1) := by
        rw [show 4 * j + 3 + 1 = 4 * (j + 1) by ring]; exact Nat.mod_eq_of_lt hj
      simp only [hm4] at s3
      rw [type1Neighbor?_isLeft s3, s2, isLeft_type2Neighbor, type1Neighbor?_isLeft s1,
        s0, isLeft_type2Neighbor, ih (by omega)]; simp
  let idx : Fin l → ℤ := fun j ↦ leftIndex (f ⟨4 * j.1, by have := j.isLt; omega⟩)
  obtain ⟨jm, _, hjm⟩ := Finset.exists_max_image Finset.univ idx ⟨⟨0, hl⟩, Finset.mem_univ _⟩
  let jprev : Fin l := ⟨(jm.1 + l - 1) % l, Nat.mod_lt _ hl⟩
  let jnext : Fin l := ⟨(jm.1 + 1) % l, Nat.mod_lt _ hl⟩
  have hprev_ne : jprev ≠ jm := by
    intro h; have h1 := congrArg Fin.val h; dsimp [jprev] at h1
    have hjm_lt := jm.isLt
    by_cases hjm0 : jm.1 = 0
    · rw [hjm0, zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [show jm.1 + l - 1 = l + (jm.1 - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hnext_ne : jnext ≠ jm := by
    intro h; have h1 := congrArg Fin.val h; dsimp [jnext] at h1
    have hjm_lt := jm.isLt
    by_cases hlt1 : jm.1 + 1 < l
    · rw [Nat.mod_eq_of_lt hlt1] at h1; omega
    · rw [show jm.1 + 1 = l by omega, Nat.mod_self] at h1; omega
  have hidx_ne : ∀ j₁ j₂ : Fin l, j₁ ≠ j₂ → idx j₁ ≠ idx j₂ := by
    intro j₁ j₂ hne heq
    have hL₁ := hisL4 j₁.1 (by have := j₁.isLt; omega)
    have hL₂ := hisL4 j₂.1 (by have := j₂.isLt; omega)
    have hne_v : f ⟨4 * j₁.1, by have := j₁.isLt; omega⟩ ≠
        f ⟨4 * j₂.1, by have := j₂.isLt; omega⟩ := fun h ↦
      hne (Fin.ext (by have h1 := Fin.ext_iff.mp (hinj h); dsimp at h1; omega))
    have hne_t2 : type2Neighbor (f ⟨4 * j₁.1, by have := j₁.isLt; omega⟩) ≠
        f ⟨4 * j₂.1, by have := j₂.isLt; omega⟩ := by
      have s0 := hstep ⟨4 * j₁.1, by have := j₁.isLt; omega⟩
      simp only [hev4 j₁.1, ↓reduceIte] at s0; rw [← s0]; intro h
      have h1 := Fin.ext_iff.mp (hinj h); dsimp at h1
      have hj1 := j₁.isLt; have hj2 := j₂.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    cases hv₁ : f ⟨4 * j₁.1, by have := j₁.isLt; omega⟩ <;>
      cases hv₂ : f ⟨4 * j₂.1, by have := j₂.isLt; omega⟩ <;> simp_all [idx]
  have hlt_prev : idx jprev < idx jm :=
    lt_of_le_of_ne (hjm jprev (Finset.mem_univ _)) (hidx_ne jprev jm hprev_ne)
  have hlt_next : idx jnext < idx jm :=
    lt_of_le_of_ne (hjm jnext (Finset.mem_univ _)) (hidx_ne jnext jm hnext_ne)
  set k := idx jm
  have hjm_lt := jm.isLt; have hjprev_lt := jprev.isLt; have hjnext_lt := jnext.isLt
  let u₀ := f ⟨4 * jm.1, by omega⟩; let u₁ := f ⟨4 * jm.1 + 1, by omega⟩
  let w_out := f ⟨4 * jm.1 + 2, by omega⟩; let v_out := f ⟨4 * jm.1 + 3, by omega⟩
  let u_next := f ⟨4 * jnext.1, by omega⟩; let u_prev := f ⟨4 * jprev.1, by omega⟩
  let u_prev1 := f ⟨4 * jprev.1 + 1, by omega⟩; let v_in := f ⟨4 * jprev.1 + 2, by omega⟩
  let w_in := f ⟨4 * jprev.1 + 3, by omega⟩
  have hu₀_L : u₀.isLeft = true := hisL4 jm.1 (by omega)
  have hu₁_eq : u₁ = type2Neighbor u₀ := by
    have s := hstep ⟨4 * jm.1, by omega⟩; simp only [hev4 jm.1, ↓reduceIte] at s
    simpa [u₁, u₀, Nat.mod_eq_of_lt (show 4 * jm.1 + 1 < 4 * l by omega)] using s
  have hw_out_t1 : type1Neighbor? s₁ s₂ u₁ = some w_out := by
    have s := hstep ⟨4 * jm.1 + 1, by omega⟩; simp only [hodd4_1 jm.1, ↓reduceIte] at s
    simpa [u₁, w_out, Nat.mod_eq_of_lt (show 4 * jm.1 + 1 + 1 < 4 * l by omega)] using s
  have hv_out_eq : v_out = type2Neighbor w_out := by
    have s := hstep ⟨4 * jm.1 + 2, by omega⟩; simp only [hev4_2 jm.1, ↓reduceIte] at s
    simpa [v_out, w_out, Nat.mod_eq_of_lt (show 4 * jm.1 + 2 + 1 < 4 * l by omega)] using s
  have hu_next_t1 : type1Neighbor? s₁ s₂ v_out = some u_next := by
    have s := hstep ⟨4 * jm.1 + 3, by omega⟩; simp only [hodd4_3 jm.1, ↓reduceIte] at s
    have hmod : (4 * jm.1 + 3 + 1) % (4 * l) = 4 * jnext.1 := by
      rw [show 4 * jm.1 + 3 + 1 = 4 * (jm.1 + 1) by ring, Nat.mul_mod_mul_left]
    simpa [v_out, u_next, hmod] using s
  have hu_prev_L : u_prev.isLeft = true := hisL4 jprev.1 (by omega)
  have hu_prev1_eq : u_prev1 = type2Neighbor u_prev := by
    have s := hstep ⟨4 * jprev.1, by omega⟩; simp only [hev4 jprev.1, ↓reduceIte] at s
    simpa [u_prev1, u_prev, Nat.mod_eq_of_lt (show 4 * jprev.1 + 1 < 4 * l by omega)] using s
  have hv_in_t1 : type1Neighbor? s₁ s₂ u_prev1 = some v_in := by
    have s := hstep ⟨4 * jprev.1 + 1, by omega⟩; simp only [hodd4_1 jprev.1, ↓reduceIte] at s
    simpa [u_prev1, v_in, Nat.mod_eq_of_lt (show 4 * jprev.1 + 1 + 1 < 4 * l by omega)] using s
  have hw_in_eq : w_in = type2Neighbor v_in := by
    have s := hstep ⟨4 * jprev.1 + 2, by omega⟩; simp only [hev4_2 jprev.1, ↓reduceIte] at s
    simpa [w_in, v_in, Nat.mod_eq_of_lt (show 4 * jprev.1 + 2 + 1 < 4 * l by omega)] using s
  have hu₀_in_t1 : type1Neighbor? s₁ s₂ w_in = some u₀ := by
    have s := hstep ⟨4 * jprev.1 + 3, by omega⟩; simp only [hodd4_3 jprev.1, ↓reduceIte] at s
    have hmod : (4 * jprev.1 + 3 + 1) % (4 * l) = 4 * jm.1 := by
      rw [show 4 * jprev.1 + 3 + 1 = 4 * (jprev.1 + 1) by ring, Nat.mul_mod_mul_left]
      dsimp [jprev]; rw [Nat.mod_add_mod, show jm.1 + l - 1 + 1 = jm.1 + l by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hjm_lt]
    simpa [w_in, u₀, hmod] using s
  have hw_out_R : w_out.isLeft = false := by
    rw [type1Neighbor?_isLeft hw_out_t1, hu₁_eq, isLeft_type2Neighbor, hu₀_L]; rfl
  have hv_in_R : v_in.isLeft = false := by
    rw [type1Neighbor?_isLeft hv_in_t1, hu_prev1_eq, isLeft_type2Neighbor, hu_prev_L]; rfl
  have h_out_lt : ctVertexMu s₁ s₂ v_out < ctVertexMu s₁ s₂ (.a k) := by
    rw [type1Neighbor?_ctVertexMu hu_next_t1]
    exact leftIndex_lt_imp_ctVertexMu_lt hs₁ (hisL4 jnext.1 (by omega)) rfl hlt_next
  have h_in_lt : ctVertexMu s₁ s₂ v_in < ctVertexMu s₁ s₂ (.a k) := by
    rw [← type1Neighbor?_ctVertexMu hv_in_t1]
    exact leftIndex_lt_imp_ctVertexMu_lt hs₁ (by simp [hu_prev1_eq, hu_prev_L]) rfl
      (by simpa [hu_prev1_eq] using hlt_prev)
  have h_out_cd : ∃ s_out : ℤ, v_out = .c s_out ∧ w_out = .d s_out := by
    cases hw_out_val : w_out with
    | c s =>
      have : ctVertexMu s₁ s₂ w_out < ctVertexMu s₁ s₂ v_out := by
        rw [hv_out_eq, hw_out_val, type2Neighbor_c]; exact hs₂.ctVertexMu_c_lt_d s₁ s
      have h_a_le : ctVertexMu s₁ s₂ (.a k) ≤ ctVertexMu s₁ s₂ w_out := by
        rw [← type1Neighbor?_ctVertexMu hw_out_t1]
        cases hu₀_v : u₀ with
        | a k' =>
          have hk' : k' = k := by simp [k, idx, u₀, hu₀_v]
          subst hk'; rw [hu₁_eq, hu₀_v, type2Neighbor_a]; exact (hs₁.ctVertexMu_a_lt_b s₂ k).le
        | b k' =>
          have hk' : k' = k := by simp [k, idx, u₀, hu₀_v]
          subst hk'; rw [hu₁_eq, hu₀_v, type2Neighbor_b]
        | c | d => simp [hu₀_v] at hu₀_L
      linarith
    | d s => exact ⟨s, by simp [hv_out_eq, hw_out_val], rfl⟩
    | a | b => simp [hw_out_val] at hw_out_R
  have h_in_cd : ∃ s_in : ℤ, v_in = .c s_in ∧ w_in = .d s_in := by
    cases hv_in_val : v_in with
    | c s => exact ⟨s, rfl, by simp [hw_in_eq, hv_in_val]⟩
    | d s =>
      have : ctVertexMu s₁ s₂ w_in < ctVertexMu s₁ s₂ v_in := by
        rw [hw_in_eq, hv_in_val, type2Neighbor_d]; exact hs₂.ctVertexMu_c_lt_d s₁ s
      have h_a_le : ctVertexMu s₁ s₂ (.a k) ≤ ctVertexMu s₁ s₂ w_in := by
        rw [type1Neighbor?_ctVertexMu hu₀_in_t1]
        cases hu₀_v : u₀ with
        | a k' =>
          have hk' : k' = k := by simp [k, idx, u₀, hu₀_v]
          subst hk'; exact le_rfl
        | b k' =>
          have hk' : k' = k := by simp [k, idx, u₀, hu₀_v]
          subst hk'; exact (hs₁.ctVertexMu_a_lt_b s₂ k).le
        | c | d => simp [hu₀_v] at hu₀_L
      linarith
    | a | b => simp [hv_in_val] at hv_in_R
  rcases h_out_cd with ⟨s_out, hv_out_c, hw_out_d⟩
  rcases h_in_cd with ⟨s_in, hv_in_c, hw_in_d⟩
  cases hu₀_val : u₀ with
  | a k' =>
    have hk' : k' = k := by simp [k, idx, u₀, hu₀_val]
    subst hk'
    have hak_t1 : type1Neighbor? s₁ s₂ (.a k) ≠ none := by
      have h1 := (type1Neighbor?_symm s₁ s₂ w_in (.a k)).mp (hu₀_val ▸ hu₀_in_t1)
      rw [h1]; simp
    have hmu_d : ctVertexMu s₁ s₂ (.d s_out) = ctVertexMu s₁ s₂ (.b k) := by
      rw [← hw_out_d, ← type1Neighbor?_ctVertexMu hw_out_t1, hu₁_eq, hu₀_val, type2Neighbor_a]
    exact hak_t1 (type1Neighbor?_eq_none_of_between_right hs₂ (u := .a k) rfl s_out
      (hv_out_c ▸ h_out_lt) (hmu_d ▸ hs₁.ctVertexMu_a_lt_b s₂ k))
  | b k' =>
    have hk' : k' = k := by simp [k, idx, u₀, hu₀_val]
    subst hk'
    have hak_t1 : type1Neighbor? s₁ s₂ (.a k) ≠ none := by
      have hu₁_a : u₁ = .a k := by simp [u₁, hu₁_eq, hu₀_val]
      rw [← hu₁_a, hw_out_t1]; simp
    have hmu_d : ctVertexMu s₁ s₂ (.d s_in) = ctVertexMu s₁ s₂ (.b k) := by
      rw [← hw_in_d, type1Neighbor?_ctVertexMu hu₀_in_t1, hu₀_val]
    exact hak_t1 (type1Neighbor?_eq_none_of_between_right hs₂ (u := .a k) rfl s_in
      (hv_in_c ▸ h_in_lt) (hmu_d ▸ hs₁.ctVertexMu_a_lt_b s₂ k))
  | c | d => simp [hu₀_val] at hu₀_L

/-! ### 4. Lemma 5: Exclusion of 8-vertex paths and path-length upper bound (`N ≤ 10`) -/

/-- **Lemma 5 (`\ref{l5}`)**: for ordered horizontal specifications `s₁, s₂`, `ctGraph s₁ s₂` has
no $8$-vertex finite path connected component. -/
theorem no_eight_path_component_of_orderedHorizSpec
    {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    ¬ IsFinitePathParam s₁ s₂ C 8 (by decide) := by
  rintro ⟨f, hinj, _, hf0_none, hf7_none, h4, hstep⟩
  have hf0_L : (f ⟨0, by omega⟩).isLeft = true := h4 ⟨2, rfl⟩
  have s0 := hstep 0 (by omega); simp only [Even.zero, ↓reduceIte] at s0
  have s1 := hstep 1 (by omega); simp only [Nat.not_even_one, ↓reduceIte] at s1
  have s2 := hstep 2 (by omega); simp only [show Even 2 by decide, ↓reduceIte] at s2
  have s3 := hstep 3 (by omega); simp only [show ¬Even 3 by decide, ↓reduceIte] at s3
  have s4 := hstep 4 (by omega); simp only [show Even 4 by decide, ↓reduceIte] at s4
  have s5 := hstep 5 (by omega); simp only [show ¬Even 5 by decide, ↓reduceIte] at s5
  have s6 := hstep 6 (by omega); simp only [show Even 6 by decide, ↓reduceIte] at s6
  have hne04 : f ⟨0, by omega⟩ ≠ f ⟨4, by omega⟩ := fun h ↦ by
    have h1 := Fin.ext_iff.mp (hinj h); dsimp at h1; omega
  rcases eight_walk_left_dichotomy hs₁ hs₂ hf0_L s0 s1 s2 s3 s4 s5 s6 hne04 with
    ⟨_, _, ht1_7⟩ | ⟨_, _, ht1_0⟩
  · exact ht1_7 hf7_none
  · exact ht1_0 hf0_none

private lemma no_large_finitePath_of_orderedHorizSpec
    {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {N : ℕ} {hN : 2 ≤ N ∧ Even N}
    (hpath : IsFinitePathParam s₁ s₂ C N hN) (h12 : 12 ≤ N) : False := by
  obtain ⟨f, hinj, _, _, _, h4, hstep⟩ := hpath
  have hex_left : ∃ w : Fin 12 → CTVertex, Function.Injective w ∧ (w ⟨0, by omega⟩).isLeft = true ∧
      ∀ (i : ℕ) (hi : i + 1 < 12),
        if Even i then w ⟨i + 1, hi⟩ = type2Neighbor (w ⟨i, by omega⟩)
        else type1Neighbor? s₁ s₂ (w ⟨i, by omega⟩) = some (w ⟨i + 1, hi⟩) := by
    by_cases h0_L : (f ⟨0, by omega⟩).isLeft = true
    · exact ⟨fun i ↦ f ⟨i.1, by omega⟩,
        fun i j hij ↦ Fin.ext (by have := Fin.ext_iff.mp (hinj hij); dsimp at this; omega),
        h0_L, fun i hi ↦ hstep i (by omega)⟩
    · have h0_F : (f ⟨0, by omega⟩).isLeft = false := Bool.eq_false_iff.mpr h0_L
      have hnot4 : ¬(4 ∣ N) := fun hd ↦ h0_L (h4 hd)
      have hN14 : 14 ≤ N := by obtain ⟨k, hk⟩ := hN.2; omega
      have hs0 := hstep 0 (by omega); simp only [Even.zero, ↓reduceIte] at hs0
      have hs1 := hstep 1 (by omega); simp only [Nat.not_even_one, ↓reduceIte] at hs1
      have hf2_L : (f ⟨2, by omega⟩).isLeft = true := by
        rw [type1Neighbor?_isLeft hs1, hs0, isLeft_type2Neighbor, h0_F]; rfl
      refine ⟨fun i ↦ f ⟨i.1 + 2, by omega⟩,
        fun i j hij ↦ Fin.ext (by have := Fin.ext_iff.mp (hinj hij); dsimp at this; omega),
        hf2_L, fun i hi ↦ ?_⟩
      have hst := hstep (i + 2) (by omega)
      have hev : Even i ↔ Even (i + 2) :=
        ⟨fun ⟨r, hr⟩ ↦ ⟨r + 1, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r - 1, by omega⟩⟩
      by_cases he : Even i
      · have he2 := hev.mp he; simp only [he, he2, ↓reduceIte] at hst ⊢; exact hst
      · have he2 : ¬Even (i + 2) := fun h ↦ he (hev.mpr h)
        simp only [he, he2, ↓reduceIte] at hst ⊢; exact hst
  rcases hex_left with ⟨w, hwinj, hw0, hwstep⟩
  have s0 : w ⟨1, by omega⟩ = type2Neighbor (w ⟨0, by omega⟩) := by
    have := hwstep 0 (by omega); simpa only [Even.zero, ↓reduceIte] using this
  have s1 : type1Neighbor? s₁ s₂ (w ⟨1, by omega⟩) = some (w ⟨2, by omega⟩) := by
    have := hwstep 1 (by omega); simpa only [Nat.not_even_one, ↓reduceIte] using this
  have s2 : w ⟨3, by omega⟩ = type2Neighbor (w ⟨2, by omega⟩) := by
    have := hwstep 2 (by omega); simpa only [show Even 2 by decide, ↓reduceIte] using this
  have s3 : type1Neighbor? s₁ s₂ (w ⟨3, by omega⟩) = some (w ⟨4, by omega⟩) := by
    have := hwstep 3 (by omega); simpa only [show ¬Even 3 by decide, ↓reduceIte] using this
  have s4 : w ⟨5, by omega⟩ = type2Neighbor (w ⟨4, by omega⟩) := by
    have := hwstep 4 (by omega); simpa only [show Even 4 by decide, ↓reduceIte] using this
  have s5 : type1Neighbor? s₁ s₂ (w ⟨5, by omega⟩) = some (w ⟨6, by omega⟩) := by
    have := hwstep 5 (by omega); simpa only [show ¬Even 5 by decide, ↓reduceIte] using this
  have s6 : w ⟨7, by omega⟩ = type2Neighbor (w ⟨6, by omega⟩) := by
    have := hwstep 6 (by omega); simpa only [show Even 6 by decide, ↓reduceIte] using this
  have s7 : type1Neighbor? s₁ s₂ (w ⟨7, by omega⟩) = some (w ⟨8, by omega⟩) := by
    have := hwstep 7 (by omega); simpa only [show ¬Even 7 by decide, ↓reduceIte] using this
  have s8 : w ⟨9, by omega⟩ = type2Neighbor (w ⟨8, by omega⟩) := by
    have := hwstep 8 (by omega); simpa only [show Even 8 by decide, ↓reduceIte] using this
  have s9 : type1Neighbor? s₁ s₂ (w ⟨9, by omega⟩) = some (w ⟨10, by omega⟩) := by
    have := hwstep 9 (by omega); simpa only [show ¬Even 9 by decide, ↓reduceIte] using this
  have s10 : w ⟨11, by omega⟩ = type2Neighbor (w ⟨10, by omega⟩) := by
    have := hwstep 10 (by omega); simpa only [show Even 10 by decide, ↓reduceIte] using this
  have hw2_L : (w ⟨2, by omega⟩).isLeft = false := by
    rw [type1Neighbor?_isLeft s1, s0, isLeft_type2Neighbor, hw0]; rfl
  have hw4_L : (w ⟨4, by omega⟩).isLeft = true := by
    rw [type1Neighbor?_isLeft s3, s2, isLeft_type2Neighbor, hw2_L]; rfl
  have hw6_L : (w ⟨6, by omega⟩).isLeft = false := by
    rw [type1Neighbor?_isLeft s5, s4, isLeft_type2Neighbor, hw4_L]; rfl
  have hw8_L : (w ⟨8, by omega⟩).isLeft = true := by
    rw [type1Neighbor?_isLeft s7, s6, isLeft_type2Neighbor, hw6_L]; rfl
  have hw10_L : (w ⟨10, by omega⟩).isLeft = false := by
    rw [type1Neighbor?_isLeft s9, s8, isLeft_type2Neighbor, hw8_L]; rfl
  have hne_idx : ∀ {i j : ℕ} (hi : i < 12) (hj : j < 12), i ≠ j → w ⟨i, hi⟩ ≠ w ⟨j, hj⟩ :=
    fun hi hj hij h ↦ hij (by have := Fin.ext_iff.mp (hwinj h); dsimp at this; exact this)
  have h0_ne : stepDelta s₁ s₂ (w ⟨0, by omega⟩) ≠ 0 := by
    have := stepDelta_left_cases hs₁ s₂ hw0; rcases hs₁ with ⟨_, _, hr₁₂, _⟩
    rcases this with h | h <;> omega
  have h1_ne : stepDelta s₁ s₂ (w ⟨2, by omega⟩) ≠ 0 := by
    have := stepDelta_right_cases hs₂ s₁ hw2_L; rcases hs₂ with ⟨_, _, hr₃₄, _⟩
    rcases this with h | h <;> omega
  have hm02 : ctVertexMu s₁ s₂ (w ⟨2, by omega⟩) - ctVertexMu s₁ s₂ (w ⟨0, by omega⟩) =
      stepDelta s₁ s₂ (w ⟨0, by omega⟩) := by rw [← type1Neighbor?_ctVertexMu s1, s0]; rfl
  have hm24 : ctVertexMu s₁ s₂ (w ⟨4, by omega⟩) - ctVertexMu s₁ s₂ (w ⟨2, by omega⟩) =
      stepDelta s₁ s₂ (w ⟨2, by omega⟩) := by rw [← type1Neighbor?_ctVertexMu s3, s2]; rfl
  have hm46 : ctVertexMu s₁ s₂ (w ⟨6, by omega⟩) - ctVertexMu s₁ s₂ (w ⟨4, by omega⟩) =
      stepDelta s₁ s₂ (w ⟨4, by omega⟩) := by rw [← type1Neighbor?_ctVertexMu s5, s4]; rfl
  have hm68 : ctVertexMu s₁ s₂ (w ⟨8, by omega⟩) - ctVertexMu s₁ s₂ (w ⟨6, by omega⟩) =
      stepDelta s₁ s₂ (w ⟨6, by omega⟩) := by rw [← type1Neighbor?_ctVertexMu s7, s6]; rfl
  have hm810 : ctVertexMu s₁ s₂ (w ⟨10, by omega⟩) - ctVertexMu s₁ s₂ (w ⟨8, by omega⟩) =
      stepDelta s₁ s₂ (w ⟨8, by omega⟩) := by rw [← type1Neighbor?_ctVertexMu s9, s8]; rfl
  have h01 := eight_walk_left_dichotomy hs₁ hs₂ hw0 s0 s1 s2 s3 s4 s5 s6
    (hne_idx (by omega) (by omega) (by omega))
  have h23 := eight_walk_right_dichotomy hs₁ hs₂ hw2_L s2 s3 s4 s5 s6 s7 s8
    (hne_idx (by omega) (by omega) (by omega))
  have h45 := eight_walk_left_dichotomy hs₁ hs₂ hw4_L s4 s5 s6 s7 s8 s9 s10
    (hne_idx (by omega) (by omega) (by omega))
  rcases h01 with ⟨hd2, hd3, _⟩ | ⟨hd2, hd3, _⟩
  · rcases h23 with ⟨hd3', _, _⟩ | ⟨_, hd4, _⟩
    · omega
    · rcases h45 with ⟨_, hd5, _⟩ | ⟨hd4', _, _⟩
      · exact eight_shift_inf_supp hs₁ hs₂ hw0 s0 s1 s2 s3 s4 s5 s6 s7
          (hne_idx (by omega) (by omega) (by omega)) (by linarith) (by linarith)
          hw10_L (by linarith)
      · omega
  · rcases h23 with ⟨_, hd4, _⟩ | ⟨hd3', _, _⟩
    · rcases h45 with ⟨hd4', _, _⟩ | ⟨_, hd5, _⟩
      · omega
      · exact eight_shift_inf_supp hs₁ hs₂ hw0 s0 s1 s2 s3 s4 s5 s6 s7
          (hne_idx (by omega) (by omega) (by omega)) (by linarith) (by linarith)
          hw10_L (by linarith)
    · omega

/-! ### 5. Repaired Theorem 2 (`\ref{t2}`) and omitted Z-shaped 6-path family -/

/-- A $6$-vertex path component `v₀ - v₁ = v₂ - v₃ = v₄ - v₅` is **S-shaped** (Diagram 5 of
Theorem 5.4 in `arXiv:2409.13341`) when its outer type-2 edges have opposite orientations. -/
def IsSPathSix (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) : Prop :=
  ∃ f : Fin 6 → CTVertex,
    Function.Injective f ∧ Set.range f = C.supp ∧
    type1Neighbor? s₁ s₂ (f 0) = none ∧ type1Neighbor? s₁ s₂ (f 5) = none ∧
    (∀ (i : ℕ) (hi : i + 1 < 6),
      if Even i then f ⟨i + 1, hi⟩ = type2Neighbor (f ⟨i, by omega⟩)
      else type1Neighbor? s₁ s₂ (f ⟨i, by omega⟩) = some (f ⟨i + 1, hi⟩)) ∧
    stepDelta s₁ s₂ (f 4) = -stepDelta s₁ s₂ (f 0)

/-- A $6$-vertex path component `v₀ - v₁ = v₂ - v₃ = v₄ - v₅` is **Z-shaped** (Diagram 6 of
Theorem 5.4, and also including the omitted monotone staircase $6$-path
$a_{k_1} - b_{k_1} = c_{k_2} - d_{k_2} = a_{k_3} - b_{k_3}$ where all three edges share the same
orientation) when its outer type-2 edges have the same orientation. -/
def IsZPathSix (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) : Prop :=
  ∃ f : Fin 6 → CTVertex,
    Function.Injective f ∧ Set.range f = C.supp ∧
    type1Neighbor? s₁ s₂ (f 0) = none ∧ type1Neighbor? s₁ s₂ (f 5) = none ∧
    (∀ (i : ℕ) (hi : i + 1 < 6),
      if Even i then f ⟨i + 1, hi⟩ = type2Neighbor (f ⟨i, by omega⟩)
      else type1Neighbor? s₁ s₂ (f ⟨i, by omega⟩) = some (f ⟨i + 1, hi⟩)) ∧
    stepDelta s₁ s₂ (f 4) = stepDelta s₁ s₂ (f 0)

private lemma path_six_param_unique_up_to_rev {s₁ s₂ : ClassTranspositionSpec}
    {C : (ctGraph s₁ s₂).ConnectedComponent}
    {f g : Fin 6 → CTVertex}
    (hf_range : Set.range f = C.supp)
    (hf_step : ∀ (i : ℕ) (hi : i + 1 < 6),
      if Even i then f ⟨i + 1, hi⟩ = type2Neighbor (f ⟨i, by omega⟩)
      else type1Neighbor? s₁ s₂ (f ⟨i, by omega⟩) = some (f ⟨i + 1, hi⟩))
    (hg_range : Set.range g = C.supp)
    (hg0 : type1Neighbor? s₁ s₂ (g 0) = none)
    (hg_step : ∀ (i : ℕ) (hi : i + 1 < 6),
      if Even i then g ⟨i + 1, hi⟩ = type2Neighbor (g ⟨i, by omega⟩)
      else type1Neighbor? s₁ s₂ (g ⟨i, by omega⟩) = some (g ⟨i + 1, hi⟩)) :
    (∀ i : Fin 6, g i = f i) ∨ (∀ i : Fin 6, g i = f ⟨5 - i.1, by omega⟩) := by
  obtain ⟨k₀, hk₀⟩ := hf_range.symm ▸ hg_range ▸ Set.mem_range_self 0
  have hk₀_end : k₀ = ⟨0, by omega⟩ ∨ k₀ = ⟨5, by omega⟩ := by
    have hk₀_lt := k₀.isLt
    interval_cases hk_val : k₀.1
    · left; exact Fin.ext hk_val
    · exfalso; have hs := hf_step 1 (by omega); simp only [Nat.not_even_one, ↓reduceIte] at hs
      have hk1 : k₀ = ⟨1, by omega⟩ := Fin.ext hk_val
      rw [← hk1, hk₀, hg0] at hs; simp at hs
    · exfalso; have hs := hf_step 1 (by omega); simp only [Nat.not_even_one, ↓reduceIte] at hs
      have hk2 : k₀ = ⟨2, by omega⟩ := Fin.ext hk_val
      rw [← hk2, hk₀, type1Neighbor?_symm, hg0] at hs; simp at hs
    · exfalso; have hs := hf_step 3 (by omega)
      simp only [show ¬Even 3 by decide, ↓reduceIte] at hs
      have hk3 : k₀ = ⟨3, by omega⟩ := Fin.ext hk_val
      rw [← hk3, hk₀, hg0] at hs; simp at hs
    · exfalso; have hs := hf_step 3 (by omega)
      simp only [show ¬Even 3 by decide, ↓reduceIte] at hs
      have hk4 : k₀ = ⟨4, by omega⟩ := Fin.ext hk_val
      rw [← hk4, hk₀, type1Neighbor?_symm, hg0] at hs; simp at hs
    · right; exact Fin.ext hk_val
  rcases hk₀_end with rfl | rfl
  · left
    have h_ind : ∀ (i : ℕ) (hi : i < 6), g ⟨i, hi⟩ = f ⟨i, hi⟩ := by
      intro i hi; induction i with
      | zero => exact hk₀.symm
      | succ i ih =>
        have hgs := hg_step i hi; have hfs := hf_step i hi
        by_cases he : Even i
        · simp only [he, ↓reduceIte] at hgs hfs; rw [hgs, hfs, ih (by omega)]
        · simp only [he, ↓reduceIte, ih (by omega)] at hgs hfs
          rw [hfs, Option.some.injEq] at hgs; exact hgs.symm
    exact fun i ↦ h_ind i.1 i.isLt
  · right
    have h_ind : ∀ (i : ℕ) (hi : i < 6), g ⟨i, hi⟩ = f ⟨5 - i, by omega⟩ := by
      intro i hi; induction i with
      | zero => exact hk₀.symm
      | succ i ih =>
        have hgs := hg_step i hi
        have hfs := hf_step (4 - i) (by omega)
        have h5i : (⟨5 - i, by omega⟩ : Fin 6) = ⟨4 - i + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        by_cases he : Even i
        · have he4 : Even (4 - i) := by
            obtain ⟨r, hr⟩ := he; refine ⟨2 - r, ?_⟩; omega
          simp only [he, ↓reduceIte, ih (by omega), h5i] at hgs
          simp only [he4, ↓reduceIte] at hfs
          rw [hgs, hfs, type2Neighbor_type2Neighbor]
          exact congrArg f (Fin.ext (by dsimp; omega))
        · have ho4 : ¬Even (4 - i) := by
            obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he; intro ⟨m, hm⟩; omega
          simp only [he, ↓reduceIte, ih (by omega), h5i] at hgs
          simp only [ho4, ↓reduceIte] at hfs
          rw [type1Neighbor?_symm] at hfs
          rw [hfs, Option.some.injEq] at hgs
          rw [← hgs]; exact congrArg f (Fin.ext (by dsimp; omega))
    exact fun i ↦ h_ind i.1 i.isLt

/-- S-shaped and Z-shaped $6$-vertex paths are mutually exclusive for ordered horizontal specs. -/
theorem not_isSPathSix_and_isZPathSix
    {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    ¬ (IsSPathSix s₁ s₂ C ∧ IsZPathSix s₁ s₂ C) := by
  rintro ⟨⟨f, _, hfr, _, _, hfs, hf_opp⟩, ⟨g, _, hgr, hg0, _, hgs, hg_same⟩⟩
  have hne0 : stepDelta s₁ s₂ (f 0) ≠ 0 := by
    rcases hs₁ with ⟨hm₁, _, hr₁₂, _⟩; rcases hs₂ with ⟨hm₂, _, hr₃₄, _⟩
    cases h0 : f 0 <;>
      simp [stepDelta_a, stepDelta_b, stepDelta_c, stepDelta_d, ← hm₁, ← hm₂] <;> omega
  rcases path_six_param_unique_up_to_rev hfr hfs hgr hg0 hgs with heq | hrev
  · rw [heq 4, heq 0, hf_opp] at hg_same; omega
  · have hf1 : f 1 = type2Neighbor (f 0) := by
      have := hfs 0 (by omega); simp only [Even.zero, ↓reduceIte] at this; exact this
    have hf5' : f 5 = type2Neighbor (f 4) := by
      have := hfs 4 (by omega); simp only [show Even 4 by decide, ↓reduceIte] at this; exact this
    have h54 : (⟨5 - (4 : Fin 6).1, by omega⟩ : Fin 6) = 1 := rfl
    have h50 : (⟨5 - (0 : Fin 6).1, by omega⟩ : Fin 6) = 5 := rfl
    rw [hrev 4, hrev 0, h54, h50, hf1, hf5', stepDelta_type2Neighbor, stepDelta_type2Neighbor,
      hf_opp] at hg_same
    omega

/-- **Repaired Theorem 2 (`\ref{t2}`)**: for ordered horizontal specifications `s₁, s₂`, every
connected component `C` of `ctGraph s₁ s₂` is a $4$-cycle (`l = 1`) or a finite path on $2$, $4$,
$6$ (either S-shaped `IsSPathSix` or Z-shaped `IsZPathSix`), or $10$ vertices. -/
theorem component_classification_orderedHorizSpec
    {s₁ s₂ : ClassTranspositionSpec}
    (hs₁ : IsOrderedHorizSpec s₁) (hs₂ : IsOrderedHorizSpec s₂)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    IsFiniteCycleParam s₁ s₂ C 1 (by omega) ∨
    IsFinitePathParam s₁ s₂ C 2 (by decide) ∨
    IsFinitePathParam s₁ s₂ C 4 (by decide) ∨
    (IsFinitePathParam s₁ s₂ C 6 (by decide) ∧ (IsSPathSix s₁ s₂ C ∨ IsZPathSix s₁ s₂ C)) ∨
    IsFinitePathParam s₁ s₂ C 10 (by decide) := by
  obtain ⟨kind, hkind⟩ := component_classification s₁ s₂ C
  cases kind with
  | finiteCycle l hl =>
    have hl1 := finiteCycle_length_eq_one_of_orderedHorizSpec hs₁ hs₂ (hl := hl) hkind
    subst hl1; exact Or.inl hkind
  | finitePath N hN =>
    have hlt12 : N < 12 := by
      by_contra hge; push Not at hge
      exact no_large_finitePath_of_orderedHorizSpec hs₁ hs₂ (hN := hN) hkind hge
    rcases hN with ⟨hN2, ⟨k, hk⟩⟩
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · have hN_eq : N = 2 := by omega
      subst hN_eq; exact Or.inr (Or.inl hkind)
    · have hN_eq : N = 4 := by omega
      subst hN_eq; exact Or.inr (Or.inr (Or.inl hkind))
    · have hN_eq : N = 6 := by omega
      subst hN_eq
      right; right; right; left; refine ⟨hkind, ?_⟩
      obtain ⟨f, hinj, hrange, hf0, hf5, _, hstep⟩ := hkind
      have hf4_isL : (f 4).isLeft = (f 0).isLeft := by
        have s0 := hstep 0 (by omega); simp only [Even.zero, ↓reduceIte] at s0
        have s1 := hstep 1 (by omega); simp only [Nat.not_even_one, ↓reduceIte] at s1
        have s2 := hstep 2 (by omega); simp only [show Even 2 by decide, ↓reduceIte] at s2
        have s3 := hstep 3 (by omega); simp only [show ¬Even 3 by decide, ↓reduceIte] at s3
        change (f ⟨4, by omega⟩).isLeft = (f ⟨0, by omega⟩).isLeft
        rw [type1Neighbor?_isLeft s3, s2, isLeft_type2Neighbor, type1Neighbor?_isLeft s1,
          s0, isLeft_type2Neighbor]
        cases (f ⟨0, by omega⟩).isLeft <;> rfl
      by_cases hL : (f 0).isLeft = true
      · rcases stepDelta_left_cases hs₁ s₂ hL with h0 | h0 <;>
          rcases stepDelta_left_cases hs₁ s₂ (hf4_isL.trans hL) with h4 | h4
        · exact Or.inr ⟨f, hinj, hrange, hf0, hf5, hstep, by rw [h4, h0]⟩
        · exact Or.inl ⟨f, hinj, hrange, hf0, hf5, hstep, by rw [h4, h0]⟩
        · exact Or.inl ⟨f, hinj, hrange, hf0, hf5, hstep, by rw [h4, h0, neg_neg]⟩
        · exact Or.inr ⟨f, hinj, hrange, hf0, hf5, hstep, by rw [h4, h0]⟩
      · have hR : (f 0).isLeft = false := Bool.eq_false_iff.mpr hL
        rcases stepDelta_right_cases hs₂ s₁ hR with h0 | h0 <;>
          rcases stepDelta_right_cases hs₂ s₁ (hf4_isL.trans hR) with h4 | h4
        · exact Or.inr ⟨f, hinj, hrange, hf0, hf5, hstep, by rw [h4, h0]⟩
        · exact Or.inl ⟨f, hinj, hrange, hf0, hf5, hstep, by rw [h4, h0]⟩
        · exact Or.inl ⟨f, hinj, hrange, hf0, hf5, hstep, by rw [h4, h0, neg_neg]⟩
        · exact Or.inr ⟨f, hinj, hrange, hf0, hf5, hstep, by rw [h4, h0]⟩
    · have hN_eq : N = 8 := by omega
      subst hN_eq
      exact False.elim (no_eight_path_component_of_orderedHorizSpec hs₁ hs₂ C hkind)
    · have hN_eq : N = 10 := by omega
      subst hN_eq
      exact Or.inr (Or.inr (Or.inr (Or.inr hkind)))
  | biInfinitePath =>
    exact False.elim ((no_infinite_component_of_orderedHorizSpec hs₁ hs₂ C).2.1 hkind)
  | rayPath =>
    exact False.elim ((no_infinite_component_of_orderedHorizSpec hs₁ hs₂ C).2.2 hkind)

private def cexSpec1 : ClassTranspositionSpec := ClassTranspositionSpec.horiz 3 0 1 (by decide)
private def cexSpec2 : ClassTranspositionSpec := ClassTranspositionSpec.horiz 4 1 3 (by decide)

private def cexWalk : Fin 6 → CTVertex
  | 0 => .a 0 | 1 => .b 0 | 2 => .c 0 | 3 => .d 0 | 4 => .a 1 | 5 => .b 1

private lemma cexWalk_injective : Function.Injective cexWalk := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [cexWalk] at hij ⊢

private lemma cexWalk_step (i : ℕ) (hi : i + 1 < 6) :
    if Even i then cexWalk ⟨i + 1, hi⟩ = type2Neighbor (cexWalk ⟨i, by omega⟩)
    else type1Neighbor? cexSpec1 cexSpec2 (cexWalk ⟨i, by omega⟩) =
      some (cexWalk ⟨i + 1, hi⟩) := by
  rcases i with _ | _ | _ | _ | _ | i
  all_goals first | (exfalso; omega) | (revert hi; decide)

private lemma cexWalk_range_eq_supp :
    Set.range cexWalk = ((ctGraph cexSpec1 cexSpec2).connectedComponentMk (.a 0)).supp := by
  let C := (ctGraph cexSpec1 cexSpec2).connectedComponentMk (.a 0)
  have hreach : ∀ (i : ℕ) (hi : i < 6),
      (ctGraph cexSpec1 cexSpec2).Reachable (.a 0) (cexWalk ⟨i, hi⟩) := by
    intro i hi; induction i with
    | zero => rfl
    | succ i ih =>
      have hadj : (ctGraph cexSpec1 cexSpec2).Adj
          (cexWalk ⟨i, by omega⟩) (cexWalk ⟨i + 1, hi⟩) := by
        rcases i with _ | _ | _ | _ | _ | i
        all_goals first | (exfalso; omega) | (revert hi; decide)
      exact (ih (by omega)).trans hadj.reachable
  apply Set.Subset.antisymm (by
    rintro _ ⟨i, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.sound (hreach i.1 i.isLt)).symm)
  intro w hw
  have h0C : (.a 0 : CTVertex) ∈ C.supp := by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  obtain ⟨p⟩ := C.reachable_of_mem_supp h0C hw
  have aux : ∀ {u z : CTVertex}, (ctGraph cexSpec1 cexSpec2).Walk u z →
      u ∈ Set.range cexWalk → z ∈ Set.range cexWalk := by
    intro u z p
    induction p with
    | nil => exact id
    | @cons u v z hadj _ ih =>
      rintro ⟨i, rfl⟩
      apply ih
      rw [ctGraph_adj_iff] at hadj
      rcases hadj with h1 | h2
      · have ht1 := (type1Neighbor?_eq_some_iff cexSpec1 cexSpec2 (cexWalk i) v).mpr h1
        fin_cases i <;>
          simp only [cexWalk, type1Neighbor?_def, cexSpec1, cexSpec2,
            ClassTranspositionSpec.horiz_def, Fin.isValue] at ht1
        · cases ht1
        · injection ht1 with h_eq; subst h_eq; exact ⟨2, rfl⟩
        · injection ht1 with h_eq; subst h_eq; exact ⟨1, rfl⟩
        · injection ht1 with h_eq; subst h_eq; exact ⟨4, rfl⟩
        · injection ht1 with h_eq; subst h_eq; exact ⟨3, rfl⟩
        · cases ht1
      · rw [ctType2Adj_def] at h2; subst h2
        fin_cases i
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨4, rfl⟩
  exact aux p ⟨0, rfl⟩

/-- **Counterexample to Theorem 2 (`\ref{t2}`)**: for $\sigma = \tau_{0(3), 1(3)}$ and
$\eta = \tau_{1(4), 3(4)}$, the connected component of `CTVertex.a 0` in `ctGraph` is a
Z-shaped $6$-vertex path $a_0 - b_0 = c_0 - d_0 = a_1 - b_1$ (`IsZPathSix`), which is neither an
S-shaped $6$-vertex path (`¬IsSPathSix`) nor any of the $2$-, $4$-, or $10$-vertex components
listed in Theorem 2 of `arXiv:2409.13341`. -/
theorem counterexample_thm2_omitted_six_path :
    let s₁ := ClassTranspositionSpec.horiz 3 0 1 (by decide)
    let s₂ := ClassTranspositionSpec.horiz 4 1 3 (by decide)
    let C := (ctGraph s₁ s₂).connectedComponentMk (.a 0)
    IsOrderedHorizSpec s₁ ∧ IsOrderedHorizSpec s₂ ∧
    IsFinitePathParam s₁ s₂ C 6 (by decide) ∧
    IsZPathSix s₁ s₂ C ∧
    ¬IsSPathSix s₁ s₂ C ∧
    ¬IsFiniteCycleParam s₁ s₂ C 1 (by omega) ∧
    ¬IsFinitePathParam s₁ s₂ C 2 (by decide) ∧
    ¬IsFinitePathParam s₁ s₂ C 4 (by decide) ∧
    ¬IsFinitePathParam s₁ s₂ C 10 (by decide) := by
  let C := (ctGraph cexSpec1 cexSpec2).connectedComponentMk (.a 0)
  change IsOrderedHorizSpec cexSpec1 ∧ IsOrderedHorizSpec cexSpec2 ∧
    IsFinitePathParam cexSpec1 cexSpec2 C 6 (by decide) ∧
    IsZPathSix cexSpec1 cexSpec2 C ∧
    ¬IsSPathSix cexSpec1 cexSpec2 C ∧
    ¬IsFiniteCycleParam cexSpec1 cexSpec2 C 1 (by omega) ∧
    ¬IsFinitePathParam cexSpec1 cexSpec2 C 2 (by decide) ∧
    ¬IsFinitePathParam cexSpec1 cexSpec2 C 4 (by decide) ∧
    ¬IsFinitePathParam cexSpec1 cexSpec2 C 10 (by decide)
  have hs₁ : IsOrderedHorizSpec cexSpec1 := isOrderedHorizSpec_horiz (by decide)
  have hs₂ : IsOrderedHorizSpec cexSpec2 := isOrderedHorizSpec_horiz (by decide)
  have hpath6 : IsFinitePathParam cexSpec1 cexSpec2 C 6 (by decide) :=
    ⟨cexWalk, cexWalk_injective, cexWalk_range_eq_supp, by decide, by decide,
      fun h ↦ by omega, cexWalk_step⟩
  have hkind6 : MatchesKind cexSpec1 cexSpec2 C (.finitePath 6 (by decide)) := hpath6
  have hz6 : IsZPathSix cexSpec1 cexSpec2 C :=
    ⟨cexWalk, cexWalk_injective, cexWalk_range_eq_supp, by decide, by decide,
      cexWalk_step, by decide⟩
  have hns6 : ¬IsSPathSix cexSpec1 cexSpec2 C := fun hs6 ↦
    not_isSPathSix_and_isZPathSix hs₁ hs₂ C ⟨hs6, hz6⟩
  refine ⟨hs₁, hs₂, hpath6, hz6, hns6, fun hc ↦ ?_, fun hp2 ↦ ?_, fun hp4 ↦ ?_, fun hp10 ↦ ?_⟩
  · cases MatchesKind_unique cexSpec1 cexSpec2 C (k₂ := .finiteCycle 1 (by omega)) hkind6 hc
  · cases MatchesKind_unique cexSpec1 cexSpec2 C (k₂ := .finitePath 2 (by decide)) hkind6 hp2
  · cases MatchesKind_unique cexSpec1 cexSpec2 C (k₂ := .finitePath 4 (by decide)) hkind6 hp4
  · cases MatchesKind_unique cexSpec1 cexSpec2 C (k₂ := .finitePath 10 (by decide)) hkind6 hp10
/-! ### 6. Corollary 1: Possible orders of products of two horizontal class transpositions -/
/-- **Corollary 1, Part 1 (`\ref{c1}`)**: because every connected component of `ctGraph` is a
$4$-cycle (order $1$) or a finite path on $2$, $4$, $6$, or $10$ vertices (orders $2$, $3$, $4$,
or $6$), the order of any product of two horizontal class transpositions divides
$\mathrm{lcm}(1, 2, 3, 4, 6) = 12$. -/
theorem orderOf_horizClassTransposition_mul_dvd_twelve (n m : ℕ) (r₁ r₂ : Fin n) (r₃ r₄ : Fin m) :
    orderOf (horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄) ∣ 12 := by
  by_cases h₁ : r₁ = r₂
  · subst h₁; simp only [horizClassTransposition_self, one_mul]
    by_cases h₂ : r₃ = r₄
    · subst h₂; simp
    · have hsq : horizClassTransposition m r₃ r₄ ^ 2 = 1 := horizClassTransposition_sq m r₃ r₄
      exact dvd_trans (orderOf_dvd_of_pow_eq_one hsq) (by decide)
  · by_cases h₂ : r₃ = r₄
    · subst h₂; simp only [horizClassTransposition_self, mul_one]
      have hsq : horizClassTransposition n r₁ r₂ ^ 2 = 1 := horizClassTransposition_sq n r₁ r₂
      exact dvd_trans (orderOf_dvd_of_pow_eq_one hsq) (by decide)
    · have hex₁ : ∃ a₁ b₁ : Fin n, a₁ < b₁ ∧
          horizClassTransposition n r₁ r₂ = horizClassTransposition n a₁ b₁ := by
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · exact ⟨r₁, r₂, hlt, rfl⟩
        · exact absurd rfl h₁
        · exact ⟨r₂, r₁, hgt, horizClassTransposition_comm n r₁ r₂⟩
      have hex₂ : ∃ a₂ b₂ : Fin m, a₂ < b₂ ∧
          horizClassTransposition m r₃ r₄ = horizClassTransposition m a₂ b₂ := by
        rcases lt_trichotomy r₃ r₄ with hlt | rfl | hgt
        · exact ⟨r₃, r₄, hlt, rfl⟩
        · exact absurd rfl h₂
        · exact ⟨r₄, r₃, hgt, horizClassTransposition_comm m r₃ r₄⟩
      rcases hex₁ with ⟨a₁, b₁, hlt₁, heq₁⟩
      rcases hex₂ with ⟨a₂, b₂, hlt₂, heq₂⟩
      let s₁ := ClassTranspositionSpec.horiz n a₁ b₁ hlt₁.ne
      let s₂ := ClassTranspositionSpec.horiz m a₂ b₂ hlt₂.ne
      have hs₁ : IsOrderedHorizSpec s₁ := isOrderedHorizSpec_horiz hlt₁
      have hs₂ : IsOrderedHorizSpec s₂ := isOrderedHorizSpec_horiz hlt₂
      have hprod : horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄ =
          s₁.toPerm * s₂.toPerm := by
        rw [heq₁, heq₂, ClassTranspositionSpec.horiz_toPerm, ClassTranspositionSpec.horiz_toPerm]
      rw [hprod]
      have hpow12 : (s₁.toPerm * s₂.toPerm) ^ 12 = 1 := by
        rw [trans_pow_eq_one_iff_forall_componentPermInt]
        intro C
        have hsum := componentPermInt_orderOf_summary s₁ s₂ C
        have hclass := component_classification_orderedHorizSpec hs₁ hs₂ C
        have hord_dvd : orderOf (componentPermInt s₁ s₂ C) ∣ 12 := by
          rcases hclass with hc1 | hp2 | hp4 | ⟨hp6, _⟩ | hp10
          · rw [componentKind_eq_of_matchesKind s₁ s₂ (k := .finiteCycle 1 (by omega)) hc1] at hsum
            rw [hsum]; norm_num
          · rw [componentKind_eq_of_matchesKind s₁ s₂ (k := .finitePath 2 (by decide)) hp2] at hsum
            rw [hsum]; norm_num
          · rw [componentKind_eq_of_matchesKind s₁ s₂ (k := .finitePath 4 (by decide)) hp4] at hsum
            rw [hsum]; norm_num
          · rw [componentKind_eq_of_matchesKind s₁ s₂ (k := .finitePath 6 (by decide)) hp6] at hsum
            rw [hsum]; norm_num
          · rw [componentKind_eq_of_matchesKind s₁ s₂ (k := .finitePath 10 (by decide)) hp10]
              at hsum
            rw [hsum]; norm_num
        exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd
      exact orderOf_dvd_of_pow_eq_one hpow12
/-- **Corollary 1, Part 1 (`\ref{c1}`) in set-membership form**: the order of any product of two
horizontal class transpositions belongs to `{1, 2, 3, 4, 6, 12}`. -/
theorem orderOf_horizClassTransposition_mul_mem (n m : ℕ) (r₁ r₂ : Fin n) (r₃ r₄ : Fin m) :
    orderOf (horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄) ∈
      ({1, 2, 3, 4, 6, 12} : Set ℕ) := by
  have hdvd := orderOf_horizClassTransposition_mul_dvd_twelve n m r₁ r₂ r₃ r₄
  have hpos : 0 < orderOf (horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨12, by omega,
      orderOf_dvd_iff_pow_eq_one.mp hdvd⟩)
  have hle := Nat.le_of_dvd (by omega) hdvd
  generalize d_val : orderOf (horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄) = d
    at hdvd hpos hle
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  interval_cases d <;> simp_all

private lemma horizClassTransposition_add_mul_period (n : ℕ) (r₁ r₂ : Fin n) (z k : ℤ) :
    horizClassTransposition n r₁ r₂ (z + k * (n : ℤ)) =
      horizClassTransposition n r₁ r₂ z + k * (n : ℤ) := by
  have hn : (n : ℤ) ≠ 0 := by have := r₁.pos; omega
  change (if (z + k * (n : ℤ)) % (n : ℤ) = (r₁ : ℤ)
    then (r₂ : ℤ) + ((z + k * (n : ℤ)) / (n : ℤ)) * (n : ℤ)
    else if (z + k * (n : ℤ)) % (n : ℤ) = (r₂ : ℤ)
    then (r₁ : ℤ) + ((z + k * (n : ℤ)) / (n : ℤ)) * (n : ℤ)
    else z + k * (n : ℤ)) =
    (if z % (n : ℤ) = (r₁ : ℤ) then (r₂ : ℤ) + (z / (n : ℤ)) * (n : ℤ)
    else if z % (n : ℤ) = (r₂ : ℤ) then (r₁ : ℤ) + (z / (n : ℤ)) * (n : ℤ)
    else z) + k * (n : ℤ)
  rw [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hn]
  split_ifs <;> ring

private lemma horizClassTransposition_mul_pow_eq_one_of_forall
    {n m d : ℕ} (hn : 0 < n) (hm : 0 < m) (r₁ r₂ : Fin n) (r₃ r₄ : Fin m)
    (hfin : ∀ r : Fin (Nat.lcm n m),
      ((horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄) ^ d) (r : ℤ) = (r : ℤ)) :
    (horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄) ^ d = 1 := by
  let L := Nat.lcm n m
  have hL : 0 < L := Nat.lcm_pos hn hm
  obtain ⟨an, han⟩ := Nat.dvd_lcm_left n m
  obtain ⟨am, ham⟩ := Nat.dvd_lcm_right n m
  have hstep : ∀ (x k : ℤ),
      (horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄) (x + k * (L : ℤ)) =
        (horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄) x + k * (L : ℤ) := by
    intro x k
    simp only [Perm.mul_apply]
    have h1 : k * (L : ℤ) = (k * (am : ℤ)) * (m : ℤ) := by
      have : (L : ℤ) = (m : ℤ) * (am : ℤ) := by exact_mod_cast ham
      rw [this]; ring
    have h2 : k * (L : ℤ) = (k * (an : ℤ)) * (n : ℤ) := by
      have : (L : ℤ) = (n : ℤ) * (an : ℤ) := by exact_mod_cast han
      rw [this]; ring
    rw [h1, horizClassTransposition_add_mul_period, ← h1, h2,
      horizClassTransposition_add_mul_period, ← h2]
  have hpow_step : ∀ (t : ℕ) (x k : ℤ),
      ((horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄) ^ t) (x + k * (L : ℤ)) =
        ((horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄) ^ t) x +
          k * (L : ℤ) := by
    intro t; induction t with
    | zero => intro x k; simp
    | succ t ih => intro x k; simp only [pow_succ', Perm.mul_apply, ih, hstep]
  ext z
  simp only [Perm.one_apply]
  have hL_pos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
  let r : Fin L := ⟨(z % (L : ℤ)).toNat, by
    have h0 := Int.emod_nonneg z hL_pos.ne'; have hlt := Int.emod_lt_of_pos z hL_pos; omega⟩
  have hr_cast : (r : ℤ) = z % (L : ℤ) := by
    simp [r]; have := Int.emod_nonneg z hL_pos.ne'; omega
  have hz_eq : z = (r : ℤ) + (z / (L : ℤ)) * (L : ℤ) := by
    have := Int.mul_ediv_add_emod z (L : ℤ); linarith
  conv_lhs => rw [hz_eq, hpow_step, hfin r]
  exact hz_eq.symm

private lemma orderOf_eq_of_pow_eq_one_and_not_dvd {G : Type*} [Monoid G] {g : G} {d : ℕ}
    (hd : 0 < d) (hpow : g ^ d = 1) (hndvd : ∀ k : ℕ, 0 < k → k < d → k ∣ d → g ^ k ≠ 1) :
    orderOf g = d := by
  rw [orderOf_eq_iff hd]
  refine ⟨hpow, fun m hmd hm0 hgm ↦ ?_⟩
  have hk_dvd_m : Nat.gcd m d ∣ m := Nat.gcd_dvd_left m d
  have hk_dvd_d : Nat.gcd m d ∣ d := Nat.gcd_dvd_right m d
  have hk0 : 0 < Nat.gcd m d := Nat.pos_of_dvd_of_pos hk_dvd_m hm0
  have hkd : Nat.gcd m d < d := lt_of_le_of_lt (Nat.le_of_dvd hm0 hk_dvd_m) hmd
  have hgk : g ^ Nat.gcd m d = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp
      (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hgm) (orderOf_dvd_of_pow_eq_one hpow))
  exact hndvd (Nat.gcd m d) hk0 hkd hk_dvd_d hgk

/-- **Corollary 1, Part 2 (`\ref{c1}`)**: every number `d ∈ {1, 2, 3, 4, 6, 12}` is realized
as the order of a product of two horizontal class transpositions. -/
theorem exists_horizClassTransposition_mul_orderOf_eq {d : ℕ}
    (hd : d ∈ ({1, 2, 3, 4, 6, 12} : Set ℕ)) :
    ∃ (n m : ℕ) (r₁ r₂ : Fin n) (r₃ r₄ : Fin m),
      orderOf (horizClassTransposition n r₁ r₂ * horizClassTransposition m r₃ r₄) = d := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, 2, 0, 0, 0, 0, by simp⟩
  · refine ⟨4, 4, 0, 1, 2, 3, ?_⟩
    apply orderOf_eq_of_pow_eq_one_and_not_dvd (by omega)
      (horizClassTransposition_mul_pow_eq_one_of_forall (by omega) (by omega) _ _ _ _
        fun r ↦ by fin_cases r <;> decide)
    intro k hk0 hk2 _ hgk
    have h0 := congrArg (fun σ : Perm ℤ ↦ σ 0) hgk; interval_cases k; revert h0; decide
  · refine ⟨3, 3, 0, 1, 0, 2, ?_⟩
    apply orderOf_eq_of_pow_eq_one_and_not_dvd (by omega)
      (horizClassTransposition_mul_pow_eq_one_of_forall (by omega) (by omega) _ _ _ _
        fun r ↦ by fin_cases r <;> decide)
    intro k hk0 hk3 _ hgk
    have h0 := congrArg (fun σ : Perm ℤ ↦ σ 0) hgk; interval_cases k <;> (revert h0; decide)
  · exact ⟨2, 3, 0, 1, 0, 1, orderOf_example_one.1⟩
  · refine ⟨2, 3, 0, 1, 0, 2, ?_⟩
    apply orderOf_eq_of_pow_eq_one_and_not_dvd (by omega)
      (horizClassTransposition_mul_pow_eq_one_of_forall (by omega) (by omega) _ _ _ _
        fun r ↦ by fin_cases r <;> decide)
    intro k hk0 hk6 _ hgk
    have h0 := congrArg (fun σ : Perm ℤ ↦ σ 0) hgk; interval_cases k <;> (revert h0; decide)
  · refine ⟨3, 4, 0, 1, 1, 3, ?_⟩
    apply orderOf_eq_of_pow_eq_one_and_not_dvd (by omega)
      (horizClassTransposition_mul_pow_eq_one_of_forall (by omega) (by omega) _ _ _ _ fun r ↦ by
        fin_cases r <;> decide)
    intro k hk0 hk12 _ hgk
    have h05 := congrArg (fun σ : Perm ℤ ↦ (σ 0, σ 5)) hgk
    interval_cases k <;> (revert h05; decide)
end Papers.arxiv_2409_13341
