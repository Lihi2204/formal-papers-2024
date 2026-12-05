module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Umme Salma, H. M. Nagesh, and Narahari N,
"On edge irregularity strength of cycle-star graphs", arXiv:2405.12263 (v1),
https://arxiv.org/abs/2405.12263v1 (Proyecciones Journal of Mathematics, Vol. 43, No. 3,
pp. 725-741, June 2024). Original paper copyright (c) 2024 Umme Salma, H. M. Nagesh, and
Narahari N, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.EdgeIrregularity
public import Papers.arxiv_2405_12263.CycleStar

/-!
# General Edge Irregularity Strength of Cycle-Star Graphs

This module formalizes the closing conjecture of Umme Salma, H. M. Nagesh, and Narahari N,
*"On edge irregularity strength of cycle-star graphs"* (`arXiv:2405.12263v1`,
`Manuscript_File.tex`), and establishes its unconditional truth in
standard Lean axioms by constructing a closed-form edge-irregular vertex labeling valid for
every cycle length $k \ge 4$ and pendant leaf count $m \ge 1$.

Combined with the triangle-star base case $k = 3$, this yields the unified exact formula
\[
  \mathrm{es}(CS_{k, m}) = \max\Bigl\{\Bigl\lceil \frac{k + m + 1}{2} \Bigr\rceil,\ m + 2\Bigr\}
\]
for all $k \ge 3$ and $m \ge 1$, matching the Ahmad–Al-Mushayt–Bača lower bound on both the
canonical disjoint-sum presentation `SimpleGraph.cycleStarGraph` and the indexed presentation
`SimpleGraph.cycleStarIndexedGraph`.

## Main declarations

- **Closing conjecture statement and presentation equivalence**:
  - `SimpleGraph.CycleStarEdgeIrregularityConjecture`: exact predicate for the paper's closing
    piecewise formula for $\mathrm{es}(CS_{k, n-k})$ when $k \ge 8$ and $n - k \ge 1$.
  - `SimpleGraph.cycleStarEdgeIrregularityConjecture_def`,
    `SimpleGraph.cycleStarEdgeIrregularityConjecture_iff`,
    `SimpleGraph.cycleStarEdgeIrregularityConjecture_iff_indexed`: definitional unfolding and
    equivalence with the corresponding statement on `SimpleGraph.cycleStarIndexedGraph`.
- **Closed-form general vertex labeling for all $k \ge 4$ and $m \ge 1$**:
  - `SimpleGraph.cycleStarTargetBound`, `SimpleGraph.cycleStarTargetBound_def`,
    `SimpleGraph.cycleStarTargetBound_eq_max_ceil`: closed-form target label bound
    $\max(\lfloor (k + m + 2) / 2 \rfloor, m + 2)$ and its rational-ceiling form.
  - `SimpleGraph.cycleStarGeneralLabeling`, `SimpleGraph.cycleStarGeneralLabeling_def`,
    `SimpleGraph.cycleStarGeneralLabeling_inl`, `SimpleGraph.cycleStarGeneralLabeling_inr`:
    explicit vertex labeling of `Fin k ⊕ Fin m` achieving distinct induced edge weights.
  - `SimpleGraph.isVertexLabeling_cycleStarGeneralLabeling`: proof that
    `cycleStarGeneralLabeling k m` is a `cycleStarTargetBound k m`-labeling for $4 \le k$ and
    $1 \le m$.
  - `SimpleGraph.isEdgeIrregularLabeling_cycleStarGeneralLabeling`: proof that
    `cycleStarGeneralLabeling k m` is an edge-irregular `cycleStarTargetBound k m`-labeling of
    `cycleStarGraph k m` for $4 \le k$ and $1 \le m$.
- **Exact edge irregularity strength for all $k \ge 3$ and unconditional resolution**:
  - `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_of_four_le_leaf`: exact value of
    $\mathrm{es}(CS_{k, m})$ for $4 \le k$ and $1 \le m$.
  - `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_eq_max`: unified exact formula for
    $\mathrm{es}(CS_{k, m})$ for all $3 \le k$ and $1 \le m$.
  - `SimpleGraph.edgeIrregularityStrength_cycleStarGraph`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarIndexedGraph`: unified exact formula for
    $CS_{k, n-k}$ on both graph presentations for $3 \le k$ and $1 \le n - k$.
  - `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_of_eight_le`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarIndexedGraph_of_eight_le`: exact two-branch
    formula for $8 \le k$ and $1 \le n - k$ on both presentations.
  - `SimpleGraph.cycleStarEdgeIrregularityConjecture_holds`: unconditional proof of
    `SimpleGraph.CycleStarEdgeIrregularityConjecture`.
- **Concrete intended-domain witnesses ($k \ge 8$, both regimes)**:
  - `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_8_1`,
    `SimpleGraph.maxDegree_lt_edgeIrregularityStrength_cycleStarGraph_8_1`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_8_5`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarIndexedGraph_8_9`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarIndexedGraph_8_13`.

## Source correspondence

- Conjecture 3.1 (lines 456–466 of `Manuscript_File.tex`) and Section 4 (lines 467–470):
  piecewise formula for $\mathrm{es}(CS_{k, n-k})$ when $k \ge 8$ and $n - k \ge 1$, formalized
  verbatim as `CycleStarEdgeIrregularityConjecture` (and transferred to `Fin n` via
  `cycleStarEdgeIrregularityConjecture_iff_indexed`), then proved unconditionally via
  `cycleStarGeneralLabeling`, `edgeIrregularityStrength_cycleStarGraph_of_eight_le`, and
  `cycleStarEdgeIrregularityConjecture_holds`, extending the exact formula uniformly to all
  $k \ge 3$ in `edgeIrregularityStrength_cycleStarGraph_eq_max`.

-/

@[expose] public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2405_12263

/-! ### 1. Closing Conjecture Statement and Presentation Equivalence -/

/-- Exact statement of the piecewise formula for the edge irregularity strength of the cycle-star
graph $CS_{k, n-k}$ across all cycle lengths `8 ≤ k` and positive leaf counts `1 ≤ n - k`,
splitting at `n ≤ 2 * k - 4` between the edge-count ceiling `⌈((n : ℚ) + 1) / 2⌉₊` and the maximum
degree `n - k + 2`. -/
def CycleStarEdgeIrregularityConjecture : Prop :=
  ∀ ⦃k n : ℕ⦄, 8 ≤ k → 1 ≤ n - k →
    (cycleStarGraph k (n - k)).edgeIrregularityStrength =
      if n ≤ 2 * k - 4 then ⌈((n : ℚ) + 1) / 2⌉₊ else n - k + 2

/-- Definitional unfolding of `SimpleGraph.CycleStarEdgeIrregularityConjecture`. -/
theorem cycleStarEdgeIrregularityConjecture_def :
    CycleStarEdgeIrregularityConjecture =
      ∀ ⦃k n : ℕ⦄, 8 ≤ k → 1 ≤ n - k →
        (cycleStarGraph k (n - k)).edgeIrregularityStrength =
          if n ≤ 2 * k - 4 then ⌈((n : ℚ) + 1) / 2⌉₊ else n - k + 2 :=
  rfl

@[simp, grind =]
theorem cycleStarEdgeIrregularityConjecture_iff :
    CycleStarEdgeIrregularityConjecture ↔
      ∀ ⦃k n : ℕ⦄, 8 ≤ k → 1 ≤ n - k →
        (cycleStarGraph k (n - k)).edgeIrregularityStrength =
          if n ≤ 2 * k - 4 then ⌈((n : ℚ) + 1) / 2⌉₊ else n - k + 2 :=
  Iff.rfl

/-- Equivalence of `SimpleGraph.CycleStarEdgeIrregularityConjecture` with the analogous piecewise
identity on the indexed cycle-star graph `SimpleGraph.cycleStarIndexedGraph k n`. -/
theorem cycleStarEdgeIrregularityConjecture_iff_indexed :
    CycleStarEdgeIrregularityConjecture ↔
      ∀ ⦃k n : ℕ⦄, 8 ≤ k → 1 ≤ n - k →
        (cycleStarIndexedGraph k n).edgeIrregularityStrength =
          if n ≤ 2 * k - 4 then ⌈((n : ℚ) + 1) / 2⌉₊ else n - k + 2 := by
  rw [cycleStarEdgeIrregularityConjecture_iff]
  refine ⟨fun h k n hk hn ↦ ?_, fun h k n hk hn ↦ ?_⟩
  · rw [(cycleStarIndexedIso (by omega) (by omega)).edgeIrregularityStrength_eq]
    exact h hk hn
  · rw [← (cycleStarIndexedIso (by omega) (by omega)).edgeIrregularityStrength_eq]
    exact h hk hn

/-! ### 2. Closed-Form General Vertex Labeling for All `k ≥ 4` and `m ≥ 1` -/

/-- Closed-form target label bound `max ((k + m + 2) / 2) (m + 2)` for the cycle-star graph
`SimpleGraph.cycleStarGraph k m`. -/
def cycleStarTargetBound (k m : ℕ) : ℕ :=
  max ((k + m + 2) / 2) (m + 2)

/-- Definitional unfolding of `SimpleGraph.cycleStarTargetBound`. -/
theorem cycleStarTargetBound_def (k m : ℕ) :
    cycleStarTargetBound k m = max ((k + m + 2) / 2) (m + 2) :=
  rfl

/-- Rational-ceiling form of `SimpleGraph.cycleStarTargetBound`:
`cycleStarTargetBound k m = max ⌈((k + m : ℚ) + 1) / 2⌉₊ (m + 2)`. -/
theorem cycleStarTargetBound_eq_max_ceil (k m : ℕ) :
    cycleStarTargetBound k m = max ⌈((k + m : ℚ) + 1) / 2⌉₊ (m + 2) := by
  have hcast : ((k + m : ℕ) : ℚ) = (k + m : ℚ) := by push_cast; rfl
  rw [cycleStarTargetBound_def, ← hcast, ceil_add_one_div_two_rat]

/-- Closed-form vertex labeling of `SimpleGraph.cycleStarGraph k m` on `Fin k ⊕ Fin m` with upper
bound `M = cycleStarTargetBound k m`: the hub `.inl 0` receives `M`, non-hub cycle vertices `.inl i`
follow a parity-adjusted half-step schedule skipping edge weight `M + 1` at the transition `i = M`,
and pendant leaves `.inr j` fill `{b + 1, ..., b + m + 1} \ {c (k - 1)}` where
`b = max 1 (k - M)`. -/
def cycleStarGeneralLabeling (k m : ℕ) : Fin k ⊕ Fin m → ℕ :=
  let M := cycleStarTargetBound k m
  let c (i : ℕ) : ℕ :=
    if i = 0 then M
    else if i ≤ M then (i + 1) / 2
    else if M % 2 = 1 then (i + 2) / 2
    else
      let r := M / 2
      let t := i - M
      if t % 2 = 1 then r + (t + 3) / 2 else r + t / 2
  let ck1 := c (k - 1)
  let b := max 1 (k - M)
  fun
    | .inl i => c i.val
    | .inr j =>
      let x := b + 1 + j.val
      if x < ck1 then x else x + 1

/-- Definitional unfolding of `SimpleGraph.cycleStarGeneralLabeling`. -/
theorem cycleStarGeneralLabeling_def (k m : ℕ) :
    cycleStarGeneralLabeling k m =
      let M := cycleStarTargetBound k m
      let c (i : ℕ) : ℕ :=
        if i = 0 then M
        else if i ≤ M then (i + 1) / 2
        else if M % 2 = 1 then (i + 2) / 2
        else
          let r := M / 2
          let t := i - M
          if t % 2 = 1 then r + (t + 3) / 2 else r + t / 2
      let ck1 := c (k - 1)
      let b := max 1 (k - M)
      fun
        | .inl i => c i.val
        | .inr j =>
          let x := b + 1 + j.val
          if x < ck1 then x else x + 1 :=
  rfl

@[simp, grind =]
theorem cycleStarGeneralLabeling_inl (k m : ℕ) (i : Fin k) :
    cycleStarGeneralLabeling k m (.inl i) =
      let M := cycleStarTargetBound k m
      if i.val = 0 then M
      else if i.val ≤ M then (i.val + 1) / 2
      else if M % 2 = 1 then (i.val + 2) / 2
      else
        let r := M / 2
        let t := i.val - M
        if t % 2 = 1 then r + (t + 3) / 2 else r + t / 2 :=
  rfl

@[simp, grind =]
theorem cycleStarGeneralLabeling_inr (k m : ℕ) (j : Fin m) :
    cycleStarGeneralLabeling k m (.inr j) =
      let M := cycleStarTargetBound k m
      let ck1 :=
        if k - 1 = 0 then M
        else if k - 1 ≤ M then (k - 1 + 1) / 2
        else if M % 2 = 1 then (k - 1 + 2) / 2
        else
          let r := M / 2
          let t := (k - 1) - M
          if t % 2 = 1 then r + (t + 3) / 2 else r + t / 2
      let x := max 1 (k - M) + 1 + j.val
      if x < ck1 then x else x + 1 :=
  rfl

section GeneralLabelingHelpers

private def cycleStarGeneralCycle (M i : ℕ) : ℕ :=
  if i = 0 then M
  else if i ≤ M then (i + 1) / 2
  else if M % 2 = 1 then (i + 2) / 2
  else if (i - M) % 2 = 1 then M / 2 + (i - M + 3) / 2
  else M / 2 + (i - M) / 2

private def cycleStarGeneralLeaf (b ck1 j : ℕ) : ℕ :=
  if b + 1 + j < ck1 then b + 1 + j else b + 1 + j + 1

private lemma cycleStarGeneralLabeling_inl_eq (k m : ℕ) (i : Fin k) :
    cycleStarGeneralLabeling k m (.inl i) =
      cycleStarGeneralCycle (cycleStarTargetBound k m) i.val :=
  rfl

private lemma cycleStarGeneralLabeling_inr_eq (k m : ℕ) (j : Fin m) :
    cycleStarGeneralLabeling k m (.inr j) =
      let M := cycleStarTargetBound k m
      cycleStarGeneralLeaf (max 1 (k - M)) (cycleStarGeneralCycle M (k - 1)) j.val :=
  rfl

private lemma cycleStarGeneral_injOn_of_edgeEquiv_injective {k m : ℕ} (hk : 3 ≤ k)
    {φ : Fin k ⊕ Fin m → ℕ}
    (hinj : Function.Injective (fun x : Fin k ⊕ Fin m ↦
      edgeWeight φ (cycleStarEdgeEquiv hk x).1)) :
    Set.InjOn (edgeWeight φ) (cycleStarGraph k m).edgeSet := by
  intro e₁ he₁ e₂ he₂ hweq
  let x₁ := (cycleStarEdgeEquiv hk).symm ⟨e₁, he₁⟩
  let x₂ := (cycleStarEdgeEquiv hk).symm ⟨e₂, he₂⟩
  have hx₁ : (cycleStarEdgeEquiv hk x₁).1 = e₁ :=
    congrArg Subtype.val ((cycleStarEdgeEquiv hk).apply_symm_apply ⟨e₁, he₁⟩)
  have hx₂ : (cycleStarEdgeEquiv hk x₂).1 = e₂ :=
    congrArg Subtype.val ((cycleStarEdgeEquiv hk).apply_symm_apply ⟨e₂, he₂⟩)
  have hxeq : x₁ = x₂ := hinj (by dsimp only; rw [hx₁, hx₂, hweq])
  rw [← hx₁, ← hx₂, hxeq]

private lemma cycleStarTargetBound_arith {k m : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) :
    3 ≤ cycleStarTargetBound k m ∧
      k + m + 1 ≤ 2 * cycleStarTargetBound k m ∧
      m + 2 ≤ cycleStarTargetBound k m ∧
      k - 1 ≤ 2 * cycleStarTargetBound k m - 3 ∧
      max 1 (k - cycleStarTargetBound k m) + m + 1 ≤ cycleStarTargetBound k m := by
  rw [cycleStarTargetBound_def]
  omega

private lemma cycleStarGeneralCycle_bounds {M i : ℕ} (hM : 3 ≤ M) (hi : i ≤ 2 * M - 3) :
    1 ≤ cycleStarGeneralCycle M i ∧ cycleStarGeneralCycle M i ≤ M := by
  simp only [cycleStarGeneralCycle]
  split_ifs <;> omega

private lemma cycleStarGeneralCycle_zero (M : ℕ) :
    cycleStarGeneralCycle M 0 = M := by
  simp [cycleStarGeneralCycle]

private lemma cycleStarGeneralCycle_zero_add_one {M : ℕ} (hM : 3 ≤ M) :
    cycleStarGeneralCycle M 0 + cycleStarGeneralCycle M 1 = M + 1 := by
  have h1 : 1 ≤ M := by omega
  simp [cycleStarGeneralCycle, h1]

private lemma cycleStarGeneralCycle_add_succ {M i : ℕ} (hi1 : 1 ≤ i) :
    cycleStarGeneralCycle M i + cycleStarGeneralCycle M (i + 1) =
      if i < M then i + 1 else i + 2 := by
  have hi0 : i ≠ 0 := by omega
  have hi10 : i + 1 ≠ 0 := by omega
  simp only [cycleStarGeneralCycle, hi0, hi10, ↓reduceIte]
  split_ifs <;> omega

private lemma max_lt_cycleStarGeneralCycle_pred {k M : ℕ} (hk : 4 ≤ k) (hM : 3 ≤ M)
    (hkM : k - 1 ≤ 2 * M - 3) :
    max 1 (k - M) < cycleStarGeneralCycle M (k - 1) := by
  unfold cycleStarGeneralCycle
  split_ifs <;> omega

private lemma cycleStarGeneralLeaf_props {b ck1 m M j : ℕ} (hb : 1 ≤ b)
    (hbM : b + m + 1 ≤ M) (hj : j < m) :
    1 ≤ cycleStarGeneralLeaf b ck1 j ∧
      cycleStarGeneralLeaf b ck1 j ≤ M ∧
      b + 1 ≤ cycleStarGeneralLeaf b ck1 j ∧
      cycleStarGeneralLeaf b ck1 j ≠ ck1 := by
  unfold cycleStarGeneralLeaf
  split_ifs <;> omega

private lemma cycleStarGeneralLeaf_injective {b ck1 j₁ j₂ : ℕ}
    (h : cycleStarGeneralLeaf b ck1 j₁ = cycleStarGeneralLeaf b ck1 j₂) :
    j₁ = j₂ := by
  unfold cycleStarGeneralLeaf at h
  split_ifs at h <;> omega

private lemma cycleStarGeneral_edgeWeight_inl {k m : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) (i : Fin k) :
    edgeWeight (cycleStarGeneralLabeling k m)
      (cycleStarEdgeEquiv (by omega) (.inl i)).1 =
      let M := cycleStarTargetBound k m
      if i.val = 0 then M + 1
      else if i.val < k - 1 then (if i.val < M then i.val + 1 else i.val + 2)
      else M + cycleStarGeneralCycle M (k - 1) := by
  obtain ⟨hM3, _, _, _, _⟩ := cycleStarTargetBound_arith hk hm
  rw [cycleStarEdgeEquiv_inl_val, edgeWeight_mk, cycleStarGeneralLabeling_inl_eq,
    cycleStarGeneralLabeling_inl_eq]
  dsimp only
  by_cases hi0 : i.val = 0
  · have hmod : (i.val + 1) % k = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hi0, ↓reduceIte]
    rw [← hi0, hmod, hi0]
    exact cycleStarGeneralCycle_zero_add_one hM3
  · by_cases hik : i.val < k - 1
    · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hi0, hik, hmod, ↓reduceIte]
      exact cycleStarGeneralCycle_add_succ (by omega)
    · have hi_eq : i.val = k - 1 := by omega
      have hmod : (i.val + 1) % k = 0 := by
        rw [show i.val + 1 = k by omega, Nat.mod_self]
      simp only [hi0, hik, ↓reduceIte]
      rw [hmod, hi_eq, cycleStarGeneralCycle_zero, add_comm]

private lemma cycleStarGeneral_edgeWeight_inr {k m : ℕ} (hk : 4 ≤ k) (j : Fin m) :
    edgeWeight (cycleStarGeneralLabeling k m)
      (cycleStarEdgeEquiv (by omega) (.inr j)).1 =
      let M := cycleStarTargetBound k m
      M + cycleStarGeneralLeaf (max 1 (k - M)) (cycleStarGeneralCycle M (k - 1)) j.val := by
  rw [cycleStarEdgeEquiv_inr_val, edgeWeight_mk, cycleStarGeneralLabeling_inl_eq,
    cycleStarGeneralLabeling_inr_eq]
  dsimp only
  unfold cycleStarGeneralCycle
  simp

end GeneralLabelingHelpers

/-- For every `4 ≤ k` and `1 ≤ m`, `SimpleGraph.cycleStarGeneralLabeling k m` is a vertex
`(cycleStarTargetBound k m)`-labeling. -/
theorem isVertexLabeling_cycleStarGeneralLabeling {k m : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) :
    IsVertexLabeling (cycleStarTargetBound k m) (cycleStarGeneralLabeling k m) := by
  obtain ⟨hM3, _, _, hkM, hbM⟩ := cycleStarTargetBound_arith hk hm
  rw [isVertexLabeling_iff]
  refine ⟨by omega, ?_⟩
  rintro (i | j)
  · rw [cycleStarGeneralLabeling_inl_eq]
    exact cycleStarGeneralCycle_bounds hM3 (by omega)
  · rw [cycleStarGeneralLabeling_inr_eq]
    obtain ⟨h1, h2, _, _⟩ := cycleStarGeneralLeaf_props (by omega) hbM j.isLt
    exact ⟨h1, h2⟩

/-- For every `4 ≤ k` and `1 ≤ m`, `SimpleGraph.cycleStarGeneralLabeling k m` is an edge-irregular
`(cycleStarTargetBound k m)`-labeling of `SimpleGraph.cycleStarGraph k m`. -/
theorem isEdgeIrregularLabeling_cycleStarGeneralLabeling {k m : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) :
    (cycleStarGraph k m).IsEdgeIrregularLabeling (cycleStarTargetBound k m)
      (cycleStarGeneralLabeling k m) := by
  rw [isEdgeIrregularLabeling_iff]
  refine ⟨isVertexLabeling_cycleStarGeneralLabeling hk hm, ?_⟩
  refine cycleStarGeneral_injOn_of_edgeEquiv_injective (by omega) ?_
  obtain ⟨hM3, _, _, hkM, hbM⟩ := cycleStarTargetBound_arith hk hm
  have hck1 :
      max 1 (k - cycleStarTargetBound k m) <
        cycleStarGeneralCycle (cycleStarTargetBound k m) (k - 1) :=
    max_lt_cycleStarGeneralCycle_pred hk hM3 hkM
  intro x₁ x₂ hweq
  dsimp only at hweq
  rcases x₁ with i₁ | j₁ <;> rcases x₂ with i₂ | j₂
  · rw [cycleStarGeneral_edgeWeight_inl hk hm i₁,
      cycleStarGeneral_edgeWeight_inl hk hm i₂] at hweq
    dsimp only at hweq
    congr 1
    apply Fin.ext
    split_ifs at hweq <;> omega
  · rw [cycleStarGeneral_edgeWeight_inl hk hm i₁,
      cycleStarGeneral_edgeWeight_inr hk j₂] at hweq
    dsimp only at hweq
    obtain ⟨_, _, hleaf_lo, hleaf_ne⟩ :=
      cycleStarGeneralLeaf_props
        (ck1 := cycleStarGeneralCycle (cycleStarTargetBound k m) (k - 1))
        (by omega) hbM j₂.isLt
    exfalso
    split_ifs at hweq <;> omega
  · rw [cycleStarGeneral_edgeWeight_inr hk j₁,
      cycleStarGeneral_edgeWeight_inl hk hm i₂] at hweq
    dsimp only at hweq
    obtain ⟨_, _, hleaf_lo, hleaf_ne⟩ :=
      cycleStarGeneralLeaf_props
        (ck1 := cycleStarGeneralCycle (cycleStarTargetBound k m) (k - 1))
        (by omega) hbM j₁.isLt
    exfalso
    split_ifs at hweq <;> omega
  · rw [cycleStarGeneral_edgeWeight_inr hk j₁,
      cycleStarGeneral_edgeWeight_inr hk j₂] at hweq
    dsimp only at hweq
    refine congrArg Sum.inr (Fin.ext (cycleStarGeneralLeaf_injective
      (b := max 1 (k - cycleStarTargetBound k m))
      (ck1 := cycleStarGeneralCycle (cycleStarTargetBound k m) (k - 1)) ?_))
    omega

/-! ### 3. Unified Exact Formula for All `k ≥ 3` and Unconditional Resolution -/

/-- Exact edge irregularity strength of `SimpleGraph.cycleStarGraph k m` for all `4 ≤ k` and
`1 ≤ m`: `(cycleStarGraph k m).edgeIrregularityStrength = max ⌈((k + m : ℚ) + 1) / 2⌉₊ (m + 2)`. -/
theorem edgeIrregularityStrength_cycleStarGraph_of_four_le_leaf {k m : ℕ} (hk : 4 ≤ k)
    (hm : 1 ≤ m) :
    (cycleStarGraph k m).edgeIrregularityStrength =
      max ⌈((k + m : ℚ) + 1) / 2⌉₊ (m + 2) := by
  have hk3 : 3 ≤ k := by omega
  have hcast : ((k + m : ℕ) : ℚ) = (k + m : ℚ) := by push_cast; rfl
  refine edgeIrregularityStrength_eq_of_le_max ?_ ?_
  · rw [card_edgeFinset_cycleStarGraph hk3, maxDegree_cycleStarGraph hk3, hcast]
  · rw [← cycleStarTargetBound_eq_max_ceil]
    exact ⟨cycleStarGeneralLabeling k m, isEdgeIrregularLabeling_cycleStarGeneralLabeling hk hm⟩

private def cycleStarGeneralThreeLabeling (m : ℕ) : Fin 3 ⊕ Fin m → ℕ
  | .inl i => if i.val = 0 then 1 else if i.val = 1 then m + 1 else m + 2
  | .inr j => j.val + 1

private theorem isEdgeIrregularLabeling_cycleStarGeneralThreeLabeling {m : ℕ} (hm : 1 ≤ m) :
    (cycleStarGraph 3 m).IsEdgeIrregularLabeling (m + 2) (cycleStarGeneralThreeLabeling m) := by
  rw [isEdgeIrregularLabeling_iff, isVertexLabeling_iff]
  refine ⟨⟨by omega, ?_⟩, cycleStarGeneral_injOn_of_edgeEquiv_injective (by decide) ?_⟩
  · rintro (i | j)
    · fin_cases i <;> simp [cycleStarGeneralThreeLabeling]
    · simp only [cycleStarGeneralThreeLabeling]; omega
  · rintro (i₁ | j₁) (i₂ | j₂) hweq
    · by_cases hij : i₁ = i₂
      · rw [hij]
      · dsimp only at hweq
        rw [cycleStarEdgeEquiv_inl_val, cycleStarEdgeEquiv_inl_val, edgeWeight_mk,
          edgeWeight_mk] at hweq
        fin_cases i₁ <;> fin_cases i₂ <;> dsimp [cycleStarGeneralThreeLabeling] at hweq <;> omega
    · dsimp only at hweq
      rw [cycleStarEdgeEquiv_inl_val, cycleStarEdgeEquiv_inr_val, edgeWeight_mk,
        edgeWeight_mk] at hweq
      fin_cases i₁ <;> dsimp [cycleStarGeneralThreeLabeling] at hweq <;> omega
    · dsimp only at hweq
      rw [cycleStarEdgeEquiv_inr_val, cycleStarEdgeEquiv_inl_val, edgeWeight_mk,
        edgeWeight_mk] at hweq
      fin_cases i₂ <;> dsimp [cycleStarGeneralThreeLabeling] at hweq <;> omega
    · simp only [cycleStarEdgeEquiv_inr_val, edgeWeight_mk,
        cycleStarGeneralThreeLabeling, ↓reduceIte] at hweq
      exact congrArg Sum.inr (Fin.ext (by omega))

/-- Unified exact formula for the edge irregularity strength of `SimpleGraph.cycleStarGraph k m`
across all cycle lengths `3 ≤ k` and positive leaf counts `1 ≤ m`. -/
theorem edgeIrregularityStrength_cycleStarGraph_eq_max {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    (cycleStarGraph k m).edgeIrregularityStrength =
      max ⌈((k + m : ℚ) + 1) / 2⌉₊ (m + 2) := by
  by_cases hk4 : 4 ≤ k
  · exact edgeIrregularityStrength_cycleStarGraph_of_four_le_leaf hk4 hm
  · obtain rfl : k = 3 := by omega
    have hcast : ((3 + m : ℕ) : ℚ) = ((3 : ℕ) + (m : ℚ)) := by push_cast; rfl
    have hmax : max ⌈(((3 : ℕ) + (m : ℚ)) + 1) / 2⌉₊ (m + 2) = m + 2 := by
      rw [← hcast, ceil_add_one_div_two_rat]
      omega
    rw [hmax]
    refine edgeIrregularityStrength_eq_of_le_max ?_
      ⟨cycleStarGeneralThreeLabeling m, isEdgeIrregularLabeling_cycleStarGeneralThreeLabeling hm⟩
    rw [card_edgeFinset_cycleStarGraph (by decide), maxDegree_cycleStarGraph (by decide), hcast,
      hmax]

/-- Exact edge irregularity strength of `SimpleGraph.cycleStarGraph k (n - k)` on `n` vertices for
all `3 ≤ k` and `1 ≤ n - k`. -/
theorem edgeIrregularityStrength_cycleStarGraph {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n - k) :
    (cycleStarGraph k (n - k)).edgeIrregularityStrength =
      max ⌈((n : ℚ) + 1) / 2⌉₊ (n - k + 2) := by
  rw [edgeIrregularityStrength_cycleStarGraph_eq_max hk hn]
  have hkn : (k : ℚ) + ((n - k : ℕ) : ℚ) = (n : ℚ) := by
    have hnat : k + (n - k) = n := by omega
    exact_mod_cast hnat
  rw [hkn]

/-- Exact edge irregularity strength of the indexed presentation
`SimpleGraph.cycleStarIndexedGraph k n` for all `3 ≤ k` and `1 ≤ n - k`. -/
theorem edgeIrregularityStrength_cycleStarIndexedGraph {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n - k) :
    (cycleStarIndexedGraph k n).edgeIrregularityStrength =
      max ⌈((n : ℚ) + 1) / 2⌉₊ (n - k + 2) := by
  rw [(cycleStarIndexedIso hk (by omega)).edgeIrregularityStrength_eq,
    edgeIrregularityStrength_cycleStarGraph hk hn]

/-- Exact two-branch formula for the edge irregularity strength of
`SimpleGraph.cycleStarGraph k (n - k)` whenever `8 ≤ k` and `1 ≤ n - k`. -/
theorem edgeIrregularityStrength_cycleStarGraph_of_eight_le {k n : ℕ} (hk : 8 ≤ k)
    (hn : 1 ≤ n - k) :
    (cycleStarGraph k (n - k)).edgeIrregularityStrength =
      if n ≤ 2 * k - 4 then ⌈((n : ℚ) + 1) / 2⌉₊ else n - k + 2 := by
  rw [edgeIrregularityStrength_cycleStarGraph (by omega) hn, ceil_add_one_div_two_rat]
  split_ifs <;> omega

/-- Exact two-branch formula for the edge irregularity strength of
`SimpleGraph.cycleStarIndexedGraph k n` whenever `8 ≤ k` and `1 ≤ n - k`. -/
theorem edgeIrregularityStrength_cycleStarIndexedGraph_of_eight_le {k n : ℕ} (hk : 8 ≤ k)
    (hn : 1 ≤ n - k) :
    (cycleStarIndexedGraph k n).edgeIrregularityStrength =
      if n ≤ 2 * k - 4 then ⌈((n : ℚ) + 1) / 2⌉₊ else n - k + 2 := by
  rw [(cycleStarIndexedIso (by omega) (by omega)).edgeIrregularityStrength_eq,
    edgeIrregularityStrength_cycleStarGraph_of_eight_le hk hn]

/-- Unconditional proof of `SimpleGraph.CycleStarEdgeIrregularityConjecture`. -/
theorem cycleStarEdgeIrregularityConjecture_holds : CycleStarEdgeIrregularityConjecture :=
  fun _ _ hk hn ↦ edgeIrregularityStrength_cycleStarGraph_of_eight_le hk hn

/-! ### 4. Concrete Intended-Domain Witnesses (`k ≥ 8`, Both Regimes) -/

/-- Ceiling-regime witness ($k = 8$, $m = 1$, $n = 9 \le 12 = 2k - 4$): the cycle-star graph
$CS_{8, 1}$ has edge irregularity strength `5`. -/
theorem edgeIrregularityStrength_cycleStarGraph_8_1 :
    (cycleStarGraph 8 1).edgeIrregularityStrength = 5 := by
  have h :=
    edgeIrregularityStrength_cycleStarGraph_of_eight_le (k := 8) (n := 9) (by decide) (by decide)
  rw [ceil_add_one_div_two_rat] at h
  exact h

/-- Strict ceiling-dominance witness on $CS_{8, 1}$: the maximum degree `3` is strictly smaller
than `(cycleStarGraph 8 1).edgeIrregularityStrength = 5`. -/
theorem maxDegree_lt_edgeIrregularityStrength_cycleStarGraph_8_1 :
    (cycleStarGraph 8 1).maxDegree < (cycleStarGraph 8 1).edgeIrregularityStrength := by
  rw [maxDegree_cycleStarGraph (by decide), edgeIrregularityStrength_cycleStarGraph_8_1]
  decide

/-- Maximum-degree-regime witness ($k = 8$, $m = 5$, $n = 13 \ge 13 = 2k - 3$): the cycle-star
graph $CS_{8, 5}$ has edge irregularity strength `7`. -/
theorem edgeIrregularityStrength_cycleStarGraph_8_5 :
    (cycleStarGraph 8 5).edgeIrregularityStrength = 7 := by
  simpa using
    edgeIrregularityStrength_cycleStarGraph_of_eight_le (k := 8) (n := 13) (by decide) (by decide)

/-- Indexed ceiling-regime witness ($k = 8$, $n = 9 \le 12 = 2k - 4$):
`(cycleStarIndexedGraph 8 9).edgeIrregularityStrength = 5`. -/
theorem edgeIrregularityStrength_cycleStarIndexedGraph_8_9 :
    (cycleStarIndexedGraph 8 9).edgeIrregularityStrength = 5 := by
  rw [edgeIrregularityStrength_cycleStarIndexedGraph_of_eight_le (by decide) (by decide),
    ceil_add_one_div_two_rat]
  decide

/-- Indexed maximum-degree-regime witness ($k = 8$, $n = 13 \ge 13 = 2k - 3$):
`(cycleStarIndexedGraph 8 13).edgeIrregularityStrength = 7`. -/
theorem edgeIrregularityStrength_cycleStarIndexedGraph_8_13 :
    (cycleStarIndexedGraph 8 13).edgeIrregularityStrength = 7 := by
  rw [edgeIrregularityStrength_cycleStarIndexedGraph_of_eight_le (by decide) (by decide)]
  decide

end Papers.arxiv_2405_12263
