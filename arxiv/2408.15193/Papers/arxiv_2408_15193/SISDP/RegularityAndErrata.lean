module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Das, Siddhartha Ganguly, Ashwin
   Aravind, Debasish Chatterjee, "Data-driven distributionally robust MPC for systems with
   multiplicative noise: A semi-infinite semi-definite programming approach", arXiv:2408.15193,
   https://arxiv.org/abs/2408.15193. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15193.SISDP.Problem

/-!
# Regularity Analysis and Counterexamples for the Relaxed Value Function

Examines Proposition `\ref{prop:regularity of G}` (`Problem_Setup.tex`, lines 96–109) of Das,
Ganguly, Aravind, and Chatterjee (`arXiv:2408.15193`) on `Matrix.SymmFrobenius (Fin n)`:

1. **Refutation of Proposition `\ref{prop:regularity of G}`(a) (non-convexity of `𝒢`)**:
   Constructs an explicit `2 × 2` compact convex matrix set `𝒜 = closedBall 0 2` with
   `IsStrictlyFeasible 2 𝒜 1` (hence `SlaterTupleAssumption 2 𝒜 1`) and two tuples
   `d⁺, d⁻ ∈ sampledConstraintSet 2 𝒜` whose midpoint `dMid` satisfies
   `relaxedValueReal 2 C 1 d⁺ ≤ -4 / 3`, `relaxedValueReal 2 C 1 d⁻ ≤ -4 / 3`, yet
   `relaxedValueReal 2 C 1 dMid = -1`, proving
   `¬ ConvexOn ℝ (sampledConstraintSet 2 𝒜) (relaxedValueReal 2 C 1)`.
2. **Refutation of Proposition `\ref{prop:regularity of G}`(b) (failure of upper
   semicontinuity under `SlaterTupleAssumption` alone)**:
   Constructs a convergent sequence `uscSeq : ℕ → Fin 3 → SemiInfiniteParam 2` in
   `sampledConstraintSet 2 (closedBall 0 2)` with
   `Filter.Tendsto uscSeq Filter.atTop (nhds uscLim)` such that
   `relaxedValueReal 2 C 1 (uscSeq k) = 0` for all `k` while `relaxedValueReal 2 C 1 uscLim = -1`,
   refuting upper semicontinuity without strict feasibility at the limit tuple.
3. **Repaired regularity theorems**:
   - `convexOn_relaxedValueRhs`: for fixed `(A^j, v_j)`, the finite-SDP value is convex in the
     right-hand-side vector `rhs : Fin (nBar n) → ℝ`.
   - `eventually_relaxedValue_lt_of_strictTuple`: local upper semicontinuity at any tuple
     admitting a strictly feasible matrix `Xbar` (`inner ℝ (d₀ j).1 Xbar < b` and
     `0 < (d₀ j).2 ⬝ᵥ (Xbar *ᵥ (d₀ j).2)`).

## Main declarations

- `Papers.«arxiv-2408.15193».not_convexOn_relaxedValueReal_prop_regularity_a`
- `Papers.«arxiv-2408.15193».not_usc_relaxedValueReal_prop_regularity_b`
- `Papers.«arxiv-2408.15193».convexOn_relaxedValueRhs`
- `Papers.«arxiv-2408.15193».eventually_relaxedValue_lt_of_strictTuple`

## Source correspondence

- `Problem_Setup.tex`, Proposition `\ref{prop:regularity of G}` (`\label{it:convexity}`,
  `\label{it:usc}`), lines 96–109.
-/

@[expose] public section

namespace Papers.arxiv_2408_15193

open Set Filter
open scoped Matrix RealInnerProductSpace

section RegularityCounterexamples

/-- Symmetric `2 × 2` matrix constructor in `Matrix.SymmFrobenius (Fin 2)`. -/
noncomputable def mkSymm2 (a c d : ℝ) : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm !![a, c; c, d]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)

@[simp] lemma mkSymm2_toMatrix (a c d : ℝ) :
    (mkSymm2 a c d).toMatrix = !![a, c; c, d] :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

private lemma inner_mkSymm2 (a₁ c₁ d₁ a₂ c₂ d₂ : ℝ) :
    inner ℝ (mkSymm2 a₁ c₁ d₁) (mkSymm2 a₂ c₂ d₂) =
      a₁ * a₂ + 2 * (c₁ * c₂) + d₁ * d₂ := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, mkSymm2_toMatrix, mkSymm2_toMatrix]
  simp [Fin.sum_univ_two]
  ring

private lemma quadForm_mkSymm2 (a c d x y : ℝ) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)).ofLp ⬝ᵥ
        ((mkSymm2 a c d).toMatrix *ᵥ (!₂[x, y] : EuclideanSpace ℝ (Fin 2)).ofLp) =
      a * (x * x) + 2 * c * (x * y) + d * (y * y) := by
  rw [mkSymm2_toMatrix]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

private lemma norm_sq_mkSymm2 (a c d : ℝ) :
    ‖mkSymm2 a c d‖ ^ 2 = a ^ 2 + 2 * c ^ 2 + d ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkSymm2]
  ring

private lemma mkSymm2_mem_closedBall_two {a c d : ℝ} (h : a ^ 2 + 2 * c ^ 2 + d ^ 2 ≤ 4) :
    mkSymm2 a c d ∈ Metric.closedBall (0 : Matrix.SymmFrobenius (Fin 2)) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg (mkSymm2 a c d), norm_sq_mkSymm2 a c d]

/-- Euclidean `2`-vector constructor in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

lemma mkVec2_def (x y : ℝ) : mkVec2 x y = (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) := rfl

private lemma norm_sq_mkVec2 (x y : ℝ) : ‖mkVec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [mkVec2, Fin.sum_univ_two]

private lemma mkVec2_mem_unitBall {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    mkVec2 x y ∈ unitBall 2 := by
  rw [unitBall_def, Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg (mkVec2 x y), norm_sq_mkVec2 x y]

private lemma symm2_eq_mkSymm2 (X : Matrix.SymmFrobenius (Fin 2)) :
    X = mkSymm2 (X.toMatrix 0 0) (X.toMatrix 0 1) (X.toMatrix 1 1) := by
  ext i j
  have hsym : X.toMatrix 1 0 = X.toMatrix 0 1 := (X.isSymm_toMatrix.apply 1 0).symm
  fin_cases i <;> fin_cases j <;> simp [mkSymm2_toMatrix, hsym]

/-- Compact, convex matrix index set `𝒜 = closedBall 0 2` in `Matrix.SymmFrobenius (Fin 2)`. -/
noncomputable def counterexampleIndexSet : Set (Matrix.SymmFrobenius (Fin 2)) :=
  Metric.closedBall 0 2

lemma counterexampleIndexSet_def :
    counterexampleIndexSet = Metric.closedBall (0 : Matrix.SymmFrobenius (Fin 2)) 2 := rfl

theorem isCompact_counterexampleIndexSet : IsCompact counterexampleIndexSet :=
  isCompact_closedBall 0 2

theorem convex_counterexampleIndexSet : Convex ℝ counterexampleIndexSet :=
  convex_closedBall 0 2

/-- `counterexampleIndexSet` satisfies uniform strict feasibility at `b = 1` via `(1/4) • I₂`. -/
theorem isStrictlyFeasible_counterexampleIndexSet :
    IsStrictlyFeasible 2 counterexampleIndexSet 1 := by
  refine ⟨mkSymm2 (1 / 4) 0 (1 / 4), ?_, ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (mkSymm2 (1 / 4) 0 (1 / 4)).isHermitian_toMatrix fun x hx ↦ ?_
    have hqf : star x ⬝ᵥ (mkSymm2 (1 / 4) 0 (1 / 4)).toMatrix *ᵥ x =
        (1 / 4 : ℝ) * (x 0 * x 0 + x 1 * x 1) := by
      rw [mkSymm2_toMatrix]
      simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hqf]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! hzero
      exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    rcases hne with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1)]
    · nlinarith [mul_self_nonneg (x 0), mul_self_pos.mpr h1]
  · intro A hA
    rw [counterexampleIndexSet_def, Metric.mem_closedBall, dist_zero_right] at hA
    have hAeq := symm2_eq_mkSymm2 A
    rw [hAeq] at hA ⊢
    set a := A.toMatrix 0 0
    set c := A.toMatrix 0 1
    set d := A.toMatrix 1 1
    have hnorm : a ^ 2 + 2 * c ^ 2 + d ^ 2 ≤ 4 := by
      rw [← norm_sq_mkSymm2]
      nlinarith [norm_nonneg (mkSymm2 a c d)]
    have had : (a + d) ^ 2 ≤ 8 := by
      nlinarith [sq_nonneg (a - d), sq_nonneg c]
    rw [inner_mkSymm2]
    nlinarith [sq_nonneg (a + d - 2)]

/-- Upper sample tuple `(A⁺, e₁), (A⁺, e₂), (A⁺, (3/5, 4/5))` for Proposition 2(a). -/
noncomputable def convPlusTuple : Fin (nBar 2) → SemiInfiniteParam 2
  | ⟨0, _⟩ => (mkSymm2 1 (1 / 2) 1, mkVec2 1 0)
  | ⟨1, _⟩ => (mkSymm2 1 (1 / 2) 1, mkVec2 0 1)
  | ⟨2, _⟩ => (mkSymm2 1 (1 / 2) 1, mkVec2 (3 / 5) (4 / 5))

/-- Lower sample tuple `(A⁻, e₁), (A⁻, e₂), (A⁻, (3/5, -4/5))` for Proposition 2(a). -/
noncomputable def convMinusTuple : Fin (nBar 2) → SemiInfiniteParam 2
  | ⟨0, _⟩ => (mkSymm2 1 (-1 / 2) 1, mkVec2 1 0)
  | ⟨1, _⟩ => (mkSymm2 1 (-1 / 2) 1, mkVec2 0 1)
  | ⟨2, _⟩ => (mkSymm2 1 (-1 / 2) 1, mkVec2 (3 / 5) (-4 / 5))

/-- Midpoint `(1/2) • convPlusTuple + (1/2) • convMinusTuple`. -/
noncomputable def convMidTuple : Fin (nBar 2) → SemiInfiniteParam 2 :=
  (1 / 2 : ℝ) • convPlusTuple + (1 / 2 : ℝ) • convMinusTuple

private lemma convPlusTuple_mem :
    convPlusTuple ∈ sampledConstraintSet 2 counterexampleIndexSet := by
  rw [mem_sampledConstraintSet_iff]
  intro j
  have hA := mkSymm2_mem_closedBall_two (a := 1) (c := 1 / 2) (d := 1) (by norm_num)
  fin_cases j
  · exact ⟨hA, mkVec2_mem_unitBall (by norm_num)⟩
  · exact ⟨hA, mkVec2_mem_unitBall (by norm_num)⟩
  · exact ⟨hA, mkVec2_mem_unitBall (by norm_num)⟩

private lemma convMinusTuple_mem :
    convMinusTuple ∈ sampledConstraintSet 2 counterexampleIndexSet := by
  rw [mem_sampledConstraintSet_iff]
  intro j
  have hA := mkSymm2_mem_closedBall_two (a := 1) (c := -1 / 2) (d := 1) (by norm_num)
  fin_cases j
  · exact ⟨hA, mkVec2_mem_unitBall (by norm_num)⟩
  · exact ⟨hA, mkVec2_mem_unitBall (by norm_num)⟩
  · exact ⟨hA, mkVec2_mem_unitBall (by norm_num)⟩

private lemma convMidTuple_mem :
    convMidTuple ∈ sampledConstraintSet 2 counterexampleIndexSet :=
  convex_sampledConstraintSet convex_counterexampleIndexSet
    convPlusTuple_mem convMinusTuple_mem (by norm_num) (by norm_num) (by norm_num)

private lemma convMidTuple_eval :
    convMidTuple ⟨0, by decide⟩ = (mkSymm2 1 0 1, mkVec2 1 0) ∧
    convMidTuple ⟨1, by decide⟩ = (mkSymm2 1 0 1, mkVec2 0 1) ∧
    convMidTuple ⟨2, by decide⟩ = (mkSymm2 1 0 1, mkVec2 (3 / 5) 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    · fin_cases i <;> fin_cases j <;>
        simp [convMidTuple, convPlusTuple, convMinusTuple] <;> norm_num
    · fin_cases i <;> simp [convMidTuple, convPlusTuple, convMinusTuple, mkVec2]; norm_num
  · ext i j
    · fin_cases i <;> fin_cases j <;>
        simp [convMidTuple, convPlusTuple, convMinusTuple] <;> norm_num
    · fin_cases i <;> simp [convMidTuple, convPlusTuple, convMinusTuple, mkVec2]; norm_num
  · ext i j
    · fin_cases i <;> fin_cases j <;>
        simp [convMidTuple, convPlusTuple, convMinusTuple] <;> norm_num
    · fin_cases i <;> simp [convMidTuple, convPlusTuple, convMinusTuple, mkVec2] <;> norm_num

/-- **Counterexample refuting Proposition `\ref{prop:regularity of G}`(a)**:
Even when `𝒜 = counterexampleIndexSet` is compact, convex, and strictly feasible (`b = 1`),
`relaxedValueReal 2 (mkSymm2 (-1) 0 0) 1` is **not** convex on `sampledConstraintSet 2 𝒜`:
at `convPlusTuple` and `convMinusTuple` both relaxed values are `≤ -4/3`, whereas at their
midpoint `convMidTuple` the relaxed value is `-1`. -/
theorem not_convexOn_relaxedValueReal_prop_regularity_a :
    let C : Matrix.SymmFrobenius (Fin 2) := mkSymm2 (-1) 0 0
    convPlusTuple ∈ sampledConstraintSet 2 counterexampleIndexSet ∧
    convMinusTuple ∈ sampledConstraintSet 2 counterexampleIndexSet ∧
    convMidTuple ∈ sampledConstraintSet 2 counterexampleIndexSet ∧
    relaxedValueReal 2 C 1 convPlusTuple ≤ -4 / 3 ∧
    relaxedValueReal 2 C 1 convMinusTuple ≤ -4 / 3 ∧
    relaxedValueReal 2 C 1 convMidTuple = -1 ∧
    ¬ ConvexOn ℝ (sampledConstraintSet 2 counterexampleIndexSet) (relaxedValueReal 2 C 1) := by
  intro C
  have hbPlus : BddBelow ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSet 2 1 convPlusTuple) := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    rw [mem_relaxedFeasibleSet_iff] at hX
    have hXeq := symm2_eq_mkSymm2 X
    have h0 := hX ⟨0, by decide⟩
    have h1 := hX ⟨1, by decide⟩
    have h2 := hX ⟨2, by decide⟩
    rw [hXeq] at h0 h1 h2 ⊢
    dsimp [convPlusTuple, C, mkVec2] at h0 h1 h2 ⊢
    rw [inner_mkSymm2, quadForm_mkSymm2] at h0 h1 h2
    rw [inner_mkSymm2]
    linarith [h0.1, h0.2, h1.2, h2.2]
  have hbMinus :
      BddBelow ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSet 2 1 convMinusTuple) := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    rw [mem_relaxedFeasibleSet_iff] at hX
    have hXeq := symm2_eq_mkSymm2 X
    have h0 := hX ⟨0, by decide⟩
    have h1 := hX ⟨1, by decide⟩
    have h2 := hX ⟨2, by decide⟩
    rw [hXeq] at h0 h1 h2 ⊢
    dsimp [convMinusTuple, C, mkVec2] at h0 h1 h2 ⊢
    rw [inner_mkSymm2, quadForm_mkSymm2] at h0 h1 h2
    rw [inner_mkSymm2]
    linarith [h0.1, h0.2, h1.2, h2.2]
  have hvalPlus : relaxedValueReal 2 C 1 convPlusTuple ≤ -4 / 3 := by
    rw [relaxedValueReal_def]
    refine le_trans (csInf_le hbPlus ⟨mkSymm2 (4 / 3) (-2 / 3) (1 / 3), ?_, rfl⟩) ?_
    · rw [mem_relaxedFeasibleSet_iff]
      intro j
      fin_cases j <;> (
        dsimp [convPlusTuple, mkVec2]
        rw [inner_mkSymm2, quadForm_mkSymm2]
        constructor <;> norm_num)
    · dsimp [C]; rw [inner_mkSymm2]; norm_num
  have hvalMinus : relaxedValueReal 2 C 1 convMinusTuple ≤ -4 / 3 := by
    rw [relaxedValueReal_def]
    refine le_trans (csInf_le hbMinus ⟨mkSymm2 (4 / 3) (2 / 3) (1 / 3), ?_, rfl⟩) ?_
    · rw [mem_relaxedFeasibleSet_iff]
      intro j
      fin_cases j <;> (
        dsimp [convMinusTuple, mkVec2]
        rw [inner_mkSymm2, quadForm_mkSymm2]
        constructor <;> norm_num)
    · dsimp [C]; rw [inner_mkSymm2]; norm_num
  obtain ⟨hm0, hm1, hm2⟩ := convMidTuple_eval
  have hXMid : mkSymm2 1 0 0 ∈ relaxedFeasibleSet 2 1 convMidTuple := by
    rw [mem_relaxedFeasibleSet_iff]
    intro j
    fin_cases j
    · rw [hm0]; dsimp [mkVec2]; rw [inner_mkSymm2, quadForm_mkSymm2]; constructor <;> norm_num
    · rw [hm1]; dsimp [mkVec2]; rw [inner_mkSymm2, quadForm_mkSymm2]; constructor <;> norm_num
    · rw [hm2]; dsimp [mkVec2]; rw [inner_mkSymm2, quadForm_mkSymm2]; constructor <;> norm_num
  have hvalMid : relaxedValueReal 2 C 1 convMidTuple = -1 := by
    rw [relaxedValueReal_def]
    have hneMid : ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSet 2 1 convMidTuple).Nonempty :=
      ⟨-1, mkSymm2 1 0 0, hXMid, by dsimp [C]; rw [inner_mkSymm2]; norm_num⟩
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-1, ?_⟩ ⟨mkSymm2 1 0 0, hXMid, by dsimp [C]; rw [inner_mkSymm2]; norm_num⟩
      rintro _ ⟨X, hX, rfl⟩
      rw [mem_relaxedFeasibleSet_iff] at hX
      have hXeq := symm2_eq_mkSymm2 X
      have h1 := hX ⟨1, by decide⟩
      rw [hm1, hXeq] at h1
      rw [hXeq]
      dsimp [C, mkVec2] at h1 ⊢
      rw [inner_mkSymm2, quadForm_mkSymm2] at h1
      rw [inner_mkSymm2]
      linarith [h1.1, h1.2]
    · refine le_csInf hneMid ?_
      rintro _ ⟨X, hX, rfl⟩
      rw [mem_relaxedFeasibleSet_iff] at hX
      have hXeq := symm2_eq_mkSymm2 X
      have h1 := hX ⟨1, by decide⟩
      rw [hm1, hXeq] at h1
      rw [hXeq]
      dsimp [C, mkVec2] at h1 ⊢
      rw [inner_mkSymm2, quadForm_mkSymm2] at h1
      rw [inner_mkSymm2]
      linarith [h1.1, h1.2]
  refine ⟨convPlusTuple_mem, convMinusTuple_mem, convMidTuple_mem,
    hvalPlus, hvalMinus, hvalMid, ?_⟩
  intro hconv
  have hineq := hconv.2 convPlusTuple_mem convMinusTuple_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change relaxedValueReal 2 C 1 convMidTuple ≤
    (1 / 2 : ℝ) • relaxedValueReal 2 C 1 convPlusTuple +
      (1 / 2 : ℝ) • relaxedValueReal 2 C 1 convMinusTuple at hineq
  simp only [smul_eq_mul] at hineq
  linarith

/-- Sequence of unit-ball vectors `(1/(2(k+1)), 0)` converging to `0` in `ℝ²`. -/
noncomputable def vSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkVec2 (1 / (2 * ((k : ℝ) + 1))) 0

/-- Limit vector `0` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vLim : EuclideanSpace ℝ (Fin 2) := mkVec2 0 0

private lemma vSeq_mem_unitBall (k : ℕ) : vSeq k ∈ unitBall 2 := by
  refine mkVec2_mem_unitBall ?_
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
  have h1 : (1 / (2 * ((k : ℝ) + 1))) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma vLim_mem_unitBall : vLim ∈ unitBall 2 :=
  mkVec2_mem_unitBall (by norm_num)

private lemma tendsto_vSeq : Filter.Tendsto vSeq Filter.atTop (nhds vLim) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (2 * ε))
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hsub : vSeq k - vLim = mkVec2 (1 / (2 * ((k : ℝ) + 1))) 0 := by
    ext i
    fin_cases i <;> simp [vSeq, vLim, mkVec2]
  rw [hsub]
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
  have hnorm : ‖mkVec2 (1 / (2 * ((k : ℝ) + 1))) 0‖ = 1 / (2 * ((k : ℝ) + 1)) := by
    have hsq := norm_sq_mkVec2 (1 / (2 * ((k : ℝ) + 1))) 0
    have hpos : 0 ≤ 1 / (2 * ((k : ℝ) + 1)) := by positivity
    nlinarith [norm_nonneg (mkVec2 (1 / (2 * ((k : ℝ) + 1))) 0),
      sq_nonneg (‖mkVec2 (1 / (2 * ((k : ℝ) + 1))) 0‖ - 1 / (2 * ((k : ℝ) + 1)))]
  rw [hnorm]
  have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 1 / (2 * ε) < (k : ℝ) + 1 := by linarith
  rw [div_lt_iff₀ (by positivity)]
  calc
    1 = ε * (2 * (1 / (2 * ε))) := by field_simp [hε.ne']
    _ < ε * (2 * ((k : ℝ) + 1)) := by nlinarith

/-- Sample sequence refuting upper semicontinuity of `relaxedValueReal` on
`sampledConstraintSet`. -/
noncomputable def uscSeq (k : ℕ) : Fin (nBar 2) → SemiInfiniteParam 2
  | ⟨0, _⟩ => (mkSymm2 (-1) 0 0, vSeq k)
  | ⟨1, _⟩ => (mkSymm2 0 0 1, 0)
  | ⟨2, _⟩ => (mkSymm2 0 0 1, 0)

/-- Limit sample tuple of `uscSeq`. -/
noncomputable def uscLim : Fin (nBar 2) → SemiInfiniteParam 2
  | ⟨0, _⟩ => (mkSymm2 (-1) 0 0, vLim)
  | ⟨1, _⟩ => (mkSymm2 0 0 1, 0)
  | ⟨2, _⟩ => (mkSymm2 0 0 1, 0)

/-- **Counterexample refuting Proposition `\ref{prop:regularity of G}`(b)**:
Even when `𝒜 = counterexampleIndexSet` is compact, convex, and strictly feasible (`b = 1`),
`uscSeq k → uscLim` inside `sampledConstraintSet 2 𝒜` satisfies `relaxedValueReal 2 C 1
(uscSeq k) = 0` for every `k : ℕ` while `relaxedValueReal 2 C 1 uscLim = -1`,
refuting `UpperSemicontinuousOn (relaxedValueReal 2 C 1) (sampledConstraintSet 2 𝒜)`. -/
theorem not_usc_relaxedValueReal_prop_regularity_b :
    let C : Matrix.SymmFrobenius (Fin 2) := mkSymm2 1 0 0
    (∀ k, uscSeq k ∈ sampledConstraintSet 2 counterexampleIndexSet) ∧
    uscLim ∈ sampledConstraintSet 2 counterexampleIndexSet ∧
    Filter.Tendsto uscSeq Filter.atTop (nhds uscLim) ∧
    (∀ k, relaxedValueReal 2 C 1 (uscSeq k) = 0) ∧
    relaxedValueReal 2 C 1 uscLim = -1 ∧
    ¬ UpperSemicontinuousOn (relaxedValueReal 2 C 1)
      (sampledConstraintSet 2 counterexampleIndexSet) := by
  intro C
  have hA1 : mkSymm2 (-1) 0 0 ∈ counterexampleIndexSet :=
    mkSymm2_mem_closedBall_two (by norm_num)
  have hA2 : mkSymm2 0 0 1 ∈ counterexampleIndexSet :=
    mkSymm2_mem_closedBall_two (by norm_num)
  have hmemSeq : ∀ k, uscSeq k ∈ sampledConstraintSet 2 counterexampleIndexSet := by
    intro k
    rw [mem_sampledConstraintSet_iff]
    intro j
    fin_cases j
    · exact ⟨hA1, vSeq_mem_unitBall k⟩
    · exact ⟨hA2, zero_mem_unitBall 2⟩
    · exact ⟨hA2, zero_mem_unitBall 2⟩
  have hmemLim : uscLim ∈ sampledConstraintSet 2 counterexampleIndexSet := by
    rw [mem_sampledConstraintSet_iff]
    intro j
    fin_cases j
    · exact ⟨hA1, vLim_mem_unitBall⟩
    · exact ⟨hA2, zero_mem_unitBall 2⟩
    · exact ⟨hA2, zero_mem_unitBall 2⟩
  have htend : Filter.Tendsto uscSeq Filter.atTop (nhds uscLim) := by
    rw [tendsto_pi_nhds]
    intro j
    fin_cases j
    · dsimp [uscSeq, uscLim]
      rw [nhds_prod_eq]
      exact tendsto_const_nhds.prodMk tendsto_vSeq
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hvalSeq : ∀ k, relaxedValueReal 2 C 1 (uscSeq k) = 0 := by
    intro k
    rw [relaxedValueReal_def]
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
    have hzeroMem : (0 : Matrix.SymmFrobenius (Fin 2)) ∈ relaxedFeasibleSet 2 1 (uscSeq k) := by
      rw [mem_relaxedFeasibleSet_iff]
      intro j
      simp
    have hlow : ∀ X ∈ relaxedFeasibleSet 2 1 (uscSeq k), (0 : ℝ) ≤ inner ℝ C X := by
      intro X hX
      rw [mem_relaxedFeasibleSet_iff] at hX
      have hXeq := symm2_eq_mkSymm2 X
      have h0 := (hX ⟨0, by decide⟩).2
      rw [hXeq] at h0 ⊢
      dsimp [uscSeq, vSeq, C, mkVec2] at h0 ⊢
      rw [quadForm_mkSymm2] at h0
      rw [inner_mkSymm2]
      have hcoef : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) * (1 / (2 * ((k : ℝ) + 1))) := by positivity
      have hx0 : 0 ≤ X.toMatrix 0 0 := by nlinarith
      linarith
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨(0 : ℝ), ?_⟩ ⟨0, hzeroMem, inner_zero_right C⟩
      rintro _ ⟨X, hX, rfl⟩
      exact hlow X hX
    · refine le_csInf ⟨0, 0, hzeroMem, inner_zero_right C⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      exact hlow X hX
  have hvalLim : relaxedValueReal 2 C 1 uscLim = -1 := by
    rw [relaxedValueReal_def]
    have hXmem : mkSymm2 (-1) 0 0 ∈ relaxedFeasibleSet 2 1 uscLim := by
      rw [mem_relaxedFeasibleSet_iff]
      intro j
      fin_cases j
      · dsimp [uscLim, vLim, mkVec2]
        rw [inner_mkSymm2, quadForm_mkSymm2]
        constructor <;> norm_num
      · dsimp [uscLim]
        rw [inner_mkSymm2]
        constructor
        · norm_num
        · simp
      · dsimp [uscLim]
        rw [inner_mkSymm2]
        constructor
        · norm_num
        · simp
    have hlow : ∀ X ∈ relaxedFeasibleSet 2 1 uscLim, (-1 : ℝ) ≤ inner ℝ C X := by
      intro X hX
      rw [mem_relaxedFeasibleSet_iff] at hX
      have hXeq := symm2_eq_mkSymm2 X
      have h0 := (hX ⟨0, by decide⟩).1
      rw [hXeq] at h0 ⊢
      dsimp [uscLim, C] at h0 ⊢
      rw [inner_mkSymm2] at h0 ⊢
      linarith
    refine le_antisymm ?_ ?_
    · refine le_trans (csInf_le ⟨(-1 : ℝ), ?_⟩ ⟨_, hXmem, ?_⟩) le_rfl
      · rintro _ ⟨X, hX, rfl⟩
        exact hlow X hX
      · dsimp [C]; rw [inner_mkSymm2]; norm_num
    · refine le_csInf ⟨-1, _, hXmem, by dsimp [C]; rw [inner_mkSymm2]; norm_num⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      exact hlow X hX
  refine ⟨hmemSeq, hmemLim, htend, hvalSeq, hvalLim, ?_⟩
  intro husc
  have hlt : relaxedValueReal 2 C 1 uscLim < -1 / 2 := by rw [hvalLim]; norm_num
  have hev : ∀ᶠ y in nhdsWithin uscLim (sampledConstraintSet 2 counterexampleIndexSet),
      relaxedValueReal 2 C 1 y < -1 / 2 :=
    husc uscLim hmemLim (-1 / 2) hlt
  have hmem_within : Tendsto uscSeq atTop
      (nhdsWithin uscLim (sampledConstraintSet 2 counterexampleIndexSet)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall hmemSeq)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hmem_within.eventually hev)
  have hK0 : relaxedValueReal 2 C 1 (uscSeq K) < -1 / 2 := hK K (Nat.le_refl K)
  have hKe : relaxedValueReal 2 C 1 (uscSeq K) = 0 := hvalSeq K
  rw [hKe] at hK0
  exact absurd hK0 (by norm_num)

end RegularityCounterexamples

section RegularityRepairs

/-- Parametric relaxed feasibility set with right-hand-side vector `rhs : Fin (nBar n) → ℝ`. -/
def relaxedFeasibleSetRhs (n : ℕ) (dbar : Fin (nBar n) → SemiInfiniteParam n)
    (rhs : Fin (nBar n) → ℝ) : Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | ∀ j : Fin (nBar n),
    inner ℝ (dbar j).1 X ≤ rhs j ∧ 0 ≤ (dbar j).2.ofLp ⬝ᵥ (X.toMatrix *ᵥ (dbar j).2.ofLp)}

@[simp, grind =] lemma mem_relaxedFeasibleSetRhs_iff {n : ℕ}
    (dbar : Fin (nBar n) → SemiInfiniteParam n) (rhs : Fin (nBar n) → ℝ)
    (X : Matrix.SymmFrobenius (Fin n)) :
    X ∈ relaxedFeasibleSetRhs n dbar rhs ↔
      ∀ j : Fin (nBar n),
        inner ℝ (dbar j).1 X ≤ rhs j ∧
          0 ≤ (dbar j).2.ofLp ⬝ᵥ (X.toMatrix *ᵥ (dbar j).2.ofLp) :=
  .rfl

/-- Real-valued optimal value of the finite SDP as a function of the RHS vector `rhs`. -/
noncomputable def relaxedValueRhs (n : ℕ) (C : Matrix.SymmFrobenius (Fin n))
    (dbar : Fin (nBar n) → SemiInfiniteParam n) (rhs : Fin (nBar n) → ℝ) : ℝ :=
  sInf ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar rhs)

lemma relaxedValueRhs_def (n : ℕ) (C : Matrix.SymmFrobenius (Fin n))
    (dbar : Fin (nBar n) → SemiInfiniteParam n) (rhs : Fin (nBar n) → ℝ) :
    relaxedValueRhs n C dbar rhs =
      sInf ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar rhs) :=
  rfl

/-- **Repaired Convexity (cf. Proposition `\ref{prop:regularity of G}`(a))**:
For a fixed tuple `dbar = ((A^j, v_j))_{j=1}^{nBar n}`, the finite-SDP value
`relaxedValueRhs n C dbar` is convex in the right-hand-side vector `rhs : Fin (nBar n) → ℝ` on its
effective domain `D` (where `relaxedFeasibleSetRhs n dbar rhs` is nonempty and bounded below). -/
theorem convexOn_relaxedValueRhs {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (dbar : Fin (nBar n) → SemiInfiniteParam n)
    {D : Set (Fin (nBar n) → ℝ)} (hD : Convex ℝ D)
    (hne : ∀ rhs ∈ D, (relaxedFeasibleSetRhs n dbar rhs).Nonempty)
    (hbdd : ∀ rhs ∈ D, BddBelow ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar rhs)) :
    ConvexOn ℝ D (relaxedValueRhs n C dbar) := by
  refine ⟨hD, fun rhs₁ hrhs₁ rhs₂ hrhs₂ a b ha hb hab ↦ ?_⟩
  rw [relaxedValueRhs_def, relaxedValueRhs_def, relaxedValueRhs_def]
  have hpair : ∀ r₁ ∈ (fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar rhs₁,
      ∀ r₂ ∈ (fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar rhs₂,
      sInf ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar (a • rhs₁ + b • rhs₂)) ≤
        a * r₁ + b * r₂ := by
    rintro _ ⟨X₁, hX₁, rfl⟩ _ ⟨X₂, hX₂, rfl⟩
    have hcomb_mem : a • X₁ + b • X₂ ∈ relaxedFeasibleSetRhs n dbar (a • rhs₁ + b • rhs₂) := by
      rw [mem_relaxedFeasibleSetRhs_iff] at hX₁ hX₂ ⊢
      intro j
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      refine ⟨add_le_add (mul_le_mul_of_nonneg_left (hX₁ j).1 ha)
        (mul_le_mul_of_nonneg_left (hX₂ j).1 hb), ?_⟩
      simp only [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hX₁ j).2) (mul_nonneg hb (hX₂ j).2)
    have hobj : inner ℝ C (a • X₁ + b • X₂) = a * inner ℝ C X₁ + b * inner ℝ C X₂ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [← hobj]
    exact csInf_le (hbdd _ (hD hrhs₁ hrhs₂ ha hb hab)) ⟨_, hcomb_mem, rfl⟩
  have h1 : ∀ r₁ ∈ (fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar rhs₁,
      sInf ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar (a • rhs₁ + b • rhs₂)) -
        a * r₁ ≤
      b * sInf ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar rhs₂) := by
    intro r₁ hr₁
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · simp only [zero_mul, sub_nonpos]
      obtain ⟨r₂, hr₂⟩ := (hne rhs₂ hrhs₂).image (fun X ↦ inner ℝ C X)
      have hp := hpair r₁ hr₁ r₂ hr₂
      simp only [zero_mul, add_zero] at hp
      exact hp
    · rw [← div_le_iff₀' hbpos]
      refine le_csInf ((hne rhs₂ hrhs₂).image _) fun r₂ hr₂ ↦ ?_
      rw [div_le_iff₀' hbpos]
      linarith [hpair r₁ hr₁ r₂ hr₂]
  rcases eq_or_lt_of_le ha with rfl | hapos
  · obtain ⟨r₁, hr₁⟩ := (hne rhs₁ hrhs₁).image (fun X ↦ inner ℝ C X)
    have h1' := h1 r₁ hr₁
    simp only [zero_mul, sub_zero] at h1'
    simp only [smul_eq_mul, zero_mul, zero_add]
    exact h1'
  · have h2 : sInf ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar (a • rhs₁ + b • rhs₂)) -
        b * sInf ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar rhs₂) ≤
        a * sInf ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSetRhs n dbar rhs₁) := by
      rw [← div_le_iff₀' hapos]
      refine le_csInf ((hne rhs₁ hrhs₁).image _) fun r₁ hr₁ ↦ ?_
      rw [div_le_iff₀' hapos]
      linarith [h1 r₁ hr₁]
    simp only [smul_eq_mul]
    linarith

/-- **Repaired Local Upper Semicontinuity (cf. Proposition `\ref{prop:regularity of G}`(b))**:
At any tuple `d₀` admitting a strictly feasible matrix `Xbar` (`inner ℝ (d₀ j).1 Xbar < b` and
`0 < (d₀ j).2 ⬝ᵥ (Xbar *ᵥ (d₀ j).2)` for all `j`), and any `r : ℝ` strictly above
`relaxedValueReal n C b d₀`, there is a neighborhood of `d₀` on which
`relaxedFeasibleSet n b d` is nonempty and `relaxedValue n C b d < (r : EReal)`. -/
theorem eventually_relaxedValue_lt_of_strictTuple {n : ℕ}
    (C : Matrix.SymmFrobenius (Fin n)) (b : ℝ)
    (d₀ : Fin (nBar n) → SemiInfiniteParam n)
    (hstrict : ∃ Xbar : Matrix.SymmFrobenius (Fin n), ∀ j : Fin (nBar n),
      inner ℝ (d₀ j).1 Xbar < b ∧
        0 < (d₀ j).2.ofLp ⬝ᵥ (Xbar.toMatrix *ᵥ (d₀ j).2.ofLp))
    {r : ℝ} (hr : relaxedValueReal n C b d₀ < r) :
    ∀ᶠ d in nhds d₀,
      (relaxedFeasibleSet n b d).Nonempty ∧ relaxedValue n C b d < (r : EReal) := by
  obtain ⟨Xbar, hXbar⟩ := hstrict
  have hne₀ : (relaxedFeasibleSet n b d₀).Nonempty :=
    ⟨Xbar, (mem_relaxedFeasibleSet_iff b d₀ Xbar).mpr fun j ↦
      ⟨(hXbar j).1.le, (hXbar j).2.le⟩⟩
  have hlt_obj : ∃ X₀ ∈ relaxedFeasibleSet n b d₀, inner ℝ C X₀ < r := by
    by_contra! hge
    have hle : r ≤ relaxedValueReal n C b d₀ := by
      rw [relaxedValueReal_def]
      exact le_csInf (hne₀.image _) fun y ⟨X, hX, hy⟩ ↦ hy ▸ hge X hX
    linarith
  obtain ⟨X₀, hX₀, hCX₀⟩ := hlt_obj
  obtain ⟨rMid, hrMid₁, hrMid₂⟩ := exists_between hCX₀
  set diff : ℝ := inner ℝ C Xbar - inner ℝ C X₀
  have hex_theta : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ inner ℝ C X₀ + θ * diff < rMid := by
    rcases le_or_gt diff 0 with hdiff | hdiff
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      nlinarith
    · refine ⟨min (1 / 2) ((rMid - inner ℝ C X₀) / (2 * diff)),
        lt_min (by norm_num) (by positivity),
        (min_le_left _ _).trans_lt (by norm_num), ?_⟩
      have hle : min (1 / 2) ((rMid - inner ℝ C X₀) / (2 * diff)) ≤
          (rMid - inner ℝ C X₀) / (2 * diff) := min_le_right _ _
      have hprod : min (1 / 2) ((rMid - inner ℝ C X₀) / (2 * diff)) * diff ≤
          (rMid - inner ℝ C X₀) / 2 := by
        calc
          min (1 / 2) ((rMid - inner ℝ C X₀) / (2 * diff)) * diff
              ≤ ((rMid - inner ℝ C X₀) / (2 * diff)) * diff :=
            mul_le_mul_of_nonneg_right hle hdiff.le
          _ = (rMid - inner ℝ C X₀) / 2 := by
            field_simp [hdiff.ne']
      linarith
  obtain ⟨θ, hθ0, hθ1, hCθ⟩ := hex_theta
  set Xθ : Matrix.SymmFrobenius (Fin n) := (1 - θ) • X₀ + θ • Xbar
  have hCXθ : inner ℝ C Xθ < rMid := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith
  have hstrictθ : ∀ j : Fin (nBar n),
      inner ℝ (d₀ j).1 Xθ < b ∧
        0 < (d₀ j).2.ofLp ⬝ᵥ (Xθ.toMatrix *ᵥ (d₀ j).2.ofLp) := by
    intro j
    rw [mem_relaxedFeasibleSet_iff] at hX₀
    constructor
    · rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : (1 - θ) * inner ℝ (d₀ j).1 X₀ ≤ (1 - θ) * b :=
        mul_le_mul_of_nonneg_left (hX₀ j).1 (by linarith)
      have h2 : θ * inner ℝ (d₀ j).1 Xbar < θ * b :=
        mul_lt_mul_of_pos_left (hXbar j).1 hθ0
      linarith
    · simp only [Xθ, map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have h1 : 0 ≤ (1 - θ) * ((d₀ j).2.ofLp ⬝ᵥ (X₀.toMatrix *ᵥ (d₀ j).2.ofLp)) :=
        mul_nonneg (by linarith) (hX₀ j).2
      have h2 : 0 < θ * ((d₀ j).2.ofLp ⬝ᵥ (Xbar.toMatrix *ᵥ (d₀ j).2.ofLp)) :=
        mul_pos hθ0 (hXbar j).2
      linarith
  have hev_all : ∀ j : Fin (nBar n), ∀ᶠ d in nhds d₀,
      inner ℝ (d j).1 Xθ < b ∧
        0 < (d j).2.ofLp ⬝ᵥ (Xθ.toMatrix *ᵥ (d j).2.ofLp) := by
    intro j
    have hcontA : Continuous fun d : Fin (nBar n) → SemiInfiniteParam n ↦
        inner ℝ (d j).1 Xθ :=
      (continuous_inner.comp ((continuous_fst.comp (continuous_apply j)).prodMk
        continuous_const))
    have hcontV : Continuous fun d : Fin (nBar n) → SemiInfiniteParam n ↦
        (d j).2.ofLp ⬝ᵥ (Xθ.toMatrix *ᵥ (d j).2.ofLp) := by
      have hlp : Continuous fun d : Fin (nBar n) → SemiInfiniteParam n ↦
          ((d j).2.ofLp : Fin n → ℝ) :=
        continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
          (continuous_snd.comp (continuous_apply j))
      have hmv : Continuous fun v : Fin n → ℝ ↦ Xθ.toMatrix *ᵥ v :=
        Xθ.toMatrix.mulVecLin.continuous_of_finiteDimensional
      exact Continuous.dotProduct hlp (hmv.comp hlp)
    exact (hcontA.tendsto d₀).eventually (eventually_lt_nhds (hstrictθ j).1) |>.and
      ((hcontV.tendsto d₀).eventually (eventually_gt_nhds (hstrictθ j).2))
  refine (eventually_all.mpr hev_all).mono fun d hd ↦ ?_
  have hXθ_mem : Xθ ∈ relaxedFeasibleSet n b d :=
    (mem_relaxedFeasibleSet_iff b d Xθ).mpr fun j ↦ ⟨(hd j).1.le, (hd j).2.le⟩
  refine ⟨⟨Xθ, hXθ_mem⟩, ?_⟩
  rw [relaxedValue_def]
  exact lt_of_le_of_lt (sInf_le ⟨Xθ, hXθ_mem, rfl⟩) (EReal.coe_lt_coe_iff.mpr (hCXθ.trans hrMid₂))

end RegularityRepairs

end Papers.arxiv_2408_15193
