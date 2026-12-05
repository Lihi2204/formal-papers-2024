module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "The extremal generalised
   Randić index for a given degree range", arXiv:2402.01346 (v2),
   https://arxiv.org/abs/2402.01346v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Randic
public import Papers.arxiv_2402_01346.DegreeRange
public import Papers.arxiv_2402_01346.GeneralRandicKernel

/-!
# Extremal Generalised Randić Index for a Given Degree Range (`arxiv-2402.01346`)

Formalization of Haslegrave's complete classification of extremal values and extremal graphs for
the generalised Randić index $R_\alpha(G) = \sum_{uv \in E(G)} (d_u d_v)^\alpha$ on finite simple
graphs with `0 < δ < Δ`, `δ ≤ G.minDegree`, and `G.maxDegree ≤ Δ`:

1. **Kernel bridge**: connects `SimpleGraph.generalRandicIndex` to `SimpleGraph.edgeDegreeSum` and
   identifies the associated degree-range kernel with `Papers.arxiv_2402_01346.randicKernel`.
2. **Lower bound Regime (1)** (`α ≤ log_{Δ/δ}(2 / (1 + Δ / δ))`):
   `(Δ ^ (1 + 2 * α) / 2) * |V| ≤ G.generalRandicIndex α`, with uniqueness (`IsRegularOfDegree Δ`)
   for strict inequality and exact boundary characterization at `α = randicLowerThreshold δ Δ`.
3. **Lower bound Regime (2)** (`randicLowerThreshold δ Δ ≤ α ≤ randicUpperThreshold δ Δ`):
   `((δ * Δ) ^ (1 + α) / (δ + Δ)) * |V| ≤ G.generalRandicIndex α`, with uniqueness
   (`IsBiregularOfDegrees δ Δ`) on the open interval.
4. **Lower bound Regime (3)** (`log_{Δ/δ}((1 + Δ / δ) / (2 * (Δ / δ))) ≤ α`):
   `(δ ^ (1 + 2 * α) / 2) * |V| ≤ G.generalRandicIndex α`, with uniqueness (`IsRegularOfDegree δ`)
   for strict inequality and exact boundary characterization at `α = randicUpperThreshold δ Δ`.
5. **Upper bounds**:
   - for `α < -1 / 2`: `G.generalRandicIndex α ≤ (δ ^ (1 + 2 * α) / 2) * |V|` iff
     `IsRegularOfDegree δ`;
   - for `-1 / 2 < α`: `G.generalRandicIndex α ≤ (Δ ^ (1 + 2 * α) / 2) * |V|` iff
     `IsRegularOfDegree Δ`.
6. **Unified classification**: `haslegrave_generalRandicIndex_classification`.
7. **Intended-domain non-vacuity and sharpness witnesses** (`δ = 1, Δ = 2`): concrete witnesses
   at `α = -1`, `α = -1 / 2`, and `α = 0` on `K_3`, `K_{1,2}`, and `K_2`.

## Main declarations

- `Papers.arxiv_2402_01346.generalRandicIndex_eq_edgeDegreeSum`
- `Papers.arxiv_2402_01346.generalRandic_kernel_eq_randicKernel`
- `Papers.arxiv_2402_01346.generalRandicIndex_lower_of_le_threshold`
- `Papers.arxiv_2402_01346.generalRandicIndex_eq_lower_iff_isRegularOfDegree_of_lt_threshold`
- `Papers.arxiv_2402_01346.generalRandicIndex_eq_lower_at_lower_threshold`
- `Papers.arxiv_2402_01346.generalRandicIndex_lower_of_between_thresholds`
- `generalRandicIndex_eq_lower_iff_isBiregularOfDegrees_of_between_thresholds`
- `Papers.arxiv_2402_01346.generalRandicIndex_lower_of_threshold_le`
- `Papers.arxiv_2402_01346.generalRandicIndex_eq_lower_iff_isRegularOfDegree_of_threshold_lt`
- `Papers.arxiv_2402_01346.generalRandicIndex_eq_lower_at_upper_threshold`
- `Papers.arxiv_2402_01346.generalRandicIndex_upper_of_lt_neg_half`
- `Papers.arxiv_2402_01346.generalRandicIndex_eq_upper_iff_isRegularOfDegree_of_lt_neg_half`
- `Papers.arxiv_2402_01346.generalRandicIndex_upper_of_neg_half_lt`
- `Papers.arxiv_2402_01346.generalRandicIndex_eq_upper_iff_isRegularOfDegree_of_neg_half_lt`
- `Papers.arxiv_2402_01346.haslegrave_generalRandicIndex_classification`
- `Papers.arxiv_2402_01346.generalRandicIndex_regime_one_witness`
- `Papers.arxiv_2402_01346.generalRandicIndex_regime_two_witness`
- `Papers.arxiv_2402_01346.generalRandicIndex_regime_three_witness`

## Source correspondence

Corresponds to `randic-short-v2.tex` (`arXiv:2402.01346v2`,
Section 2, Theorem 3, lines 60–85), using the repaired threshold ordering
`randicLowerThreshold < randicUpperThreshold` for `c = Δ / δ > 1` (see `README.md`,
`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2402_01346

open SimpleGraph

/-! ### 1. Kernel Bridge -/

section Bridge

/-- Bridge between `SimpleGraph.generalRandicIndex` and `SimpleGraph.edgeDegreeSum`. -/
theorem generalRandicIndex_eq_edgeDegreeSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.generalRandicIndex α =
      G.edgeDegreeSum (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm]) :=
  G.generalRandicIndex_def α

/-- For positive integer degrees `1 ≤ x` and `1 ≤ y`, the degree-range kernel associated with
`((x * y : ℕ) : ℝ) ^ α` equals `SimpleGraph.randicKernel α (x : ℝ) (y : ℝ)`. -/
theorem generalRandic_kernel_eq_randicKernel (α : ℝ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ((x * y : ℕ) : ℝ) * (((x * y : ℕ) : ℝ) ^ α) / ((x + y : ℕ) : ℝ) =
      randicKernel α (x : ℝ) (y : ℝ) := by
  have hxy_pos : (0 : ℝ) < ((x * y : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hx hy
  rw [randicKernel_def, ← Nat.cast_mul x y, ← Nat.cast_add x y, Real.rpow_add hxy_pos,
    Real.rpow_one]

private lemma diag_kernel_eq_rpow (α : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ((d * d : ℕ) : ℝ) * (((d * d : ℕ) : ℝ) ^ α) / ((d + d : ℕ) : ℝ) =
      (d : ℝ) ^ (1 + 2 * α) / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [generalRandic_kernel_eq_randicKernel α hd hd, randicKernel_self α hd_pos]

private lemma offdiag_kernel_eq_rpow (α : ℝ) {δ Δ : ℕ} (hδ : 1 ≤ δ) (hΔ : 1 ≤ Δ) :
    ((δ * Δ : ℕ) : ℝ) * (((δ * Δ : ℕ) : ℝ) ^ α) / ((δ + Δ : ℕ) : ℝ) =
      ((δ * Δ : ℕ) : ℝ) ^ (1 + α) / ((δ + Δ : ℕ) : ℝ) := by
  rw [generalRandic_kernel_eq_randicKernel α hδ hΔ, randicKernel_def, ← Nat.cast_mul δ Δ,
    ← Nat.cast_add δ Δ]

end Bridge

/-! ### 2. Lower Bound Regime (1) -/

section LowerRegimeOne

variable {V : Type*} [Fintype V]

private lemma lower_regime_one_kernel_min {δ Δ : ℕ} (hδ0 : 0 < δ) (hδΔ : δ < Δ) {α : ℝ}
    (hα : α ≤ Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ)))
    {x y : ℕ} (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    ((Δ * Δ : ℕ) : ℝ) * (((Δ * Δ : ℕ) : ℝ) ^ α) / ((Δ + Δ : ℕ) : ℝ) ≤
      ((x * y : ℕ) : ℝ) * (((x * y : ℕ) : ℝ) ^ α) / ((x + y : ℕ) : ℝ) := by
  have hδ1 : 1 ≤ δ := hδ0
  have hΔ1 : 1 ≤ Δ := hδ1.trans hδΔ.le
  have hx1 : 1 ≤ x := hδ1.trans hx
  have hy1 : 1 ≤ y := hx1.trans hxy
  rw [generalRandic_kernel_eq_randicKernel α hΔ1 hΔ1,
    generalRandic_kernel_eq_randicKernel α hx1 hy1]
  rw [← randicLowerThreshold_def] at hα
  exact randicKernel_self_Delta_le_of_le_lower (by exact_mod_cast hδ0) (by exact_mod_cast hδΔ)
    hα (by exact_mod_cast hx) (by exact_mod_cast hxy) (by exact_mod_cast hy)

/-- Lower bound Regime (1) for the generalised Randić index: if `0 < δ < Δ`, `δ ≤ G.minDegree`,
`G.maxDegree ≤ Δ`, and `α ≤ Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ))`, then
`((Δ : ℝ) ^ (1 + 2 * α) / 2) * |V| ≤ G.generalRandicIndex α`. -/
theorem generalRandicIndex_lower_of_le_threshold
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ0 : 0 < δ) (hδΔ : δ < Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) {α : ℝ}
    (hα : α ≤ Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ))) :
    ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ≤ G.generalRandicIndex α := by
  have hδ1 : 1 ≤ δ := hδ0
  have hΔ1 : 1 ≤ Δ := hδ1.trans hδΔ.le
  rw [generalRandicIndex_eq_edgeDegreeSum, ← diag_kernel_eq_rpow α hΔ1]
  exact edgeDegreeSum_ge_of_minDegree_le_maxDegree G hδ0
    (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm])
    (fun x y hx hxy hy ↦ lower_regime_one_kernel_min hδ0 hδΔ hα hx hxy hy) hδ hΔ

/-- Strict interior equality characterization for Lower bound Regime (1): when
`α < Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ))`, equality holds if and only if `G` is
`Δ`-regular. -/
theorem generalRandicIndex_eq_lower_iff_isRegularOfDegree_of_lt_threshold
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ0 : 0 < δ) (hδΔ : δ < Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) {α : ℝ}
    (hα : α < Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ))) :
    G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
      G.IsRegularOfDegree Δ := by
  have hδ1 : 1 ≤ δ := hδ0
  have hΔ1 : 1 ≤ Δ := hδ1.trans hδΔ.le
  rw [generalRandicIndex_eq_edgeDegreeSum, ← diag_kernel_eq_rpow α hΔ1,
    ← isBiregularOfDegrees_self_iff G Δ]
  refine edgeDegreeSum_eq_iff_isBiregularOfDegrees_of_unique G hδ0 hΔ1 hΔ1
    (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm])
    (fun x y hx hxy hy ↦ lower_regime_one_kernel_min hδ0 hδΔ hα.le hx hxy hy)
    (fun x y hx hxy hy heq ↦ ?_) hδ hΔ
  have hx1 : 1 ≤ x := hδ1.trans hx
  have hy1 : 1 ≤ y := hx1.trans hxy
  rw [generalRandic_kernel_eq_randicKernel α hx1 hy1,
    generalRandic_kernel_eq_randicKernel α hΔ1 hΔ1] at heq
  rw [← randicLowerThreshold_def] at hα
  have hxy_real := (randicKernel_eq_self_Delta_iff_of_lt_lower (by exact_mod_cast hδ0)
    (by exact_mod_cast hδΔ) hα (by exact_mod_cast hx) (by exact_mod_cast hxy)
    (by exact_mod_cast hy)).mp heq
  exact ⟨by exact_mod_cast hxy_real.1, by exact_mod_cast hxy_real.2⟩

/-- Boundary equality characterization for Lower bound Regime (1): when
`α = Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ))`, both `Δ`-regular graphs and
`(δ, Δ)`-biregular graphs attain equality, and equality holds if and only if every edge has
degrees `(δ, Δ)`, `(Δ, δ)`, or `(Δ, Δ)`. -/
theorem generalRandicIndex_eq_lower_at_lower_threshold
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ0 : 0 < δ) (hδΔ : δ < Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) {α : ℝ}
    (hα : α = Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ))) :
    (G.IsRegularOfDegree Δ →
        G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ)) ∧
      (G.IsBiregularOfDegrees δ Δ →
        G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ)) ∧
      (G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
        ∀ ⦃u v : V⦄, G.Adj u v →
          (G.degree u = δ ∧ G.degree v = Δ) ∨
            (G.degree u = Δ ∧ G.degree v = δ) ∨
            (G.degree u = Δ ∧ G.degree v = Δ)) := by
  have hδ1 : 1 ≤ δ := hδ0
  have hΔ1 : 1 ≤ Δ := hδ1.trans hδΔ.le
  have hiff :
      G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
        ∀ ⦃u v : V⦄, G.Adj u v →
          (G.degree u = δ ∧ G.degree v = Δ) ∨
            (G.degree u = Δ ∧ G.degree v = δ) ∨
            (G.degree u = Δ ∧ G.degree v = Δ) := by
    rw [generalRandicIndex_eq_edgeDegreeSum, ← diag_kernel_eq_rpow α hΔ1]
    rw [edgeDegreeSum_eq_iff_adj_kernel_eq G hδ0
      (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm])
      (fun x y hx hxy hy ↦ lower_regime_one_kernel_min hδ0 hδΔ hα.le hx hxy hy) hδ hΔ]
    rw [← randicLowerThreshold_def] at hα
    refine forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ ?_
    have hdu_lo : δ ≤ G.degree u := hδ.trans (G.minDegree_le_degree u)
    have hdu_hi : G.degree u ≤ Δ := (G.degree_le_maxDegree u).trans hΔ
    have hdv_lo : δ ≤ G.degree v := hδ.trans (G.minDegree_le_degree v)
    have hdv_hi : G.degree v ≤ Δ := (G.degree_le_maxDegree v).trans hΔ
    have hdu1 : 1 ≤ G.degree u := hδ1.trans hdu_lo
    have hdv1 : 1 ≤ G.degree v := hδ1.trans hdv_lo
    rw [generalRandic_kernel_eq_randicKernel α hdu1 hdv1,
      generalRandic_kernel_eq_randicKernel α hΔ1 hΔ1]
    rcases le_total (G.degree u) (G.degree v) with huv | hvu
    · rw [randicKernel_eq_self_Delta_iff_of_eq_lower (by exact_mod_cast hδ0)
        (by exact_mod_cast hδΔ) hα (by exact_mod_cast hdu_lo) (by exact_mod_cast huv)
        (by exact_mod_cast hdv_hi)]
      simp only [Nat.cast_inj]
      omega
    · rw [randicKernel_comm α (G.degree u : ℝ) (G.degree v : ℝ),
        randicKernel_eq_self_Delta_iff_of_eq_lower (by exact_mod_cast hδ0)
        (by exact_mod_cast hδΔ) hα (by exact_mod_cast hdv_lo) (by exact_mod_cast hvu)
        (by exact_mod_cast hdu_hi)]
      simp only [Nat.cast_inj]
      omega
  exact ⟨fun hreg ↦ hiff.mpr fun _ _ _ ↦ Or.inr (Or.inr ⟨hreg _, hreg _⟩),
    fun hbi ↦ hiff.mpr fun _ _ huv ↦ (hbi.2 huv).elim Or.inl fun h ↦ Or.inr (Or.inl h), hiff⟩

end LowerRegimeOne

/-! ### 3. Lower Bound Regime (2) -/

section LowerRegimeTwo

variable {V : Type*} [Fintype V]

private lemma lower_regime_two_kernel_min {δ Δ : ℕ} (hδ0 : 0 < δ) (hδΔ : δ < Δ) {α : ℝ}
    (hα1 : Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ)) ≤ α)
    (hα2 : α ≤ Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))))
    {x y : ℕ} (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    ((δ * Δ : ℕ) : ℝ) * (((δ * Δ : ℕ) : ℝ) ^ α) / ((δ + Δ : ℕ) : ℝ) ≤
      ((x * y : ℕ) : ℝ) * (((x * y : ℕ) : ℝ) ^ α) / ((x + y : ℕ) : ℝ) := by
  have hδ1 : 1 ≤ δ := hδ0
  have hΔ1 : 1 ≤ Δ := hδ1.trans hδΔ.le
  have hx1 : 1 ≤ x := hδ1.trans hx
  have hy1 : 1 ≤ y := hx1.trans hxy
  rw [generalRandic_kernel_eq_randicKernel α hδ1 hΔ1,
    generalRandic_kernel_eq_randicKernel α hx1 hy1]
  rw [← randicLowerThreshold_def] at hα1
  rw [← randicUpperThreshold_def] at hα2
  exact randicKernel_delta_Delta_le_of_between (by exact_mod_cast hδ0) (by exact_mod_cast hδΔ)
    hα1 hα2 (by exact_mod_cast hx) (by exact_mod_cast hxy) (by exact_mod_cast hy)

/-- Lower bound Regime (2) for the generalised Randić index: if `0 < δ < Δ`, `δ ≤ G.minDegree`,
`G.maxDegree ≤ Δ`, and `α` lies between `randicLowerThreshold δ Δ` and
`randicUpperThreshold δ Δ`, then
`(((δ * Δ : ℕ) : ℝ) ^ (1 + α) / ((δ + Δ : ℕ) : ℝ)) * |V| ≤ G.generalRandicIndex α`. -/
theorem generalRandicIndex_lower_of_between_thresholds
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ0 : 0 < δ) (hδΔ : δ < Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) {α : ℝ}
    (hα1 : Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ)) ≤ α)
    (hα2 : α ≤ Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ)))) :
    (((δ * Δ : ℕ) : ℝ) ^ (1 + α) / ((δ + Δ : ℕ) : ℝ)) * (Fintype.card V : ℝ) ≤
      G.generalRandicIndex α := by
  have hδ1 : 1 ≤ δ := hδ0
  have hΔ1 : 1 ≤ Δ := hδ1.trans hδΔ.le
  rw [generalRandicIndex_eq_edgeDegreeSum, ← offdiag_kernel_eq_rpow α hδ1 hΔ1]
  exact edgeDegreeSum_ge_of_minDegree_le_maxDegree G hδ0
    (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm])
    (fun x y hx hxy hy ↦ lower_regime_two_kernel_min hδ0 hδΔ hα1 hα2 hx hxy hy) hδ hΔ

/-- Strict interior equality characterization for Lower bound Regime (2): when `α` lies strictly
between `randicLowerThreshold δ Δ` and `randicUpperThreshold δ Δ`, equality holds if and only if
`G` is `(δ, Δ)`-biregular. -/
theorem generalRandicIndex_eq_lower_iff_isBiregularOfDegrees_of_between_thresholds
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ0 : 0 < δ) (hδΔ : δ < Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) {α : ℝ}
    (hα1 : Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ)) < α)
    (hα2 : α < Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ)))) :
    G.generalRandicIndex α =
        (((δ * Δ : ℕ) : ℝ) ^ (1 + α) / ((δ + Δ : ℕ) : ℝ)) * (Fintype.card V : ℝ) ↔
      G.IsBiregularOfDegrees δ Δ := by
  have hδ1 : 1 ≤ δ := hδ0
  have hΔ1 : 1 ≤ Δ := hδ1.trans hδΔ.le
  rw [generalRandicIndex_eq_edgeDegreeSum, ← offdiag_kernel_eq_rpow α hδ1 hΔ1]
  refine edgeDegreeSum_eq_iff_isBiregularOfDegrees_of_unique G hδ0 hδ1 hΔ1
    (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm])
    (fun x y hx hxy hy ↦ lower_regime_two_kernel_min hδ0 hδΔ hα1.le hα2.le hx hxy hy)
    (fun x y hx hxy hy heq ↦ ?_) hδ hΔ
  have hx1 : 1 ≤ x := hδ1.trans hx
  have hy1 : 1 ≤ y := hx1.trans hxy
  rw [generalRandic_kernel_eq_randicKernel α hx1 hy1,
    generalRandic_kernel_eq_randicKernel α hδ1 hΔ1] at heq
  rw [← randicLowerThreshold_def] at hα1
  rw [← randicUpperThreshold_def] at hα2
  have hxy_real := (randicKernel_eq_delta_Delta_iff_of_between (by exact_mod_cast hδ0)
    (by exact_mod_cast hδΔ) hα1 hα2 (by exact_mod_cast hx) (by exact_mod_cast hxy)
    (by exact_mod_cast hy)).mp heq
  exact ⟨by exact_mod_cast hxy_real.1, by exact_mod_cast hxy_real.2⟩

end LowerRegimeTwo

/-! ### 4. Lower Bound Regime (3) -/

section LowerRegimeThree

variable {V : Type*} [Fintype V]

private lemma lower_regime_three_kernel_min {δ Δ : ℕ} (hδ0 : 0 < δ) (hδΔ : δ < Δ) {α : ℝ}
    (hα : Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))) ≤ α)
    {x y : ℕ} (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    ((δ * δ : ℕ) : ℝ) * (((δ * δ : ℕ) : ℝ) ^ α) / ((δ + δ : ℕ) : ℝ) ≤
      ((x * y : ℕ) : ℝ) * (((x * y : ℕ) : ℝ) ^ α) / ((x + y : ℕ) : ℝ) := by
  have hδ1 : 1 ≤ δ := hδ0
  have hx1 : 1 ≤ x := hδ1.trans hx
  have hy1 : 1 ≤ y := hx1.trans hxy
  rw [generalRandic_kernel_eq_randicKernel α hδ1 hδ1,
    generalRandic_kernel_eq_randicKernel α hx1 hy1]
  rw [← randicUpperThreshold_def] at hα
  exact randicKernel_self_delta_le_of_upper_le (by exact_mod_cast hδ0) (by exact_mod_cast hδΔ)
    hα (by exact_mod_cast hx) (by exact_mod_cast hxy) (by exact_mod_cast hy)

/-- Lower bound Regime (3) for the generalised Randić index: if `0 < δ < Δ`, `δ ≤ G.minDegree`,
`G.maxDegree ≤ Δ`, and
`Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))) ≤ α`, then
`((δ : ℝ) ^ (1 + 2 * α) / 2) * |V| ≤ G.generalRandicIndex α`. -/
theorem generalRandicIndex_lower_of_threshold_le
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ0 : 0 < δ) (hδΔ : δ < Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) {α : ℝ}
    (hα : Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))) ≤ α) :
    ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ≤ G.generalRandicIndex α := by
  have hδ1 : 1 ≤ δ := hδ0
  rw [generalRandicIndex_eq_edgeDegreeSum, ← diag_kernel_eq_rpow α hδ1]
  exact edgeDegreeSum_ge_of_minDegree_le_maxDegree G hδ0
    (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm])
    (fun x y hx hxy hy ↦ lower_regime_three_kernel_min hδ0 hδΔ hα hx hxy hy) hδ hΔ

/-- Strict interior equality characterization for Lower bound Regime (3): when
`Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))) < α`, equality holds if and
only if `G` is `δ`-regular. -/
theorem generalRandicIndex_eq_lower_iff_isRegularOfDegree_of_threshold_lt
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ0 : 0 < δ) (hδΔ : δ < Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) {α : ℝ}
    (hα : Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))) < α) :
    G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
      G.IsRegularOfDegree δ := by
  have hδ1 : 1 ≤ δ := hδ0
  rw [generalRandicIndex_eq_edgeDegreeSum, ← diag_kernel_eq_rpow α hδ1,
    ← isBiregularOfDegrees_self_iff G δ]
  refine edgeDegreeSum_eq_iff_isBiregularOfDegrees_of_unique G hδ0 hδ1 hδ1
    (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm])
    (fun x y hx hxy hy ↦ lower_regime_three_kernel_min hδ0 hδΔ hα.le hx hxy hy)
    (fun x y hx hxy hy heq ↦ ?_) hδ hΔ
  have hx1 : 1 ≤ x := hδ1.trans hx
  have hy1 : 1 ≤ y := hx1.trans hxy
  rw [generalRandic_kernel_eq_randicKernel α hx1 hy1,
    generalRandic_kernel_eq_randicKernel α hδ1 hδ1] at heq
  rw [← randicUpperThreshold_def] at hα
  have hxy_real := (randicKernel_eq_self_delta_iff_of_upper_lt (by exact_mod_cast hδ0)
    (by exact_mod_cast hδΔ) hα (by exact_mod_cast hx) (by exact_mod_cast hxy)
    (by exact_mod_cast hy)).mp heq
  exact ⟨by exact_mod_cast hxy_real.1, by exact_mod_cast hxy_real.2⟩

/-- Boundary equality characterization for Lower bound Regime (3): when
`α = Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ)))`, both `δ`-regular graphs
and `(δ, Δ)`-biregular graphs attain equality, and equality holds if and only if every edge has
degrees `(δ, δ)`, `(δ, Δ)`, or `(Δ, δ)`. -/
theorem generalRandicIndex_eq_lower_at_upper_threshold
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ0 : 0 < δ) (hδΔ : δ < Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) {α : ℝ}
    (hα : α = Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ)))) :
    (G.IsRegularOfDegree δ →
        G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ)) ∧
      (G.IsBiregularOfDegrees δ Δ →
        G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ)) ∧
      (G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
        ∀ ⦃u v : V⦄, G.Adj u v →
          (G.degree u = δ ∧ G.degree v = δ) ∨
            (G.degree u = δ ∧ G.degree v = Δ) ∨
            (G.degree u = Δ ∧ G.degree v = δ)) := by
  have hδ1 : 1 ≤ δ := hδ0
  have hiff :
      G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
        ∀ ⦃u v : V⦄, G.Adj u v →
          (G.degree u = δ ∧ G.degree v = δ) ∨
            (G.degree u = δ ∧ G.degree v = Δ) ∨
            (G.degree u = Δ ∧ G.degree v = δ) := by
    rw [generalRandicIndex_eq_edgeDegreeSum, ← diag_kernel_eq_rpow α hδ1]
    rw [edgeDegreeSum_eq_iff_adj_kernel_eq G hδ0
      (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm])
      (fun x y hx hxy hy ↦ lower_regime_three_kernel_min hδ0 hδΔ hα.ge hx hxy hy) hδ hΔ]
    rw [← randicUpperThreshold_def] at hα
    refine forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ ?_
    have hdu_lo : δ ≤ G.degree u := hδ.trans (G.minDegree_le_degree u)
    have hdu_hi : G.degree u ≤ Δ := (G.degree_le_maxDegree u).trans hΔ
    have hdv_lo : δ ≤ G.degree v := hδ.trans (G.minDegree_le_degree v)
    have hdv_hi : G.degree v ≤ Δ := (G.degree_le_maxDegree v).trans hΔ
    have hdu1 : 1 ≤ G.degree u := hδ1.trans hdu_lo
    have hdv1 : 1 ≤ G.degree v := hδ1.trans hdv_lo
    rw [generalRandic_kernel_eq_randicKernel α hdu1 hdv1,
      generalRandic_kernel_eq_randicKernel α hδ1 hδ1]
    rcases le_total (G.degree u) (G.degree v) with huv | hvu
    · rw [randicKernel_eq_self_delta_iff_of_eq_upper (by exact_mod_cast hδ0)
        (by exact_mod_cast hδΔ) hα (by exact_mod_cast hdu_lo) (by exact_mod_cast huv)
        (by exact_mod_cast hdv_hi)]
      simp only [Nat.cast_inj]
      omega
    · rw [randicKernel_comm α (G.degree u : ℝ) (G.degree v : ℝ),
        randicKernel_eq_self_delta_iff_of_eq_upper (by exact_mod_cast hδ0)
        (by exact_mod_cast hδΔ) hα (by exact_mod_cast hdv_lo) (by exact_mod_cast hvu)
        (by exact_mod_cast hdu_hi)]
      simp only [Nat.cast_inj]
      omega
  exact ⟨fun hreg ↦ hiff.mpr fun _ _ _ ↦ Or.inl ⟨hreg _, hreg _⟩,
    fun hbi ↦ hiff.mpr fun _ _ huv ↦ Or.inr (hbi.2 huv), hiff⟩

end LowerRegimeThree

/-! ### 5. Upper Bounds -/

section UpperBounds

variable {V : Type*} [Fintype V]

private lemma upper_lt_neg_half_kernel_max {δ : ℕ} (hδ0 : 0 < δ) {α : ℝ} (hα : α < -1 / 2)
    {x y : ℕ} (hx : δ ≤ x) (hxy : x ≤ y) :
    ((x * y : ℕ) : ℝ) * (((x * y : ℕ) : ℝ) ^ α) / ((x + y : ℕ) : ℝ) ≤
      ((δ * δ : ℕ) : ℝ) * (((δ * δ : ℕ) : ℝ) ^ α) / ((δ + δ : ℕ) : ℝ) := by
  have hδ1 : 1 ≤ δ := hδ0
  have hx1 : 1 ≤ x := hδ1.trans hx
  have hy1 : 1 ≤ y := hx1.trans hxy
  rw [generalRandic_kernel_eq_randicKernel α hx1 hy1,
    generalRandic_kernel_eq_randicKernel α hδ1 hδ1]
  exact randicKernel_le_self_delta_of_lt_neg_half hα (by exact_mod_cast hδ0)
    (by exact_mod_cast hx) (by exact_mod_cast hxy)

private lemma upper_neg_half_lt_kernel_max {Δ : ℕ} (hΔ1 : 1 ≤ Δ) {α : ℝ} (hα : -1 / 2 < α)
    {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    ((x * y : ℕ) : ℝ) * (((x * y : ℕ) : ℝ) ^ α) / ((x + y : ℕ) : ℝ) ≤
      ((Δ * Δ : ℕ) : ℝ) * (((Δ * Δ : ℕ) : ℝ) ^ α) / ((Δ + Δ : ℕ) : ℝ) := by
  have hy1 : 1 ≤ y := hx.trans hxy
  rw [generalRandic_kernel_eq_randicKernel α hx hy1, generalRandic_kernel_eq_randicKernel α hΔ1 hΔ1]
  exact randicKernel_le_self_Delta_of_neg_half_lt hα (by exact_mod_cast hx)
    (by exact_mod_cast hxy) (by exact_mod_cast hy)

/-- Upper bound for `α < -1 / 2`: if `0 < δ` and `δ ≤ G.minDegree`, then
`G.generalRandicIndex α ≤ ((δ : ℝ) ^ (1 + 2 * α) / 2) * |V|`. -/
theorem generalRandicIndex_upper_of_lt_neg_half
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℕ}
    (hδ0 : 0 < δ) (hδ : δ ≤ G.minDegree) {α : ℝ} (hα : α < -1 / 2) :
    G.generalRandicIndex α ≤ ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) := by
  have hδ1 : 1 ≤ δ := hδ0
  rw [generalRandicIndex_eq_edgeDegreeSum, ← diag_kernel_eq_rpow α hδ1]
  exact edgeDegreeSum_le_of_minDegree_le_maxDegree G (Δ := G.maxDegree) hδ0
    (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α)
    (fun _ _ ↦ by rw [mul_comm]) (fun _ _ hx hxy _ ↦ upper_lt_neg_half_kernel_max hδ0 hα hx hxy)
    hδ le_rfl

/-- Equality characterization for the upper bound at `α < -1 / 2`: equality holds if and only
if `G` is `δ`-regular. -/
theorem generalRandicIndex_eq_upper_iff_isRegularOfDegree_of_lt_neg_half
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℕ}
    (hδ0 : 0 < δ) (hδ : δ ≤ G.minDegree) {α : ℝ} (hα : α < -1 / 2) :
    G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
      G.IsRegularOfDegree δ := by
  have hδ1 : 1 ≤ δ := hδ0
  rw [generalRandicIndex_eq_edgeDegreeSum, ← diag_kernel_eq_rpow α hδ1,
    ← isBiregularOfDegrees_self_iff G δ]
  refine edgeDegreeSum_le_eq_iff_isBiregularOfDegrees_of_unique G (Δ := G.maxDegree) hδ0 hδ1 hδ1
    (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α)
    (fun _ _ ↦ by rw [mul_comm]) (fun _ _ hx hxy _ ↦ upper_lt_neg_half_kernel_max hδ0 hα hx hxy)
    (fun x y hx hxy _ heq ↦ ?_) hδ le_rfl
  have hx1 : 1 ≤ x := hδ1.trans hx
  have hy1 : 1 ≤ y := hx1.trans hxy
  rw [generalRandic_kernel_eq_randicKernel α hx1 hy1,
    generalRandic_kernel_eq_randicKernel α hδ1 hδ1] at heq
  have hxy_real := (randicKernel_eq_self_delta_iff_of_lt_neg_half hα (by exact_mod_cast hδ0)
    (by exact_mod_cast hx) (by exact_mod_cast hxy)).mp heq
  exact ⟨by exact_mod_cast hxy_real.1, by exact_mod_cast hxy_real.2⟩

/-- Upper bound for `-1 / 2 < α`: if `1 ≤ G.minDegree` and `G.maxDegree ≤ Δ`, then
`G.generalRandicIndex α ≤ ((Δ : ℝ) ^ (1 + 2 * α) / 2) * |V|`. -/
theorem generalRandicIndex_upper_of_neg_half_lt
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : 1 ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) {α : ℝ} (hα : -1 / 2 < α) :
    G.generalRandicIndex α ≤ ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) := by
  have hΔ1 : 1 ≤ Δ := hdeg.trans (G.minDegree_le_maxDegree.trans hΔ)
  rw [generalRandicIndex_eq_edgeDegreeSum, ← diag_kernel_eq_rpow α hΔ1]
  exact edgeDegreeSum_le_of_minDegree_le_maxDegree G le_rfl
    (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm])
    (fun _ _ hx hxy hy ↦ upper_neg_half_lt_kernel_max hΔ1 hα hx hxy hy) hdeg hΔ

/-- Equality characterization for the upper bound at `-1 / 2 < α`: equality holds if and only
if `G` is `Δ`-regular. -/
theorem generalRandicIndex_eq_upper_iff_isRegularOfDegree_of_neg_half_lt
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : 1 ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) {α : ℝ} (hα : -1 / 2 < α) :
    G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
      G.IsRegularOfDegree Δ := by
  have hΔ1 : 1 ≤ Δ := hdeg.trans (G.minDegree_le_maxDegree.trans hΔ)
  rw [generalRandicIndex_eq_edgeDegreeSum, ← diag_kernel_eq_rpow α hΔ1,
    ← isBiregularOfDegrees_self_iff G Δ]
  refine edgeDegreeSum_le_eq_iff_isBiregularOfDegrees_of_unique G le_rfl hΔ1 hΔ1
    (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm])
    (fun _ _ hx hxy hy ↦ upper_neg_half_lt_kernel_max hΔ1 hα hx hxy hy)
    (fun x y hx hxy hy heq ↦ ?_) hdeg hΔ
  have hy1 : 1 ≤ y := hx.trans hxy
  rw [generalRandic_kernel_eq_randicKernel α hx hy1,
    generalRandic_kernel_eq_randicKernel α hΔ1 hΔ1] at heq
  have hxy_real := (randicKernel_eq_self_Delta_iff_of_neg_half_lt hα (by exact_mod_cast hx)
    (by exact_mod_cast hxy) (by exact_mod_cast hy)).mp heq
  exact ⟨by exact_mod_cast hxy_real.1, by exact_mod_cast hxy_real.2⟩

end UpperBounds

/-! ### 6. Unified Classification -/

section Classification

variable {V : Type*} [Fintype V]

/-- Complete classification of the extremal generalised Randić index for a given degree range
`0 < δ < Δ`: lower bounds with boundary sufficiency, strict-interior uniqueness, and exact
boundary characterizations across all three regimes, together with both upper-bound regimes
(`α < -1 / 2` and `-1 / 2 < α`) and their iff regularity characterizations. -/
theorem haslegrave_generalRandicIndex_classification
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ0 : 0 < δ) (hδΔ : δ < Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) (α : ℝ) :
    (α ≤ Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ)) →
        ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ≤ G.generalRandicIndex α ∧
          (G.IsRegularOfDegree Δ →
            G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ))) ∧
      (α < Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ)) →
        (G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
          G.IsRegularOfDegree Δ)) ∧
      (α = Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ)) →
        (G.IsRegularOfDegree Δ →
            G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ)) ∧
          (G.IsBiregularOfDegrees δ Δ →
            G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ)) ∧
          (G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
            ∀ ⦃u v : V⦄, G.Adj u v →
              (G.degree u = δ ∧ G.degree v = Δ) ∨
                (G.degree u = Δ ∧ G.degree v = δ) ∨
                (G.degree u = Δ ∧ G.degree v = Δ))) ∧
      (Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ)) ≤ α →
        α ≤ Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))) →
          (((δ * Δ : ℕ) : ℝ) ^ (1 + α) / ((δ + Δ : ℕ) : ℝ)) * (Fintype.card V : ℝ) ≤
              G.generalRandicIndex α ∧
            (G.IsBiregularOfDegrees δ Δ →
              G.generalRandicIndex α =
                (((δ * Δ : ℕ) : ℝ) ^ (1 + α) / ((δ + Δ : ℕ) : ℝ)) * (Fintype.card V : ℝ))) ∧
      (Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ)) < α →
        α < Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))) →
          (G.generalRandicIndex α =
              (((δ * Δ : ℕ) : ℝ) ^ (1 + α) / ((δ + Δ : ℕ) : ℝ)) * (Fintype.card V : ℝ) ↔
            G.IsBiregularOfDegrees δ Δ)) ∧
      (Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))) ≤ α →
        ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ≤ G.generalRandicIndex α ∧
          (G.IsRegularOfDegree δ →
            G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ))) ∧
      (Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))) < α →
        (G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
          G.IsRegularOfDegree δ)) ∧
      (α = Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))) →
        (G.IsRegularOfDegree δ →
            G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ)) ∧
          (G.IsBiregularOfDegrees δ Δ →
            G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ)) ∧
          (G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
            ∀ ⦃u v : V⦄, G.Adj u v →
              (G.degree u = δ ∧ G.degree v = δ) ∨
                (G.degree u = δ ∧ G.degree v = Δ) ∨
                (G.degree u = Δ ∧ G.degree v = δ))) ∧
      (α < -1 / 2 →
        G.generalRandicIndex α ≤ ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ∧
          (G.generalRandicIndex α = ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
            G.IsRegularOfDegree δ)) ∧
      (-1 / 2 < α →
        G.generalRandicIndex α ≤ ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ∧
          (G.generalRandicIndex α = ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ↔
            G.IsRegularOfDegree Δ)) := by
  have hδ1 : 1 ≤ δ := hδ0
  have hΔ1 : 1 ≤ Δ := hδ1.trans hδΔ.le
  have hdeg : 1 ≤ G.minDegree := hδ1.trans hδ
  refine ⟨fun hα ↦ ⟨generalRandicIndex_lower_of_le_threshold G hδ0 hδΔ hδ hΔ hα,
      fun hreg ↦ hreg.generalRandicIndex_eq_card hΔ1 α⟩,
    fun hα ↦ generalRandicIndex_eq_lower_iff_isRegularOfDegree_of_lt_threshold G hδ0 hδΔ hδ hΔ hα,
    fun hα ↦ generalRandicIndex_eq_lower_at_lower_threshold G hδ0 hδΔ hδ hΔ hα,
    fun hα1 hα2 ↦ ⟨generalRandicIndex_lower_of_between_thresholds G hδ0 hδΔ hδ hΔ hα1 hα2,
      fun hbi ↦ hbi.generalRandicIndex_eq hδ1 hΔ1 α⟩,
    fun hα1 hα2 ↦
      generalRandicIndex_eq_lower_iff_isBiregularOfDegrees_of_between_thresholds
        G hδ0 hδΔ hδ hΔ hα1 hα2,
    fun hα ↦ ⟨generalRandicIndex_lower_of_threshold_le G hδ0 hδΔ hδ hΔ hα,
      fun hreg ↦ hreg.generalRandicIndex_eq_card hδ1 α⟩,
    fun hα ↦ generalRandicIndex_eq_lower_iff_isRegularOfDegree_of_threshold_lt G hδ0 hδΔ hδ hΔ hα,
    fun hα ↦ generalRandicIndex_eq_lower_at_upper_threshold G hδ0 hδΔ hδ hΔ hα,
    fun hα ↦ ⟨generalRandicIndex_upper_of_lt_neg_half G hδ0 hδ hα,
      generalRandicIndex_eq_upper_iff_isRegularOfDegree_of_lt_neg_half G hδ0 hδ hα⟩,
    fun hα ↦ ⟨generalRandicIndex_upper_of_neg_half_lt G hdeg hΔ hα,
      generalRandicIndex_eq_upper_iff_isRegularOfDegree_of_neg_half_lt G hdeg hΔ hα⟩⟩

end Classification

/-! ### 7. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma k2_range :
    1 ≤ (⊤ : SimpleGraph (Fin 2)).minDegree ∧ (⊤ : SimpleGraph (Fin 2)).maxDegree ≤ 2 := by
  have hmin : (⊤ : SimpleGraph (Fin 2)).minDegree = 1 := by simp
  have hmax : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by simp
  omega

private lemma k3_range :
    1 ≤ (⊤ : SimpleGraph (Fin 3)).minDegree ∧ (⊤ : SimpleGraph (Fin 3)).maxDegree ≤ 2 := by
  have hmin : (⊤ : SimpleGraph (Fin 3)).minDegree = 2 := by simp
  have hmax : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by simp
  omega

private lemma k12_range [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    1 ≤ (completeBipartiteGraph (Fin 1) (Fin 2)).minDegree ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).maxDegree ≤ 2 := by
  have hmin : (completeBipartiteGraph (Fin 1) (Fin 2)).minDegree = 1 := by
    rw [minDegree_completeBipartiteGraph (by decide : 0 < 1) (by decide : 0 < 2)]
    decide
  have hmax : (completeBipartiteGraph (Fin 1) (Fin 2)).maxDegree = 2 := by
    rw [maxDegree_completeBipartiteGraph (by decide : 0 < 1) (by decide : 0 < 2)]
    decide
  omega

private lemma k2_eval (α : ℝ) : (⊤ : SimpleGraph (Fin 2)).generalRandicIndex α = 1 := by
  rw [(IsRegularOfDegree.top (V := Fin 2)).generalRandicIndex_eq_card (d := 1) (by decide) α]
  simp

private lemma k3_eval (α : ℝ) :
    (⊤ : SimpleGraph (Fin 3)).generalRandicIndex α =
      (2 : ℝ) ^ (1 + 2 * α) / 2 * 3 := by
  rw [(IsRegularOfDegree.top (V := Fin 3)).generalRandicIndex_eq_card (d := 2) (by decide) α]
  simp

private lemma k12_eval [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] (α : ℝ) :
    (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex α = (2 : ℝ) ^ (1 + α) := by
  rw [generalRandicIndex_completeBipartiteGraph_of_pos (by decide : 0 < 1) (by decide : 0 < 2)]
  norm_num

/-- Sharpness and non-vacuity witness for Lower bound Regime (1) (`δ = 1, Δ = 2, α = -1`):
`α = -1` lies strictly below `randicLowerThreshold 1 2`; `K_3` achieves the lower bound `3 / 4`;
`K_{1,2}` evaluates to `1` strictly between the lower bound `3 / 4` and upper bound `3 / 2`;
and `K_2` achieves the upper bound `1` (strictly above `3 / 4` and its own lower bound `1 / 2`). -/
theorem generalRandicIndex_regime_one_witness
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    (-1 : ℝ) < Real.logb ((2 : ℝ) / 1) (2 / (1 + (2 : ℝ) / 1)) ∧
      1 ≤ (⊤ : SimpleGraph (Fin 3)).minDegree ∧ (⊤ : SimpleGraph (Fin 3)).maxDegree ≤ 2 ∧
      1 ≤ (completeBipartiteGraph (Fin 1) (Fin 2)).minDegree ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).maxDegree ≤ 2 ∧
      1 ≤ (⊤ : SimpleGraph (Fin 2)).minDegree ∧ (⊤ : SimpleGraph (Fin 2)).maxDegree ≤ 2 ∧
      (⊤ : SimpleGraph (Fin 3)).generalRandicIndex (-1) = 3 / 4 ∧
      (⊤ : SimpleGraph (Fin 3)).generalRandicIndex (-1) =
        ((2 : ℝ) ^ (1 + 2 * (-1 : ℝ)) / 2) * (Fintype.card (Fin 3) : ℝ) ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1) = 1 ∧
      (3 / 4 : ℝ) < (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1) ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1) <
        ((1 : ℝ) ^ (1 + 2 * (-1 : ℝ)) / 2) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) ∧
      (⊤ : SimpleGraph (Fin 2)).generalRandicIndex (-1) = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).generalRandicIndex (-1) =
        ((1 : ℝ) ^ (1 + 2 * (-1 : ℝ)) / 2) * (Fintype.card (Fin 2) : ℝ) ∧
      ((2 : ℝ) ^ (1 + 2 * (-1 : ℝ)) / 2) * (Fintype.card (Fin 2) : ℝ) <
        (⊤ : SimpleGraph (Fin 2)).generalRandicIndex (-1) ∧
      (3 / 4 : ℝ) < (⊤ : SimpleGraph (Fin 2)).generalRandicIndex (-1) := by
  have hα : (-1 : ℝ) < Real.logb ((2 : ℝ) / 1) (2 / (1 + (2 : ℝ) / 1)) := by
    rw [← randicLowerThreshold_def]
    exact neg_one_lt_randicLowerThreshold (by norm_num) (by norm_num)
  have hk3 : (⊤ : SimpleGraph (Fin 3)).generalRandicIndex (-1) = 3 / 4 := by
    rw [k3_eval]
    have hpow : (2 : ℝ) ^ (1 + 2 * (-1 : ℝ)) = 1 / 2 := by
      rw [show (1 + 2 * (-1 : ℝ)) = (-1 : ℝ) by ring, Real.rpow_neg (by norm_num), Real.rpow_one]
      norm_num
    rw [hpow]
    norm_num
  have hk3_lb : (⊤ : SimpleGraph (Fin 3)).generalRandicIndex (-1) =
      ((2 : ℝ) ^ (1 + 2 * (-1 : ℝ)) / 2) * (Fintype.card (Fin 3) : ℝ) := by
    rw [k3_eval, Fintype.card_fin]
    norm_num
  have hk12 : (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1) = 1 := by
    rw [k12_eval]
    have hexp : (1 + (-1 : ℝ)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hk2 : (⊤ : SimpleGraph (Fin 2)).generalRandicIndex (-1) = 1 := k2_eval (-1)
  have hk2_ub : (⊤ : SimpleGraph (Fin 2)).generalRandicIndex (-1) =
      ((1 : ℝ) ^ (1 + 2 * (-1 : ℝ)) / 2) * (Fintype.card (Fin 2) : ℝ) := by
    rw [hk2, Real.one_rpow, Fintype.card_fin]
    norm_num
  have hk2_lb_lt : ((2 : ℝ) ^ (1 + 2 * (-1 : ℝ)) / 2) * (Fintype.card (Fin 2) : ℝ) <
      (⊤ : SimpleGraph (Fin 2)).generalRandicIndex (-1) := by
    rw [hk2, Fintype.card_fin, show (1 + 2 * (-1 : ℝ)) = (-1 : ℝ) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_one]
    norm_num
  have hk12_ub_lt : (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1) <
      ((1 : ℝ) ^ (1 + 2 * (-1 : ℝ)) / 2) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) := by
    rw [hk12, Real.one_rpow, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    norm_num
  refine ⟨hα, k3_range.1, k3_range.2, k12_range.1, k12_range.2, k2_range.1, k2_range.2,
    hk3, hk3_lb, hk12, ?_, hk12_ub_lt, hk2, hk2_ub, hk2_lb_lt, ?_⟩
  · rw [hk12]; norm_num
  · rw [hk2]; norm_num

/-- Sharpness and non-vacuity witness for Lower bound Regime (2) (`δ = 1, Δ = 2, α = -1 / 2`):
`α = -1 / 2` lies strictly between `randicLowerThreshold 1 2` and `randicUpperThreshold 1 2`;
`K_{1,2}` achieves the lower bound `√2 < 3 / 2`; and `K_2` (`1`) and `K_3` (`3 / 2`) achieve
`|V| / 2`, strictly exceeding `(√2 / 3) * |V|`. -/
theorem generalRandicIndex_regime_two_witness
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    Real.logb ((2 : ℝ) / 1) (2 / (1 + (2 : ℝ) / 1)) < (-1 / 2 : ℝ) ∧
      (-1 / 2 : ℝ) < Real.logb ((2 : ℝ) / 1) ((1 + (2 : ℝ) / 1) / (2 * ((2 : ℝ) / 1))) ∧
      1 ≤ (completeBipartiteGraph (Fin 1) (Fin 2)).minDegree ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).maxDegree ≤ 2 ∧
      1 ≤ (⊤ : SimpleGraph (Fin 2)).minDegree ∧ (⊤ : SimpleGraph (Fin 2)).maxDegree ≤ 2 ∧
      1 ≤ (⊤ : SimpleGraph (Fin 3)).minDegree ∧ (⊤ : SimpleGraph (Fin 3)).maxDegree ≤ 2 ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) = Real.sqrt 2 ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) =
        (((1 * 2 : ℕ) : ℝ) ^ (1 + (-1 / 2 : ℝ)) / ((1 + 2 : ℕ) : ℝ)) *
          (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) < (3 / 2 : ℝ) ∧
      (⊤ : SimpleGraph (Fin 2)).generalRandicIndex (-1 / 2) = (Fintype.card (Fin 2) : ℝ) / 2 ∧
      (((1 * 2 : ℕ) : ℝ) ^ (1 + (-1 / 2 : ℝ)) / ((1 + 2 : ℕ) : ℝ)) *
          (Fintype.card (Fin 2) : ℝ) <
        (⊤ : SimpleGraph (Fin 2)).generalRandicIndex (-1 / 2) ∧
      (⊤ : SimpleGraph (Fin 3)).generalRandicIndex (-1 / 2) = (Fintype.card (Fin 3) : ℝ) / 2 ∧
      (((1 * 2 : ℕ) : ℝ) ^ (1 + (-1 / 2 : ℝ)) / ((1 + 2 : ℕ) : ℝ)) *
          (Fintype.card (Fin 3) : ℝ) <
        (⊤ : SimpleGraph (Fin 3)).generalRandicIndex (-1 / 2) := by
  have hα1 : Real.logb ((2 : ℝ) / 1) (2 / (1 + (2 : ℝ) / 1)) < (-1 / 2 : ℝ) := by
    rw [← randicLowerThreshold_def]
    exact randicLowerThreshold_lt_neg_half (by norm_num) (by norm_num)
  have hα2 : (-1 / 2 : ℝ) < Real.logb ((2 : ℝ) / 1) ((1 + (2 : ℝ) / 1) / (2 * ((2 : ℝ) / 1))) := by
    rw [← randicUpperThreshold_def]
    exact neg_half_lt_randicUpperThreshold (by norm_num) (by norm_num)
  have hsqrt : (2 : ℝ) ^ (1 + (-1 / 2 : ℝ)) = Real.sqrt 2 := by
    rw [show (1 + (-1 / 2 : ℝ)) = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
  have hsqrt_lt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hk12 :
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) = Real.sqrt 2 := by
    rw [k12_eval, hsqrt]
  have hk12_lb : (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) =
      (((1 * 2 : ℕ) : ℝ) ^ (1 + (-1 / 2 : ℝ)) / ((1 + 2 : ℕ) : ℝ)) *
        (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) := by
    rw [hk12, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    norm_num
    rw [← Real.sqrt_eq_rpow]
  have hk2 :
      (⊤ : SimpleGraph (Fin 2)).generalRandicIndex (-1 / 2) = (Fintype.card (Fin 2) : ℝ) / 2 := by
    rw [k2_eval, Fintype.card_fin]
    norm_num
  have hk3 :
      (⊤ : SimpleGraph (Fin 3)).generalRandicIndex (-1 / 2) = (Fintype.card (Fin 3) : ℝ) / 2 := by
    rw [k3_eval, Fintype.card_fin]
    have hexp : (1 + 2 * (-1 / 2 : ℝ)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
    norm_num
  have hk2_lt : (((1 * 2 : ℕ) : ℝ) ^ (1 + (-1 / 2 : ℝ)) / ((1 + 2 : ℕ) : ℝ)) *
      (Fintype.card (Fin 2) : ℝ) < (⊤ : SimpleGraph (Fin 2)).generalRandicIndex (-1 / 2) := by
    rw [hk2, Fintype.card_fin]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    linarith
  have hk3_lt : (((1 * 2 : ℕ) : ℝ) ^ (1 + (-1 / 2 : ℝ)) / ((1 + 2 : ℕ) : ℝ)) *
      (Fintype.card (Fin 3) : ℝ) < (⊤ : SimpleGraph (Fin 3)).generalRandicIndex (-1 / 2) := by
    rw [hk3, Fintype.card_fin]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    linarith
  refine ⟨hα1, hα2, k12_range.1, k12_range.2, k2_range.1, k2_range.2, k3_range.1, k3_range.2,
    hk12, hk12_lb, ?_, hk2, hk2_lt, hk3, hk3_lt⟩
  rw [hk12]
  exact hsqrt_lt

/-- Sharpness and non-vacuity witness for Lower bound Regime (3) (`δ = 1, Δ = 2, α = 0`):
`α = 0` lies strictly above `randicUpperThreshold 1 2`; `K_2` achieves the lower bound `1`
(strictly below `2`); `K_{1,2}` evaluates to `2` strictly between `1` (and its lower bound `3 / 2`)
and `3`; and `K_3` achieves the upper bound `3` (strictly above `3 / 2`). -/
theorem generalRandicIndex_regime_three_witness
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    Real.logb ((2 : ℝ) / 1) ((1 + (2 : ℝ) / 1) / (2 * ((2 : ℝ) / 1))) < (0 : ℝ) ∧
      1 ≤ (⊤ : SimpleGraph (Fin 2)).minDegree ∧ (⊤ : SimpleGraph (Fin 2)).maxDegree ≤ 2 ∧
      1 ≤ (completeBipartiteGraph (Fin 1) (Fin 2)).minDegree ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).maxDegree ≤ 2 ∧
      1 ≤ (⊤ : SimpleGraph (Fin 3)).minDegree ∧ (⊤ : SimpleGraph (Fin 3)).maxDegree ≤ 2 ∧
      (⊤ : SimpleGraph (Fin 2)).generalRandicIndex 0 = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).generalRandicIndex 0 =
        ((1 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 2) : ℝ) ∧
      (⊤ : SimpleGraph (Fin 2)).generalRandicIndex 0 <
        ((2 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 2) : ℝ) ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex 0 = 2 ∧
      ((1 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) <
        (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex 0 ∧
      (1 : ℝ) < (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex 0 ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex 0 <
        ((2 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) ∧
      (⊤ : SimpleGraph (Fin 3)).generalRandicIndex 0 = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).generalRandicIndex 0 =
        ((2 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 3) : ℝ) ∧
      ((1 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 3) : ℝ) <
        (⊤ : SimpleGraph (Fin 3)).generalRandicIndex 0 := by
  have hα : Real.logb ((2 : ℝ) / 1) ((1 + (2 : ℝ) / 1) / (2 * ((2 : ℝ) / 1))) < (0 : ℝ) := by
    rw [← randicUpperThreshold_def]
    exact randicUpperThreshold_lt_zero (by norm_num) (by norm_num)
  have hk2 : (⊤ : SimpleGraph (Fin 2)).generalRandicIndex 0 = 1 := k2_eval 0
  have hk2_lb : (⊤ : SimpleGraph (Fin 2)).generalRandicIndex 0 =
      ((1 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 2) : ℝ) := by
    rw [hk2, Fintype.card_fin]
    norm_num
  have hk2_ub_lt : (⊤ : SimpleGraph (Fin 2)).generalRandicIndex 0 <
      ((2 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 2) : ℝ) := by
    rw [hk2, Fintype.card_fin]
    norm_num
  have hk12 : (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex 0 = 2 := by
    rw [k12_eval]
    norm_num
  have hk12_lb_lt : ((1 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) <
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex 0 := by
    rw [hk12, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hk12_ub_lt : (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex 0 <
      ((2 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) := by
    rw [hk12, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hk3 : (⊤ : SimpleGraph (Fin 3)).generalRandicIndex 0 = 3 := by
    rw [k3_eval]
    norm_num
  have hk3_ub : (⊤ : SimpleGraph (Fin 3)).generalRandicIndex 0 =
      ((2 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 3) : ℝ) := by
    rw [hk3, Fintype.card_fin]
    norm_num
  have hk3_lb_lt : ((1 : ℝ) ^ (1 + 2 * (0 : ℝ)) / 2) * (Fintype.card (Fin 3) : ℝ) <
      (⊤ : SimpleGraph (Fin 3)).generalRandicIndex 0 := by
    rw [hk3, Fintype.card_fin]
    norm_num
  refine ⟨hα, k2_range.1, k2_range.2, k12_range.1, k12_range.2, k3_range.1, k3_range.2,
    hk2, hk2_lb, hk2_ub_lt, hk12, hk12_lb_lt, ?_, hk12_ub_lt, hk3, hk3_ub, hk3_lb_lt⟩
  rw [hk12]
  norm_num

end Witnesses

end Papers.arxiv_2402_01346
