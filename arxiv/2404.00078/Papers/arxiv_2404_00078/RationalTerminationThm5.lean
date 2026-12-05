module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.RationalTerminationIET
public import Papers.arxiv_2404_00078.TwoSquare

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rational-Barrier Termination, Minimal-Attractor Equidistribution (Theorem 5), and Witnesses

This module formalizes Theorem 5 (`\label{thm5}`, `paper-ids-bcy.tex:2692–2702`), the rational-
endpoint continued-fraction gap bounds (`paper-ids-bcy.tex:3039–3062`), the post-Theorem-5
`k`-fold covering and conjugated minimal-attractor unique-ergodicity conclusions
(`paper-ids-bcy.tex:3082–3093`), and concrete non-vacuity and Figures 27–28 witnesses for
`arXiv:2404.00078` (*Irreversible and dissipative systems*, J. Beck, W. W. L. Chen, Y. Yang):

- **`HasRationalBarrierEndpoints` and `exists_common_denom`**: rational `y`-coordinates for all
  endpoints `frontier P.barrierSet` of the one-sided barrier `B`, and existence of a positive
  common denominator `Q ≥ 1` magnifying all barrier endpoints to integer grid heights `r / Q`.
- **`lem62_fract_shift_gap` and `lem62_rational_endpoint_gap`**: continued-fraction lower bounds
  `1 / (2 * q_k) < |{b + m₁ α} - {b + m₂ α}|` (`0 ≤ m₁ < m₂ < q_k`) and
  `1 / (2 * q_k * Q) < |{r₁ / Q - m₁ α} - {r₂ / Q - m₂ α}|` for distinct magnified endpoints with
  `Q * |m₁ - m₂| < q_k`.
- **Theorem 5 (`thm5`)**: finite termination of the iterative extension process and slope-`α`
  polygonality of both `P.recurrentSet α` and `P.transientSet α` when `B` has rational endpoints.
- **Post-Theorem-5 covering degree and minimal-attractor equidistribution
  (`thm5_covering_degree`, `thm5_minimal_iet_equidistribution`)**: constructs and conjugates the
  genuine induced interval exchange `T` on `[0, k)` and its `Q`-magnification `T_Q` on `[0, Q * k)`
  from `(P, hQ)` alone, transferring ergodicity and unique ergodicity from `lem41` on `T_Q` to `T`
  and `P.dissipativeEdgeMap α` on `infSkyscraper P α`.
- **Non-perpendicular Figures 27–28 and non-vacuity witnesses (`fig27Origami`, `fig27System`,
  `fig28System`, `twoSquareSystem_half_minimal_iet_connected`)**: concrete producers for
  `HasRationalBarrierEndpoints`, `SplittingFreeImages`, `thm5`, `lem61_bound`, and the connected
  overlapping-graph branch of `thm5_minimal_iet_equidistribution`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section RationalEndpointsAndGapBounds

/-- Hypothesis of Theorem 5 (`paper-ids-bcy.tex:2695–2696`): every endpoint in
`frontier P.barrierSet` of the vertical intervals making up the one-sided barrier `B` has a
rational `y`-coordinate. -/
def HasRationalBarrierEndpoints {Sq : Type*} (P : DissipativeSystem Sq) : Prop :=
  ∀ y ∈ frontier P.barrierSet, ∃ q : ℚ, (q : ℝ) = y

lemma hasRationalBarrierEndpoints_def {Sq : Type*} (P : DissipativeSystem Sq) :
    HasRationalBarrierEndpoints P ↔ ∀ y ∈ frontier P.barrierSet, ∃ q : ℚ, (q : ℝ) = y := by rfl

/-- Common-denominator magnification (`paper-ids-bcy.tex:3041–3044`): if `P` satisfies
`HasRationalBarrierEndpoints`, there exists `Q : ℕ` with `1 ≤ Q` such that every
`y ∈ frontier P.barrierSet` has the form `(r : ℝ) / Q` for some `r : ℤ`. -/
theorem HasRationalBarrierEndpoints.exists_common_denom {Sq : Type*} {P : DissipativeSystem Sq}
    (hQ : HasRationalBarrierEndpoints P) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ y ∈ frontier P.barrierSet, ∃ r : ℤ, y = (r : ℝ) / (Q : ℝ) := by
  classical
  let F : Finset ℝ := P.barrierFiniteUnion.finite_frontier.toFinset
  let qOf (y : ℝ) : ℚ := if hy : y ∈ frontier P.barrierSet then (hQ y hy).choose else 0
  have hqOf {y : ℝ} (hy : y ∈ frontier P.barrierSet) : (qOf y : ℝ) = y := by
    simp only [qOf, hy, ↓reduceDIte]
    exact (hQ y hy).choose_spec
  let Q : ℕ := ∏ y ∈ F, (qOf y).den
  have hQ_pos : 1 ≤ Q := Finset.one_le_prod fun y _ ↦ (qOf y).den_pos
  refine ⟨Q, hQ_pos, fun y hy ↦ ?_⟩
  have hyF : y ∈ F := P.barrierFiniteUnion.finite_frontier.mem_toFinset.mpr hy
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun z ↦ (qOf z).den) hyF
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_le_zero hm0
    have hQ0 : Q = 0 := by dsimp only [Q]; rw [hm, hm_zero, mul_zero]
    omega
  refine ⟨(qOf y).num * (m : ℤ), ?_⟩
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  calc
    y = (qOf y : ℝ) := (hqOf hy).symm
    _ = ((qOf y).num : ℝ) / ((qOf y).den : ℝ) := Rat.cast_def (qOf y)
    _ = (((qOf y).num : ℝ) * (m : ℝ)) / (((qOf y).den : ℝ) * (m : ℝ)) :=
      (mul_div_mul_right ((qOf y).num : ℝ) ((qOf y).den : ℝ) hm_ne).symm
    _ = (((qOf y).num * (m : ℤ) : ℤ) : ℝ) / (Q : ℝ) := by
      dsimp only [Q]
      rw [hm]
      push_cast
      rfl

/-- Unmagnified fractional-shift lower bound (`paper-ids-bcy.tex:3050`): for irrational `α`,
`b : ℝ`, and `m₁ < m₂` with `m₂ - m₁ < q_k(α)`, one has
`1 / (2 * q_k(α)) < |Int.fract (b + m₁ * α) - Int.fract (b + m₂ * α)|`. -/
theorem lem62_fract_shift_gap {α : ℝ} (hα : Irrational α) (b : ℝ) {k m₁ m₂ : ℕ}
    (hlt : m₁ < m₂) (hq : m₂ - m₁ < Dynamics.convDen α k) :
    1 / (2 * (Dynamics.convDen α k : ℝ)) <
      |Int.fract (b + (m₁ : ℝ) * α) - Int.fract (b + (m₂ : ℝ) * α)| := by
  let d : ℕ := m₂ - m₁
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hstep := lem62 hα k d hd1 hq
  let z : ℤ := ⌊b + (m₂ : ℝ) * α⌋ - ⌊b + (m₁ : ℝ) * α⌋
  have hdiff : Int.fract (b + (m₂ : ℝ) * α) - Int.fract (b + (m₁ : ℝ) * α) =
      (d : ℝ) * α - (z : ℝ) := by
    dsimp only [d, z]
    rw [Int.fract, Int.fract, Nat.cast_sub hlt.le]
    push_cast
    ring
  have hle : Real.distInt ((d : ℝ) * α) ≤
      |Int.fract (b + (m₁ : ℝ) * α) - Int.fract (b + (m₂ : ℝ) * α)| := by
    rw [abs_sub_comm, hdiff]
    exact Real.distInt_le_abs_sub_int ((d : ℝ) * α) z
  exact hstep.trans_le hle

/-- Magnified rational-endpoint gap bound (`paper-ids-bcy.tex:3039–3062`): for irrational `α`,
common denominator `Q ≥ 1`, integers `r₁, r₂ : ℤ`, and step counts `m₁, m₂ : ℕ` satisfying
`Q * (m₁ - m₂ : ℤ).natAbs < q_k(α)`, any two distinct points
`y₁ = Int.fract (r₁ / Q - m₁ * α)` and `y₂ = Int.fract (r₂ / Q - m₂ * α)` satisfy
`1 / (2 * q_k(α) * Q) < |y₁ - y₂|`. -/
theorem lem62_rational_endpoint_gap {α : ℝ} (hα : Irrational α) {k Q : ℕ} (hQ1 : 1 ≤ Q)
    (r₁ r₂ : ℤ) {m₁ m₂ : ℕ} (hq : Q * ((m₁ : ℤ) - m₂).natAbs < Dynamics.convDen α k)
    (h_ne : Int.fract ((r₁ : ℝ) / Q - (m₁ : ℝ) * α) ≠
      Int.fract ((r₂ : ℝ) / Q - (m₂ : ℝ) * α)) :
    1 / (2 * (Dynamics.convDen α k : ℝ) * (Q : ℝ)) <
      |Int.fract ((r₁ : ℝ) / Q - (m₁ : ℝ) * α) -
        Int.fract ((r₂ : ℝ) / Q - (m₂ : ℝ) * α)| := by
  let a₁ : ℝ := (r₁ : ℝ) / Q - (m₁ : ℝ) * α
  let a₂ : ℝ := (r₂ : ℝ) / Q - (m₂ : ℝ) * α
  let y₁ : ℝ := Int.fract a₁
  let y₂ : ℝ := Int.fract a₂
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hqk1 : 1 ≤ Dynamics.convDen α k := Dynamics.one_le_convDen hα k
  have hqk_pos : (0 : ℝ) < Dynamics.convDen α k := by exact_mod_cast hqk1
  let Z : ℤ := r₁ - r₂ - (Q : ℤ) * (⌊a₁⌋ - ⌊a₂⌋)
  have hQ_diff : (Q : ℝ) * (y₁ - y₂) =
      (Z : ℝ) - (((Q : ℤ) * ((m₁ : ℤ) - m₂) : ℤ) : ℝ) * α := by
    dsimp only [y₁, y₂, a₁, a₂, Z]
    rw [Int.fract, Int.fract]
    push_cast
    field_simp [hQ_pos.ne']
    ring
  suffices hmul : 1 / (2 * (Dynamics.convDen α k : ℝ)) < (Q : ℝ) * |y₁ - y₂| by
    have hdiv : (1 / (2 * (Dynamics.convDen α k : ℝ))) / (Q : ℝ) < |y₁ - y₂| :=
      (div_lt_iff₀ hQ_pos).mpr (by simpa [mul_comm] using hmul)
    rwa [div_div] at hdiv
  rw [← abs_of_pos hQ_pos, ← abs_mul, hQ_diff]
  by_cases hm_eq : m₁ = m₂
  · subst hm_eq
    simp only [sub_self, mul_zero, Int.cast_zero, zero_mul, sub_zero] at hQ_diff ⊢
    have hZ_ne : Z ≠ 0 := fun hZ0 ↦ by
      have h0 : (Q : ℝ) * (y₁ - y₂) = 0 := by simpa [hZ0] using hQ_diff
      exact sub_ne_zero.mpr h_ne ((mul_eq_zero.mp h0).resolve_left hQ_pos.ne')
    have hZ_ge1 : (1 : ℝ) ≤ |(Z : ℝ)| := by
      have : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZ_ne
      exact_mod_cast this
    have hqk1_real : (1 : ℝ) ≤ Dynamics.convDen α k := by exact_mod_cast hqk1
    have hhalf_lt : 1 / (2 * (Dynamics.convDen α k : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact hhalf_lt.trans_le hZ_ge1
  · let n : ℕ := Q * ((m₁ : ℤ) - m₂).natAbs
    have hn1 : 1 ≤ n :=
      Nat.mul_pos hQ1 (Int.natAbs_pos.mpr (sub_ne_zero.mpr (by omega)))
    have hstep := lem62 hα k n hn1 hq
    rcases lt_or_gt_of_ne hm_eq with hlt | hgt
    · have hnat : ((n : ℕ) : ℤ) = -((Q : ℤ) * ((m₁ : ℤ) - m₂)) := by
        have habs : (((m₁ : ℤ) - m₂).natAbs : ℤ) = (m₂ : ℤ) - m₁ := by omega
        rw [show ((n : ℕ) : ℤ) = (Q : ℤ) * (((m₁ : ℤ) - m₂).natAbs : ℤ) from Nat.cast_mul _ _,
          habs]
        ring
      have heq_abs : |(Z : ℝ) - (((Q : ℤ) * ((m₁ : ℤ) - m₂) : ℤ) : ℝ) * α| =
          |(n : ℝ) * α - ((-Z : ℤ) : ℝ)| := by
        have hcast : ((n : ℕ) : ℝ) = -(((Q : ℤ) * ((m₁ : ℤ) - m₂) : ℤ) : ℝ) := by
          exact_mod_cast hnat
        rw [hcast]
        push_cast
        congr 1
        ring
      rw [heq_abs]
      exact hstep.trans_le (Real.distInt_le_abs_sub_int ((n : ℝ) * α) (-Z))
    · have hnat : ((n : ℕ) : ℤ) = (Q : ℤ) * ((m₁ : ℤ) - m₂) := by
        have habs : (((m₁ : ℤ) - m₂).natAbs : ℤ) = (m₁ : ℤ) - m₂ := by omega
        rw [show ((n : ℕ) : ℤ) = (Q : ℤ) * (((m₁ : ℤ) - m₂).natAbs : ℤ) from Nat.cast_mul _ _,
          habs]
      have heq_abs : |(Z : ℝ) - (((Q : ℤ) * ((m₁ : ℤ) - m₂) : ℤ) : ℝ) * α| =
          |(n : ℝ) * α - (Z : ℝ)| := by
        have hcast : ((n : ℕ) : ℝ) = (((Q : ℤ) * ((m₁ : ℤ) - m₂) : ℤ) : ℝ) := by
          exact_mod_cast hnat
        rw [← hcast, abs_sub_comm]
      rw [heq_abs]
      exact hstep.trans_le (Real.distInt_le_abs_sub_int ((n : ℝ) * α) Z)

end RationalEndpointsAndGapBounds

section Theorem5AndEquidistribution

/-- **Theorem 5 (`\label{thm5}`, `paper-ids-bcy.tex:2692–2702`)**: in the setting of Theorem 4, if
all endpoints of the vertical intervals making up the one-sided barrier `B` have rational
`y`-coordinates (`HasRationalBarrierEndpoints P`), then the iterative extension process terminates
after finitely many steps (`∃ N, extStepSet P α N =ᵐ[volume] extStepSet P α (N + 1)`), and both
`P.recurrentSet α` and `P.transientSet α` are finite unions of polygons with vertical or slope-`α`
boundary edges. -/
theorem thm5 {Sq : Type*} [Finite Sq] [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (P : DissipativeSystem Sq) (hQ : HasRationalBarrierEndpoints P) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    (∃ Q : ℕ, 1 ≤ Q ∧ ∀ y ∈ frontier P.barrierSet, ∃ r : ℤ, y = (r : ℝ) / (Q : ℝ)) ∧
    (P.recurrentSet α =ᵐ[P.phaseMeasure]
      firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ extInfSet P α)) ∧
    (P.transientSet α =ᵐ[P.phaseMeasure]
      firstReturnStrip P α (edgeSetB P) ∪
        ⋃ i : ℕ, firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ
          (extStepSet P α i \ extStepSet P α (i + 1)))) ∧
    (∃ N : ℕ, extStepSet P α N =ᵐ[volume] extStepSet P α (N + 1)) ∧
    P.IsSlopePolygonUnion α (P.recurrentSet α) ∧
    P.IsSlopePolygonUnion α (P.transientSet α) :=
  ⟨hQ.exists_common_denom, thm7 P hα0 hα hne⟩

/-- Post-Theorem-5 integer covering degree (`paper-ids-bcy.tex:3082–3086`): under the hypotheses of
Theorem 5, `P.recurrentSet α` has integer area `k` (`1 ≤ k < Fintype.card Sq`), corresponding
to a `k`-fold covering of irrational slope-`α` geodesic flow on the unit torus `[0, 1)²`. -/
theorem thm5_covering_degree {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (hQ : HasRationalBarrierEndpoints P)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    (∃ Q : ℕ, 1 ≤ Q ∧ ∀ y ∈ frontier P.barrierSet, ∃ r : ℤ, y = (r : ℝ) / (Q : ℝ)) ∧
    ∃ k : ℕ, 1 ≤ k ∧ k < Fintype.card Sq ∧
      P.phaseMeasure (P.recurrentSet α) = (k : ℝ≥0∞) :=
  ⟨hQ.exists_common_denom, recurrentSet_phaseMeasure_card_bounds P hα0 hα hne⟩

/-- Post-Theorem-5 induced interval exchange and minimal-attractor equidistribution
(`paper-ids-bcy.tex:3082–3093`): from `(P, hQ)` alone (with no external uncoupled `T`), constructs
a common denominator `Q ≥ 1`, covering degree `1 ≤ k < Fintype.card Sq`, induced interval exchange
`T` on `[0, k)`, its `Q`-magnification `T_Q` on `[0, Q * k)` with all discontinuities modulo `1`
inside `critPts (Q * α) ℓ₀`, and measure-preserving inverse charts `(Φ, Φ_inv)` conjugating
`P.dissipativeEdgeMap α` on `infSkyscraper P α` to `T` on `[0, k)`. Whenever the overlapping graph
of `T_Q` is connected, `T_Q` and `T` are ergodic and uniquely ergodic (with normalized Lebesgue
measures) and `P.dissipativeEdgeMap α` is ergodic on `infSkyscraper P α`. -/
theorem thm5_minimal_iet_equidistribution {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (hQ : HasRationalBarrierEndpoints P)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    ∃ (Q k d ℓ₀ : ℕ) (T T_Q : Dynamics.IntervalExchange d)
        (Φ : Sq × ℝ → ℝ) (Φ_inv : ℝ → Sq × ℝ),
      1 ≤ Q ∧ (∀ y ∈ frontier P.barrierSet, ∃ r : ℤ, y = (r : ℝ) / (Q : ℝ)) ∧
      1 ≤ k ∧ k < Fintype.card Sq ∧ P.phaseMeasure (P.recurrentSet α) = (k : ℝ≥0∞) ∧
      T.totalLength = (k : ℝ) ∧ T_Q.totalLength = ((Q * k : ℕ) : ℝ) ∧
      (∀ x ∈ T.domain, T_Q ((Q : ℝ) * x) = (Q : ℝ) * T x) ∧
      (∀ x ∈ T.domain, Int.fract (T x) = Int.fract (x + α)) ∧
      (∀ z ∈ T_Q.discontinuities, Int.fract z ∈ critPts ((Q : ℝ) * α) ℓ₀) ∧
      (∀ u ∈ T_Q.domain, Int.fract (T_Q u) = Int.fract (u + (Q : ℝ) * α)) ∧
      MeasurePreserving Φ ((Measure.count.prod volume).restrict (infSkyscraper P α))
        (volume.restrict T.domain) ∧
      MeasurePreserving Φ_inv (volume.restrict T.domain)
        ((Measure.count.prod volume).restrict (infSkyscraper P α)) ∧
      (∀ᵐ q ∂((Measure.count.prod volume).restrict (infSkyscraper P α)),
        Φ (P.dissipativeEdgeMap α q) = T (Φ q)) ∧
      (∀ᵐ q ∂((Measure.count.prod volume).restrict (infSkyscraper P α)), Φ_inv (Φ q) = q) ∧
      (∀ᵐ x ∂(volume.restrict T.domain), Φ (Φ_inv x) = x) ∧
      ((ietOverlappingGraph ((Q : ℝ) * α) ℓ₀ (Q * k) T_Q).Connected →
        Ergodic (T_Q : ℝ → ℝ) (volume.restrict T_Q.domain) ∧
        Ergodic (MapsTo.restrict T_Q T_Q.domain T_Q.domain T_Q.mapsTo_domain)
          (volume.comap Subtype.val) ∧
        (∃ hUE_Q : IsUniquelyErgodic (MapsTo.restrict T_Q T_Q.domain T_Q.domain T_Q.mapsTo_domain),
          hUE_Q.uniqueErgodicMeasure =
            (((Q * k : ℕ) : ℝ≥0∞)⁻¹) • (volume.comap (Subtype.val : T_Q.domain → ℝ))) ∧
        Ergodic (T : ℝ → ℝ) (volume.restrict T.domain) ∧
        Ergodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain)
          (volume.comap Subtype.val) ∧
        (∃ hUE : IsUniquelyErgodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain),
          hUE.uniqueErgodicMeasure =
            ((k : ℝ≥0∞)⁻¹) • (volume.comap (Subtype.val : T.domain → ℝ))) ∧
        Ergodic (P.dissipativeEdgeMap α)
          ((Measure.count.prod volume).restrict (infSkyscraper P α))) := by
  obtain ⟨Q, hQ1, hQ_bar⟩ := hQ.exists_common_denom
  obtain ⟨k, d, ℓ₀, T, T_Q, Φ, Φ_inv, hk1, hk_lt, hk_rec, hT_len, hTQ_len, hconj_Q, hT_shift,
    hTQ_disc, hTQ_shift, hmp_Φ, hmp_Φ_inv, hconj, hinv1, hinv2⟩ :=
    exists_conjugated_magnified_iet P Q hQ1 hQ_bar hα0 hα hne
  refine ⟨Q, k, d, ℓ₀, T, T_Q, Φ, Φ_inv, hQ1, hQ_bar, hk1, hk_lt, hk_rec, hT_len, hTQ_len,
    hconj_Q, hT_shift, hTQ_disc, hTQ_shift, hmp_Φ, hmp_Φ_inv, hconj, hinv1, hinv2, fun hconn ↦ ?_⟩
  obtain ⟨hErg_Q, hErgDom_Q, hUE_Q, hErg_T, hErgDom_T, hUE_T⟩ :=
    ergodic_and_uniquelyErgodic_of_magnified_connected hQ1 T T_Q hα hT_len hTQ_len hconj_Q
      hTQ_disc hTQ_shift hconn
  exact ⟨hErg_Q, hErgDom_Q, hUE_Q, hErg_T, hErgDom_T, hUE_T,
    ergodic_dissipativeEdgeMap_of_conj P hα0 hα hne T hmp_Φ_inv hconj hinv1 hinv2 hErg_T⟩

end Theorem5AndEquidistribution

section Figures27And28AndNonVacuityWitnesses

/-- The 5-square cross translation surface with non-perpendicular edge identifications from
Figures 27–28 (`paper-ids-bcy.tex:1991–2025`): squares `0 = L, 1 = C, 2 = R, 3 = T, 4 = Bot`,
with horizontal permutation `σa = (0 1 2 3)(4)` and vertical permutation `σb = (4 1 3)(0 2)`. -/
def fig27Origami : Dynamics.Origami (Fin 5) where
  σa := ⟨![1, 2, 3, 0, 4], ![3, 0, 1, 2, 4], by decide, by decide⟩
  σb := ⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩

lemma fig27Origami_σa_apply (i : Fin 5) :
    fig27Origami.σa i = ![1, 2, 3, 0, 4] i := by rfl

lemma fig27Origami_σb_apply (i : Fin 5) :
    fig27Origami.σb i = ![2, 3, 0, 4, 1] i := by rfl

/-- The non-perpendicular 5-square origami of Figures 27–28 is connected. -/
theorem fig27Origami_isConnected : fig27Origami.IsConnected := by
  rw [Dynamics.Origami.isConnected_iff]
  refine ⟨⟨0⟩, ⟨fun s₁ s₂ ↦ ?_⟩⟩
  have hreach (s : Fin 5) : ∃ g ∈ fig27Origami.monodromySubgroup, g 0 = s := by
    have ha := fig27Origami.σa_mem_monodromySubgroup
    have hb := fig27Origami.σb_mem_monodromySubgroup
    fin_cases s
    · exact ⟨1, one_mem _, rfl⟩
    · exact ⟨fig27Origami.σa, ha, by decide⟩
    · exact ⟨fig27Origami.σb, hb, by decide⟩
    · exact ⟨fig27Origami.σb * fig27Origami.σa, mul_mem hb ha, by decide⟩
    · exact ⟨fig27Origami.σb * (fig27Origami.σb * fig27Origami.σa),
        mul_mem hb (mul_mem hb ha), by decide⟩
  obtain ⟨g₁, hg₁, h1⟩ := hreach s₁
  obtain ⟨g₂, hg₂, h2⟩ := hreach s₂
  refine ⟨⟨g₂ * g₁⁻¹, mul_mem hg₂ (inv_mem hg₁)⟩, ?_⟩
  change (g₂ * g₁⁻¹) s₁ = s₂
  rw [← h1, ← Equiv.Perm.mul_apply, mul_assoc, inv_mul_cancel, mul_one, h2]

/-- Non-commutativity of the monodromy permutations of `fig27Origami` (`σa (σb 2) = 1 ≠ 4 =
σb (σa 2)`), confirming non-perpendicular edge identification. -/
theorem fig27Origami_noncomm :
    fig27Origami.σa (fig27Origami.σb 2) ≠ fig27Origami.σb (fig27Origami.σa 2) := by
  decide

lemma isFiniteIntervalUnion_half : IsFiniteIntervalUnion (Ico (0 : ℝ) (1 / 2)) :=
  ⟨1, fun _ ↦ Ico 0 (1 / 2), fun _ ↦ ⟨ordConnected_Ico, fun _ h ↦ ⟨h.1, by linarith [h.2]⟩⟩,
    by simp [iUnion_const]⟩

private lemma hasRational_half :
    ∀ y ∈ frontier (Ico (0 : ℝ) (1 / 2)), ∃ q : ℚ, (q : ℝ) = y := by
  intro y hy
  rw [frontier_Ico (by norm_num : (0 : ℝ) < 1 / 2)] at hy
  rcases hy with rfl | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨1 / 2, by norm_num⟩

/-- Dissipative system of Figure 27 (`paper-ids-bcy.tex:1992–2013`): non-perpendicular 5-square
cross `fig27Origami`, barrier `B = [0, 1/2)` on the right edge of center square `1`, jump target
`A` on vertical edge `v₂` (left edge of square `0`). -/
noncomputable def fig27System : DissipativeSystem (Fin 5) where
  origami := fig27Origami
  connected := fig27Origami_isConnected
  barrierSquare := 1
  jumpTargetSquare := 0
  sameHorizStreet := ⟨3, by decide⟩
  distinctVertEdge := by decide
  barrierSet := Ico (0 : ℝ) (1 / 2)
  barrierFiniteUnion := isFiniteIntervalUnion_half

/-- Dissipative system of Figure 28 (`paper-ids-bcy.tex:1993–2025`): non-perpendicular 5-square
cross `fig27Origami`, barrier `B = [0, 1/2)` on the right edge of center square `1`, jump target
`A` on vertical edge `v₄` (left edge of square `1`). -/
noncomputable def fig28System : DissipativeSystem (Fin 5) where
  origami := fig27Origami
  connected := fig27Origami_isConnected
  barrierSquare := 1
  jumpTargetSquare := 1
  sameHorizStreet := Dynamics.Origami.mem_horizStreet_self _ _
  distinctVertEdge := by decide
  barrierSet := Ico (0 : ℝ) (1 / 2)
  barrierFiniteUnion := isFiniteIntervalUnion_half

/-- Concrete producer of `HasRationalBarrierEndpoints` on `fig27System`. -/
theorem fig27System_hasRationalBarrierEndpoints : HasRationalBarrierEndpoints fig27System :=
  hasRational_half

/-- Concrete producer of `HasRationalBarrierEndpoints` on `fig28System`. -/
theorem fig28System_hasRationalBarrierEndpoints : HasRationalBarrierEndpoints fig28System :=
  hasRational_half

lemma fig27System_openBarrierSet_nonempty : fig27System.openBarrierSet.Nonempty := by
  refine ⟨(1 / 4 : ℝ), ?_⟩
  rw [DissipativeSystem.openBarrierSet_def]
  change (1 / 4 : ℝ) ∈ interior (Ico (0 : ℝ) (1 / 2))
  rw [interior_Ico]
  norm_num

/-- Concrete producer of `SplittingFreeImages` on `fig27System` for every positive irrational slope
`α`. -/
theorem fig27System_eventually_splittingFreeImages {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, SplittingFreeImages fig27System α s :=
  exists_eventually_splittingFreeImages fig27System hα0 hα fig27System_openBarrierSet_nonempty

/-- Concrete instantiation of Theorem 5 (`thm5`) and Lemma 6.1 (`lem61_bound`) on the
non-perpendicular 5-square system `fig27System` at every positive irrational slope `α`. -/
theorem fig27System_thm5_and_thm7 {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (∃ N : ℕ, extStepSet fig27System α N =ᵐ[volume] extStepSet fig27System α (N + 1)) ∧
    fig27System.IsSlopePolygonUnion α (fig27System.recurrentSet α) ∧
    fig27System.IsSlopePolygonUnion α (fig27System.transientSet α) ∧
    (∃ c₁ : ℕ, 1 ≤ c₁ ∧ ∀ s : ℕ, specialSumS fig27System α s ≤ c₁) := by
  have h5 := thm5 fig27System fig27System_hasRationalBarrierEndpoints hα0 hα
    fig27System_openBarrierSet_nonempty
  exact ⟨h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2,
    lem61_bound fig27System hα0 hα fig27System_openBarrierSet_nonempty⟩

/-- Concrete connected-overlapping-graph witness for Theorem 5 minimal-attractor equidistribution:
on `P = twoSquareSystem (Ico 0 (1 / 2))` with `Q = 2` and any positive irrational slope `α`, the
genuinely constructed and conjugated `2`-magnified interval exchange `T_Q` on `[0, 2)` from
`exists_conjugated_magnified_iet` has connected overlapping graph
`(ietOverlappingGraph (2 * α) ℓ₀ 2 T_Q).Connected`, hence `T_Q`, `T`, and `P.dissipativeEdgeMap α`
on `infSkyscraper P α` are unconditionally ergodic and (`T`, `T_Q`) uniquely ergodic. -/
theorem twoSquareSystem_half_minimal_iet_connected {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    let P := twoSquareSystem (Ico (0 : ℝ) (1 / 2)) isFiniteIntervalUnion_half
    ∃ (d ℓ₀ : ℕ) (T T_Q : Dynamics.IntervalExchange d)
        (Φ : twoSquareRegion.squares × ℝ → ℝ) (Φ_inv : ℝ → twoSquareRegion.squares × ℝ),
      P.phaseMeasure (P.recurrentSet α) = 1 ∧
      T.totalLength = 1 ∧ T_Q.totalLength = 2 ∧
      (∀ x ∈ T.domain, T_Q (2 * x) = 2 * T x) ∧
      (∀ z ∈ T_Q.discontinuities, Int.fract z ∈ critPts (2 * α) ℓ₀) ∧
      (ietOverlappingGraph (2 * α) ℓ₀ 2 T_Q).Connected ∧
      MeasurePreserving Φ ((Measure.count.prod volume).restrict (infSkyscraper P α))
        (volume.restrict T.domain) ∧
      MeasurePreserving Φ_inv (volume.restrict T.domain)
        ((Measure.count.prod volume).restrict (infSkyscraper P α)) ∧
      (∀ᵐ q ∂((Measure.count.prod volume).restrict (infSkyscraper P α)),
        Φ (P.dissipativeEdgeMap α q) = T (Φ q)) ∧
      Ergodic (T_Q : ℝ → ℝ) (volume.restrict T_Q.domain) ∧
      Ergodic (T : ℝ → ℝ) (volume.restrict T.domain) ∧
      (∃ hUE : IsUniquelyErgodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain),
        hUE.uniqueErgodicMeasure = (volume.comap (Subtype.val : T.domain → ℝ))) ∧
      Ergodic (P.dissipativeEdgeMap α)
        ((Measure.count.prod volume).restrict (infSkyscraper P α)) := by
  intro P
  have hQ_bar : ∀ y ∈ frontier P.barrierSet, ∃ r : ℤ, y = (r : ℝ) / (2 : ℕ) := by
    intro y hy
    change y ∈ frontier (Ico (0 : ℝ) (1 / 2)) at hy
    rw [frontier_Ico (by norm_num : (0 : ℝ) < 1 / 2)] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  have hne : P.openBarrierSet.Nonempty := by
    refine ⟨(1 / 4 : ℝ), ?_⟩
    rw [DissipativeSystem.openBarrierSet_def]
    change (1 / 4 : ℝ) ∈ interior (Ico (0 : ℝ) (1 / 2))
    rw [interior_Ico]
    norm_num
  obtain ⟨k, d, ℓ₀, T, T_Q, Φ, Φ_inv, hk1, hk_lt, hk_rec, hT_len, hTQ_len, hconj_Q, hT_shift,
    hTQ_disc, hTQ_shift, hmp_Φ, hmp_Φ_inv, hconj, hinv1, hinv2⟩ :=
    exists_conjugated_magnified_iet P 2 (by omega) hQ_bar hα0 hα hne
  have hcard2 : Fintype.card twoSquareRegion.squares = 2 := by decide
  have hk_eq : k = 1 := by omega
  subst hk_eq
  have h2α : Irrational (2 * α) := by
    simpa [Int.cast_ofNat] using hα.intCast_mul (by norm_num : (2 : ℤ) ≠ 0)
  have hT_dom : T.domain = Ico (0 : ℝ) 1 := by rw [T.domain_def, hT_len, Nat.cast_one]
  have hTQ_dom : T_Q.domain = Ico (0 : ℝ) 2 := by
    rw [T_Q.domain_def, hTQ_len]; norm_num
  have hT_rot (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : T x = Int.fract (x + α) := by
    have hxD : x ∈ T.domain := hT_dom ▸ hx
    have hTx : T x ∈ Ico (0 : ℝ) 1 := hT_dom ▸ T.mapsTo_domain hxD
    rw [← Int.fract_eq_self.mpr hTx, hT_shift x hxD]
  have hTQ_apply (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 2) : T_Q u = 2 * Int.fract (u / 2 + α) := by
    have hx : u / 2 ∈ T.domain := hT_dom ▸ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 := hconj_Q (u / 2) hx
    rw [show ((2 : ℕ) : ℝ) * (u / 2) = u by push_cast; ring] at h1
    rw [h1, Nat.cast_ofNat, hT_rot (u / 2) (hT_dom ▸ hx)]
  have hTQ_iter (n : ℕ) : (T_Q : ℝ → ℝ)^[n] 0 = 2 * Int.fract ((n : ℝ) * α) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hmem : 2 * Int.fract ((n : ℝ) * α) ∈ Ico (0 : ℝ) 2 :=
        ⟨by linarith [Int.fract_nonneg ((n : ℝ) * α)],
         by linarith [Int.fract_lt_one ((n : ℝ) * α)]⟩
      rw [hTQ_apply _ hmem, show 2 * Int.fract ((n : ℝ) * α) / 2 = Int.fract ((n : ℝ) * α) by ring,
        fract_add_fract_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hflat_mem (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 2) :
      ∃ v : Fin 2 × Fin (ℓ₀ + 2), x ∈ flatCritInterval (2 * α) ℓ₀ (v.1.1, v.2) := by
    by_cases hx1 : x < 1
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ((iUnion_critInterval_eq_Ico h2α ℓ₀).symm ▸
        (show x ∈ Ico (0 : ℝ) 1 from ⟨hx.1, hx1⟩))
      exact ⟨(0, j), by simpa [flatCritInterval_def, critInterval_def] using hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ((iUnion_critInterval_eq_Ico h2α ℓ₀).symm ▸
        (show x - 1 ∈ Ico (0 : ℝ) 1 from ⟨by linarith, by linarith [hx.2]⟩))
      refine ⟨(1, j), ?_⟩
      simp only [flatCritInterval_def, Fin.val_one, Nat.cast_one, mem_Ico]
      rw [critInterval_def] at hj
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hflat_uniq {v₁ v₂ : Fin 2 × Fin (ℓ₀ + 2)} {x : ℝ}
      (h1 : x ∈ flatCritInterval (2 * α) ℓ₀ (v₁.1.1, v₁.2))
      (h2 : x ∈ flatCritInterval (2 * α) ℓ₀ (v₂.1.1, v₂.2)) : v₁ = v₂ := by
    have hle1 : (v₁.1.1 : ℝ) ≤ x :=
      (le_add_of_nonneg_right (critEndpoint_nonneg h2α ℓ₀ v₁.2.castSucc)).trans h1.1
    have hlt1 : x < (v₁.1.1 : ℝ) + 1 := by
      have := h1.2; dsimp only at this; linarith [critEndpoint_le_one h2α ℓ₀ v₁.2.succ]
    have hle2 : (v₂.1.1 : ℝ) ≤ x :=
      (le_add_of_nonneg_right (critEndpoint_nonneg h2α ℓ₀ v₂.2.castSucc)).trans h2.1
    have hlt2 : x < (v₂.1.1 : ℝ) + 1 := by
      have := h2.2; dsimp only at this; linarith [critEndpoint_le_one h2α ℓ₀ v₂.2.succ]
    have hc : v₁.1 = v₂.1 := Fin.ext (by
      have hc1 : v₁.1.1 < v₂.1.1 + 1 := by exact_mod_cast (by linarith : (v₁.1.1 : ℝ) < v₂.1.1 + 1)
      have hc2 : v₂.1.1 < v₁.1.1 + 1 := by exact_mod_cast (by linarith : (v₂.1.1 : ℝ) < v₁.1.1 + 1)
      omega)
    have hj : v₁.2 = v₂.2 := critInterval_eq_of_mem h2α
      (y := x - (v₁.1.1 : ℝ)) ⟨by linarith [h1.1], by linarith [h1.2]⟩
      ⟨by rw [hc]; linarith [h2.1], by rw [hc]; linarith [h2.2]⟩
    exact Prod.ext hc hj
  let G := ietOverlappingGraph (2 * α) ℓ₀ 2 T_Q
  have hreach_iter (n : ℕ) :
      ∃ v : Fin 2 × Fin (ℓ₀ + 2),
        (T_Q : ℝ → ℝ)^[n] 0 ∈ flatCritInterval (2 * α) ℓ₀ (v.1.1, v.2) ∧ G.Reachable (0, 0) v := by
    induction n with
    | zero =>
      refine ⟨(0, 0), ?_, .refl _⟩
      simp only [Function.iterate_zero, id_eq, flatCritInterval_def, Fin.val_zero, Nat.cast_zero,
        zero_add, mem_Ico]
      have h0 : critEndpoint (2 * α) ℓ₀ (0 : Fin (ℓ₀ + 2)).castSucc = 0 := critEndpoint_zero h2α ℓ₀
      have hlt := strictMono_critEndpoint h2α ℓ₀ (0 : Fin (ℓ₀ + 2)).castSucc_lt_succ
      exact ⟨by linarith, by linarith⟩
    | succ n ih =>
      obtain ⟨v, hv_mem, hv_reach⟩ := ih
      have hnext_Ico : (T_Q : ℝ → ℝ)^[n + 1] 0 ∈ Ico (0 : ℝ) 2 := by
        rw [hTQ_iter]; exact ⟨by linarith [Int.fract_nonneg (((n + 1 : ℕ) : ℝ) * α)],
          by linarith [Int.fract_lt_one (((n + 1 : ℕ) : ℝ) * α)]⟩
      obtain ⟨w, hw_mem⟩ := hflat_mem _ hnext_Ico
      refine ⟨w, hw_mem, hv_reach.trans ?_⟩
      by_cases hvw : v = w
      · exact hvw ▸ .refl _
      · exact SimpleGraph.Adj.reachable ⟨hvw, Or.inl ⟨(T_Q : ℝ → ℝ)^[n] 0, hv_mem, by
          rwa [← Function.iterate_succ_apply' (T_Q : ℝ → ℝ) n 0]⟩⟩
  have hconn_raw : G.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    have h0 (w : Fin 2 × Fin (ℓ₀ + 2)) : G.Reachable (0, 0) w := by
      let a : ℝ := ((w.1.1 : ℝ) + critEndpoint (2 * α) ℓ₀ w.2.castSucc) / 2
      let b : ℝ := ((w.1.1 : ℝ) + critEndpoint (2 * α) ℓ₀ w.2.succ) / 2
      have ha0 : 0 ≤ a := by
        dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) w.1.1,
          critEndpoint_nonneg h2α ℓ₀ w.2.castSucc]
      have hab : a < b := by
        dsimp [a, b]; linarith [strictMono_critEndpoint h2α ℓ₀ w.2.castSucc_lt_succ]
      have hb1 : b ≤ 1 := by
        have hw1 : (w.1.1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : w.1.1 ≤ 1)
        dsimp [b]; linarith [critEndpoint_le_one h2α ℓ₀ w.2.succ]
      obtain ⟨n, _, hn⟩ := origamiEdgeMap_exists_iterate_mem Dynamics.Origami.trivial
        Dynamics.Origami.isConnected_trivial hα0 hα () () (y₀ := 0) ⟨le_rfl, one_pos⟩ ha0 hab hb1
      have htriv (m : ℕ) :
          ((origamiEdgeMap Dynamics.Origami.trivial α)^[m] ((), (0 : ℝ))).2 =
            Int.fract ((m : ℝ) * α) := by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Function.iterate_succ_apply', origamiEdgeMap_def, ihm, fract_add_fract_eq,
            Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hn_mem : Int.fract ((n : ℝ) * α) ∈ Ioo a b := by rw [← htriv n]; exact hn.2
      have hiter_w : (T_Q : ℝ → ℝ)^[n] 0 ∈ flatCritInterval (2 * α) ℓ₀ (w.1.1, w.2) := by
        rw [hTQ_iter]
        exact ⟨by dsimp [a] at hn_mem; linarith [hn_mem.1],
          by dsimp [b] at hn_mem; linarith [hn_mem.2]⟩
      obtain ⟨v', hv'_mem, hv'_reach⟩ := hreach_iter n
      exact hflat_uniq hv'_mem hiter_w ▸ hv'_reach
    exact (h0 u).symm.trans (h0 v)
  have hconn : (ietOverlappingGraph (((2 : ℕ) : ℝ) * α) ℓ₀ (2 * 1) T_Q).Connected := by
    simpa only [Nat.cast_ofNat, mul_one] using hconn_raw
  obtain ⟨hErg_Q, _, _, hErg_T, _, ⟨hUE_T, hUEM_T⟩⟩ :=
    ergodic_and_uniquelyErgodic_of_magnified_connected (by omega : 1 ≤ 2) T T_Q hα hT_len hTQ_len
      hconj_Q hTQ_disc hTQ_shift hconn
  have hErg_sky :=
    ergodic_dissipativeEdgeMap_of_conj P hα0 hα hne T hmp_Φ_inv hconj hinv1 hinv2 hErg_T
  refine ⟨d, ℓ₀, T, T_Q, Φ, Φ_inv, by simpa using hk_rec, by simpa using hT_len,
    by simpa using hTQ_len, by simpa using hconj_Q, by simpa using hTQ_disc, hconn_raw, hmp_Φ,
    hmp_Φ_inv, hconj, hErg_Q, hErg_T, ⟨hUE_T, by simpa using hUEM_T⟩, hErg_sky⟩

end Figures27And28AndNonVacuityWitnesses

end Papers.arxiv_2404_00078
