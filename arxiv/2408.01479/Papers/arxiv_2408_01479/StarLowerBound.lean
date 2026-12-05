module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong Huang, Yusuke Kobayashi, Yaping Mao,
   Bo Ning, Xiumin Wang, "On the two problems in Ramsey achievement games", arXiv:2408.01479,
   https://arxiv.org/abs/2408.01479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2408_01479.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lower Bound for `(p, q)`-Biased Achievement Numbers of Stars

Formalization of Section 2.1 (`Stars`, Theorem `\label{th-Lower}` and Claims `\label{claim1}`,
`\label{clm:star02}`–`\label{clm:star05}`) from Huang–Kobayashi–Mao–Ning–Wang,
"On the two problems in Ramsey achievement games" (`arXiv:2408.01479`).

## Main declarations

- `Papers.arxiv_2408_01479.exists_alpha_gt_one`: Claim `\label{claim1}`, producing `α > 1` with
  `2 * p - 1 + α ^ (-β * q) - 2 * p * α⁻¹ < 0` for `β = (2 * p + ε) / q`.
- `Papers.arxiv_2408_01479.exists_nat_log_add_le`: asymptotic threshold `n₀ ≥ 1` ensuring
  `log_α (((2 * p + q) * n) / (2 * p)) + p ≤ ((2 * p^2 - 2 * p + q) / (2 * p * q)) * ε * n`.
- `Papers.arxiv_2408_01479.vertexPotential`: potential function `φ(v)` at vertex `v : Fin N`.
- `Papers.arxiv_2408_01479.potential_sum_strict_decrease`: Claim `\label{clm:star02}`, strict
  one-round decrease of `∑ v, φ(v)` under Bob's greedy vertex-potential reply.
- `Papers.arxiv_2408_01479.StarLowerInvariant`,
  `Papers.arxiv_2408_01479.starLowerInvariant_potential_le`,
  `Papers.arxiv_2408_01479.starLowerInvariant_degree_diff_le_after_alice`,
  `Papers.arxiv_2408_01479.blue_degree_lt_of_bound`: Claims `\label{clm:star03}`–
  `\label{clm:star05}`, the round invariant and upper bound `d_B(v) < n`.
- `Papers.arxiv_2408_01479.star_not_biasedWeakGraphWins_of_le`,
  `Papers.arxiv_2408_01479.star_biasedAchievementNum_lower`: Theorem `\label{th-Lower}`,
  asymptotic lower bound `a(p, q; K_{1, n}) ≥ a*(p, q; K_{1, n}) ≥ (1 + q / (2 * p) - ε) * n`.

## Source correspondence

- `main.tex` (`arXiv:2408.01479`, lines 262–434):
  - Theorem `\label{th-Lower}`: `star_biasedAchievementNum_lower`,
    `star_not_biasedWeakGraphWins_of_le`
  - Claim `\label{claim1}`: `exists_alpha_gt_one`
  - Claim `\label{clm:star02}`: `potential_sum_strict_decrease`
  - Claim `\label{clm:star03}`: `starLowerInvariant_potential_le`
  - Claim `\label{clm:star04}`: `starLowerInvariant_degree_diff_le_after_alice`
  - Claim `\label{clm:star05}`: `blue_degree_lt_of_bound`

## Formalization Notes

None in the statements; in the proof of Claim `\label{clm:star05}`, the displayed algebra in the
source has minor typographical slips (`+ 1` for `+ p` and `(2p + q - 4p^2)` for `(2q - 2p^2)`),
which do not affect validity under the standing assumption `q ≤ p`.
-/

public section

namespace Papers.arxiv_2408_01479

open Combinatorics SimpleGraph
open scoped ENNReal

/-! ### 1. Parameter Selection and Asymptotic Threshold -/

section Parameters

/-- **Claim**: for `p : ℕ`, `1 ≤ q`, and `0 < ε`, setting `β = (2 * p + ε) / q`,
there exists `α > 1` satisfying `2 * p - 1 + α ^ (-β * q) - 2 * p * α⁻¹ < 0`. -/
theorem exists_alpha_gt_one (p : ℕ) {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    let β : ℝ := (2 * (p : ℝ) + ε) / (q : ℝ)
    ∃ α : ℝ, 1 < α ∧ 2 * (p : ℝ) - 1 + α ^ (-β * (q : ℝ)) - 2 * (p : ℝ) * α⁻¹ < 0 := by
  intro β
  have hqNe : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℝ → ℝ := fun x ↦ 2 * (p : ℝ) - 1 + x ^ (-β * (q : ℝ)) - 2 * (p : ℝ) * x⁻¹
  have hf1 : f 1 = 0 := by simp [f]
  have hPow : HasDerivAt (fun x : ℝ ↦ x ^ (-β * (q : ℝ))) (-β * (q : ℝ)) 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -β * (q : ℝ)) (Or.inl one_ne_zero)
  have hInv : HasDerivAt (fun x : ℝ ↦ 2 * (p : ℝ) * x⁻¹) (-(2 * (p : ℝ))) 1 := by
    simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul (2 * (p : ℝ))
  have hDeriv : HasDerivAt f (-ε) 1 := by
    have hDiff := ((hasDerivAt_const (1 : ℝ) (2 * (p : ℝ) - 1)).add hPow).sub hInv
    have hEqVal : 0 + -β * (q : ℝ) - -(2 * (p : ℝ)) = -ε := by
      dsimp [β]; field_simp [hqNe]; ring
    exact hEqVal ▸ hDiff
  have hSlope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (f (1 + t) - f 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-ε)) := by
    simpa [smul_eq_mul] using hDeriv.tendsto_slope_zero_right
  have hEvNeg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t⁻¹ * (f (1 + t) - f 1) < 0 :=
    hSlope.eventually (Iio_mem_nhds (neg_lt_zero.mpr hε))
  obtain ⟨δ, hδPos, hδNeg⟩ := (eventually_mem_nhdsWithin.and hEvNeg).exists
  refine ⟨1 + δ, lt_add_of_pos_right 1 hδPos, ?_⟩
  have hfNeg : f (1 + δ) - f 1 < 0 := by
    simpa [mul_inv_cancel_left₀ hδPos.ne'] using mul_lt_mul_of_pos_left hδNeg hδPos
  simpa [f, hf1] using hfNeg

/-- Asymptotic threshold `n₀ ≥ 1` such that for every `n ≥ n₀`,
`Real.logb α (((2 * p + q) * n) / (2 * p)) + p ≤ ((2 * p^2 - 2 * p + q) / (2 * p * q)) * ε * n`.
-/
theorem exists_nat_log_add_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {α ε : ℝ} (hα : 1 < α)
    (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      Real.logb α (((2 * (p : ℝ) + (q : ℝ)) * (n : ℝ)) / (2 * (p : ℝ))) + (p : ℝ) ≤
        ((2 * (p : ℝ) ^ 2 - 2 * (p : ℝ) + (q : ℝ)) / (2 * (p : ℝ) * (q : ℝ))) * ε * (n : ℝ) := by
  let c : ℝ := (2 * (p : ℝ) + (q : ℝ)) / (2 * (p : ℝ))
  let d : ℝ := ((2 * (p : ℝ) ^ 2 - 2 * (p : ℝ) + (q : ℝ)) / (2 * (p : ℝ) * (q : ℝ))) * ε
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hcPos : 0 < c := by positivity
  have hPolyPos : 0 < 2 * (p : ℝ) ^ 2 - 2 * (p : ℝ) + (q : ℝ) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    nlinarith
  have hdPos : 0 < d := by positivity
  have hLogAlphaPos : 0 < Real.log α := Real.log_pos hα
  have hLogCN : Filter.Tendsto (fun n : ℕ ↦ Real.log (c * (n : ℝ)) / (c * (n : ℝ)))
      Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop hcPos tendsto_natCast_atTop_atTop)
  have hLogbDiv : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb α (c * (n : ℝ)) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have hScaled := hLogCN.const_mul (c / Real.log α)
    rw [mul_zero] at hScaled
    refine hScaled.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnPos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.logb]; field_simp [hcPos.ne', hLogAlphaPos.ne', hnPos]
  have hSumTend : Filter.Tendsto
      (fun n : ℕ ↦ (Real.logb α (c * (n : ℝ)) + (p : ℝ)) / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa [add_div] using hLogbDiv.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 1).and (hSumTend.eventually (Iio_mem_nhds hdPos)))
  refine ⟨max n₀ 1, le_max_right n₀ 1, fun n hn ↦ ?_⟩
  have hPair := hn₀ n ((le_max_left n₀ 1).trans hn)
  have hMul := ((div_lt_iff₀ (Nat.cast_pos.mpr hPair.1)).mp hPair.2).le
  have hcMul : c * (n : ℝ) = ((2 * (p : ℝ) + (q : ℝ)) * (n : ℝ)) / (2 * (p : ℝ)) := by
    dsimp [c]; rw [div_mul_eq_mul_div]
  have hdMul : d * (n : ℝ) =
      ((2 * (p : ℝ) ^ 2 - 2 * (p : ℝ) + (q : ℝ)) / (2 * (p : ℝ) * (q : ℝ))) * ε * (n : ℝ) := rfl
  rwa [hcMul, hdMul] at hMul

private lemma one_sub_rpow_neg_le {α : ℝ} (hα : 1 < α) :
    ∀ m : ℕ, 1 - α ^ (-(m : ℝ)) ≤ (m : ℝ) * (1 - α⁻¹)
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_rpow_neg_le hα m
    have hαPos : 0 < α := zero_lt_one.trans hα
    have hPowLe : α ^ (-(m : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hα.le (neg_nonpos.mpr (Nat.cast_nonneg m))
    have hInvPos : 0 ≤ 1 - α⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hα.le)
    have hStep : α ^ (-((m + 1 : ℕ) : ℝ)) = α ^ (-(m : ℝ)) * α⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one, neg_add_rev, add_comm, Real.rpow_add hαPos,
        Real.rpow_neg_one]
    rw [hStep, Nat.cast_add, Nat.cast_one]
    nlinarith

end Parameters

/-! ### 2. Vertex Potential and One-Round Potential Decrease -/

section Potential

/-- The vertex potential `φ(v)` at vertex `v : Fin N` for blue edge set `A` and red edge set `C`:
equals `0` when `v` is saturated (`d_A(v) + d_C(v) = N - 1`), and `α ^ (d_A(v) - β * d_C(v))`
otherwise. -/
noncomputable def vertexPotential (N : ℕ) (α β : ℝ)
    (A C : Finset (Sym2 (Fin N))) (v : Fin N) : ℝ :=
  if colorDegree A v + colorDegree C v = N - 1 then 0
  else α ^ ((colorDegree A v : ℝ) - β * (colorDegree C v : ℝ))

/-- Definitional expansion of `vertexPotential`. -/
lemma vertexPotential_def (N : ℕ) (α β : ℝ) (A C : Finset (Sym2 (Fin N))) (v : Fin N) :
    vertexPotential N α β A C v =
      if colorDegree A v + colorDegree C v = N - 1 then 0
      else α ^ ((colorDegree A v : ℝ) - β * (colorDegree C v : ℝ)) := by
  rw [vertexPotential]

/-- `vertexPotential` vanishes at saturated vertices. -/
theorem vertexPotential_eq_zero_of_saturated {N : ℕ} {α β : ℝ}
    {A C : Finset (Sym2 (Fin N))} {v : Fin N} (hSat : colorDegree A v + colorDegree C v = N - 1) :
    vertexPotential N α β A C v = 0 := by
  simp only [vertexPotential_def, hSat, ↓reduceIte]

/-- Exponential formula for `vertexPotential` at unsaturated vertices. -/
theorem vertexPotential_of_ne_saturated {N : ℕ} {α β : ℝ}
    {A C : Finset (Sym2 (Fin N))} {v : Fin N}
    (hUnsat : colorDegree A v + colorDegree C v ≠ N - 1) :
    vertexPotential N α β A C v = α ^ ((colorDegree A v : ℝ) - β * (colorDegree C v : ℝ)) := by
  simp only [vertexPotential_def, hUnsat, ↓reduceIte]

/-- At the empty board state on `K_N` (`2 ≤ N`), every vertex has potential `1`. -/
@[simp]
theorem vertexPotential_empty {N : ℕ} (hN : 2 ≤ N) (α β : ℝ) (v : Fin N) :
    vertexPotential N α β ∅ ∅ v = 1 := by
  rw [vertexPotential_of_ne_saturated (by simp; omega)]; simp

/-- Nonnegativity of `vertexPotential` for `0 < α`. -/
theorem vertexPotential_nonneg {N : ℕ} {α : ℝ} (hα : 0 < α) (β : ℝ)
    (A C : Finset (Sym2 (Fin N))) (v : Fin N) :
    0 ≤ vertexPotential N α β A C v := by
  rw [vertexPotential_def]; split_ifs
  · exact le_rfl
  · exact (Real.rpow_pos_of_pos hα _).le

/-- Strict positivity of `vertexPotential` at strictly unsaturated vertices. -/
theorem vertexPotential_pos_of_lt {N : ℕ} {α : ℝ} (hα : 0 < α) (β : ℝ)
    {A C : Finset (Sym2 (Fin N))} {v : Fin N} (hLt : colorDegree A v + colorDegree C v < N - 1) :
    0 < vertexPotential N α β A C v := by
  rw [vertexPotential_of_ne_saturated hLt.ne]; exact Real.rpow_pos_of_pos hα _

/-- Each vertex potential is bounded by the total potential sum over all vertices. -/
theorem vertexPotential_le_sum {N : ℕ} {α : ℝ} (hα : 0 < α) (β : ℝ)
    (A C : Finset (Sym2 (Fin N))) (v : Fin N) :
    vertexPotential N α β A C v ≤ ∑ u : Fin N, vertexPotential N α β A C u :=
  Finset.single_le_sum (fun u _ ↦ vertexPotential_nonneg hα β A C u) (Finset.mem_univ v)

/-- For an unsaturated vertex `v`, `vertexPotential N α β A C v ≤ N` implies
`d_A(v) - β * d_C(v) ≤ Real.logb α N`. -/
theorem degree_diff_le_logb_of_unsaturated {N : ℕ} (hN : 1 ≤ N) {α β : ℝ} (hα : 1 < α)
    {A C : Finset (Sym2 (Fin N))} {v : Fin N}
    (hUnsat : colorDegree A v + colorDegree C v ≠ N - 1)
    (hLe : vertexPotential N α β A C v ≤ (N : ℝ)) :
    (colorDegree A v : ℝ) - β * (colorDegree C v : ℝ) ≤ Real.logb α (N : ℝ) := by
  rw [vertexPotential_of_ne_saturated hUnsat] at hLe
  exact (Real.le_logb_iff_rpow_le hα (Nat.cast_pos.mpr hN)).mpr hLe

private lemma disjoint_union_left_of_sdiff {N : ℕ} {A C P : Finset (Sym2 (Fin N))}
    (hDisjAC : Disjoint A C) (hP : P ⊆ completeEdgeBoard N \ (A ∪ C)) :
    Disjoint A P ∧ Disjoint (A ∪ P) C := by
  refine ⟨Finset.disjoint_left.mpr fun _ heA heP ↦
    (Finset.mem_sdiff.mp (hP heP)).2 (Finset.mem_union_left C heA),
    Finset.disjoint_left.mpr fun _ heAP heC ↦ (Finset.mem_union.mp heAP).elim
      (fun heA ↦ Finset.disjoint_left.mp hDisjAC heA heC)
      fun heP ↦ (Finset.mem_sdiff.mp (hP heP)).2 (Finset.mem_union_right A heC)⟩

private lemma disjoint_union_right_of_sdiff {N : ℕ} {A C P Q : Finset (Sym2 (Fin N))}
    (hDisjAP_C : Disjoint (A ∪ P) C) (hQ : Q ⊆ completeEdgeBoard N \ ((A ∪ P) ∪ C)) :
    Disjoint (A ∪ P) (C ∪ Q) :=
  Finset.disjoint_left.mpr fun _ heAP heCQ ↦ (Finset.mem_union.mp heCQ).elim
    (Finset.disjoint_left.mp hDisjAP_C heAP)
    fun heQ ↦ (Finset.mem_sdiff.mp (hQ heQ)).2 (Finset.mem_union_left C heAP)

private lemma vertexPotential_alice_step_le {N : ℕ} {α β : ℝ} (hα : 1 < α)
    {A C P : Finset (Sym2 (Fin N))} (hDisjAC : Disjoint A C)
    (hP : P ⊆ completeEdgeBoard N \ (A ∪ C)) (w : Fin N)
    (hwMax : ∀ u : Fin N, vertexPotential N α β (A ∪ P) C u ≤
      vertexPotential N α β (A ∪ P) C w) (u : Fin N) :
    vertexPotential N α β (A ∪ P) C u - vertexPotential N α β A C u ≤
      (colorDegree P u : ℝ) * (1 - α⁻¹) * vertexPotential N α β (A ∪ P) C w := by
  have hαPos : 0 < α := zero_lt_one.trans hα
  obtain ⟨hDisjAP, hDisjAPC⟩ := disjoint_union_left_of_sdiff hDisjAC hP
  have hDegAP : colorDegree (A ∪ P) u = colorDegree A u + colorDegree P u :=
    colorDegree_union_disjoint hDisjAP u
  have hInvNonneg : 0 ≤ 1 - α⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hα.le)
  have hwNonneg : 0 ≤ vertexPotential N α β (A ∪ P) C w :=
    vertexPotential_nonneg hαPos β (A ∪ P) C w
  have hRhsNonneg :
      0 ≤ (colorDegree P u : ℝ) * (1 - α⁻¹) * vertexPotential N α β (A ∪ P) C w := by positivity
  by_cases hP0 : colorDegree P u = 0
  · have hDegEq : colorDegree (A ∪ P) u = colorDegree A u := by omega
    simp only [vertexPotential_def, hDegEq, hP0, Nat.cast_zero, zero_mul, sub_self, le_refl]
  · by_cases hSat : colorDegree (A ∪ P) u + colorDegree C u = N - 1
    · rw [vertexPotential_eq_zero_of_saturated hSat, zero_sub]
      exact (neg_nonpos.mpr (vertexPotential_nonneg hαPos β A C u)).trans hRhsNonneg
    · have hLe : colorDegree (A ∪ P) u + colorDegree C u ≤ N - 1 := colorDegree_add_le hDisjAPC u
      have hUnsatA : colorDegree A u + colorDegree C u ≠ N - 1 := by omega
      rw [vertexPotential_of_ne_saturated hSat, vertexPotential_of_ne_saturated hUnsatA, hDegAP]
      have hFactor :
          α ^ ((colorDegree A u : ℝ) - β * (colorDegree C u : ℝ)) =
            α ^ (-(colorDegree P u : ℝ)) *
              α ^ (((colorDegree A u + colorDegree P u : ℕ) : ℝ) -
                β * (colorDegree C u : ℝ)) := by
        rw [← Real.rpow_add hαPos]; congr 1; push_cast; ring
      have hSubEq :
          α ^ (((colorDegree A u + colorDegree P u : ℕ) : ℝ) - β * (colorDegree C u : ℝ)) -
              α ^ (-(colorDegree P u : ℝ)) *
                α ^ (((colorDegree A u + colorDegree P u : ℕ) : ℝ) -
                  β * (colorDegree C u : ℝ)) =
            (1 - α ^ (-(colorDegree P u : ℝ))) * vertexPotential N α β (A ∪ P) C u := by
        rw [vertexPotential_of_ne_saturated hSat, hDegAP]; ring
      rw [hFactor, hSubEq]
      have hOneSubNonneg : 0 ≤ 1 - α ^ (-(colorDegree P u : ℝ)) := by
        have hExpLe : α ^ (-(colorDegree P u : ℝ)) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hα.le
            (neg_nonpos.mpr (Nat.cast_nonneg (colorDegree P u)))
        linarith
      have hProd := mul_le_mul (one_sub_rpow_neg_le hα (colorDegree P u)) (hwMax u)
        (vertexPotential_nonneg hαPos β (A ∪ P) C u) (by positivity)
      simpa [mul_assoc] using hProd

/-- Alice-step potential bound: Alice's move `P` increases the potential sum
by at most `(2 * p - 2 * p * α⁻¹) * φ(A ∪ P, C, w)`. -/
theorem potential_sum_alice_step_le {N p : ℕ} {α β : ℝ} (hα : 1 < α)
    {A C P : Finset (Sym2 (Fin N))} (hDisjAC : Disjoint A C)
    (hP : P ⊆ completeEdgeBoard N \ (A ∪ C)) (hPCard : P.card ≤ p) (w : Fin N)
    (hwMax : ∀ u : Fin N, vertexPotential N α β (A ∪ P) C u ≤
      vertexPotential N α β (A ∪ P) C w) :
    ∑ v : Fin N, vertexPotential N α β (A ∪ P) C v -
        ∑ v : Fin N, vertexPotential N α β A C v ≤
      (2 * (p : ℝ) - 2 * (p : ℝ) * α⁻¹) * vertexPotential N α β (A ∪ P) C w := by
  have hαPos : 0 < α := zero_lt_one.trans hα
  have hInvNonneg : 0 ≤ 1 - α⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hα.le)
  have hwNonneg : 0 ≤ vertexPotential N α β (A ∪ P) C w :=
    vertexPotential_nonneg hαPos β (A ∪ P) C w
  have hSumDeg : ∑ u : Fin N, (colorDegree P u : ℝ) = (2 * P.card : ℝ) := by
    exact_mod_cast sum_colorDegree_eq_two_mul_card (hP.trans Finset.sdiff_subset)
  calc
    ∑ v : Fin N, vertexPotential N α β (A ∪ P) C v - ∑ v : Fin N, vertexPotential N α β A C v
      = ∑ u : Fin N, (vertexPotential N α β (A ∪ P) C u - vertexPotential N α β A C u) := by
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ u : Fin N,
          (colorDegree P u : ℝ) * (1 - α⁻¹) * vertexPotential N α β (A ∪ P) C w :=
          Finset.sum_le_sum fun u _ ↦ vertexPotential_alice_step_le hα hDisjAC hP w hwMax u
    _ = (2 * (P.card : ℝ)) * ((1 - α⁻¹) * vertexPotential N α β (A ∪ P) C w) := by
          simp_rw [mul_assoc]; rw [← Finset.sum_mul, hSumDeg, mul_assoc]
    _ ≤ (2 * (p : ℝ)) * ((1 - α⁻¹) * vertexPotential N α β (A ∪ P) C w) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hInvNonneg hwNonneg)
          have hpCast : (P.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hPCard
          linarith
    _ = (2 * (p : ℝ) - 2 * (p : ℝ) * α⁻¹) * vertexPotential N α β (A ∪ P) C w := by ring

private lemma vertexPotential_bob_pointwise_le {N : ℕ} {α β : ℝ} (hα : 1 < α) (hβ : 0 ≤ β)
    {A C Q : Finset (Sym2 (Fin N))} (hCQ : Disjoint A (C ∪ Q)) (v : Fin N) :
    vertexPotential N α β A (C ∪ Q) v ≤ vertexPotential N α β A C v := by
  have hαPos : 0 < α := zero_lt_one.trans hα
  by_cases hSat : colorDegree A v + colorDegree (C ∪ Q) v = N - 1
  · rw [vertexPotential_eq_zero_of_saturated hSat]; exact vertexPotential_nonneg hαPos β A C v
  · have hLe : colorDegree A v + colorDegree (C ∪ Q) v ≤ N - 1 := colorDegree_add_le hCQ v
    have hMono : colorDegree C v ≤ colorDegree (C ∪ Q) v :=
      colorDegree_mono Finset.subset_union_left v
    have hUnsatC : colorDegree A v + colorDegree C v ≠ N - 1 := by omega
    rw [vertexPotential_of_ne_saturated hSat, vertexPotential_of_ne_saturated hUnsatC]
    refine Real.rpow_le_rpow_of_exponent_le hα.le ?_
    have hMonoR : (colorDegree C v : ℝ) ≤ (colorDegree (C ∪ Q) v : ℝ) := by exact_mod_cast hMono
    nlinarith

private lemma exists_bob_reply_at_max {N q : ℕ} {A C P : Finset (Sym2 (Fin N))}
    (hDisjAC : Disjoint A C) (hP : P ⊆ completeEdgeBoard N \ (A ∪ C))
    (hqRem : q ≤ (completeEdgeBoard N \ ((A ∪ P) ∪ C)).card) (w : Fin N) :
    ∃ Q ⊆ completeEdgeBoard N \ ((A ∪ P) ∪ C), Q.card = q ∧
      (colorDegree (A ∪ P) w + colorDegree (C ∪ Q) w = N - 1 ∨
        colorDegree (C ∪ Q) w = colorDegree C w + q) := by
  let rem := completeEdgeBoard N \ ((A ∪ P) ∪ C)
  let remW := rem ∩ incidentEdgeFinset N w
  by_cases hqW : q ≤ remW.card
  · obtain ⟨Q, hQSubW, hQCard⟩ := Finset.exists_subset_card_eq hqW
    have hQSubRem : Q ⊆ rem := hQSubW.trans Finset.inter_subset_left
    have hDisjCQ : Disjoint C Q := Finset.disjoint_left.mpr fun _ heC heQ ↦
      (Finset.mem_sdiff.mp (hQSubRem heQ)).2 (Finset.mem_union_right _ heC)
    have hDegQ : colorDegree Q w = q := by
      rw [colorDegree_def, Finset.inter_eq_left.mpr (hQSubW.trans Finset.inter_subset_right),
        hQCard]
    refine ⟨Q, hQSubRem, hQCard, Or.inr ?_⟩
    rw [colorDegree_union_disjoint hDisjCQ w, hDegQ]
  · have hWlt : remW.card < q := Nat.lt_of_not_ge hqW
    have hDiffCard : q - remW.card ≤ (rem \ remW).card := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left]
      exact Nat.sub_le_sub_right hqRem _
    obtain ⟨Q', hQ'Sub, hQ'Card⟩ := Finset.exists_subset_card_eq hDiffCard
    let Q := remW ∪ Q'
    have hDisjWQ' : Disjoint remW Q' := Finset.disjoint_left.mpr fun _ heW heQ' ↦
      (Finset.mem_sdiff.mp (hQ'Sub heQ')).2 heW
    have hQSubRem : Q ⊆ rem :=
      Finset.union_subset Finset.inter_subset_left (hQ'Sub.trans Finset.sdiff_subset)
    have hQCard : Q.card = q := by rw [Finset.card_union_of_disjoint hDisjWQ', hQ'Card]; omega
    have hDisjAP_CQ := disjoint_union_right_of_sdiff (disjoint_union_left_of_sdiff hDisjAC hP).2
      hQSubRem
    have hCoverW : ((A ∪ P) ∪ (C ∪ Q)) ∩ incidentEdgeFinset N w = incidentEdgeFinset N w := by
      ext e
      refine ⟨fun h ↦ (Finset.mem_inter.mp h).2, fun heW ↦ Finset.mem_inter.mpr ⟨?_, heW⟩⟩
      by_cases heAPC : e ∈ (A ∪ P) ∪ C
      · rcases Finset.mem_union.mp heAPC with heAP | heC
        · exact Finset.mem_union_left _ heAP
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ heC)
      · have heRem : e ∈ rem :=
          Finset.mem_sdiff.mpr ⟨incidentEdgeFinset_subset_completeEdgeBoard N w heW, heAPC⟩
        exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨heRem, heW⟩)))
    refine ⟨Q, hQSubRem, hQCard, Or.inl ?_⟩
    rw [← colorDegree_union_disjoint hDisjAP_CQ w, colorDegree_def, hCoverW,
      card_incidentEdgeFinset]

/-- Bob-step potential bound: Bob's reply `Q` at `w` decreases the
potential sum by at least `(1 - α ^ (-β * q)) * φ(A ∪ P, C, w)`. -/
theorem potential_sum_bob_step_le {N q : ℕ} {α β : ℝ} (hα : 1 < α) (hβ : 0 ≤ β)
    {A C P Q : Finset (Sym2 (Fin N))} (hDisjAC : Disjoint A C)
    (hP : P ⊆ completeEdgeBoard N \ (A ∪ C))
    (hQ : Q ⊆ completeEdgeBoard N \ ((A ∪ P) ∪ C)) (w : Fin N)
    (hwReply : colorDegree (A ∪ P) w + colorDegree (C ∪ Q) w = N - 1 ∨
      colorDegree (C ∪ Q) w = colorDegree C w + q) :
    ∑ v : Fin N, vertexPotential N α β (A ∪ P) (C ∪ Q) v -
        ∑ v : Fin N, vertexPotential N α β (A ∪ P) C v ≤
      (α ^ (-β * (q : ℝ)) - 1) * vertexPotential N α β (A ∪ P) C w := by
  have hαPos : 0 < α := zero_lt_one.trans hα
  have hDisjAP_CQ := disjoint_union_right_of_sdiff (disjoint_union_left_of_sdiff hDisjAC hP).2 hQ
  have hwStep :
      vertexPotential N α β (A ∪ P) (C ∪ Q) w ≤
        α ^ (-β * (q : ℝ)) * vertexPotential N α β (A ∪ P) C w := by
    rcases hwReply with hSat | hDegCQ
    · rw [vertexPotential_eq_zero_of_saturated hSat]
      exact mul_nonneg (Real.rpow_pos_of_pos hαPos _).le
        (vertexPotential_nonneg hαPos β (A ∪ P) C w)
    · by_cases hSatCQ : colorDegree (A ∪ P) w + colorDegree (C ∪ Q) w = N - 1
      · rw [vertexPotential_eq_zero_of_saturated hSatCQ]
        exact mul_nonneg (Real.rpow_pos_of_pos hαPos _).le
          (vertexPotential_nonneg hαPos β (A ∪ P) C w)
      · have hLe : colorDegree (A ∪ P) w + colorDegree (C ∪ Q) w ≤ N - 1 :=
          colorDegree_add_le hDisjAP_CQ w
        have hMono : colorDegree C w ≤ colorDegree (C ∪ Q) w :=
          colorDegree_mono Finset.subset_union_left w
        have hUnsatC : colorDegree (A ∪ P) w + colorDegree C w ≠ N - 1 := by omega
        rw [vertexPotential_of_ne_saturated hSatCQ, vertexPotential_of_ne_saturated hUnsatC,
          hDegCQ, ← Real.rpow_add hαPos]
        refine le_of_eq (congrArg (α ^ ·) ?_)
        push_cast; ring
  have hwSub :
      vertexPotential N α β (A ∪ P) (C ∪ Q) w - vertexPotential N α β (A ∪ P) C w ≤
        (α ^ (-β * (q : ℝ)) - 1) * vertexPotential N α β (A ∪ P) C w := by
    rw [sub_one_mul]; exact sub_le_sub_right hwStep _
  have hRestLe :
      ∑ v ∈ Finset.univ.erase w, vertexPotential N α β (A ∪ P) (C ∪ Q) v ≤
        ∑ v ∈ Finset.univ.erase w, vertexPotential N α β (A ∪ P) C v :=
    Finset.sum_le_sum fun v _ ↦ vertexPotential_bob_pointwise_le hα hβ hDisjAP_CQ v
  have hSumQ := (Finset.add_sum_erase Finset.univ (vertexPotential N α β (A ∪ P) (C ∪ Q))
    (Finset.mem_univ w)).symm
  have hSumC := (Finset.add_sum_erase Finset.univ (vertexPotential N α β (A ∪ P) C)
    (Finset.mem_univ w)).symm
  calc
    ∑ v : Fin N, vertexPotential N α β (A ∪ P) (C ∪ Q) v -
        ∑ v : Fin N, vertexPotential N α β (A ∪ P) C v
      = (vertexPotential N α β (A ∪ P) (C ∪ Q) w - vertexPotential N α β (A ∪ P) C w) +
          (∑ v ∈ Finset.univ.erase w, vertexPotential N α β (A ∪ P) (C ∪ Q) v -
            ∑ v ∈ Finset.univ.erase w, vertexPotential N α β (A ∪ P) C v) := by
          rw [hSumQ, hSumC]; ring
    _ ≤ (α ^ (-β * (q : ℝ)) - 1) * vertexPotential N α β (A ∪ P) C w + 0 :=
          add_le_add hwSub (sub_nonpos.mpr hRestLe)
    _ = (α ^ (-β * (q : ℝ)) - 1) * vertexPotential N α β (A ∪ P) C w := add_zero _

private lemma exists_pos_potential_of_nonempty_rem {N : ℕ} {α : ℝ} (hα : 0 < α) (β : ℝ)
    {A C P : Finset (Sym2 (Fin N))} (hDisjAC : Disjoint A C)
    (hP : P ⊆ completeEdgeBoard N \ (A ∪ C))
    (hneRem : (completeEdgeBoard N \ ((A ∪ P) ∪ C)).Nonempty) :
    ∃ a : Fin N, 0 < vertexPotential N α β (A ∪ P) C a ∧
      0 < vertexPotential N α β A C a := by
  obtain ⟨e₀, he₀⟩ := hneRem
  obtain ⟨he₀Board, he₀Not⟩ := Finset.mem_sdiff.mp he₀
  have hNotDiag : ¬ e₀.IsDiag := mem_completeEdgeBoard_iff.mp he₀Board
  induction e₀ using Sym2.ind with | _ a b =>
  have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hNotDiag
  have he₀Inc : s(a, b) ∈ incidentEdgeFinset N a :=
    s_mem_incidentEdgeFinset_iff.mpr ⟨hab, Or.inl rfl⟩
  have hDisjAP_C : Disjoint (A ∪ P) C := (disjoint_union_left_of_sdiff hDisjAC hP).2
  have hSubErase :
      ((A ∪ P) ∪ C) ∩ incidentEdgeFinset N a ⊆ (incidentEdgeFinset N a).erase s(a, b) := by
    intro e he; obtain ⟨heU, heInc⟩ := Finset.mem_inter.mp he
    exact Finset.mem_erase.mpr ⟨fun hEq ↦ he₀Not (hEq ▸ heU), heInc⟩
  have hCardLe : colorDegree ((A ∪ P) ∪ C) a ≤ (incidentEdgeFinset N a).card - 1 := by
    rw [colorDegree_def, ← Finset.card_erase_of_mem he₀Inc]; exact Finset.card_le_card hSubErase
  have hIncPos : 1 ≤ (incidentEdgeFinset N a).card := Finset.card_pos.mpr ⟨s(a, b), he₀Inc⟩
  have hCardInc : (incidentEdgeFinset N a).card = N - 1 := card_incidentEdgeFinset N a
  have hDegAPC : colorDegree (A ∪ P) a + colorDegree C a < N - 1 := by
    rw [← colorDegree_union_disjoint hDisjAP_C a]; omega
  have hDegAC : colorDegree A a + colorDegree C a < N - 1 := by
    have hMono := colorDegree_mono (Finset.subset_union_left (s₁ := A) (s₂ := P)) a; omega
  exact ⟨a, vertexPotential_pos_of_lt hα β hDegAPC, vertexPotential_pos_of_lt hα β hDegAC⟩

/-- **Claim**: when `2 * p - 1 + α ^ (-β * q) - 2 * p * α⁻¹ < 0` and
unclaimed edges remain after Alice's move `P` (`P.card ≤ p`), Bob has a legal reply `Q`
(`Q.card = min q |rem|`) strictly decreasing the total vertex potential. -/
theorem potential_sum_strict_decrease {N p q : ℕ} {α β : ℝ}
    (hα : 1 < α) (hβ : 0 ≤ β)
    (hCond : 2 * (p : ℝ) - 1 + α ^ (-β * (q : ℝ)) - 2 * (p : ℝ) * α⁻¹ < 0)
    {A C P : Finset (Sym2 (Fin N))} (hA : A ⊆ completeEdgeBoard N)
    (hC : C ⊆ completeEdgeBoard N) (hDisjAC : Disjoint A C)
    (hP : P ⊆ completeEdgeBoard N \ (A ∪ C)) (hPCard : P.card ≤ p)
    (hneRem : (completeEdgeBoard N \ ((A ∪ P) ∪ C)).Nonempty) :
    ∃ Q ⊆ completeEdgeBoard N \ ((A ∪ P) ∪ C),
      Q.card = min q (completeEdgeBoard N \ ((A ∪ P) ∪ C)).card ∧
      ∑ v : Fin N, vertexPotential N α β (A ∪ P) (C ∪ Q) v <
        ∑ v : Fin N, vertexPotential N α β A C v := by
  have hαPos : 0 < α := zero_lt_one.trans hα
  obtain ⟨a, haPosAP, haPosA⟩ := exists_pos_potential_of_nonempty_rem hαPos β hDisjAC hP hneRem
  let rem := completeEdgeBoard N \ ((A ∪ P) ∪ C)
  by_cases hqRem : q ≤ rem.card
  · obtain ⟨w, _, hwMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
      (vertexPotential N α β (A ∪ P) C) ⟨a, Finset.mem_univ a⟩
    have hwMaxAll : ∀ u : Fin N,
        vertexPotential N α β (A ∪ P) C u ≤ vertexPotential N α β (A ∪ P) C w :=
      fun u ↦ hwMax u (Finset.mem_univ u)
    have hwPos : 0 < vertexPotential N α β (A ∪ P) C w := lt_of_lt_of_le haPosAP (hwMaxAll a)
    obtain ⟨Q, hQSub, hQCard, hwReply⟩ := exists_bob_reply_at_max hDisjAC hP hqRem w
    have hAlice := potential_sum_alice_step_le hα hDisjAC hP hPCard w hwMaxAll
    have hBob := potential_sum_bob_step_le hα hβ hDisjAC hP hQSub w hwReply
    have hDiffNeg :
        (2 * (p : ℝ) - 1 + α ^ (-β * (q : ℝ)) - 2 * (p : ℝ) * α⁻¹) *
          vertexPotential N α β (A ∪ P) C w < 0 := mul_neg_of_neg_of_pos hCond hwPos
    refine ⟨Q, hQSub, by rw [hQCard, min_eq_left hqRem], ?_⟩
    have hSplit :
        (2 * (p : ℝ) - 1 + α ^ (-β * (q : ℝ)) - 2 * (p : ℝ) * α⁻¹) *
            vertexPotential N α β (A ∪ P) C w =
          (α ^ (-β * (q : ℝ)) - 1) * vertexPotential N α β (A ∪ P) C w +
            (2 * (p : ℝ) - 2 * (p : ℝ) * α⁻¹) * vertexPotential N α β (A ∪ P) C w := by ring
    linarith [hAlice, hBob, hSplit, hDiffNeg]
  · have hRemLt : rem.card < q := Nat.lt_of_not_ge hqRem
    have hAPBoard : A ∪ P ⊆ completeEdgeBoard N :=
      Finset.union_subset hA (hP.trans Finset.sdiff_subset)
    have hDisjAP_CRem :=
      disjoint_union_right_of_sdiff (disjoint_union_left_of_sdiff hDisjAC hP).2 Finset.Subset.rfl
    have hPart : (A ∪ P) ∪ (C ∪ rem) = completeEdgeBoard N := by
      rw [← Finset.union_assoc, Finset.union_sdiff_of_subset (Finset.union_subset hAPBoard hC)]
    have hSumZero : ∑ v : Fin N, vertexPotential N α β (A ∪ P) (C ∪ rem) v = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ vertexPotential_eq_zero_of_saturated ?_
      rw [← colorDegree_union_disjoint hDisjAP_CRem v, hPart, colorDegree_def,
        Finset.inter_eq_right.mpr (incidentEdgeFinset_subset_completeEdgeBoard N v),
        card_incidentEdgeFinset]
    have hSumPos : 0 < ∑ v : Fin N, vertexPotential N α β A C v :=
      lt_of_lt_of_le haPosA (vertexPotential_le_sum hαPos β A C a)
    exact ⟨rem, Finset.Subset.rfl, (min_eq_right hRemLt.le).symm, hSumZero ▸ hSumPos⟩

end Potential

/-! ### 3. Bob's Invariant and Blue Degree Bound -/

section InvariantAndDegree

/-- Inductive strategy invariant for Bob in the `(p, q)`-biased star game on `K_N`:
disjoint board subsets `A, C ⊆ E(K_N)`, bounded potential sum `∑ v, φ(v) ≤ N`, and vertexwise
exponent upper bound `d_A(v) - β * d_C(v) ≤ log_α N + p`. -/
def StarLowerInvariant (N p : ℕ) (α β : ℝ) (A C : Finset (Sym2 (Fin N))) : Prop :=
  A ⊆ completeEdgeBoard N ∧
  C ⊆ completeEdgeBoard N ∧
  Disjoint A C ∧
  (∑ v : Fin N, vertexPotential N α β A C v ≤ (N : ℝ)) ∧
  (∀ v : Fin N,
    (colorDegree A v : ℝ) - β * (colorDegree C v : ℝ) ≤ Real.logb α (N : ℝ) + (p : ℝ))

/-- Definitional expansion of `StarLowerInvariant`. -/
lemma starLowerInvariant_def (N p : ℕ) (α β : ℝ) (A C : Finset (Sym2 (Fin N))) :
    StarLowerInvariant N p α β A C =
      (A ⊆ completeEdgeBoard N ∧ C ⊆ completeEdgeBoard N ∧ Disjoint A C ∧
        (∑ v : Fin N, vertexPotential N α β A C v ≤ (N : ℝ)) ∧
        (∀ v : Fin N,
          (colorDegree A v : ℝ) - β * (colorDegree C v : ℝ) ≤
            Real.logb α (N : ℝ) + (p : ℝ))) := by
  rw [StarLowerInvariant]

/-- Initial board `(∅, ∅)` satisfies `StarLowerInvariant` whenever `1 ≤ N` and `1 < α`. -/
theorem starLowerInvariant_empty {N p : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 1 < α) (β : ℝ) :
    StarLowerInvariant N p α β ∅ ∅ := by
  rw [starLowerInvariant_def]
  refine ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _, ?_, ?_⟩
  · have hEach : ∀ v : Fin N, vertexPotential N α β ∅ ∅ v ≤ (1 : ℝ) := fun v ↦ by
      rw [vertexPotential_def]; split_ifs
      · exact zero_le_one
      · simp
    exact (Finset.sum_le_sum fun v _ ↦ hEach v).trans_eq (by simp)
  · intro v
    simp only [colorDegree_empty, Nat.cast_zero, mul_zero, sub_self]
    have hLogNonneg : 0 ≤ Real.logb α (N : ℝ) := Real.logb_nonneg hα (by exact_mod_cast hN)
    have hpNonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    linarith

/-- **Claim**: under `StarLowerInvariant`, every vertex `v : Fin N` satisfies
`vertexPotential N α β A C v ≤ N`. -/
theorem starLowerInvariant_potential_le {N p : ℕ} {α β : ℝ} (hα : 0 < α)
    {A C : Finset (Sym2 (Fin N))} (hInv : StarLowerInvariant N p α β A C) (v : Fin N) :
    vertexPotential N α β A C v ≤ (N : ℝ) :=
  (vertexPotential_le_sum hα β A C v).trans ((starLowerInvariant_def _ _ _ _ _ _).mp hInv).2.2.2.1

/-- **Claim (`\label{clm:star04}`, step bound)**: after Alice claims `P` (`P.card ≤ p`) from a
position satisfying `StarLowerInvariant`, every vertex satisfies
`d_{A ∪ P}(v) - β * d_C(v) ≤ Real.logb α N + p`. -/
theorem starLowerInvariant_degree_diff_le_after_alice {N p : ℕ} (hN : 1 ≤ N)
    {α β : ℝ} (hα : 1 < α) {A C P : Finset (Sym2 (Fin N))}
    (hInv : StarLowerInvariant N p α β A C) (hP : P ⊆ completeEdgeBoard N \ (A ∪ C))
    (hPCard : P.card ≤ p) (v : Fin N) :
    (colorDegree (A ∪ P) v : ℝ) - β * (colorDegree C v : ℝ) ≤ Real.logb α (N : ℝ) + (p : ℝ) := by
  have hαPos : 0 < α := zero_lt_one.trans hα
  obtain ⟨_, _, hDisjAC, _, hDiffOld⟩ := (starLowerInvariant_def _ _ _ _ _ _).mp hInv
  obtain ⟨hDisjAP, hDisjAPC⟩ := disjoint_union_left_of_sdiff hDisjAC hP
  have hDegAP : colorDegree (A ∪ P) v = colorDegree A v + colorDegree P v :=
    colorDegree_union_disjoint hDisjAP v
  by_cases hSat : colorDegree A v + colorDegree C v = N - 1
  · have hLe : colorDegree (A ∪ P) v + colorDegree C v ≤ N - 1 := colorDegree_add_le hDisjAPC v
    have hEq : colorDegree (A ∪ P) v = colorDegree A v := by omega
    simpa [hEq] using hDiffOld v
  · have hLogLe : (colorDegree A v : ℝ) - β * (colorDegree C v : ℝ) ≤ Real.logb α (N : ℝ) :=
      degree_diff_le_logb_of_unsaturated hN hα hSat
        (starLowerInvariant_potential_le hαPos hInv v)
    have hPLe : colorDegree P v ≤ p := by
      rw [colorDegree_def]
      exact (Finset.card_le_card Finset.inter_subset_left).trans hPCard
    have hPLeR : (colorDegree P v : ℝ) ≤ (p : ℝ) := by exact_mod_cast hPLe
    rw [hDegAP]; push_cast; linarith

/-- One full round preserves `StarLowerInvariant` whenever unclaimed edges remain after Alice's
move `P`. -/
theorem starLowerInvariant_step {N p q : ℕ} (hN : 1 ≤ N) {α β : ℝ} (hα : 1 < α)
    (hβ : 0 ≤ β) (hCond : 2 * (p : ℝ) - 1 + α ^ (-β * (q : ℝ)) - 2 * (p : ℝ) * α⁻¹ < 0)
    {A C P : Finset (Sym2 (Fin N))} (hInv : StarLowerInvariant N p α β A C)
    (hP : P ⊆ completeEdgeBoard N \ (A ∪ C)) (hPCard : P.card ≤ p)
    (hneRem : (completeEdgeBoard N \ ((A ∪ P) ∪ C)).Nonempty) :
    ∃ Q ⊆ completeEdgeBoard N \ ((A ∪ P) ∪ C),
      Q.card = min q (completeEdgeBoard N \ ((A ∪ P) ∪ C)).card ∧
      StarLowerInvariant N p α β (A ∪ P) (C ∪ Q) := by
  obtain ⟨hA, hC, hDisjAC, hSumLe, _⟩ := (starLowerInvariant_def _ _ _ _ _ _).mp hInv
  obtain ⟨Q, hQSub, hQCard, hSumLt⟩ :=
    potential_sum_strict_decrease hα hβ hCond hA hC hDisjAC hP hPCard hneRem
  have hDisjAP_CQ := disjoint_union_right_of_sdiff (disjoint_union_left_of_sdiff hDisjAC hP).2 hQSub
  refine ⟨Q, hQSub, hQCard, ?_⟩
  rw [starLowerInvariant_def]
  refine ⟨Finset.union_subset hA (hP.trans Finset.sdiff_subset),
    Finset.union_subset hC (hQSub.trans Finset.sdiff_subset), hDisjAP_CQ,
    hSumLt.le.trans hSumLe, fun v ↦ ?_⟩
  have hAfterAlice := starLowerInvariant_degree_diff_le_after_alice hN hα hInv hP hPCard v
  have hMonoC : (colorDegree C v : ℝ) ≤ (colorDegree (C ∪ Q) v : ℝ) := by
    exact_mod_cast colorDegree_mono Finset.subset_union_left v
  nlinarith

/-- **Claim**: combining `dA + dC < N` and
`dA - β * dC ≤ log_α N + p` with `N ≤ (1 + q / (2 * p) - ε) * n` yields `dA < n`. -/
theorem blue_degree_lt_of_bound {N n p q dA dC : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hqp : q ≤ p)
    {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) (hNPos : 1 ≤ N)
    (hNLe : (N : ℝ) ≤ (1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ))
    (hLog : Real.logb α (((2 * (p : ℝ) + (q : ℝ)) * (n : ℝ)) / (2 * (p : ℝ))) + (p : ℝ) ≤
      ((2 * (p : ℝ) ^ 2 - 2 * (p : ℝ) + (q : ℝ)) / (2 * (p : ℝ) * (q : ℝ))) * ε * (n : ℝ))
    (hDegSum : dA + dC < N)
    (hDegDiff : (dA : ℝ) - ((2 * (p : ℝ) + ε) / (q : ℝ)) * (dC : ℝ) ≤
      Real.logb α (N : ℝ) + (p : ℝ)) :
    dA < n := by
  have hp : 1 ≤ p := hq.trans hqp
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let β : ℝ := (2 * (p : ℝ) + ε) / (q : ℝ)
  have hβPos : 0 < β := by positivity
  have hNUpper : (N : ℝ) ≤ ((2 * (p : ℝ) + (q : ℝ)) * (n : ℝ)) / (2 * (p : ℝ)) := by
    have hSub : (1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ) ≤
        (1 + (q : ℝ) / (2 * (p : ℝ))) * (n : ℝ) := by nlinarith
    have hEq : (1 + (q : ℝ) / (2 * (p : ℝ))) * (n : ℝ) =
        ((2 * (p : ℝ) + (q : ℝ)) * (n : ℝ)) / (2 * (p : ℝ)) := by field_simp [hpPos.ne']
    exact hNLe.trans (hSub.trans_eq hEq)
  have hLogNLe := Real.logb_le_logb_of_le hα (Nat.cast_pos.mpr hNPos) hNUpper
  have hDegSumR : (dA : ℝ) + (dC : ℝ) < (N : ℝ) := by exact_mod_cast hDegSum
  have hMulSum : β * (dA : ℝ) + β * (dC : ℝ) < β * (N : ℝ) := by nlinarith
  have hComb :
      (1 + β) * (dA : ℝ) <
        β * ((1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ)) +
          ((2 * (p : ℝ) ^ 2 - 2 * (p : ℝ) + (q : ℝ)) / (2 * (p : ℝ) * (q : ℝ))) * ε * (n : ℝ) := by
    have h1 : (1 + β) * (dA : ℝ) < β * (N : ℝ) + Real.logb α (N : ℝ) + (p : ℝ) := by
      have hDiff : (dA : ℝ) - β * (dC : ℝ) ≤ Real.logb α (N : ℝ) + (p : ℝ) := hDegDiff
      linarith
    have h2 : β * (N : ℝ) ≤ β * ((1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hNLe hβPos.le
    linarith
  have hRhsDiff :
      β * ((1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ)) +
          ((2 * (p : ℝ) ^ 2 - 2 * (p : ℝ) + (q : ℝ)) / (2 * (p : ℝ) * (q : ℝ))) * ε * (n : ℝ) -
        (1 + β) * (n : ℝ) =
      (((2 * (q : ℝ) - 2 * (p : ℝ) ^ 2 - 2 * (p : ℝ)) * ε - 2 * (p : ℝ) * ε ^ 2) /
        (2 * (p : ℝ) * (q : ℝ))) * (n : ℝ) := by
    dsimp [β]; field_simp [hpPos.ne', hqPos.ne']; ring
  have hCoeffNeg :
      (2 * (q : ℝ) - 2 * (p : ℝ) ^ 2 - 2 * (p : ℝ)) * ε - 2 * (p : ℝ) * ε ^ 2 ≤ 0 := by
    have hqpR : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
    have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hPoly : 2 * (q : ℝ) - 2 * (p : ℝ) ^ 2 - 2 * (p : ℝ) ≤ 0 := by nlinarith
    have hEps2 : 0 ≤ 2 * (p : ℝ) * ε ^ 2 := by positivity
    nlinarith
  have hDivNonpos :
      (((2 * (q : ℝ) - 2 * (p : ℝ) ^ 2 - 2 * (p : ℝ)) * ε - 2 * (p : ℝ) * ε ^ 2) /
        (2 * (p : ℝ) * (q : ℝ))) * (n : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hCoeffNeg (by positivity)) hnPos.le
  exact_mod_cast lt_of_mul_lt_mul_left (by linarith : (1 + β) * (dA : ℝ) < (1 + β) * (n : ℝ))
    (by linarith)

end InvariantAndDegree

/-! ### 4. Main Asymptotic Star Lower Bound -/

section MainTheorem

/-- **Theorem (`\label{th-Lower}`, game-level form)**: for `1 ≤ q ≤ p` and `ε > 0`, there exists
`n₀ ≥ 1` such that for every `n ≥ n₀` and every `N ≤ (1 + q / (2 * p) - ε) * n`, Maker cannot
force a `(p, q)`-biased weak achievement copy of `K_{1, n}` on `K_N`. -/
theorem star_not_biasedWeakGraphWins_of_le {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ N : ℕ,
      (N : ℝ) ≤ (1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ) →
      ¬ BiasedWeakGraphWins p q N (SimpleGraph.starGraph (0 : Fin (n + 1))) := by
  have hp : 1 ≤ p := hq.trans hqp
  let β : ℝ := (2 * (p : ℝ) + ε) / (q : ℝ)
  have hβPos : 0 < β := by
    have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    positivity
  obtain ⟨α, hα1, hαCond⟩ := exists_alpha_gt_one p hq hε
  obtain ⟨n₀, hn₀1, hLog⟩ := exists_nat_log_add_le hp hq hα1 hε
  refine ⟨n₀, hn₀1, fun n hn N hNLe ↦ ?_⟩
  by_cases hNSmall : N < n + 1
  · exact not_biasedWeakGraphWins_of_lt_card (SimpleGraph.starGraph (0 : Fin (n + 1)))
      (by simpa [Fintype.card_fin] using hNSmall)
  · have hNGe : n + 1 ≤ N := Nat.le_of_not_lt hNSmall
    have hn1 : 1 ≤ n := hn₀1.trans hn
    have hN1 : 1 ≤ N := by omega
    have hLogN := hLog n hn
    have hNotWinOfInv : ∀ A C : Finset (Sym2 (Fin N)), Disjoint A C →
        (∀ v : Fin N, (colorDegree A v : ℝ) - β * (colorDegree C v : ℝ) ≤
          Real.logb α (N : ℝ) + (p : ℝ)) →
        A ∉ graphAchievementFamily N (SimpleGraph.starGraph (0 : Fin (n + 1))) := by
      intro A C hDisj hDiff hMem
      obtain ⟨v, hvDeg⟩ := (mem_graphAchievementFamily_starGraph_succ_iff (N := N)).mp hMem
      have hDegSum : colorDegree A v + colorDegree C v < N := by
        have hLe := colorDegree_add_le hDisj v; omega
      have hLt := blue_degree_lt_of_bound hn1 hq hqp hα1 hε hN1 hNLe hLogN hDegSum (hDiff v)
      omega
    rw [biasedWeakGraphWins_def, ← completeEdgeBoard_def]
    refine not_biasedWeakWins_of_invariant (StarLowerInvariant N p α β)
      (starLowerInvariant_empty hN1 hα1 β) ?_ ?_
    · intro A C hInv
      have hInv' := (starLowerInvariant_def _ _ _ _ _ _).mp hInv
      exact hNotWinOfInv A C hInv'.2.2.1 hInv'.2.2.2.2
    · intro A C hInv P hPSub hPCard _
      have hInv' := (starLowerInvariant_def _ _ _ _ _ _).mp hInv
      have hPCardLe : P.card ≤ p := hPCard.le.trans (Nat.min_le_left _ _)
      have hDisjAPC : Disjoint (A ∪ P) C := (disjoint_union_left_of_sdiff hInv'.2.2.1 hPSub).2
      refine ⟨hNotWinOfInv (A ∪ P) C hDisjAPC
        (starLowerInvariant_degree_diff_le_after_alice hN1 hα1 hInv hPSub hPCardLe), ?_⟩
      intro hneRem
      exact starLowerInvariant_step hN1 hα1 hβPos.le hαCond hInv hPSub hPCardLe hneRem

/-- **Theorem**: for `1 ≤ q ≤ p` and `ε > 0`, there exists `n₀ ≥ 1` such that
for all `n ≥ n₀`,
`a(p, q; K_{1, n}) ≥ a*(p, q; K_{1, n}) ≥ (1 + q / (2 * p) - ε) * n`
(stated both in `EReal` and as finite-value real inequalities). -/
theorem star_biasedAchievementNum_lower {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      (((1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ) : ℝ) : EReal) ≤
        ((biasedWeakAchievementNum p q (SimpleGraph.starGraph (0 : Fin (n + 1))) : ℝ≥0∞) :
          EReal) ∧
      biasedWeakAchievementNum p q (SimpleGraph.starGraph (0 : Fin (n + 1))) ≤
        biasedAchievementNum p q (SimpleGraph.starGraph (0 : Fin (n + 1))) ∧
      (∀ N : ℕ, biasedWeakAchievementNum p q (SimpleGraph.starGraph (0 : Fin (n + 1))) = N →
        (1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ) ≤ (N : ℝ)) ∧
      (∀ N : ℕ, biasedAchievementNum p q (SimpleGraph.starGraph (0 : Fin (n + 1))) = N →
        (1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ) ≤ (N : ℝ)) := by
  obtain ⟨n₀, hn₀1, hNoWin⟩ := star_not_biasedWeakGraphWins_of_le hq hqp hε
  refine ⟨n₀, hn₀1, fun n hn ↦ ?_⟩
  let H := SimpleGraph.starGraph (0 : Fin (n + 1))
  have hWeakNat : ∀ N : ℕ, biasedWeakAchievementNum p q H = N →
      (1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ) ≤ (N : ℝ) := fun N hEq ↦
    le_of_not_ge fun hLe ↦
      hNoWin n hn N hLe (biasedWeakAchievementNum_eq_coe_iff.mp hEq).2.1
  have hStrongNat : ∀ N : ℕ, biasedAchievementNum p q H = N →
      (1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ) ≤ (N : ℝ) := fun N hEq ↦
    le_of_not_ge fun hLe ↦
      hNoWin n hn N hLe (biasedAchievementNum_eq_coe_iff.mp hEq).2.1.to_biasedWeakGraphWins
  have hEReal :
      (((1 + (q : ℝ) / (2 * (p : ℝ)) - ε) * (n : ℝ) : ℝ) : EReal) ≤
        ((biasedWeakAchievementNum p q H : ℝ≥0∞) : EReal) := by
    cases hVal : biasedWeakAchievementNum p q H with
    | top => rw [ENat.toENNReal_top]; exact le_top
    | coe N =>
      rw [ENat.toENNReal_coe, ENNReal.toEReal_natCast, ← EReal.coe_natCast, EReal.coe_le_coe_iff]
      exact hWeakNat N hVal
  exact ⟨hEReal, obs_biased_weak_le_strong p q H, hWeakNat, hStrongNat⟩

end MainTheorem

end Papers.arxiv_2408_01479
