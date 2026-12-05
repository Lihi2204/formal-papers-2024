module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EERO RÄTY, ISTVÁN TOMON, "Large cuts in
   hypergraphs via energy", arXiv:2410.01682, https://arxiv.org/abs/2410.01682, DOI:
   https://doi.org/10.1017/s0305004125000362. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01682.DegreeCodegreeCuts

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# General and Linear `r`-Uniform Max-`k`-Cut Surplus Theorems (`r ≥ 4`, `k ∈ {r - 1, r}`)

This module formalizes Theorem `\label{thm:rk}` (Sections 1 and 5, lines 152–157 and 595–599) of
Eero Räty and István Tomon, *Large Cuts in Hypergraphs via Energy* (`arXiv:2410.01682`), under
standard Lean axioms on both `MultiHypergraph V E` and `TauCeti.UniformHypergraph r V`:

1. **General `r`-uniform `k`-cut surplus and cut size** (`\label{thm:rk}`, first bound):
   iterating `surplus_underlying_le_four_mul_r_mul_surplus` and
   `surplus_underlying_pred_eq_two_mul_surplus` down to `i = 3` and applying
   `DegreeCodegreeCuts.surplus_three_ge_rpow_three_fifths_div_log_sq_explicit` proves
   `H.surplus k = Ω_r(m ^ (3 / 5) / (Real.log m) ^ 2)` for all `r ≥ 4` and `k ∈ {r - 1, r}`.
2. **Codegree-parameterized and linear `r`-uniform `k`-cut surplus and cut size**
   (`\label{thm:rk}`, second bound): tracking `maxPairCodegree_underlying_of_isUniform` down to
   `i = 3` (where the `3`-shadow codegree scales by `(r - 2)!`) and applying
   `DegreeCodegreeCuts.surplus_three_ge_rpow_three_fourths_div_codeg_explicit` proves
   `H.surplus k = Ω_r(m ^ (3 / 4) / (D ^ (3 / 4) * (Real.log m) ^ 2))`, specializing at `D = 1`
   to `Ω_r(m ^ (3 / 4) / (Real.log m) ^ 2)` for linear `r`-uniform hypergraphs.
3. **Intended-domain joint non-vacuity witnesses** on `K_5^{(4)}` (`exists_uniformFour_witness`)
   and on a `2`-edge linear `4`-uniform hypergraph on `Fin 7` (`exists_linear_four_witness`),
   verifying both `k = 3` and `k = 4`.

## Main declarations

- `Papers.arxiv_2410_01682.exists_const_surplus_r_ge_rpow_three_fifths`
- `Papers.arxiv_2410_01682.exists_const_surplus_rk_ge_rpow_three_fifths`
- `Papers.arxiv_2410_01682.exists_kCutCard_rk_ge`
- `Papers.arxiv_2410_01682.uniformHypergraph_surplus_rk_ge`
- `Papers.arxiv_2410_01682.uniformHypergraph_kCutCard_rk_ge`
- `Papers.arxiv_2410_01682.exists_const_surplus_rk_ge_rpow_three_fourths_div_codeg`
- `Papers.arxiv_2410_01682.exists_const_surplus_rk_ge_rpow_three_fourths_of_linear`
- `Papers.arxiv_2410_01682.exists_kCutCard_rk_ge_of_linear`
- `Papers.arxiv_2410_01682.uniformHypergraph_surplus_rk_linear`
- `Papers.arxiv_2410_01682.uniformHypergraph_kCutCard_rk_linear`
- `Papers.arxiv_2410_01682.exists_uniformFour_witness`
- `Papers.arxiv_2410_01682.exists_linear_four_witness`

## Source correspondence

- `main.tex`, Section 1 (`\label{thm:rk}`, lines 152–157) &
  Section 5 (lines 595–599):
  - General bound (`k ∈ {r - 1, r}`): `exists_const_surplus_rk_ge_rpow_three_fifths`,
    `exists_kCutCard_rk_ge`, `uniformHypergraph_surplus_rk_ge`, `uniformHypergraph_kCutCard_rk_ge`.
  - Codegree and linear bound (`k ∈ {r - 1, r}`):
    `exists_const_surplus_rk_ge_rpow_three_fourths_div_codeg`,
    `exists_const_surplus_rk_ge_rpow_three_fourths_of_linear`, `exists_kCutCard_rk_ge_of_linear`,
    `uniformHypergraph_surplus_rk_linear`, `uniformHypergraph_kCutCard_rk_linear`.

## Formalization Notes

None (uses the repaired `underlying` surplus inequality from `CutsAndUnderlying.lean`, which
changes only the `r`-dependent constant).
-/

public section

open scoped Finset

namespace Papers.arxiv_2410_01682

section ScalingHelpers

private lemma rpow_div_log_sq_underlying_le {K : ℝ} {m : ℕ} {α : ℝ} (hK : 1 ≤ K) (hm : 2 ≤ m)
    (hα : 0 ≤ α) :
    (m : ℝ) ^ α / (Real.log (m : ℝ)) ^ 2 ≤
      (2 * Real.log K + 1) ^ 2 * ((K * (m : ℝ)) ^ α / (Real.log (K * (m : ℝ))) ^ 2) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hK_pos : (0 : ℝ) < K := by linarith
  have hlog_m : (1 / 2 : ℝ) < Real.log (m : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) hm2)
  have hlog_K_nn : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlog_Km_pos : 0 < Real.log (K * (m : ℝ)) :=
    Real.log_pos (by nlinarith)
  have hlog_Km_le : Real.log (K * (m : ℝ)) ≤ (2 * Real.log K + 1) * Real.log (m : ℝ) := by
    rw [Real.log_mul hK_pos.ne' hm_pos.ne']
    nlinarith
  have hden_le : (Real.log (K * (m : ℝ))) ^ 2 ≤
      (2 * Real.log K + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 := by
    calc (Real.log (K * (m : ℝ))) ^ 2
        = Real.log (K * (m : ℝ)) * Real.log (K * (m : ℝ)) := sq _
      _ ≤ ((2 * Real.log K + 1) * Real.log (m : ℝ)) *
            ((2 * Real.log K + 1) * Real.log (m : ℝ)) :=
          mul_le_mul hlog_Km_le hlog_Km_le hlog_Km_pos.le (by positivity)
      _ = (2 * Real.log K + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 := by ring
  have hnum_le : (m : ℝ) ^ α ≤ (K * (m : ℝ)) ^ α :=
    Real.rpow_le_rpow hm_pos.le (by nlinarith) hα
  have hc_pos : 0 < (2 * Real.log K + 1) ^ 2 := by positivity
  have h1 : (m : ℝ) ^ α / ((2 * Real.log K + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2) ≤
      (K * (m : ℝ)) ^ α / (Real.log (K * (m : ℝ))) ^ 2 :=
    div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
  calc (m : ℝ) ^ α / (Real.log (m : ℝ)) ^ 2
      = (2 * Real.log K + 1) ^ 2 *
          ((m : ℝ) ^ α / ((2 * Real.log K + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2)) := by
        field_simp [hc_pos.ne']
    _ ≤ (2 * Real.log K + 1) ^ 2 * ((K * (m : ℝ)) ^ α / (Real.log (K * (m : ℝ))) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hc_pos.le

private lemma log_underlying_sq_le {K : ℝ} {m : ℕ} (hK : 1 ≤ K) (hm : 2 ≤ m) :
    (Real.log (K * (m : ℝ))) ^ 2 ≤ (2 * Real.log K + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hK_pos : (0 : ℝ) < K := by linarith
  have hlog_m : (1 / 2 : ℝ) < Real.log (m : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) hm2)
  have hlog_K_nn : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlog_Km_pos : 0 < Real.log (K * (m : ℝ)) := Real.log_pos (by nlinarith)
  have hlog_Km_le : Real.log (K * (m : ℝ)) ≤ (2 * Real.log K + 1) * Real.log (m : ℝ) := by
    rw [Real.log_mul hK_pos.ne' hm_pos.ne']
    nlinarith
  calc (Real.log (K * (m : ℝ))) ^ 2
      = Real.log (K * (m : ℝ)) * Real.log (K * (m : ℝ)) := sq _
    _ ≤ ((2 * Real.log K + 1) * Real.log (m : ℝ)) *
          ((2 * Real.log K + 1) * Real.log (m : ℝ)) :=
        mul_le_mul hlog_Km_le hlog_Km_le hlog_Km_pos.le (by positivity)
    _ = (2 * Real.log K + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 := by ring

private lemma underlying_pred_isUniform_card {V E : Type*} {H : MultiHypergraph V E} {r : ℕ}
    (hr : 4 ≤ r) (hH : H.IsUniform r) (hm : 2 ≤ #H.edges) :
    (H.underlying (r - 1)).IsUniform (r - 4 + 3) ∧
      #(H.underlying (r - 1)).edges = r * #H.edges ∧
      2 ≤ #(H.underlying (r - 1)).edges := by
  have hH' : (H.underlying (r - 1)).IsUniform (r - 4 + 3) := by
    rw [show r - 4 + 3 = r - 1 by omega]
    exact H.isUniform_underlying (r - 1)
  have hedges_eq : #(H.underlying (r - 1)).edges = r * #H.edges := by
    have h1 := MultiHypergraph.card_edges_underlying_of_isUniform hH (r - 1)
    have hch : r.choose (r - 1) = r := by
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      simp [Nat.choose_succ_self_right]
    rwa [hch] at h1
  exact ⟨hH', hedges_eq, by rw [hedges_eq]; nlinarith⟩

private lemma underlying_pred_surplus_le_four_mul {V E : Type*} {H : MultiHypergraph V E}
    {r k : ℕ} (hr : 4 ≤ r) (hk : k = r - 1 ∨ k = r) (hH : H.IsUniform r) :
    (H.underlying (r - 1)).surplus (r - 1) (r - 1) ≤ 4 * (r : ℝ) * H.surplus r k := by
  rcases hk with rfl | rfl
  · have hpred := surplus_underlying_pred_eq_two_mul_surplus (H := H) (by omega) hH
    have hnn := MultiHypergraph.surplus_nonneg (k := r - 1) hH (by omega)
    have h2_le : (2 : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ 4 * r)
    rw [hpred]
    nlinarith
  · exact surplus_underlying_le_four_mul_r_mul_surplus (H := H) (by omega) hH

end ScalingHelpers

section GeneralRUniform

private lemma exists_const_surplus_self_three_fifths_aux.{u, v} (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} {E : Type (max u v)} (H : MultiHypergraph V E),
        H.IsUniform (n + 3) → 2 ≤ #H.edges →
        c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
          H.surplus (n + 3) (n + 3) := by
  induction n with
  | zero =>
    exact ⟨1 / 300000000, by norm_num, fun H hH hm ↦
      surplus_three_ge_rpow_three_fifths_div_log_sq_explicit hH hm⟩
  | succ n ih =>
    obtain ⟨c, hc, hih⟩ := ih
    let K : ℝ := ((n + 4 : ℕ) : ℝ)
    let C : ℝ := c / (4 * K * (2 * Real.log K + 1) ^ 2)
    have hK_ge : (1 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast (by omega : 1 ≤ n + 4)
    have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK_ge
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun {V E} H hH hm ↦ ?_⟩
    have hH' : (H.underlying (n + 3)).IsUniform (n + 3) :=
      H.isUniform_underlying (n + 3)
    have hedges_eq : #(H.underlying (n + 3)).edges = (n + 4) * #H.edges := by
      have h1 := MultiHypergraph.card_edges_underlying_of_isUniform hH (n + 3)
      rw [show n + 1 + 3 = n + 4 by omega, Nat.choose_succ_self_right (n + 3)] at h1
      exact h1
    have hedges_ge2 : 2 ≤ #(H.underlying (n + 3)).edges := by
      rw [hedges_eq]; nlinarith
    have h1 := rpow_div_log_sq_underlying_le (α := (3 : ℝ) / 5) hK_ge hm (by norm_num)
    have h2 := hih (H.underlying (n + 3)) hH' hedges_ge2
    rw [hedges_eq, Nat.cast_mul] at h2
    have h3 := surplus_underlying_le_four_mul_r_mul_surplus (H := H) (r := n + 4) (by omega) hH
    rw [show n + 4 - 1 = n + 3 by omega] at h3
    change C * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
      H.surplus (n + 4) (n + 4)
    have hmul : C * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
        (c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 5) /
          (Real.log (K * (#H.edges : ℝ))) ^ 2)) / (4 * K) := by
      dsimp only [C, K]
      calc (c / (4 * ((n + 4 : ℕ) : ℝ) * (2 * Real.log ((n + 4 : ℕ) : ℝ) + 1) ^ 2)) *
            ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2)
          = (c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2)) /
              (4 * ((n + 4 : ℕ) : ℝ) * (2 * Real.log ((n + 4 : ℕ) : ℝ) + 1) ^ 2) := by ring
        _ ≤ (c * ((2 * Real.log ((n + 4 : ℕ) : ℝ) + 1) ^ 2 *
              ((((n + 4 : ℕ) : ℝ) * (#H.edges : ℝ)) ^ ((3 : ℝ) / 5) /
                (Real.log (((n + 4 : ℕ) : ℝ) * (#H.edges : ℝ))) ^ 2))) /
              (4 * ((n + 4 : ℕ) : ℝ) * (2 * Real.log ((n + 4 : ℕ) : ℝ) + 1) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc.le) (by positivity)
        _ = (c * ((((n + 4 : ℕ) : ℝ) * (#H.edges : ℝ)) ^ ((3 : ℝ) / 5) /
              (Real.log (((n + 4 : ℕ) : ℝ) * (#H.edges : ℝ))) ^ 2)) /
              (4 * ((n + 4 : ℕ) : ℝ)) := by
            have hnz : 2 * Real.log ((n + 4 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hnz]
    have hdiv : (c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 5) /
          (Real.log (K * (#H.edges : ℝ))) ^ 2)) / (4 * K) ≤ H.surplus (n + 4) (n + 4) := by
      rw [div_le_iff₀ (by positivity)]
      calc c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 5) / (Real.log (K * (#H.edges : ℝ))) ^ 2)
          ≤ (H.underlying (n + 3)).surplus (n + 3) (n + 3) := by dsimp only [K]; exact h2
        _ ≤ 4 * K * H.surplus (n + 4) (n + 4) := by dsimp only [K]; exact h3
        _ = H.surplus (n + 4) (n + 4) * (4 * K) := by ring
    exact hmul.trans hdiv

/-- **General `r`-uniform `k`-cut surplus theorem** (`\label{thm:rk}`, `r ≥ 4`, `k ∈ {r - 1, r}`):
for every `r ≥ 4`, there exists `c > 0` depending only on `r` such that for `k ∈ {r - 1, r}` and
every `r`-uniform multi-hypergraph `H` with `m ≥ 2` edges,
`c * m ^ (3 / 5) / (Real.log m) ^ 2 ≤ H.surplus r k`. -/
theorem exists_const_surplus_rk_ge_rpow_three_fifths.{u, v} {r : ℕ} (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, (k = r - 1 ∨ k = r) →
        ∀ {V : Type u} {E : Type v} (H : MultiHypergraph V E), H.IsUniform r → 2 ≤ #H.edges →
          c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus r k := by
  obtain ⟨c, hc, hih⟩ := exists_const_surplus_self_three_fifths_aux.{u, v} (r - 4)
  let K : ℝ := (r : ℝ)
  let C : ℝ := c / (4 * K * (2 * Real.log K + 1) ^ 2)
  have hK_ge : (1 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast (by omega : 1 ≤ r)
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK_ge
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {k} hk {V E} H hH hm ↦ ?_⟩
  obtain ⟨hH', hedges_eq, hedges_ge2⟩ := underlying_pred_isUniform_card hr hH hm
  have h1 := rpow_div_log_sq_underlying_le (α := (3 : ℝ) / 5) hK_ge hm (by norm_num)
  have h2 := hih (H.underlying (r - 1)) hH' hedges_ge2
  rw [show r - 4 + 3 = r - 1 by omega, hedges_eq, Nat.cast_mul] at h2
  have hmul : C * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
      (c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 5) /
        (Real.log (K * (#H.edges : ℝ))) ^ 2)) / (4 * K) := by
    dsimp only [C, K]
    calc (c / (4 * (r : ℝ) * (2 * Real.log (r : ℝ) + 1) ^ 2)) *
          ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2)
        = (c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2)) /
            (4 * (r : ℝ) * (2 * Real.log (r : ℝ) + 1) ^ 2) := by ring
      _ ≤ (c * ((2 * Real.log (r : ℝ) + 1) ^ 2 *
            (((r : ℝ) * (#H.edges : ℝ)) ^ ((3 : ℝ) / 5) /
              (Real.log ((r : ℝ) * (#H.edges : ℝ))) ^ 2))) /
            (4 * (r : ℝ) * (2 * Real.log (r : ℝ) + 1) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc.le) (by positivity)
      _ = (c * (((r : ℝ) * (#H.edges : ℝ)) ^ ((3 : ℝ) / 5) /
            (Real.log ((r : ℝ) * (#H.edges : ℝ))) ^ 2)) / (4 * (r : ℝ)) := by
          have hnz : 2 * Real.log (r : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hnz]
  have hstep : (H.underlying (r - 1)).surplus (r - 1) (r - 1) ≤ 4 * K * H.surplus r k :=
    underlying_pred_surplus_le_four_mul hr hk hH
  have hdiv : (c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 5) /
        (Real.log (K * (#H.edges : ℝ))) ^ 2)) / (4 * K) ≤ H.surplus r k := by
    rw [div_le_iff₀ (by positivity)]
    calc c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 5) / (Real.log (K * (#H.edges : ℝ))) ^ 2)
        ≤ (H.underlying (r - 1)).surplus (r - 1) (r - 1) := by dsimp only [K]; exact h2
      _ ≤ 4 * K * H.surplus r k := hstep
      _ = H.surplus r k * (4 * K) := by ring
  exact hmul.trans hdiv

/-- **General `r`-uniform `r`-cut surplus theorem** (`\label{thm:rk}`, `r ≥ 3`, `k = r`):
for every `r ≥ 3`, there exists `c > 0` such that every `r`-uniform multi-hypergraph `H` with
`m ≥ 2` edges satisfies `c * m ^ (3 / 5) / (Real.log m) ^ 2 ≤ H.surplus r r`. -/
theorem exists_const_surplus_r_ge_rpow_three_fifths.{u, v} {r : ℕ} (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} {E : Type v} (H : MultiHypergraph V E), H.IsUniform r → 2 ≤ #H.edges →
        c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus r r := by
  by_cases hr3 : r = 3
  · subst hr3
    exact ⟨1 / 300000000, by norm_num, fun H hH hm ↦
      surplus_three_ge_rpow_three_fifths_div_log_sq_explicit hH hm⟩
  · obtain ⟨c, hc, hbound⟩ :=
      exists_const_surplus_rk_ge_rpow_three_fifths.{u, v} (r := r) (by omega)
    exact ⟨c, hc, fun H hH hm ↦ hbound (Or.inr rfl) H hH hm⟩

/-- Explicit `k`-cut edge count form of `\label{thm:rk}` (general `r`-uniform, `k ∈ {r - 1, r}`)
on `MultiHypergraph`. -/
theorem exists_kCutCard_rk_ge.{u, v} {r : ℕ} (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, (k = r - 1 ∨ k = r) →
        ∀ {V : Type u} {E : Type v} (H : MultiHypergraph V E), H.IsUniform r → 2 ≤ #H.edges →
          ∃ col : V → Fin k,
            ((Nat.stirlingSecond r k : ℝ) * (k.factorial : ℝ) / (k : ℝ) ^ r) * (#H.edges : ℝ) +
                c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
              (H.kCutCard k col : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_const_surplus_rk_ge_rpow_three_fifths.{u, v} hr
  refine ⟨c, hc, fun {k} hk {V E} H hH hm ↦ ?_⟩
  have hk_pos : 0 < k := by rcases hk with rfl | rfl <;> omega
  obtain ⟨col, hcol⟩ := H.exists_kCutCard_eq_maxKCut (k := k) hk_pos
  have hb := hbound hk H hH hm
  rw [MultiHypergraph.surplus_def, ← hcol] at hb
  exact ⟨col, by linarith⟩

/-- **Theorem 1.4 (`\label{thm:rk}`, general part) on `TauCeti.UniformHypergraph r V`**:
for every `r ≥ 4`, there exists `c > 0` such that for `k ∈ {r - 1, r}` and every `r`-uniform
hypergraph `H` with `m ≥ 2` edges, `c * m ^ (3 / 5) / (Real.log m) ^ 2 ≤ H.surplus k`. -/
theorem uniformHypergraph_surplus_rk_ge.{u} {r : ℕ} (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, (k = r - 1 ∨ k = r) →
        ∀ {V : Type u} (H : TauCeti.UniformHypergraph r V), 2 ≤ #H.edges →
          c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus k := by
  obtain ⟨c, hc, hbound⟩ := exists_const_surplus_rk_ge_rpow_three_fifths.{u, u} hr
  refine ⟨c, hc, fun {k} hk {V} H hm ↦ ?_⟩
  have hb := hbound hk H.toMultiHypergraph H.isUniform_toMultiHypergraph
    (by simpa [H.toMultiHypergraph_edges] using hm)
  simpa [H.toMultiHypergraph_edges, H.surplus_def] using hb

/-- Explicit `k`-cut edge count form of `\label{thm:rk}` (general `r`-uniform, `k ∈ {r - 1, r}`)
on `TauCeti.UniformHypergraph r V`. -/
theorem uniformHypergraph_kCutCard_rk_ge.{u} {r : ℕ} (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, (k = r - 1 ∨ k = r) →
        ∀ {V : Type u} (H : TauCeti.UniformHypergraph r V), 2 ≤ #H.edges →
          ∃ col : V → Fin k,
            ((Nat.stirlingSecond r k : ℝ) * (k.factorial : ℝ) / (k : ℝ) ^ r) * (#H.edges : ℝ) +
                c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
              (H.kCutCard k col : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_kCutCard_rk_ge.{u, u} hr
  refine ⟨c, hc, fun {k} hk {V} H hm ↦ ?_⟩
  obtain ⟨col, hcol⟩ := hbound hk H.toMultiHypergraph H.isUniform_toMultiHypergraph
    (by simpa [H.toMultiHypergraph_edges] using hm)
  exact ⟨col, by simpa [H.toMultiHypergraph_edges, H.kCutCard_def] using hcol⟩

end GeneralRUniform

section CodegreeAndLinearRUniform

private lemma exists_const_surplus_self_codeg_aux.{u, v} (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} {E : Type (max u v)} (H : MultiHypergraph V E) {D₀ : ℕ},
        H.IsUniform (n + 3) → 2 ≤ #H.edges → H.maxPairCodegree ≤ D₀ →
        c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
          ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)) ≤
          H.surplus (n + 3) (n + 3) := by
  induction n with
  | zero =>
    exact ⟨1 / 5000000000, by norm_num, fun H _ hH hm hD ↦
      surplus_three_ge_rpow_three_fourths_div_codeg_explicit hH hm hD⟩
  | succ n ih =>
    obtain ⟨c, hc, hih⟩ := ih
    let K : ℝ := ((n + 4 : ℕ) : ℝ)
    let C : ℝ := c / (4 * K * (2 * Real.log K + 1) ^ 2)
    have hK_ge : (1 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast (by omega : 1 ≤ n + 4)
    have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK_ge
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun {V E} H {D₀} hH hm hD ↦ ?_⟩
    by_cases hD0 : D₀ = 0
    · subst hD0
      simp only [Nat.cast_zero]
      rw [Real.zero_rpow (by norm_num), zero_mul, div_zero, mul_zero]
      exact MultiHypergraph.surplus_nonneg hH (by omega)
    have hD_pos_nat : 1 ≤ D₀ := Nat.pos_of_ne_zero hD0
    have hD_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD_pos_nat
    let D' : ℕ := (n + 2) * D₀
    have hH' : (H.underlying (n + 3)).IsUniform (n + 3) := H.isUniform_underlying (n + 3)
    have hedges_eq : #(H.underlying (n + 3)).edges = (n + 4) * #H.edges := by
      have h1 := MultiHypergraph.card_edges_underlying_of_isUniform hH (n + 3)
      rw [show n + 1 + 3 = n + 4 by omega, Nat.choose_succ_self_right (n + 3)] at h1
      exact h1
    have hedges_ge2 : 2 ≤ #(H.underlying (n + 3)).edges := by
      rw [hedges_eq]; nlinarith
    have hD' : (H.underlying (n + 3)).maxPairCodegree ≤ D' := by
      have h1 := MultiHypergraph.maxPairCodegree_underlying_of_isUniform hH (by omega : 2 ≤ n + 3)
      rw [show n + 1 + 3 - 2 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
        Nat.choose_succ_self_right (n + 1)] at h1
      rw [h1]
      exact Nat.mul_le_mul_left (n + 2) hD
    have h2 := hih (H.underlying (n + 3)) hH' hedges_ge2 hD'
    rw [hedges_eq, Nat.cast_mul] at h2
    have hD'_cast : (D' : ℝ) = ((n + 2 : ℕ) : ℝ) * (D₀ : ℝ) := by push_cast [D']; rfl
    rw [hD'_cast] at h2
    have h3 := surplus_underlying_le_four_mul_r_mul_surplus (H := H) (r := n + 4) (by omega) hH
    rw [show n + 4 - 1 = n + 3 by omega] at h3
    have hm2_r : (2 : ℝ) ≤ (#H.edges : ℝ) := by exact_mod_cast hm
    have hlog_m : (1 / 2 : ℝ) < Real.log (#H.edges : ℝ) :=
      half_lt_log_two.trans_le (Real.log_le_log (by norm_num) hm2_r)
    have hlog_Km_pos : 0 < Real.log (K * (#H.edges : ℝ)) :=
      Real.log_pos (by nlinarith)
    have hden_log := log_underlying_sq_le (K := K) (m := #H.edges) hK_ge hm
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 2)
    have hn2_le_K : ((n + 2 : ℕ) : ℝ) ≤ K := by
      dsimp only [K]; exact_mod_cast (by omega : n + 2 ≤ n + 4)
    have hfrac_codeg : (#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (D₀ : ℝ) ^ ((3 : ℝ) / 4) ≤
        (K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
          (((n + 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) := by
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
        Real.mul_rpow hn2_pos.le hD_pos.le]
      have hk_rpow : ((n + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ K ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow hn2_pos.le hn2_le_K (by norm_num)
      have hratio : 1 ≤ K ^ ((3 : ℝ) / 4) / ((n + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
        (one_le_div (Real.rpow_pos_of_pos hn2_pos _)).mpr hk_rpow
      have hterm_nn : 0 ≤ (#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (D₀ : ℝ) ^ ((3 : ℝ) / 4) := by
        positivity
      calc (#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (D₀ : ℝ) ^ ((3 : ℝ) / 4)
          = 1 * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (D₀ : ℝ) ^ ((3 : ℝ) / 4)) := (one_mul _).symm
        _ ≤ (K ^ ((3 : ℝ) / 4) / ((n + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
              ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (D₀ : ℝ) ^ ((3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right hratio hterm_nn
        _ = (K ^ ((3 : ℝ) / 4) * (#H.edges : ℝ) ^ ((3 : ℝ) / 4)) /
              (((n + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (D₀ : ℝ) ^ ((3 : ℝ) / 4)) := by ring
    have hstep1 : (#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
          ((2 * Real.log K + 1) ^ 2 *
            ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)) ≤
        (K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
          ((((n + 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) *
            (Real.log (K * (#H.edges : ℝ))) ^ 2) := by
      have hD_nz : (D₀ : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
      have hn2_nz : ((n + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 :=
        (Real.rpow_pos_of_pos hn2_pos _).ne'
      have hlog1_nz : 2 * Real.log K + 1 ≠ 0 := by positivity
      have hlogm_nz : Real.log (#H.edges : ℝ) ≠ 0 := by linarith
      have hlogKm_nz : Real.log (K * (#H.edges : ℝ)) ≠ 0 := hlog_Km_pos.ne'
      have hA : (#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
            ((2 * Real.log K + 1) ^ 2 *
              ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)) =
          ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (D₀ : ℝ) ^ ((3 : ℝ) / 4)) /
            ((2 * Real.log K + 1) ^ 2 * (Real.log (#H.edges : ℝ)) ^ 2) := by
        field_simp [hD_nz, hlog1_nz, hlogm_nz]
      have hB : (K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
            ((((n + 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) *
              (Real.log (K * (#H.edges : ℝ))) ^ 2) =
          ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
              (((n + 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4)) /
            (Real.log (K * (#H.edges : ℝ))) ^ 2 := by
        rw [Real.mul_rpow hn2_pos.le hD_pos.le]
        field_simp [hn2_nz, hD_nz, hlogKm_nz]
      rw [hA, hB]
      exact div_le_div₀ (by positivity) hfrac_codeg (by positivity) hden_log
    change C * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
        ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)) ≤
      H.surplus (n + 4) (n + 4)
    have hmul : C * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
          ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)) ≤
        (c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
          ((((n + 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) *
            (Real.log (K * (#H.edges : ℝ))) ^ 2))) / (4 * K) := by
      dsimp only [C, K]
      calc (c / (4 * ((n + 4 : ℕ) : ℝ) * (2 * Real.log ((n + 4 : ℕ) : ℝ) + 1) ^ 2)) *
            ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
              ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2))
          = (c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
              ((2 * Real.log ((n + 4 : ℕ) : ℝ) + 1) ^ 2 *
                ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)))) /
              (4 * ((n + 4 : ℕ) : ℝ)) := by
            have hnz : 2 * Real.log ((n + 4 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hnz]
        _ ≤ (c * ((((n + 4 : ℕ) : ℝ) * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
              ((((n + 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) *
                (Real.log (((n + 4 : ℕ) : ℝ) * (#H.edges : ℝ))) ^ 2))) /
              (4 * ((n + 4 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 hc.le) (by positivity)
    have hdiv : (c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
          ((((n + 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) *
            (Real.log (K * (#H.edges : ℝ))) ^ 2))) / (4 * K) ≤ H.surplus (n + 4) (n + 4) := by
      rw [div_le_iff₀ (by positivity)]
      calc c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
            ((((n + 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) *
              (Real.log (K * (#H.edges : ℝ))) ^ 2))
          ≤ (H.underlying (n + 3)).surplus (n + 3) (n + 3) := by dsimp only [K]; exact h2
        _ ≤ 4 * K * H.surplus (n + 4) (n + 4) := by dsimp only [K]; exact h3
        _ = H.surplus (n + 4) (n + 4) * (4 * K) := by ring
    exact hmul.trans hdiv

/-- **Codegree-parameterized `r`-uniform `k`-cut surplus theorem** (`r ≥ 4`, `k ∈ {r - 1, r}`):
for every `r ≥ 4`, there exists `c > 0` depending only on `r` such that for `k ∈ {r - 1, r}` and
every `r`-uniform multi-hypergraph `H` with `m ≥ 2` edges and `H.maxPairCodegree ≤ D₀`,
`c * m ^ (3 / 4) / (D₀ ^ (3 / 4) * (Real.log m) ^ 2) ≤ H.surplus r k`. -/
theorem exists_const_surplus_rk_ge_rpow_three_fourths_div_codeg.{u, v} {r : ℕ} (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, (k = r - 1 ∨ k = r) →
        ∀ {V : Type u} {E : Type v} (H : MultiHypergraph V E) {D₀ : ℕ},
          H.IsUniform r → 2 ≤ #H.edges → H.maxPairCodegree ≤ D₀ →
          c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
            ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)) ≤ H.surplus r k := by
  obtain ⟨c, hc, hih⟩ := exists_const_surplus_self_codeg_aux.{u, v} (r - 4)
  let K : ℝ := (r : ℝ)
  let C : ℝ := c / (4 * K * (2 * Real.log K + 1) ^ 2 * ((r - 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4))
  have hK_ge : (1 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast (by omega : 1 ≤ r)
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK_ge
  have hr2_pos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {k} hk {V E} H {D₀} hH hm hD ↦ ?_⟩
  by_cases hD0 : D₀ = 0
  · subst hD0
    simp only [Nat.cast_zero]
    rw [Real.zero_rpow (by norm_num), zero_mul, div_zero, mul_zero]
    exact MultiHypergraph.surplus_nonneg hH (by rcases hk with rfl | rfl <;> omega)
  have hD_pos_nat : 1 ≤ D₀ := Nat.pos_of_ne_zero hD0
  have hD_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD_pos_nat
  let D' : ℕ := (r - 2) * D₀
  obtain ⟨hH', hedges_eq, hedges_ge2⟩ := underlying_pred_isUniform_card hr hH hm
  have hD' : (H.underlying (r - 1)).maxPairCodegree ≤ D' := by
    have h1 := MultiHypergraph.maxPairCodegree_underlying_of_isUniform hH (by omega : 2 ≤ r - 1)
    have hch : (r - 2).choose (r - 1 - 2) = r - 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 4 := ⟨r - 4, by omega⟩
      simp [show m + 4 - 2 = (m + 1) + 1 by omega, Nat.choose_succ_self_right]
    rw [hch] at h1
    rw [h1]
    exact Nat.mul_le_mul_left (r - 2) hD
  have h2 := hih (H.underlying (r - 1)) hH' hedges_ge2 hD'
  rw [show r - 4 + 3 = r - 1 by omega, hedges_eq, Nat.cast_mul] at h2
  have hD'_cast : (D' : ℝ) = ((r - 2 : ℕ) : ℝ) * (D₀ : ℝ) := by push_cast [D']; rfl
  rw [hD'_cast] at h2
  have hm2_r : (2 : ℝ) ≤ (#H.edges : ℝ) := by exact_mod_cast hm
  have hlog_m : (1 / 2 : ℝ) < Real.log (#H.edges : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) hm2_r)
  have hlog_Km_pos : 0 < Real.log (K * (#H.edges : ℝ)) := Real.log_pos (by nlinarith)
  have hden_log := log_underlying_sq_le (K := K) (m := #H.edges) hK_ge hm
  have hr_rpow_ge : (1 : ℝ) ≤ K ^ ((3 : ℝ) / 4) := Real.one_le_rpow hK_ge (by norm_num)
  have hnum_le : (#H.edges : ℝ) ^ ((3 : ℝ) / 4) ≤ (K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by nlinarith) (by norm_num)
  have hstep1 : (#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
        ((2 * Real.log K + 1) ^ 2 * ((r - 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
          ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)) ≤
      (K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
        ((((r - 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) *
          (Real.log (K * (#H.edges : ℝ))) ^ 2) := by
    rw [Real.mul_rpow hr2_pos.le hD_pos.le]
    have hden_eq : ((r - 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (D₀ : ℝ) ^ ((3 : ℝ) / 4) *
          (Real.log (K * (#H.edges : ℝ))) ^ 2 ≤
        (2 * Real.log K + 1) ^ 2 * ((r - 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
          ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2) := by
      have hmul_le := mul_le_mul_of_nonneg_left hden_log
        (mul_nonneg (Real.rpow_nonneg hr2_pos.le ((3 : ℝ) / 4))
          (Real.rpow_nonneg hD_pos.le ((3 : ℝ) / 4)))
      exact hmul_le.trans_eq (by ring)
    exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_eq
  have hmul : C * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
        ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)) ≤
      (c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
        ((((r - 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) *
          (Real.log (K * (#H.edges : ℝ))) ^ 2))) / (4 * K) := by
    dsimp only [C, K]
    calc (c / (4 * (r : ℝ) * (2 * Real.log (r : ℝ) + 1) ^ 2 *
            ((r - 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4))) *
          ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
            ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2))
        = (c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
            ((2 * Real.log (r : ℝ) + 1) ^ 2 * ((r - 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
              ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)))) /
            (4 * (r : ℝ)) := by
          have hnz1 : 2 * Real.log (r : ℝ) + 1 ≠ 0 := by positivity
          have hnz2 : ((r - 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 :=
            (Real.rpow_pos_of_pos hr2_pos _).ne'
          field_simp [hnz1, hnz2]
      _ ≤ (c * (((r : ℝ) * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
            ((((r - 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) *
              (Real.log ((r : ℝ) * (#H.edges : ℝ))) ^ 2))) / (4 * (r : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 hc.le) (by positivity)
  have hstep : (H.underlying (r - 1)).surplus (r - 1) (r - 1) ≤ 4 * K * H.surplus r k :=
    underlying_pred_surplus_le_four_mul hr hk hH
  have hdiv : (c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
        ((((r - 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) *
          (Real.log (K * (#H.edges : ℝ))) ^ 2))) / (4 * K) ≤ H.surplus r k := by
    rw [div_le_iff₀ (by positivity)]
    calc c * ((K * (#H.edges : ℝ)) ^ ((3 : ℝ) / 4) /
          ((((r - 2 : ℕ) : ℝ) * (D₀ : ℝ)) ^ ((3 : ℝ) / 4) *
            (Real.log (K * (#H.edges : ℝ))) ^ 2))
        ≤ (H.underlying (r - 1)).surplus (r - 1) (r - 1) := by dsimp only [K]; exact h2
      _ ≤ 4 * K * H.surplus r k := hstep
      _ = H.surplus r k * (4 * K) := by ring
  exact hmul.trans hdiv

/-- **Linear `r`-uniform `k`-cut surplus theorem** (`\label{thm:rk}`, linear case on
`MultiHypergraph`, `r ≥ 4`, `k ∈ {r - 1, r}`): every `r`-uniform multi-hypergraph `H` with
`H.maxPairCodegree ≤ 1` and `m ≥ 2` edges satisfies `c * m ^ (3 / 4) / (Real.log m) ^ 2 ≤
H.surplus r k`. -/
theorem exists_const_surplus_rk_ge_rpow_three_fourths_of_linear.{u, v} {r : ℕ} (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, (k = r - 1 ∨ k = r) →
        ∀ {V : Type u} {E : Type v} (H : MultiHypergraph V E), H.IsUniform r → 2 ≤ #H.edges →
          H.maxPairCodegree ≤ 1 →
          c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus r k := by
  obtain ⟨c, hc, hbound⟩ := exists_const_surplus_rk_ge_rpow_three_fourths_div_codeg.{u, v} hr
  refine ⟨c, hc, fun {k} hk {V E} H hH hm hlin ↦ ?_⟩
  simpa using hbound hk H hH hm hlin

/-- Explicit `k`-cut edge count form of `\label{thm:rk}` (linear `r`-uniform, `k ∈ {r - 1, r}`)
on `MultiHypergraph`. -/
theorem exists_kCutCard_rk_ge_of_linear.{u, v} {r : ℕ} (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, (k = r - 1 ∨ k = r) →
        ∀ {V : Type u} {E : Type v} (H : MultiHypergraph V E), H.IsUniform r → 2 ≤ #H.edges →
          H.maxPairCodegree ≤ 1 →
          ∃ col : V → Fin k,
            ((Nat.stirlingSecond r k : ℝ) * (k.factorial : ℝ) / (k : ℝ) ^ r) * (#H.edges : ℝ) +
                c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
              (H.kCutCard k col : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_const_surplus_rk_ge_rpow_three_fourths_of_linear.{u, v} hr
  refine ⟨c, hc, fun {k} hk {V E} H hH hm hlin ↦ ?_⟩
  have hk_pos : 0 < k := by rcases hk with rfl | rfl <;> omega
  obtain ⟨col, hcol⟩ := H.exists_kCutCard_eq_maxKCut (k := k) hk_pos
  have hb := hbound hk H hH hm hlin
  rw [MultiHypergraph.surplus_def, ← hcol] at hb
  exact ⟨col, by linarith⟩

/-- **Theorem 1.4 (`\label{thm:rk}`, linear part) on `TauCeti.UniformHypergraph r V`**:
for every `r ≥ 4`, there exists `c > 0` such that for `k ∈ {r - 1, r}` and every linear
`r`-uniform hypergraph `H` with `m ≥ 2` edges, `c * m ^ (3 / 4) / (Real.log m) ^ 2 ≤
H.surplus k`. -/
theorem uniformHypergraph_surplus_rk_linear.{u} {r : ℕ} (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, (k = r - 1 ∨ k = r) →
        ∀ {V : Type u} (H : TauCeti.UniformHypergraph r V), H.IsLinear → 2 ≤ #H.edges →
          c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus k := by
  obtain ⟨c, hc, hbound⟩ := exists_const_surplus_rk_ge_rpow_three_fourths_of_linear.{u, u} hr
  refine ⟨c, hc, fun {k} hk {V} H hlin hm ↦ ?_⟩
  have hb := hbound hk H.toMultiHypergraph H.isUniform_toMultiHypergraph
    (by simpa [H.toMultiHypergraph_edges] using hm)
    (H.isLinear_iff_maxPairCodegree_le_one.mp hlin)
  simpa [H.toMultiHypergraph_edges, H.surplus_def] using hb

/-- Explicit `k`-cut edge count form of `\label{thm:rk}` (linear `r`-uniform, `k ∈ {r - 1, r}`)
on `TauCeti.UniformHypergraph r V`. -/
theorem uniformHypergraph_kCutCard_rk_linear.{u} {r : ℕ} (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, (k = r - 1 ∨ k = r) →
        ∀ {V : Type u} (H : TauCeti.UniformHypergraph r V), H.IsLinear → 2 ≤ #H.edges →
          ∃ col : V → Fin k,
            ((Nat.stirlingSecond r k : ℝ) * (k.factorial : ℝ) / (k : ℝ) ^ r) * (#H.edges : ℝ) +
                c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
              (H.kCutCard k col : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_kCutCard_rk_ge_of_linear.{u, u} hr
  refine ⟨c, hc, fun {k} hk {V} H hlin hm ↦ ?_⟩
  obtain ⟨col, hcol⟩ := hbound hk H.toMultiHypergraph H.isUniform_toMultiHypergraph
    (by simpa [H.toMultiHypergraph_edges] using hm)
    (H.isLinear_iff_maxPairCodegree_le_one.mp hlin)
  exact ⟨col, by simpa [H.toMultiHypergraph_edges, H.kCutCard_def] using hcol⟩

end CodegreeAndLinearRUniform

section Witnesses

/-- **Intended-domain joint non-vacuity witness for `\label{thm:rk}` (general `r = 4`)** on
`K_5^{(4)}` (`TauCeti.UniformHypergraph.complete 4 (Fin 5)`): verifies `#H.edges = 5 ≥ 2` and
positive general lower bounds for both `k = 3` and `k = 4`. -/
theorem exists_uniformFour_witness :
    let H := TauCeti.UniformHypergraph.complete 4 (Fin 5);
    #H.edges = 5 ∧ 2 ≤ #H.edges ∧
      ∃ c : ℝ, 0 < c ∧
        0 < c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ∧
        c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus 3 ∧
        c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus 4 := by
  let H := TauCeti.UniformHypergraph.complete 4 (Fin 5)
  have hm5 : #H.edges = 5 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]; decide
  have hm2 : 2 ≤ #H.edges := by rw [hm5]; decide
  obtain ⟨c, hc, hbound⟩ := uniformHypergraph_surplus_rk_ge.{0} (r := 4) le_rfl
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hpos : 0 < c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) := by
    rw [hm5]; positivity
  exact ⟨hm5, hm2, c, hc, hpos, hbound (Or.inl rfl) H hm2, hbound (Or.inr rfl) H hm2⟩

/-- **Intended-domain joint non-vacuity witness for `\label{thm:rk}` (linear `r = 4`)** on the
`2`-edge linear `4`-uniform hypergraph `{ {0, 1, 2, 3}, {0, 4, 5, 6} }` over `Fin 7`: verifies
linearity, `#H.edges = 2`, and positive `m ^ (3 / 4) / (Real.log m) ^ 2` lower bounds for both
`k = 3` and `k = 4`. -/
theorem exists_linear_four_witness :
    ∃ H : TauCeti.UniformHypergraph 4 (Fin 7),
      H.IsLinear ∧ #H.edges = 2 ∧
        ∃ c : ℝ, 0 < c ∧
          0 < c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) ∧
          c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus 3 ∧
          c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus 4 := by
  let H : TauCeti.UniformHypergraph 4 (Fin 7) :=
    { edges := {({0, 1, 2, 3} : Finset (Fin 7)), ({0, 4, 5, 6} : Finset (Fin 7))}
      edge_card := fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> decide }
  have hm2 : #H.edges = 2 := by decide
  have hlin : H.IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff_card_inter_le_one]
    intro e₁ h₁ e₂ h₂ hne
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  obtain ⟨c, hc, hbound⟩ := uniformHypergraph_surplus_rk_linear.{0} (r := 4) le_rfl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) := by
    rw [hm2]; positivity
  exact ⟨H, hlin, hm2, c, hc, hpos, hbound (Or.inl rfl) H hlin (by rw [hm2]),
    hbound (Or.inr rfl) H hlin (by rw [hm2])⟩

end Witnesses

end Papers.arxiv_2410_01682
