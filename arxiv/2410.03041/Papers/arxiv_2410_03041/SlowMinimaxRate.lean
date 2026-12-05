module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.FastMinimaxRate

/-!
# Slow Minimax Rate for Bounded Variation Signals (`arXiv:2410.03041v4`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
slow minimax MSE upper bound (`\label{thm:slow}`) for `r`-th order bounded total variation signals
across all `r ≥ 1`, in both the floored-variation formulation (`thm_slow_floored`) and the
variation-floor formulation (`thm_slow_repaired`).

## Main declarations

- `thm_slow_floored`: `1 - n^(-c)` slow rate using `V_eff = max V (σ * log n / √n)`.
- `thm_slow_repaired`: `1 - n^(-c)` slow rate under `c_floor * σ * log n / √n ≤ V`.

## Source correspondence

- Section 7 (`slowfast.tex:123–145`, `\label{thm:slow}`) and Appendix G (`slowfastproofs.tex:1–118`)
  of `arXiv:2410.03041v4`.

## Formalization notes

- As documented in `SlowMinimaxCounterexamples.lean`, the unfloored statement of `thm:slow` requires
  a lower bound on the total variation parameter `V` relative to `σ * log n / √n` so that the
  piecewise-polynomial approximation step width stays below `1` and the zero-signal noise floor is
  dominated; we formalize both the floored-variation bound (`thm_slow_floored`, using
  `V_eff = max V (σ * log n / √n)`) and the variation-floor bound (`thm_slow_repaired`, under
  `c_floor * σ * log n / √n ≤ V`, with `n ≥ 2` and probability `≥ 1 - n^(-c)`).
-/

public section

namespace Papers.arxiv_2410_03041

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal BigOperators

/-! ### 1. Slow Rate Exponent Algebra and Core Estimator Bound (`thm:slow`) -/

section SlowRate

private lemma slow_rpow_identities {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {σ V_eff : ℝ}
    (hσ : 0 < σ) (hV : 0 < V_eff) (hfl : σ * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ V_eff) :
    let u := Real.log (n : ℝ); let S := σ ^ 2 * u ^ 2
    let E := ((n : ℝ) * V_eff ^ 2) ^ ((1 : ℝ) / (2 * r + 1)) * S ^ ((2 * r : ℝ) / (2 * r + 1))
    let δ := (S / ((n : ℝ) * V_eff ^ 2)) ^ ((r : ℝ) / (2 * r + 1))
    let lam_star := (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) * V_eff ^ (-(1 : ℝ) / (2 * r + 1)) *
      σ ^ (1 + 1 / (2 * r + 1 : ℝ)) * u ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ))
    let τ := (n : ℝ) ^ ((1 : ℝ) / 3) * V_eff ^ (-(1 : ℝ) / 3) * S ^ ((2 : ℝ) / 3)
    (0 < δ ∧ δ ≤ 1) ∧
    (E / (n : ℝ) = (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) * V_eff ^ ((2 : ℝ) / (2 * r + 1)) *
      S ^ ((2 * r : ℝ) / (2 * r + 1))) ∧ ((n : ℝ) * V_eff ^ 2 * δ ^ 2 = E) ∧
    (δ ^ (-(1 : ℝ) / (r : ℝ)) * S = E) ∧ ((n : ℝ) * σ ^ 4 * u ^ 2 / lam_star ^ 2 = E / u) ∧
    (lam_star ^ 2 * (δ ^ (-(2 : ℝ) / (r : ℝ)) / (n : ℝ)) = E / u) ∧
    (r = 1 → τ * V_eff = E ∧ τ ≤ (n : ℝ) * V_eff ∧
      Real.sqrt ((n : ℝ) * V_eff / τ) * S = E ∧ lam_star ^ 2 * (V_eff / τ) = E / u) := by
  intro u S E δ lam_star τ
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr_ne : (r : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < r).ne'
  have hd_ne : (2 * (r : ℝ) + 1) ≠ 0 := (by positivity : (0 : ℝ) < 2 * (r : ℝ) + 1).ne'
  have hu_pos : 0 < u := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hNV_pos : 0 < (n : ℝ) * V_eff ^ 2 := by positivity
  have hS_le_NV : S ≤ (n : ℝ) * V_eff ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hfl) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h1; simpa [S, mul_comm] using h1
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 := by
    dsimp [δ]
    exact Real.rpow_le_one (by positivity) ((div_le_one hNV_pos).mpr hS_le_NV) (by positivity)
  have rp : ∀ {x : ℝ}, 0 < x → ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) :=
    fun {_} hx a b ↦ (Real.rpow_add hx a b).symm
  have rp2 : ∀ {x : ℝ}, 0 ≤ x → ∀ a : ℝ, (x ^ a) ^ (2 : ℕ) = x ^ (a * 2) := fun {_} hx a ↦ by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx, Nat.cast_ofNat]
  have hV2 : ∀ a : ℝ, (V_eff ^ 2) ^ a = V_eff ^ (2 * a) := fun a ↦ by
    rw [← Real.rpow_natCast V_eff 2, ← Real.rpow_mul hV.le]; push_cast; ring
  have hS2 : ∀ a : ℝ, S ^ a = σ ^ (2 * a) * u ^ (2 * a) := fun a ↦ by
    dsimp [S]; rw [Real.mul_rpow (sq_nonneg σ) (sq_nonneg u), ← Real.rpow_natCast σ 2,
      ← Real.rpow_natCast u 2, ← Real.rpow_mul hσ.le, ← Real.rpow_mul hu_pos.le]; push_cast; ring
  have hE_div_n : E / (n : ℝ) = (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) *
      V_eff ^ ((2 : ℝ) / (2 * r + 1)) * S ^ ((2 * r : ℝ) / (2 * r + 1)) := by
    dsimp [E]; rw [Real.mul_rpow hn_pos.le (sq_nonneg V_eff), hV2,
      mul_div_right_comm, mul_div_right_comm _ _ (n : ℝ), ← Real.rpow_sub_one hn_pos.ne']
    simp only [show (1 : ℝ) / (2 * (r : ℝ) + 1) - 1 = -(2 * (r : ℝ)) / (2 * (r : ℝ) + 1) by
      field_simp [hd_ne]; ring, show 2 * ((1 : ℝ) / (2 * (r : ℝ) + 1)) = 2 / (2 * r + 1) by ring]
  have hNV_delta : (n : ℝ) * V_eff ^ 2 * δ ^ 2 = E := by
    dsimp [δ, E]
    rw [rp2 (by positivity), Real.div_rpow hS_pos.le hNV_pos.le,
      show (r : ℝ) / (2 * r + 1) * 2 = (2 * r : ℝ) / (2 * r + 1) by ring]
    have hdiv_pow : (n : ℝ) * V_eff ^ 2 / ((n : ℝ) * V_eff ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1)) =
        ((n : ℝ) * V_eff ^ 2) ^ ((1 : ℝ) / (2 * r + 1)) := by
      calc (n : ℝ) * V_eff ^ 2 / ((n : ℝ) * V_eff ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1))
          = ((n : ℝ) * V_eff ^ 2) ^ (1 : ℝ) /
              ((n : ℝ) * V_eff ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1)) := by rw [Real.rpow_one]
        _ = ((n : ℝ) * V_eff ^ 2) ^ ((1 : ℝ) - (2 * r : ℝ) / (2 * r + 1)) :=
            (Real.rpow_sub hNV_pos _ _).symm
        _ = _ := by congr 1; field_simp [hd_ne]; ring
    rw [mul_div_assoc', mul_div_right_comm, hdiv_pow]
  have hδ_neg : ∀ k : ℝ, δ ^ (k / (r : ℝ)) =
      ((n : ℝ) * V_eff ^ 2) ^ (-k / (2 * r + 1)) * S ^ (k / (2 * r + 1)) := fun k ↦ by
    dsimp [δ]; rw [← Real.rpow_mul (by positivity), Real.div_rpow hS_pos.le hNV_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hNV_pos.le,
      show (r : ℝ) / (2 * r + 1) * (k / (r : ℝ)) = k / (2 * r + 1) by field_simp [hr_ne],
      show -(k / (2 * (r : ℝ) + 1)) = -k / (2 * r + 1) by ring, mul_comm]
  have hδ_neg1 : δ ^ (-(1 : ℝ) / (r : ℝ)) * S = E := by
    rw [hδ_neg (-1), neg_neg, mul_assoc]
    have hS_pow : S ^ (-(1 : ℝ) / (2 * r + 1)) * S = S ^ ((2 * r : ℝ) / (2 * r + 1)) := by
      calc S ^ (-(1 : ℝ) / (2 * r + 1)) * S
          = S ^ (-(1 : ℝ) / (2 * r + 1)) * S ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = S ^ (-(1 : ℝ) / (2 * r + 1) + 1) := (Real.rpow_add hS_pos _ _).symm
        _ = S ^ ((2 * r : ℝ) / (2 * r + 1)) := by congr 1; field_simp [hd_ne]; ring
    rw [show (-1 : ℝ) / (2 * r + 1) = -(1 : ℝ) / (2 * r + 1) by ring, hS_pow]
  have hE_split : E = (n : ℝ) ^ ((1 : ℝ) / (2 * r + 1)) * V_eff ^ ((2 : ℝ) / (2 * r + 1)) *
      σ ^ ((4 * r : ℝ) / (2 * r + 1)) * u ^ ((4 * r : ℝ) / (2 * r + 1)) := by
    dsimp [E]; rw [Real.mul_rpow hn_pos.le (sq_nonneg V_eff), hV2, hS2,
      show 2 * ((1 : ℝ) / (2 * r + 1)) = 2 / (2 * r + 1) by ring,
      show 2 * ((2 * (r : ℝ)) / (2 * r + 1)) = (4 * r : ℝ) / (2 * r + 1) by ring]; ring
  have hlam_sq : lam_star ^ 2 = (n : ℝ) ^ ((2 * r : ℝ) / (2 * r + 1)) *
      V_eff ^ (-(2 : ℝ) / (2 * r + 1)) * σ ^ (2 + 2 / (2 * r + 1 : ℝ)) *
      u ^ (1 + 2 / (2 * r + 1 : ℝ)) := by
    dsimp [lam_star]; simp only [mul_pow, rp2 hn_pos.le, rp2 hV.le, rp2 hσ.le, rp2 hu_pos.le]
    simp only [show (r : ℝ) / (2 * r + 1) * 2 = (2 * r : ℝ) / (2 * r + 1) by ring,
      show -(1 : ℝ) / (2 * r + 1) * 2 = -(2 : ℝ) / (2 * r + 1) by ring,
      show (1 + 1 / (2 * (r : ℝ) + 1)) * 2 = 2 + 2 / (2 * r + 1 : ℝ) by ring,
      show ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ) + 1)) * 2 = 1 + 2 / (2 * r + 1 : ℝ) by ring]
  have hterm3 : (n : ℝ) * σ ^ 4 * u ^ 2 / lam_star ^ 2 = E / u := by
    have heq : E * lam_star ^ 2 = (n : ℝ) * σ ^ 4 * u ^ 2 * u := by
      calc E * lam_star ^ 2
          = ((n : ℝ) ^ ((1 : ℝ) / (2 * r + 1)) * (n : ℝ) ^ ((2 * r : ℝ) / (2 * r + 1))) *
            (V_eff ^ ((2 : ℝ) / (2 * r + 1)) * V_eff ^ (-(2 : ℝ) / (2 * r + 1))) *
            (σ ^ ((4 * r : ℝ) / (2 * r + 1)) * σ ^ (2 + 2 / (2 * r + 1 : ℝ))) *
            (u ^ ((4 * r : ℝ) / (2 * r + 1)) * u ^ (1 + 2 / (2 * r + 1 : ℝ))) := by
              rw [hE_split, hlam_sq]; ring
        _ = (n : ℝ) * 1 * σ ^ (4 : ℕ) * u ^ (3 : ℕ) := by
            rw [rp hn_pos, rp hV, rp hσ, rp hu_pos,
              show (1 : ℝ) / (2 * r + 1) + (2 * r : ℝ) / (2 * r + 1) = 1 by
                field_simp [hd_ne]; ring,
              show (2 : ℝ) / (2 * r + 1) + -(2 : ℝ) / (2 * r + 1) = 0 by ring,
              show (4 * r : ℝ) / (2 * r + 1) + (2 + 2 / (2 * r + 1 : ℝ)) = ((4 : ℕ) : ℝ) by
                push_cast; field_simp [hd_ne]; ring,
              show (4 * r : ℝ) / (2 * r + 1) + (1 + 2 / (2 * r + 1 : ℝ)) = ((3 : ℕ) : ℝ) by
                push_cast; field_simp [hd_ne]; ring,
              Real.rpow_one, Real.rpow_zero, Real.rpow_natCast, Real.rpow_natCast]
        _ = _ := by ring
    rw [div_eq_iff (by dsimp [lam_star]; positivity), div_mul_eq_mul_div,
      eq_div_iff hu_pos.ne', heq]
  have hterm4 : lam_star ^ 2 * (δ ^ (-(2 : ℝ) / (r : ℝ)) / (n : ℝ)) = E / u := by
    have hδ2 : δ ^ (-(2 : ℝ) / (r : ℝ)) = (n : ℝ) ^ ((2 : ℝ) / (2 * r + 1)) *
        V_eff ^ ((4 : ℝ) / (2 * r + 1)) * σ ^ (-(4 : ℝ) / (2 * r + 1)) *
        u ^ (-(4 : ℝ) / (2 * r + 1)) := by
      rw [hδ_neg (-2), neg_neg, Real.mul_rpow hn_pos.le (sq_nonneg V_eff), hV2, hS2]
      simp only [show 2 * ((2 : ℝ) / (2 * r + 1)) = 4 / (2 * r + 1) by ring,
        show 2 * (-(2 : ℝ) / (2 * r + 1)) = -(4 : ℝ) / (2 * r + 1) by ring]; ring
    have hn_id : (n : ℝ) ^ ((2 * r : ℝ) / (2 * r + 1)) *
        ((n : ℝ) ^ ((2 : ℝ) / (2 * r + 1)) / (n : ℝ)) = (n : ℝ) ^ ((1 : ℝ) / (2 * r + 1)) := by
      rw [mul_div_assoc', div_eq_mul_inv, ← Real.rpow_neg_one, rp hn_pos, rp hn_pos]
      congr 1; field_simp [hd_ne]; ring
    have hV_id : V_eff ^ (-(2 : ℝ) / (2 * r + 1)) * V_eff ^ ((4 : ℝ) / (2 * r + 1)) =
        V_eff ^ ((2 : ℝ) / (2 * r + 1)) := by rw [rp hV]; congr 1; ring
    have hσ_id : σ ^ (2 + 2 / (2 * r + 1 : ℝ)) * σ ^ (-(4 : ℝ) / (2 * r + 1)) =
        σ ^ ((4 * r : ℝ) / (2 * r + 1)) := by rw [rp hσ]; congr 1; field_simp [hd_ne]; ring
    have hu_id : u ^ (1 + 2 / (2 * r + 1 : ℝ)) * u ^ (-(4 : ℝ) / (2 * r + 1)) * u =
        u ^ ((4 * r : ℝ) / (2 * r + 1)) := by
      calc u ^ (1 + 2 / (2 * r + 1 : ℝ)) * u ^ (-(4 : ℝ) / (2 * r + 1)) * u
          = u ^ (1 + 2 / (2 * r + 1 : ℝ)) * u ^ (-(4 : ℝ) / (2 * r + 1)) * u ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = u ^ ((1 + 2 / (2 * r + 1 : ℝ)) + (-(4 : ℝ) / (2 * r + 1)) + 1) := by
            rw [rp hu_pos, rp hu_pos]
        _ = u ^ ((4 * r : ℝ) / (2 * r + 1)) := by congr 1; field_simp [hd_ne]; ring
    rw [eq_div_iff hu_pos.ne', hlam_sq, hδ2, hE_split, ← hn_id, ← hV_id, ← hσ_id, ← hu_id]; ring
  refine ⟨⟨hδ_pos, hδ_le⟩, hE_div_n, hNV_delta, hδ_neg1, hterm3, hterm4, fun hr1 ↦ ?_⟩
  subst hr1; have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hτ_V : τ * V_eff = E := by
    dsimp [τ, E]
    calc (n : ℝ) ^ ((1 : ℝ) / 3) * V_eff ^ (-(1 : ℝ) / 3) * S ^ ((2 : ℝ) / 3) * V_eff
        = (n : ℝ) ^ ((1 : ℝ) / 3) * (V_eff ^ (-(1 : ℝ) / 3) * V_eff ^ (1 : ℝ)) *
          S ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]; ring
      _ = (n : ℝ) ^ ((1 : ℝ) / 3) * V_eff ^ ((2 : ℝ) / 3) * S ^ ((2 : ℝ) / 3) := by
          rw [rp hV]; congr 2; norm_num
      _ = _ := by rw [Real.mul_rpow hn_pos.le (sq_nonneg V_eff), hV2]; norm_num
  have hτ_le : τ ≤ (n : ℝ) * V_eff := by
    refine le_of_mul_le_mul_right ?_ hV
    calc τ * V_eff = E := hτ_V
      _ ≤ ((n : ℝ) * V_eff ^ 2) ^ ((1 : ℝ) / 3) * ((n : ℝ) * V_eff ^ 2) ^ ((2 : ℝ) / 3) := by
          dsimp [E]; norm_num; gcongr
      _ = (n : ℝ) * V_eff * V_eff := by rw [rp hNV_pos]; norm_num; ring
  have hsqrt_τ : Real.sqrt ((n : ℝ) * V_eff / τ) * S = E := by
    have hE3 : E ^ 3 = (n : ℝ) * V_eff ^ 2 * S ^ 2 := by
      dsimp [E]; rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_natCast (_ ^ _),
        ← Real.rpow_mul hNV_pos.le, ← Real.rpow_mul hS_pos.le]; norm_num
    have hsq : (Real.sqrt ((n : ℝ) * V_eff / τ) * S) ^ 2 * E = E ^ 2 * E := by
      calc (Real.sqrt ((n : ℝ) * V_eff / τ) * S) ^ 2 * E
          = (n : ℝ) * V_eff / τ * S ^ 2 * E := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ = ((n : ℝ) * V_eff ^ 2 * S ^ 2) * (E / (τ * V_eff)) := by
            field_simp [hV.ne', hτ_pos.ne']
        _ = E ^ 2 * E := by rw [← hE3, hτ_V, div_self hE_pos.ne']; ring
    exact (sq_eq_sq₀ (by positivity) hE_pos.le).mp (mul_right_cancel₀ hE_pos.ne' hsq)
  have hlam_τ : lam_star ^ 2 * (V_eff / τ) = E / u := by
    have hVτ : V_eff / τ = δ ^ (-(2 : ℝ) / ((1 : ℕ) : ℝ)) / (n : ℝ) := by
      rw [Nat.cast_one, div_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hδ_pos.le, Real.rpow_natCast, div_eq_div_iff hτ_pos.ne' hn_pos.ne']
      calc V_eff * (n : ℝ) = ((n : ℝ) * V_eff ^ 2 * δ ^ 2) / (V_eff * δ ^ 2) := by
            field_simp [hV.ne', hδ_pos.ne']
        _ = (τ * V_eff) / (V_eff * δ ^ 2) := by rw [hNV_delta, hτ_V]
        _ = (δ ^ 2)⁻¹ * τ := by field_simp [hV.ne']
    rw [hVτ]; exact hterm4
  exact ⟨hτ_V, hτ_le, hsqrt_τ, hlam_τ⟩

private noncomputable abbrev slowVeff (r n : ℕ) (σ : ℝ) (θstar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (totalVariation r θstar) (σ * Real.log (n : ℝ) / Real.sqrt (n : ℝ))

private noncomputable abbrev slowLamStar (r n : ℕ) (σ V : ℝ) : ℝ :=
  (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) * V ^ (-(1 : ℝ) / (2 * r + 1)) *
    σ ^ (1 + 1 / (2 * r + 1 : ℝ)) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ))

private abbrev SubgaussSlowProb (r n : ℕ) (σ lam c V C_mse : ℝ)
    (θstar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ}, iIndepFun eps P →
    (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
    1 - (n : ℝ) ^ (-c) ≤ P.real {ω | ∀ θhat : EuclideanSpace ℝ (Fin n),
      IsMinmaxTrendFilter (r - 1) lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
      (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤
        C_mse * (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) * V ^ ((2 : ℝ) / (2 * r + 1)) *
          (σ ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1))}

private lemma slow_core_of_bound {r : ℕ} (hr : 1 ≤ r) {c c_lo c_hi K_bias K_dist K_lam : ℝ}
    (hc : 0 < c) (hc_lo : 0 < c_lo) (_hKb : 0 ≤ K_bias) (hKd : 0 ≤ K_dist) (hKl : 0 ≤ K_lam)
    (hpart_bd : ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 < σ → ∀ (θstar : EuclideanSpace ℝ (Fin n))
      {lam : ℝ}, let V_eff := slowVeff r n σ θstar; let lam_star := slowLamStar r n σ V_eff
      let E := ((n : ℝ) * V_eff ^ 2) ^ ((1 : ℝ) / (2 * r + 1)) *
        (σ ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1))
      c_lo * lam_star ≤ lam → lam ≤ c_hi * lam_star →
      ∃ P_part : Finset (Finset (Fin n)), IsIntervalPartition n P_part ∧
        ∑ i : Fin n, (max |biasPos (r - 1) i (pieceOf P_part i) θstar|
          |biasNeg (r - 1) i (pieceOf P_part i) θstar|) ^ 2 ≤ K_bias * E ∧
        σ ^ 2 * Real.log (n : ℝ) *
          ∑ i : Fin n, (1 : ℝ) / (distBoundary i (pieceOf P_part i) : ℝ) ≤ K_dist * E ∧
        lam ^ 2 * ∑ i : Fin n, (1 : ℝ) / ((pieceOf P_part i).card : ℝ) ^ 2 ≤ K_lam * E) :
    ∃ C_mse > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ (θstar : EuclideanSpace ℝ (Fin n)) {lam : ℝ},
        c_lo * slowLamStar r n σ (slowVeff r n σ θstar) ≤ lam →
        lam ≤ c_hi * slowLamStar r n σ (slowVeff r n σ θstar) →
        SubgaussSlowProb r n σ lam c (slowVeff r n σ θstar) C_mse θstar := by
  obtain ⟨C_r, hC_r, hmain⟩ := thm_maingeneral (r - 1) hc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_mse : ℝ :=
    4 * (K_bias + 4 * C_r ^ 2 * K_dist + C_r ^ 2 / (c_lo ^ 2 * Real.log 2) + 4 * K_lam)
  refine ⟨C_mse, by positivity, fun {n} hn {σ} hσ θstar {lam} hlo hhi {Ω} _ {P} {eps} hindep
      hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let V_eff := slowVeff r n σ θstar; let S := σ ^ 2 * (Real.log (n : ℝ)) ^ 2
  let E := ((n : ℝ) * V_eff ^ 2) ^ ((1 : ℝ) / (2 * r + 1)) * S ^ ((2 * r : ℝ) / (2 * r + 1))
  let lam_star := slowLamStar r n σ V_eff
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hlam0 : lam_star = 0 := by
      dsimp [lam_star, slowLamStar]; rw [Real.zero_rpow (by positivity)]; ring
    change c_lo * lam_star ≤ lam at hlo; change lam ≤ c_hi * lam_star at hhi
    rw [hlam0, mul_zero] at hlo hhi; obtain rfl : lam = 0 := le_antisymm hhi hlo
    refine rpow_neg_le_measureReal_of_ae c ?_
    filter_upwards [ae_zero_of_subgaussian_zero hsub] with ω hω θhat hhat
    rw [hω, add_zero, isMinmaxTrendFilter_zero_iff] at hhat
    subst hhat; rw [Finset.sum_eq_zero (fun _ _ ↦ by simp), mul_zero]; positivity
  · have hV_pos : 0 < V_eff := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hlam_pos : 0 < lam :=
      lt_of_lt_of_le (mul_pos hc_lo (by dsimp [lam_star, slowLamStar]; positivity)) hlo
    obtain ⟨_, hE_n, _, _, hterm3_star, _, _⟩ :=
      slow_rpow_identities hr hn hσ_pos hV_pos (le_max_right _ _)
    have hterm3 : (n : ℝ) * (C_r ^ 2 * σ ^ 4 * (Real.log (n : ℝ)) ^ 2 / lam ^ 2) ≤
        (C_r ^ 2 / (c_lo ^ 2 * Real.log 2)) * E := by
      have hlam_sq : (c_lo * lam_star) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
      have h1 : (n : ℝ) * (C_r ^ 2 * σ ^ 4 * (Real.log (n : ℝ)) ^ 2 / lam ^ 2) ≤
          (C_r ^ 2 / c_lo ^ 2) * (E / Real.log (n : ℝ)) := by
        rw [← hterm3_star]; calc (n : ℝ) * (C_r ^ 2 * σ ^ 4 * (Real.log (n : ℝ)) ^ 2 / lam ^ 2)
            = C_r ^ 2 * ((n : ℝ) * σ ^ 4 * (Real.log (n : ℝ)) ^ 2 / lam ^ 2) := by ring
          _ ≤ C_r ^ 2 * ((n : ℝ) * σ ^ 4 * (Real.log (n : ℝ)) ^ 2 / (c_lo * lam_star) ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
                hlam_sq) (by positivity)
          _ = _ := by rw [mul_pow]; ring
      have hdiv_le : E / Real.log (n : ℝ) ≤ (1 / Real.log 2) * E := by
        rw [div_eq_mul_inv, one_div, mul_comm E]
        exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hlog_pos hlog2_pos).mpr
          (Real.log_le_log zero_lt_two (by exact_mod_cast hn))) (by dsimp [E]; positivity)
      exact h1.trans ((mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans_eq (by ring))
    obtain ⟨P_part, _, hbias, hT1, hT2⟩ := hpart_bd hn hσ_pos θstar hlo hhi
    refine (hmain (by omega) hσ hindep hsub).trans
      (measureReal_mono (fun ω hω θhat hhat ↦ ?_) (measure_ne_top P _))
    have hsq : ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤ 4 * (∑ i : Fin n,
          (max |biasPos (r - 1) i (pieceOf P_part i) θstar|
            |biasNeg (r - 1) i (pieceOf P_part i) θstar|) ^ 2 +
          4 * C_r ^ 2 * (σ ^ 2 * Real.log (n : ℝ) *
            ∑ i : Fin n, (1 : ℝ) / (distBoundary i (pieceOf P_part i) : ℝ)) +
          (n : ℝ) * (C_r ^ 2 * σ ^ 4 * (Real.log (n : ℝ)) ^ 2 / lam ^ 2) +
          4 * (lam ^ 2 * ∑ i : Fin n, (1 : ℝ) / ((pieceOf P_part i).card : ℝ) ^ 2)) := by
      have h1 : ∀ i : Fin n, (θhat i - θstar i) ^ 2 ≤ 4 * (
          (max |biasPos (r - 1) i (pieceOf P_part i) θstar|
            |biasNeg (r - 1) i (pieceOf P_part i) θstar|) ^ 2 +
          4 * C_r ^ 2 * σ ^ 2 * Real.log (n : ℝ) *
            ((1 : ℝ) / (distBoundary i (pieceOf P_part i) : ℝ)) +
          C_r ^ 2 * σ ^ 4 * (Real.log (n : ℝ)) ^ 2 / lam ^ 2 +
          4 * lam ^ 2 * ((1 : ℝ) / ((pieceOf P_part i).card : ℝ) ^ 2)) := fun i ↦ by
        have hb := hω θstar hlam_pos θhat hhat i (pieceOf P_part i)
          (mem_intervalsContaining.mpr ⟨pieceOf_mem_discreteIntervals ‹_› i, mem_pieceOf ‹_› i⟩)
        have hsd := localSD_le_of_mem (lam := lam) hC_r.le hσ_pos.le
          (pieceOf_mem_discreteIntervals ‹_› i) (mem_pieceOf ‹_› i)
        have hneg : -max |biasPos (r - 1) i (pieceOf P_part i) θstar|
            |biasNeg (r - 1) i (pieceOf P_part i) θstar| ≤
            biasNeg (r - 1) i (pieceOf P_part i) θstar := by
          linarith [neg_abs_le (biasNeg (r - 1) i (pieceOf P_part i) θstar),
            le_max_right |biasPos (r - 1) i (pieceOf P_part i) θstar|
              |biasNeg (r - 1) i (pieceOf P_part i) θstar|]
        have hpos : biasPos (r - 1) i (pieceOf P_part i) θstar ≤ max
            |biasPos (r - 1) i (pieceOf P_part i) θstar|
            |biasNeg (r - 1) i (pieceOf P_part i) θstar| := (le_abs_self _).trans (le_max_left _ _)
        have habs : |θhat i - θstar i| ≤ max |biasPos (r - 1) i (pieceOf P_part i) θstar|
              |biasNeg (r - 1) i (pieceOf P_part i) θstar| +
            2 * C_r * σ * Real.sqrt (Real.log (n : ℝ)) /
              Real.sqrt (distBoundary i (pieceOf P_part i) : ℝ) +
            C_r * σ ^ 2 * Real.log (n : ℝ) / lam + 2 * lam / ((pieceOf P_part i).card : ℝ) :=
          abs_le.mpr ⟨by linarith [hb.1, hneg, hsd], by linarith [hb.2, hpos, hsd]⟩
        calc (θhat i - θstar i) ^ 2 = |θhat i - θstar i| ^ 2 := (sq_abs _).symm
          _ ≤ (_ + _ + _ + _) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ ≤ 4 * (_ ^ 2 + (_ / _) ^ 2 + (_ / _) ^ 2 + (_ / _) ^ 2) := sq_add_four_le _ _ _ _
          _ = _ := by
            rw [div_pow, div_pow, div_pow]
            simp only [mul_pow]
            rw [Real.sq_sqrt hlog_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)]
            ring
      exact (Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq (by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]; ring)
    have hE_sum : ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤ C_mse * E := by
      have hT1' := mul_le_mul_of_nonneg_left hT1 (by positivity : 0 ≤ 4 * C_r ^ 2)
      have hT2' := mul_le_mul_of_nonneg_left hT2 (by norm_num : (0 : ℝ) ≤ 4)
      dsimp [C_mse]; linarith
    exact (mul_le_mul_of_nonneg_left hE_sum (by positivity)).trans_eq (by
      rw [one_div_mul_eq_div, mul_div_assoc]; dsimp only [V_eff, S, E]; rw [hE_n]; ring)

private lemma slow_rdp_part_bound {r : ℕ} (hr : 2 ≤ r) {c c_lo c_hi K_lam : ℝ}
    (hc : 0 < c) (hc_lo : 0 < c_lo) (hK : 0 ≤ K_lam)
    (hinv_bd : ∀ {n : ℕ}, 2 ≤ n → ∀ (θstar : EuclideanSpace ℝ (Fin n)) {δ : ℝ},
      0 < δ → δ ≤ 1 → ∑ J ∈ rdpPartition r θstar δ, (1 : ℝ) / (J.card : ℝ) ≤
        K_lam * Real.log (n : ℝ) * (δ ^ (-(2 : ℝ) / (r : ℝ)) / (n : ℝ))) :
    ∃ C_mse > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ (θstar : EuclideanSpace ℝ (Fin n)) {lam : ℝ},
        c_lo * slowLamStar r n σ (slowVeff r n σ θstar) ≤ lam →
        lam ≤ c_hi * slowLamStar r n σ (slowVeff r n σ θstar) →
        SubgaussSlowProb r n σ lam c (slowVeff r n σ θstar) C_mse θstar := by
  obtain ⟨Cb, hCb, hbias_rdp⟩ := bias_le_of_mem_rdpPartition (by omega : 1 ≤ r)
  obtain ⟨Cc, hCc, hcard_rdp⟩ := rdpPartition_card_le (r := r) (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine slow_core_of_bound (K_bias := Cb ^ 2) (K_dist := 2 * Cc * (1 + 1 / Real.log 2))
    (K_lam := c_hi ^ 2 * K_lam) (by omega : 1 ≤ r) hc hc_lo (sq_nonneg Cb) (by positivity)
    (by positivity) fun {n} hn {σ} hσ θstar {lam} hlo hhi ↦ ?_
  have hn_pos : 0 < n := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let V_eff := slowVeff r n σ θstar; let S := σ ^ 2 * (Real.log (n : ℝ)) ^ 2
  let E := ((n : ℝ) * V_eff ^ 2) ^ ((1 : ℝ) / (2 * r + 1)) * S ^ ((2 * r : ℝ) / (2 * r + 1))
  let δ := (S / ((n : ℝ) * V_eff ^ 2)) ^ ((r : ℝ) / (2 * r + 1))
  let lam_star := slowLamStar r n σ V_eff
  have hV_pos : 0 < V_eff := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨⟨hδ_pos, hδ_le⟩, _, hNV_delta, hδ_neg1, _, hterm4, _⟩ :=
    slow_rpow_identities (by omega : 1 ≤ r) hn hσ hV_pos (le_max_right _ _)
  let P_part := rdpPartition r θstar δ
  have hP := isIntervalPartition_rdpPartition hn_pos r θstar δ
  refine ⟨P_part, hP, ?_, ?_, ?_⟩
  · have hV_le : totalVariation r θstar ≤ V_eff :=
      le_max_left (totalVariation r θstar) (σ * Real.log (n : ℝ) / Real.sqrt (n : ℝ))
    refine (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _))
      ((hbias_rdp hn_pos θstar hδ_pos.le i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hV_le hCb.le) hδ_pos.le)) 2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [V_eff, S, δ] at hNV_delta ⊢; rw [← hNV_delta]; ring
  · have hlog_add : Real.log (n : ℝ) + 1 ≤ (1 + 1 / Real.log 2) * Real.log (n : ℝ) := by
      have : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
        (one_le_div hlog2_pos).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast hn))
      linarith [show (1 + 1 / Real.log 2) * Real.log (n : ℝ) =
        Real.log (n : ℝ) + Real.log (n : ℝ) / Real.log 2 by ring]
    have h1 := (sum_inv_distBoundary_le_card_mul_log hn_pos hP).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hcard_rdp hn_pos θstar hδ_pos hδ_le) zero_le_two)
      hlog_add (by positivity) (by positivity))
    calc σ ^ 2 * Real.log (n : ℝ) *
          ∑ i : Fin n, (1 : ℝ) / (distBoundary i (pieceOf P_part i) : ℝ)
        ≤ σ ^ 2 * Real.log (n : ℝ) *
            (2 * (Cc * δ ^ (-(1 / (r : ℝ)))) * ((1 + 1 / Real.log 2) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * Cc * (1 + 1 / Real.log 2) * (δ ^ (-(1 : ℝ) / (r : ℝ)) * S) := by
          dsimp [S]; rw [show -(1 / (r : ℝ)) = -(1 : ℝ) / (r : ℝ) by ring]; ring
      _ = _ := by rw [hδ_neg1]
  · have hlam_sq := pow_le_pow_left₀ (le_trans (by positivity) hlo) hhi 2
    have hinvr := (sum_pieceOf_inv_card_sq hP).trans_le (hinv_bd hn θstar hδ_pos hδ_le)
    calc lam ^ 2 * ∑ i : Fin n, (1 : ℝ) / ((pieceOf P_part i).card : ℝ) ^ 2
        ≤ (c_hi * lam_star) ^ 2 *
            (K_lam * Real.log (n : ℝ) * (δ ^ (-(2 : ℝ) / (r : ℝ)) / n)) :=
          mul_le_mul hlam_sq hinvr (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (c_hi ^ 2 * K_lam) *
            (Real.log (n : ℝ) * (lam_star ^ 2 * (δ ^ (-(2 : ℝ) / (r : ℝ)) / n))) := by
          rw [mul_pow]; ring
      _ = (c_hi ^ 2 * K_lam) * (Real.log (n : ℝ) * (E / Real.log (n : ℝ))) := by rw [hterm4]
      _ = (c_hi ^ 2 * K_lam) * E := by rw [mul_div_cancel₀ E hlog_pos.ne']

private lemma thm_slow_core {r : ℕ} (hr : 1 ≤ r) {c c_lo c_hi : ℝ}
    (hc : 0 < c) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi) :
    ∃ C_mse > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ (θstar : EuclideanSpace ℝ (Fin n)) {lam : ℝ},
        c_lo * slowLamStar r n σ (slowVeff r n σ θstar) ≤ lam →
        lam ≤ c_hi * slowLamStar r n σ (slowVeff r n σ θstar) →
        SubgaussSlowProb r n σ lam c (slowVeff r n σ θstar) C_mse θstar := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases (by omega : r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | hr3
  · refine slow_core_of_bound (K_bias := 5) (K_dist := 6 * (1 + 1 / Real.log 2))
      (K_lam := 4 * c_hi ^ 2 / Real.log 2) (le_refl 1) hc hc_lo (by norm_num) (by positivity)
      (by positivity) fun {n} hn {σ} hσ θstar {lam} hlo hhi ↦ ?_
    have hn_pos : 0 < n := by omega
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let V_eff := slowVeff 1 n σ θstar; let S := σ ^ 2 * (Real.log (n : ℝ)) ^ 2
    let τ := (n : ℝ) ^ ((1 : ℝ) / 3) * V_eff ^ (-(1 : ℝ) / 3) * S ^ ((2 : ℝ) / 3)
    let lam_star := slowLamStar 1 n σ V_eff
    have hV_le : totalVariation 1 θstar ≤ V_eff := le_max_left _ _
    have hV_pos : 0 < V_eff := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    obtain ⟨_, _, _, _, _, _, hr1_id⟩ :=
      slow_rpow_identities (le_refl 1) hn hσ hV_pos (le_max_right _ _)
    obtain ⟨hτ_V, hτ_le, hsqrt_τ, hlam_τ⟩ := hr1_id rfl
    obtain ⟨P_part, hP, hcard, hbias, hinv⟩ :=
      exists_slow_rate_partition_one hn_pos θstar (τ := τ) (by dsimp [τ]; positivity)
    have hlog_add : Real.log (n : ℝ) + 1 ≤ (1 + 1 / Real.log 2) * Real.log (n : ℝ) := by
      have : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
        (one_le_div hlog2_pos).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast hn))
      linarith [show (1 + 1 / Real.log 2) * Real.log (n : ℝ) =
        Real.log (n : ℝ) + Real.log (n : ℝ) / Real.log 2 by ring]
    have hcard_le : (P_part.card : ℝ) ≤ 3 * Real.sqrt ((n : ℝ) * V_eff / τ) := by
      have hsq : Real.sqrt ((n : ℝ) * totalVariation 1 θstar / τ) ≤
          Real.sqrt ((n : ℝ) * V_eff / τ) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hV_le hn_real.le) (by dsimp [τ]; positivity))
      have h1le : 1 ≤ Real.sqrt ((n : ℝ) * V_eff / τ) :=
        Real.one_le_sqrt.mpr ((one_le_div (by dsimp [τ]; positivity)).mpr hτ_le)
      linarith
    refine ⟨P_part, hP, hbias.trans ((mul_le_mul_of_nonneg_left hV_le (by positivity)).trans_eq
      (by rw [mul_assoc, hτ_V])), ?_, ?_⟩
    · have h1 := (sum_inv_distBoundary_le_card_mul_log hn_pos hP).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hcard_le zero_le_two) hlog_add
          (by positivity) (by positivity))
      calc σ ^ 2 * Real.log (n : ℝ) *
            ∑ i : Fin n, (1 : ℝ) / (distBoundary i (pieceOf P_part i) : ℝ)
          ≤ σ ^ 2 * Real.log (n : ℝ) *
              (2 * (3 * Real.sqrt ((n : ℝ) * V_eff / τ)) *
                ((1 + 1 / Real.log 2) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6 * (1 + 1 / Real.log 2) * (Real.sqrt ((n : ℝ) * V_eff / τ) * S) := by
            dsimp [S]; ring
        _ = _ := by rw [hsqrt_τ]
    · have h1n : (1 : ℝ) / (n : ℝ) ≤ V_eff / τ :=
        (div_le_div_iff₀ hn_real (by dsimp [τ]; positivity)).mpr
          (by dsimp only [S, τ] at hτ_le ⊢; rw [mul_comm V_eff]; linarith [hτ_le])
      have hVτ_le : 3 * totalVariation 1 θstar / τ ≤ 3 * V_eff / τ := by gcongr
      have hinv' : ∑ i : Fin n, (1 : ℝ) / ((pieceOf P_part i).card : ℝ) ^ 2 ≤ 4 * V_eff / τ :=
        hinv.trans (by linarith [show 3 * V_eff / τ + V_eff / τ = 4 * V_eff / τ by ring])
      have hlam_sq := pow_le_pow_left₀ (le_trans (by positivity) hlo) hhi 2
      calc lam ^ 2 * ∑ i : Fin n, (1 : ℝ) / ((pieceOf P_part i).card : ℝ) ^ 2
          ≤ (c_hi * lam_star) ^ 2 * (4 * V_eff / τ) :=
            mul_le_mul hlam_sq hinv' (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = 4 * c_hi ^ 2 * (lam_star ^ 2 * (V_eff / τ)) := by rw [mul_pow]; ring
        _ = 4 * c_hi ^ 2 * (((n : ℝ) * V_eff ^ 2) ^ ((1 : ℝ) / (2 * (1 : ℕ) + 1)) *
              S ^ ((2 * (1 : ℕ) : ℝ) / (2 * (1 : ℕ) + 1)) / Real.log (n : ℝ)) := by rw [hlam_τ]
        _ ≤ 4 * c_hi ^ 2 * (((n : ℝ) * V_eff ^ 2) ^ ((1 : ℝ) / (2 * (1 : ℕ) + 1)) *
              S ^ ((2 * (1 : ℕ) : ℝ) / (2 * (1 : ℕ) + 1)) / Real.log 2) := by
            gcongr; exact_mod_cast hn
        _ = _ := by dsimp only [V_eff, S]; ring
  · obtain ⟨Cs2, hCs2, hsum2⟩ := sum_inv_card_rdpPartition_two
    refine slow_rdp_part_bound (le_refl 2) hc hc_lo hCs2.le fun {n} hn θstar {δ} hδ0 hδ1 ↦
      (hsum2 hn θstar hδ0 hδ1).trans_eq ?_
    rw [Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]; ring
  · obtain ⟨Csr, hCsr, hsumr⟩ := sum_inv_card_rdpPartition_ge_three hr3
    refine slow_rdp_part_bound (by omega : 2 ≤ r) hc hc_lo (div_nonneg hCsr.le hlog2_pos.le)
      fun {n} hn θstar {δ} hδ0 hδ1 ↦ ?_
    have h1_le : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast hn))
    exact ((hsumr (by omega) θstar hδ0 hδ1).trans (le_mul_of_one_le_right (by positivity) h1_le)
      ).trans_eq (by rw [show -(2 / (r : ℝ)) = -(2 : ℝ) / (r : ℝ) by ring]; ring)

/-- Floored Slow Rate Theorem (`thm:slow` without lower-bound hypothesis on `V`): holds for all
`r ≥ 1`, `n ≥ 2`, `σ ≥ 0`, and all `θstar` using `V_eff = max (totalVariation r θstar)
(σ * log n / √n)`. -/
theorem thm_slow_floored {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) :
    ∃ C_lam > 0, ∃ C_mse > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ (θstar : EuclideanSpace ℝ (Fin n)),
        let V_eff := max (totalVariation r θstar) (σ * Real.log (n : ℝ) / Real.sqrt (n : ℝ))
        let lam := C_lam * (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) * V_eff ^ (-(1 : ℝ) / (2 * r + 1)) *
          σ ^ (1 + 1 / (2 * r + 1 : ℝ)) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ))
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ}, iIndepFun eps P →
          (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
          1 - (n : ℝ) ^ (-c) ≤ P.real {ω | ∀ θhat : EuclideanSpace ℝ (Fin n),
            IsMinmaxTrendFilter (r - 1) lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
            (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤
              C_mse * (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) * V_eff ^ ((2 : ℝ) / (2 * r + 1)) *
                (σ ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1))} := by
  obtain ⟨C_mse, hC_mse, hcore⟩ := thm_slow_core hr hc one_pos one_pos
  exact ⟨1, one_pos, C_mse, hC_mse, fun {n} hn {σ} hσ θstar {Ω} _ {P} {eps} hindep hsub ↦
    hcore hn hσ θstar (lam := _) (le_of_eq (by dsimp [slowLamStar]; ring))
      (le_of_eq (by dsimp [slowLamStar]; ring)) hindep hsub⟩

/-- Repaired Slow Rate Theorem (`thm:slow`): under the floor
`c_floor * σ * log n / √n ≤ totalVariation r θstar` (`c_floor > 0`), Minmax Trend Filtering of
order `r - 1` achieves the slow minimax rate with probability at least `1 - n^(-c)`. -/
theorem thm_slow_repaired {r : ℕ} (hr : 1 ≤ r) {c c_floor : ℝ} (hc : 0 < c)
    (hc_floor : 0 < c_floor) :
    ∃ C_lam > 0, ∃ C_mse > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ (θstar : EuclideanSpace ℝ (Fin n)), let V := totalVariation r θstar
        c_floor * σ * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ V →
        let lam := C_lam * (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) * V ^ (-(1 : ℝ) / (2 * r + 1)) *
          σ ^ (1 + 1 / (2 * r + 1 : ℝ)) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ))
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ}, iIndepFun eps P →
          (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
          1 - (n : ℝ) ^ (-c) ≤ P.real {ω | ∀ θhat : EuclideanSpace ℝ (Fin n),
            IsMinmaxTrendFilter (r - 1) lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
            (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤
              C_mse * (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) * V ^ ((2 : ℝ) / (2 * r + 1)) *
                (σ ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1))} := by
  let M : ℝ := max 1 (1 / c_floor); have hM1 : 1 ≤ M := le_max_left _ _
  have hc_hi : 0 < M ^ ((1 : ℝ) / (2 * r + 1)) := by positivity
  obtain ⟨C_core, hC_core, hcore⟩ := thm_slow_core hr hc one_pos hc_hi
  refine ⟨1, one_pos, M ^ ((2 : ℝ) / (2 * r + 1)) * C_core, by positivity,
    fun {n} hn {σ} hσ θstar hfl {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let V := totalVariation r θstar; let V_eff := slowVeff r n σ θstar
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · refine rpow_neg_le_measureReal_of_ae c ?_
    filter_upwards [ae_zero_of_subgaussian_zero hsub] with ω hω θhat hhat
    have hlam0 : (1 : ℝ) * (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) * V ^ (-(1 : ℝ) / (2 * r + 1)) *
        (0 : ℝ) ^ (1 + 1 / (2 * r + 1 : ℝ)) *
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ)) = 0 := by
      rw [Real.zero_rpow (by positivity)]; ring
    rw [hω, add_zero, hlam0, isMinmaxTrendFilter_zero_iff] at hhat
    rw [hhat, Finset.sum_eq_zero (fun _ _ ↦ by simp), mul_zero]
    have := totalVariation_nonneg r θstar; positivity
  · have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hV_pos : 0 < V := lt_of_lt_of_le
      (by positivity : 0 < c_floor * σ * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) hfl
    have hV_le : V ≤ V_eff := le_max_left _ _
    have hVeff_le : V_eff ≤ M * V := max_le (le_mul_of_one_le_left hV_pos.le hM1) (by
      have h1 : σ * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ (1 / c_floor) * V := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_floor]
        linarith [show σ * Real.log (n : ℝ) / Real.sqrt (n : ℝ) * c_floor =
          c_floor * σ * Real.log (n : ℝ) / Real.sqrt (n : ℝ) by ring, hfl]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hV_pos.le))
    have hneg_exp : -(1 : ℝ) / (2 * r + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    let K := (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) * σ ^ (1 + 1 / (2 * r + 1 : ℝ)) *
      (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ))
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    have hlam_lo : 1 * slowLamStar r n σ V_eff ≤ 1 * (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) *
        V ^ (-(1 : ℝ) / (2 * r + 1)) * σ ^ (1 + 1 / (2 * r + 1 : ℝ)) *
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ)) :=
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hV_pos hV_le hneg_exp)
        hK_nn).trans_eq' (by dsimp [K]; ring)).trans_eq (by dsimp [K]; ring)
    have hlam_hi : 1 * (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) * V ^ (-(1 : ℝ) / (2 * r + 1)) *
        σ ^ (1 + 1 / (2 * r + 1 : ℝ)) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ)) ≤
        M ^ ((1 : ℝ) / (2 * r + 1)) * slowLamStar r n σ V_eff := by
      have h1 := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hV_pos hV_le) hVeff_le hneg_exp
      rw [Real.mul_rpow (by positivity) hV_pos.le,
        show M ^ (-(1 : ℝ) / (2 * r + 1)) = (M ^ ((1 : ℝ) / (2 * r + 1)))⁻¹ by
          rw [show -(1 : ℝ) / (2 * r + 1) = -((1 : ℝ) / (2 * r + 1)) by ring,
            Real.rpow_neg (by positivity)]] at h1
      have hVr : V ^ (-(1 : ℝ) / (2 * r + 1)) ≤
          M ^ ((1 : ℝ) / (2 * r + 1)) * V_eff ^ (-(1 : ℝ) / (2 * r + 1)) := by
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ M ^ ((1 : ℝ) / (2 * r + 1)))
        rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h2
      exact ((mul_le_mul_of_nonneg_left hVr hK_nn).trans_eq' (by dsimp [K]; ring)).trans_eq
        (by dsimp [K]; ring)
    refine (hcore hn hσ θstar hlam_lo hlam_hi hindep hsub).trans
      (measureReal_mono (fun ω hω θhat hhat ↦ (hω θhat hhat).trans ?_) (measure_ne_top P _))
    have hVeff_rpow : V_eff ^ ((2 : ℝ) / (2 * r + 1)) ≤
        M ^ ((2 : ℝ) / (2 * r + 1)) * V ^ ((2 : ℝ) / (2 * r + 1)) :=
      (Real.rpow_le_rpow (by positivity) hVeff_le (by positivity)).trans_eq
        (Real.mul_rpow (by positivity) hV_pos.le)
    calc C_core * (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) * V_eff ^ ((2 : ℝ) / (2 * r + 1)) *
          (σ ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1))
        ≤ C_core * (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) * (M ^ ((2 : ℝ) / (2 * r + 1)) *
            V ^ ((2 : ℝ) / (2 * r + 1))) *
            (σ ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1)) := by gcongr
      _ = _ := by ring

end SlowRate

end Papers.arxiv_2410_03041

end
