module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Benjamin Gunby,
   Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte, "On Off-Diagonal Hypergraph Ramsey
   Numbers", arXiv:2404.02021, https://arxiv.org/abs/2404.02021, DOI:
   https://doi.org/10.1093/imrn/rnaf122. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02021.SteppingUpBase
public import Papers.arxiv_2404_02021.SteppingUpRed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear Triple Systems with Superpolynomial Off-Diagonal Ramsey Numbers

This module completes the stepping-up argument of Conlon, Fox, Gunby, He, Mubayi, Suk, and
Verstraëte (`arXiv:2404.02021`, `main.tex:137-143, 816-820`), importing `SteppingUpBase` and
`SteppingUpRed` and using only standard Lean axioms:

- **Theorem 1.4**: `exists_linear_ramsey3_Kn3_gt` proves that
  for all sufficiently large `k`, there exists a linear $3$-uniform hypergraph `F` on `Fin k`
  such that `r(F, K_n^{(3)}) > 2 ^ (c * (log n) ^ (√k / (128 * log^5 k)))`.
- **Bohman–Frieze–Mubayi Corollary (`main.tex:143`)**: `card_edges_ge_of_not_properColoring`
  and `mul_cube_le_minEdgesChromaticAtLeast_of_nonempty` establish the general lower bound
  `(1 / 2000) * m^3 ≤ m_m(F)`, while `exists_linear_minEdgesChromaticAtLeast_le` and
  `exists_linear_minEdgesChromaticAtLeast_bounds` prove `m_m(F) ≤ m^{3+ε}` for large `m`.
-/

namespace Papers.arxiv_2404_02021

open Finset TauCeti.UniformHypergraph

public section

/-! ### 1. Theorem 1.4 -/

private lemma kn3_embeds_of_le {a b : ℕ} (hab : a ≤ b) {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) :
    (Kn3 b).Embeds H → (Kn3 a).Embeds H := fun h ↦ by
  classical
  rcases embeds_iff.mp h with ⟨φ, hφ⟩
  rcases isEmbed_iff.mp hφ with ⟨hφ_inj, hφ_hom⟩
  have hcast_inj : Function.Injective (Fin.castLE hab) := fun x y hxy ↦
    Fin.ext (Fin.mk.inj hxy)
  refine embeds_iff.mpr ⟨fun i ↦ φ (Fin.castLE hab i),
    isEmbed_iff.mpr ⟨hφ_inj.comp hcast_inj, ?_⟩⟩
  rw [isHom_iff]; intro e he
  rw [mem_edges_complete] at he
  have he_map : e.map (Fin.castLEEmb hab) ∈ (Kn3 b).edges :=
    mem_edges_complete.mpr (by rw [Finset.card_map, he])
  have him := (isHom_iff.mp hφ_hom) _ he_map
  have him_eq : e.image (fun i ↦ φ (Fin.castLE hab i)) = (e.map (Fin.castLEEmb hab)).image φ := by
    ext y; simp only [Finset.mem_image, Finset.mem_map, Fin.coe_castLEEmb]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨Fin.castLE hab i, ⟨i, hi, rfl⟩, h⟩,
      fun ⟨j, ⟨i, hi, hj⟩, h⟩ ↦ ⟨i, hi, hj ▸ h⟩⟩
  rwa [him_eq]

private lemma eventually_four_le_stepExp :
    ∀ᶠ k : ℕ in Filter.atTop,
      (4 : ℝ) ≤ Real.sqrt (k : ℝ) / (64 * (Real.log (k : ℝ)) ^ 5) := by
  have h3 : ∀ᶠ k : ℕ in Filter.atTop, 3 ≤ k := Filter.eventually_ge_atTop 3
  have hr := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).bound
    (by norm_num : 0 < (1 / 4 : ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hr, h3] with k hk hk3
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  rw [Real.norm_of_nonneg hlog_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hkpos.le _)] at hk
  have h5 : (Real.log (k : ℝ)) ^ 5 ≤ (k : ℝ) ^ ((5 : ℝ) / 12) / 1024 := by
    have hpow1 : ((k : ℝ) ^ ((1 : ℝ) / 12)) ^ (5 : ℕ) = (k : ℝ) ^ ((5 : ℝ) / 12) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
    have hpow : ((1 / 4 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 12)) ^ (5 : ℕ) =
        (k : ℝ) ^ ((5 : ℝ) / 12) / 1024 := by
      rw [mul_pow, hpow1]; ring
    exact (pow_le_pow_left₀ hlog_pos.le hk 5).trans_eq hpow
  have h512 : (k : ℝ) ^ ((5 : ℝ) / 12) ≤ Real.sqrt (k : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hrpow_nonneg : 0 ≤ (k : ℝ) ^ ((5 : ℝ) / 12) := Real.rpow_nonneg hkpos.le _
  rw [le_div_iff₀ (by positivity)]
  linarith only [h5, h512, hrpow_nonneg]

private lemma linear_ramsey3_q_bounds {k : ℕ} (hk3 : 3 ≤ k) {α u : ℝ} (hα : 4 ≤ α)
    (hN_exp : Real.exp 2 < u) (hN_log : Real.log u ≤ u ^ ((1 : ℝ) / 8))
    (hM1 : ((2 ^ k : ℝ) + 3) * (4 * α) ≤ u ^ ((1 : ℝ) / 8))
    (hM2 : 8 * α ≤ u ^ ((1 : ℝ) / 8)) (hM5 : (16 : ℝ) ≤ u ^ ((1 : ℝ) / 8)) :
    let q : ℕ := Nat.floor (u / (4 * α * Real.log u))
    2 < u ∧ 2 ^ k < q ∧ 3 ≤ q ∧ 1 < Real.log (q : ℝ) ∧
      (q : ℝ) ≤ u ∧ u ^ ((5 : ℝ) / 8) ≤ (q : ℝ) / Real.log (q : ℝ) ∧
      (q : ℝ) / Real.log (q : ℝ) ≤ u ∧
      ((q - 1 : ℕ) : ℝ) * (2 * α * Real.log u) ≤ u / 2 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp2 : (2 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [hexp1]
  have hu_gt2 : 2 < u := hexp2.trans hN_exp
  have hu_pos : 0 < u := by linarith only [hu_gt2]
  have hu1 : 1 ≤ u := by linarith only [hu_gt2]
  have hlog_u_gt2 : 2 < Real.log u := by
    simpa [Real.log_exp] using Real.log_lt_log (by positivity) hN_exp
  have hden_le : 4 * α * Real.log u ≤ u ^ ((1 : ℝ) / 4) / 2 := by
    have hmul : 4 * α * Real.log u ≤ (u ^ ((1 : ℝ) / 8) / 2) * u ^ ((1 : ℝ) / 8) :=
      mul_le_mul (by linarith only [hM2]) hN_log (by linarith only [hlog_u_gt2]) (by positivity)
    have hadd : u ^ ((1 : ℝ) / 8) * u ^ ((1 : ℝ) / 8) = u ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hu_pos]; norm_num
    rw [div_mul_eq_mul_div, hadd] at hmul
    exact hmul
  let qReal : ℝ := u / (4 * α * Real.log u)
  have hden_pos : 0 < 4 * α * Real.log u := by positivity
  have hden_ge1 : 1 ≤ 4 * α * Real.log u := by nlinarith only [hα, hlog_u_gt2]
  have hqReal_ge : 2 * u ^ ((3 : ℝ) / 4) ≤ qReal := by
    have hu_split : u = u ^ ((3 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hu_pos]; norm_num
    rw [show qReal = u / (4 * α * Real.log u) from rfl, le_div_iff₀ hden_pos]
    calc 2 * u ^ ((3 : ℝ) / 4) * (4 * α * Real.log u)
        ≤ 2 * u ^ ((3 : ℝ) / 4) * (u ^ ((1 : ℝ) / 4) / 2) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = u ^ ((3 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) := by ring
      _ = u := hu_split.symm
  have hu34_ge : u ^ ((1 : ℝ) / 8) ≤ u ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  let q : ℕ := Nat.floor qReal
  have hq_le_qReal : (q : ℝ) ≤ qReal := Nat.floor_le (by positivity)
  have hq_gt_sub : qReal - 1 < (q : ℝ) := Nat.sub_one_lt_floor qReal
  have hq_ge_u34 : u ^ ((3 : ℝ) / 4) < (q : ℝ) := by
    linarith only [hqReal_ge, hq_gt_sub, hu34_ge, hM5]
  have hq_le_u : (q : ℝ) ≤ u :=
    hq_le_qReal.trans (div_le_self hu_pos.le hden_ge1)
  have h2kq : 2 ^ k < q := by
    have h4a : (1 : ℝ) ≤ 4 * α := by linarith only [hα]
    have h1 : (2 ^ k : ℝ) + 3 ≤ u ^ ((1 : ℝ) / 8) :=
      le_trans (le_mul_of_one_le_right (by positivity) h4a) hM1
    have h2 : ((2 ^ k : ℝ) : ℝ) < (q : ℝ) := by linarith only [h1, hu34_ge, hq_ge_u34]
    exact_mod_cast h2
  have hq3 : 3 ≤ q := by
    have h23 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    omega
  have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
    have h3q : Real.exp 1 < (q : ℝ) :=
      lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
        (by exact_mod_cast hq3)
    simpa [Real.log_exp] using Real.log_lt_log (by positivity) h3q
  have hlogq_le : Real.log (q : ℝ) ≤ u ^ ((1 : ℝ) / 8) :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) hq_le_u).trans hN_log
  have hqr_ge : u ^ ((5 : ℝ) / 8) ≤ (q : ℝ) / Real.log (q : ℝ) := by
    rw [le_div_iff₀ (by linarith only [hlogq_gt1])]
    have h58 : u ^ ((5 : ℝ) / 8) * u ^ ((1 : ℝ) / 8) = u ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hu_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hlogq_le (Real.rpow_nonneg hu_pos.le ((5 : ℝ) / 8))
    linarith only [hmul, h58, hq_ge_u34]
  have hqr_le_u : (q : ℝ) / Real.log (q : ℝ) ≤ u :=
    (div_le_self (Nat.cast_nonneg q) hlogq_gt1.le).trans hq_le_u
  have hq1_prod : ((q - 1 : ℕ) : ℝ) * (2 * α * Real.log u) ≤ u / 2 := by
    have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ qReal := by
      have : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
      exact this.trans hq_le_qReal
    have hmul : ((q - 1 : ℕ) : ℝ) * (2 * α * Real.log u) ≤ qReal * (2 * α * Real.log u) :=
      mul_le_mul_of_nonneg_right hq1_le (by positivity)
    have hqeq : qReal * (2 * α * Real.log u) = u / 2 := by
      dsimp [qReal]; field_simp [hden_pos.ne']; ring
    exact hmul.trans_eq hqeq
  exact ⟨hu_gt2, h2kq, hq3, hlogq_gt1, hq_le_u, hqr_ge, hqr_le_u, hq1_prod⟩

private lemma linear_ramsey3_m_bounds {N q : ℕ} {c₁ α u : ℝ} (hc₁ : 0 < c₁) (hα : 4 ≤ α)
    (hu_eq : u = Real.log (N : ℝ)) (hu_gt2 : 2 < u) (hlogq_gt1 : 1 < Real.log (q : ℝ))
    (hqr_ge : u ^ ((5 : ℝ) / 8) ≤ (q : ℝ) / Real.log (q : ℝ))
    (hqr_le_u : (q : ℝ) / Real.log (q : ℝ) ≤ u) (hq_le_u : (q : ℝ) ≤ u)
    (hq1_prod : ((q - 1 : ℕ) : ℝ) * (2 * α * Real.log u) ≤ u / 2)
    (hM3 : 3 / c₁ ≤ u ^ ((1 : ℝ) / 8)) (hM4 : 2 * c₁ ≤ u ^ ((1 : ℝ) / 8)) :
    let m : ℕ := Nat.floor (c₁ * ((q : ℝ) / Real.log (q : ℝ)) ^ α)
    1 ≤ m ∧ u ^ (α / 2) < (m : ℝ) ∧ (m + q - 1).choose (q - 1) + 1 ≤ N := by
  have hu_pos : 0 < u := by linarith only [hu_gt2]
  have hu1 : 1 ≤ u := by linarith only [hu_gt2]
  let m : ℕ := Nat.floor (c₁ * ((q : ℝ) / Real.log (q : ℝ)) ^ α)
  have hpow_ge : u ^ (α / 2) * u ^ (α / 8) ≤ ((q : ℝ) / Real.log (q : ℝ)) ^ α := by
    have h1 : (u ^ ((5 : ℝ) / 8)) ^ α ≤ ((q : ℝ) / Real.log (q : ℝ)) ^ α :=
      Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) hqr_ge (by linarith only [hα])
    have h2 : (u ^ ((5 : ℝ) / 8)) ^ α = u ^ (α / 2) * u ^ (α / 8) := by
      rw [← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos]; ring_nf
    linarith only [h1, h2]
  have hc1_u8 : 3 ≤ c₁ * u ^ (α / 8) := by
    have hle : u ^ ((1 : ℝ) / 8) ≤ u ^ (α / 8) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith only [hα])
    have h3 : 3 ≤ c₁ * u ^ ((1 : ℝ) / 8) := by
      rwa [div_le_iff₀ hc₁, mul_comm] at hM3
    exact h3.trans (mul_le_mul_of_nonneg_left hle hc₁.le)
  have hua2_ge1 : 1 ≤ u ^ (α / 2) := Real.one_le_rpow hu1 (by linarith only [hα])
  have hm_arg_ge : u ^ (α / 2) + 2 ≤ c₁ * ((q : ℝ) / Real.log (q : ℝ)) ^ α := by
    have h1 : c₁ * (u ^ (α / 2) * u ^ (α / 8)) ≤ c₁ * ((q : ℝ) / Real.log (q : ℝ)) ^ α :=
      mul_le_mul_of_nonneg_left hpow_ge hc₁.le
    have h2 : 3 * u ^ (α / 2) ≤ (c₁ * u ^ (α / 8)) * u ^ (α / 2) :=
      mul_le_mul_of_nonneg_right hc1_u8 (by positivity)
    linarith only [h1, h2, hua2_ge1]
  have hm_gt_ua2 : u ^ (α / 2) < (m : ℝ) := by
    have hsub := Nat.sub_one_lt_floor (c₁ * ((q : ℝ) / Real.log (q : ℝ)) ^ α)
    change c₁ * ((q : ℝ) / Real.log (q : ℝ)) ^ α - 1 < (m : ℝ) at hsub
    linarith only [hm_arg_ge, hsub]
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt hua2_ge1 hm_gt_ua2
    exact_mod_cast this.le
  have hm_le_u2a : (m : ℝ) ≤ c₁ * u ^ α := by
    have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := zero_le_one.trans hlogq_gt1.le
    have hqr_nonneg : 0 ≤ (q : ℝ) / Real.log (q : ℝ) :=
      div_nonneg (Nat.cast_nonneg q) hlogq_nonneg
    have hm_le := Nat.floor_le (mul_nonneg hc₁.le (Real.rpow_nonneg hqr_nonneg α))
    have hpow := Real.rpow_le_rpow hqr_nonneg hqr_le_u (by linarith only [hα])
    exact hm_le.trans (mul_le_mul_of_nonneg_left hpow hc₁.le)
  have hqm : q ≤ m := by
    have hua2 : u ≤ u ^ (α / 2) := by
      conv_lhs => rw [← Real.rpow_one u]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith only [hα])
    have : (q : ℝ) < (m : ℝ) := hq_le_u.trans_lt (hua2.trans_lt hm_gt_ua2)
    exact_mod_cast this.le
  have h2m_le : (2 * (m : ℝ)) ≤ u ^ (2 * α) := by
    have h2c : 2 * (m : ℝ) ≤ (2 * c₁) * u ^ α := by linarith only [hm_le_u2a]
    have hu_split : u ^ (2 * α) = u ^ α * u ^ α := by
      rw [← Real.rpow_add hu_pos]; ring_nf
    have hle : u ^ ((1 : ℝ) / 8) ≤ u ^ α :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith only [hα])
    have hpos_ua : 0 ≤ u ^ α := Real.rpow_nonneg hu_pos.le _
    calc 2 * (m : ℝ) ≤ (2 * c₁) * u ^ α := h2c
      _ ≤ u ^ ((1 : ℝ) / 8) * u ^ α := mul_le_mul_of_nonneg_right hM4 hpos_ua
      _ ≤ u ^ α * u ^ α := mul_le_mul_of_nonneg_right hle hpos_ua
      _ = u ^ (2 * α) := hu_split.symm
  have hchoose_le : (((m + q - 1).choose (q - 1) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have hnat : (m + q - 1).choose (q - 1) ≤ (2 * m) ^ (q - 1) :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
    have hreal : (((m + q - 1).choose (q - 1) : ℕ) : ℝ) ≤ (u ^ (2 * α)) ^ (q - 1) := by
      have h1 : (((m + q - 1).choose (q - 1) : ℕ) : ℝ) ≤ (2 * (m : ℝ)) ^ (q - 1) := by
        exact_mod_cast hnat
      exact h1.trans (pow_le_pow_left₀ (by positivity) h2m_le _)
    have hlog_pow : Real.log ((u ^ (2 * α)) ^ (q - 1)) ≤ u / 2 := by
      rw [Real.log_pow, Real.log_rpow hu_pos]
      exact hq1_prod
    have hexp_half : (u ^ (2 * α)) ^ (q - 1) ≤ Real.exp (u / 2) := by
      rw [← Real.exp_log (pow_pos (Real.rpow_pos_of_pos hu_pos _) _)]
      exact Real.exp_le_exp.mpr hlog_pow
    have hexp_u : Real.exp (u / 2) + 1 ≤ (N : ℝ) := by
      have hhalf2 : (2 : ℝ) < Real.exp (u / 2) :=
        (lt_trans (by norm_num) Real.exp_one_gt_d9).trans
          (Real.exp_lt_exp.mpr (by linarith only [hu_gt2]))
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        by_contra h0; push Not at h0
        have hN0 : N = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg N)
        subst hN0; rw [hu_eq, Nat.cast_zero, Real.log_zero] at hu_pos
        exact lt_irrefl 0 hu_pos
      have hsq : Real.exp (u / 2) * Real.exp (u / 2) = (N : ℝ) := by
        rw [← Real.exp_add, show u / 2 + u / 2 = u by ring, hu_eq, Real.exp_log hN_pos]
      calc Real.exp (u / 2) + 1 ≤ Real.exp (u / 2) + Real.exp (u / 2) := by linarith only [hhalf2]
        _ = 2 * Real.exp (u / 2) := by ring
        _ ≤ Real.exp (u / 2) * Real.exp (u / 2) :=
          mul_le_mul_of_nonneg_right hhalf2.le (by positivity)
        _ = (N : ℝ) := hsq
    push_cast
    linarith only [hreal, hexp_half, hexp_u]
  exact ⟨hm1, hm_gt_ua2, by exact_mod_cast hchoose_le⟩

private lemma ramsey3_gt_of_steppingUp_params {k m q N : ℕ} {α u : ℝ}
    (hm1 : 1 ≤ m) (hq2 : 2 ≤ q) (hchoose_nat : (m + q - 1).choose (q - 1) + 1 ≤ N)
    (hm_gt_ua2 : u ^ (α / 2) < (m : ℝ))
    (hα_half : α / 2 = Real.sqrt (k : ℝ) / (128 * (Real.log (k : ℝ)) ^ 5))
    (F : TauCeti.UniformHypergraph 3 (Fin k))
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hno_red : ¬ F.Embeds ((Kn3 (2 ^ m)).colorClass (steppingUpColoring G) false))
    (hG_indep : ∀ I : Finset (Fin m), G.IsIndepSet (I : Set (Fin m)) → #I < q) :
    (2 : ℝ) ^ (1 * u ^ (Real.sqrt (k : ℝ) / (128 * (Real.log (k : ℝ)) ^ 5))) <
      (ramsey3 F (Kn3 N) : ℝ) := by
  have hno_blue : ¬ (Kn3 N).Embeds ((Kn3 (2 ^ m)).colorClass (steppingUpColoring G) true) :=
    fun hEmb ↦ not_embeds_blue_clique_steppingUpColoring_succ hm1 hq2 G hG_indep
      (kn3_embeds_of_le hchoose_nat _ hEmb)
  have hramsey_gt : 2 ^ m < ramsey3 F (Kn3 N) := by
    by_contra hle; push Not at hle
    have hr := (edgeRamseyNumber₂_le_iff).mp hle
    rcases (isEdgeRamsey₂_iff).mp hr (steppingUpColoring G) with hred | hblue
    · exact hno_red hred
    · exact hno_blue hblue
  have hpow_lt : (2 : ℝ) ^ (1 * u ^ (α / 2)) < ((2 ^ m : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) * u ^ (α / 2) < (m : ℝ) := by linarith only [hm_gt_ua2]
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
    simpa [Real.rpow_natCast] using hlt
  have hramsey_real : ((2 ^ m : ℕ) : ℝ) < (ramsey3 F (Kn3 N) : ℝ) := by exact_mod_cast hramsey_gt
  rw [hα_half] at hpow_lt
  exact hpow_lt.trans hramsey_real

private lemma exists_linear_ramsey3_with_exp_gt :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (2 : ℝ) ≤ Real.sqrt (k : ℝ) / (128 * (Real.log (k : ℝ)) ^ 5) ∧
      ∃ F : TauCeti.UniformHypergraph 3 (Fin k),
        F.IsLinear ∧
        ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
          (2 : ℝ) ^ (c * (Real.log (n : ℝ)) ^
            (Real.sqrt (k : ℝ) / (128 * (Real.log (k : ℝ)) ^ 5))) <
            (ramsey3 F (Kn3 n) : ℝ) := by
  obtain ⟨k₁, hk₁⟩ := exists_pseudorandom_linear_triple_system
  obtain ⟨k₂, hk₂⟩ := not_embeds_red_steppingUpColoring
  obtain ⟨k₃, hk₃⟩ := Filter.eventually_atTop.mp eventually_four_le_stepExp
  refine ⟨max (max k₁ k₂) (max k₃ 3), fun k hk ↦ ?_⟩
  have hk_1 : k₁ ≤ k := by omega
  have hk_2 : k₂ ≤ k := by omega
  have hk_3 : k₃ ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  let α : ℝ := Real.sqrt (k : ℝ) / (64 * (Real.log (k : ℝ)) ^ 5)
  have hα : 4 ≤ α := hk₃ k hk_3
  have hα2 : (2 : ℝ) ≤ Real.sqrt (k : ℝ) / (128 * (Real.log (k : ℝ)) ^ 5) := by
    have heq : Real.sqrt (k : ℝ) / (128 * (Real.log (k : ℝ)) ^ 5) = α / 2 := by
      dsimp [α]; ring
    linarith only [hα, heq]
  refine ⟨hα2, ?_⟩
  obtain ⟨F, hF⟩ := hk₁ k hk_1
  have hFlin : F.IsLinear := ((isPseudorandomLinearTripleSystem_iff k F).mp hF).1
  obtain ⟨c₁, hc₁, hG_ex⟩ := exists_sparse_high_clique_graph k hk3
  refine ⟨F, hFlin, 1, one_pos, ?_⟩
  have hu_tend : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_exp : ∀ᶠ N : ℕ in Filter.atTop, Real.exp 2 < Real.log (N : ℝ) :=
    hu_tend.eventually (Filter.eventually_gt_atTop (Real.exp 2))
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop,
      Real.log (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 8) := by
    have hr := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound one_pos
    filter_upwards [hu_tend.eventually hr, hev_exp] with N hN hN2
    have hu1 : 1 ≤ Real.log (N : ℝ) := by
      linarith only [hN2, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.norm_of_nonneg (Real.log_nonneg hu1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith only [hu1]) _)] at hN
    linarith only [hN]
  let M : ℝ := max (max (((2 ^ k : ℝ) + 3) * (4 * α)) (8 * α))
    (max (3 / c₁) (max (2 * c₁) 16))
  have hev_M : ∀ᶠ N : ℕ in Filter.atTop, M ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 8) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hu_tend).eventually
      (Filter.eventually_ge_atTop M)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hev_exp.and (hev_log.and hev_M))
  refine ⟨n₀, fun N hN ↦ ?_⟩
  obtain ⟨hN_exp, hN_log, hN_M⟩ := hn₀ N hN
  set u : ℝ := Real.log (N : ℝ)
  have hM1 : (((2 ^ k : ℝ) + 3) * (4 * α)) ≤ u ^ ((1 : ℝ) / 8) :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN_M
  have hM2 : 8 * α ≤ u ^ ((1 : ℝ) / 8) :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN_M
  have hM3 : 3 / c₁ ≤ u ^ ((1 : ℝ) / 8) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN_M
  have hM4 : 2 * c₁ ≤ u ^ ((1 : ℝ) / 8) :=
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans hN_M
  have hM5 : (16 : ℝ) ≤ u ^ ((1 : ℝ) / 8) :=
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)).trans hN_M
  obtain ⟨hu_gt2, h2kq, hq3, hlogq_gt1, hq_le_u, hqr_ge, hqr_le_u, hq1_prod⟩ :=
    linear_ramsey3_q_bounds hk3 hα hN_exp hN_log hM1 hM2 hM5
  set q : ℕ := Nat.floor (u / (4 * α * Real.log u))
  obtain ⟨G, instG, hG_indep, hG_sparse⟩ := hG_ex q h2kq
  let _ : DecidableRel G.Adj := instG
  obtain ⟨hm1, hm_gt_ua2, hchoose_nat⟩ :=
    linear_ramsey3_m_bounds hc₁ hα rfl hu_gt2 hlogq_gt1 hqr_ge hqr_le_u hq_le_u hq1_prod hM3 hM4
  have hα_half : α / 2 = Real.sqrt (k : ℝ) / (128 * (Real.log (k : ℝ)) ^ 5) := by
    dsimp [α]; ring
  exact ramsey3_gt_of_steppingUp_params hm1 (by omega) hchoose_nat hm_gt_ua2 hα_half F G
    (hk₂ k hk_2 _ F G hF hG_sparse) hG_indep

/-- **Theorem 1.4**: for all sufficiently large `k`, there exists a
linear $3$-uniform hypergraph `F` on `Fin k` such that
`r(F, K_n^{(3)}) > 2 ^ (c * (log n) ^ (√k / (128 * log^5 k)))` for some `c > 0` and all
sufficiently large `n`. -/
theorem exists_linear_ramsey3_Kn3_gt :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ F : TauCeti.UniformHypergraph 3 (Fin k),
      F.IsLinear ∧
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (2 : ℝ) ^ (c * (Real.log (n : ℝ)) ^
          (Real.sqrt (k : ℝ) / (128 * (Real.log (k : ℝ)) ^ 5))) <
          (ramsey3 F (Kn3 n) : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := exists_linear_ramsey3_with_exp_gt
  exact ⟨k₀, fun k hk ↦ (hk₀ k hk).2⟩

/-! ### 2. Bohman–Frieze–Mubayi Corollary (`main.tex:143`) -/

private lemma exists_vertex_cover_card_le {N : ℕ} (E : Finset (Finset (Fin N)))
    (hE : ∀ e ∈ E, e.Nonempty) :
    ∃ C : Finset (Fin N), #C ≤ #E ∧ ∀ e ∈ E, ¬ (e ⊆ Finset.univ \ C) := by
  classical
  induction E using Finset.induction with
  | empty => exact ⟨∅, by simp, fun _ h ↦ by simp at h⟩
  | @insert a E ha ih =>
    obtain ⟨C, hC_card, hC_cov⟩ := ih fun e he ↦ hE e (Finset.mem_insert_of_mem he)
    obtain ⟨v, hv⟩ := hE a (Finset.mem_insert_self a E)
    refine ⟨insert v C, (Finset.card_insert_le v C).trans (by
      rw [Finset.card_insert_of_notMem ha]; omega), fun e he hsub ↦ ?_⟩
    rcases Finset.mem_insert.mp he with rfl | heE
    · have := hsub hv; simp at this
    · exact hC_cov e heE fun x hx ↦ by
        have := hsub hx; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          true_and, not_or] at this
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, this.2⟩

private lemma exists_coloring_induce_le {N f : ℕ} (hf : 1 ≤ f)
    (H : TauCeti.UniformHypergraph 3 (Fin N)) (hH_edges : #H.edges = f)
    (S : Finset (Fin N)) (hS_le : #S ≤ 6 * f) :
    let L : ℝ := (6 * (f : ℝ)) ^ ((1 : ℝ) / 3)
    let A : ℝ := (12 / (5 : ℝ)) * Real.sqrt (6 * (f : ℝ))
    ∃ (t : ℕ) (col : Fin N → ℕ),
      (∀ x ∈ S, col x < t) ∧
      (∀ e ∈ H.edges, e ⊆ S → ∃ u ∈ e, ∃ v ∈ e, col u ≠ col v) ∧
      (t : ℝ) ≤ if (#S : ℝ) ≤
        L then (#S : ℝ) else L + 1 + A * (1 / Real.sqrt L - 1 / Real.sqrt (#S)) := by
  classical
  let L : ℝ := (6 * (f : ℝ)) ^ ((1 : ℝ) / 3)
  let A : ℝ := (12 / (5 : ℝ)) * Real.sqrt (6 * (f : ℝ))
  have hf_real : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hf_pos : (0 : ℝ) < (f : ℝ) := by linarith only [hf_real]
  have h6f_gt1 : 1 < 6 * (f : ℝ) := by linarith only [hf_real]
  have hL_gt1 : 1 < L := Real.one_lt_rpow h6f_gt1 (by norm_num)
  have hL_pos : 0 < L := by linarith only [hL_gt1]
  have hA_pos : 0 < A := by positivity
  suffices h : ∀ (n : ℕ) (S : Finset (Fin N)), #S = n → n ≤ 6 * f →
      ∃ (t : ℕ) (col : Fin N → ℕ),
        (∀ x ∈ S, col x < t) ∧
        (∀ e ∈ H.edges, e ⊆ S → ∃ u ∈ e, ∃ v ∈ e, col u ≠ col v) ∧
        (t : ℝ) ≤ if (n : ℝ) ≤ L then (n : ℝ)
          else L + 1 + A * (1 / Real.sqrt L - 1 / Real.sqrt n) from
    h #S S rfl hS_le
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSn hn_le
    by_cases hleL : (n : ℝ) ≤ L
    · let emb := S.orderIsoOfFin hSn
      refine ⟨n, fun x ↦ if hx : x ∈ S then (emb.symm ⟨x, hx⟩).1 else 0, fun x hx ↦ ?_,
        fun e heF heS ↦ ?_, ?_⟩
      · simp only [hx, ↓reduceDIte]; exact (emb.symm ⟨x, hx⟩).2
      · obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ e, ∃ q ∈ e, p ≠ q := by
          have he3 : #e = 3 := H.edge_card e heF
          have hne : e.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨p, hp⟩ := hne
          have h2 : 2 ≤ #(e.erase p) := by rw [Finset.card_erase_of_mem hp, he3]
          obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < #(e.erase p))
          exact ⟨p, hp, q, Finset.mem_of_mem_erase hq, (Finset.mem_erase.mp hq).1.symm⟩
        refine ⟨p, hp, q, hq, ?_⟩
        simp only [heS hp, heS hq, ↓reduceDIte]
        intro heq
        have hsub : emb.symm ⟨p, heS hp⟩ = emb.symm ⟨q, heS hq⟩ := Fin.ext heq
        exact hpq (Subtype.ext_iff.mp (emb.symm.injective hsub))
      · simp only [hleL, ↓reduceIte, le_rfl]
    · have hn_gt_L : L < (n : ℝ) := lt_of_not_ge hleL
      have hn_pos_real : (0 : ℝ) < (n : ℝ) := lt_trans hL_pos hn_gt_L
      have hn_pos : 0 < n := by exact_mod_cast hn_pos_real
      let HS : TauCeti.UniformHypergraph 3 S := {
        edges := Finset.univ.filter fun e : Finset S ↦
          e.map (Function.Embedding.subtype _) ∈ H.edges
        edge_card := fun e he ↦ by
          have := H.edge_card _ (Finset.mem_filter.mp he).2
          simpa [Finset.card_map] using this
      }
      have hHS_edges : #HS.edges ≤ f := by
        rw [← hH_edges]
        refine Finset.card_le_card_of_injOn (fun e ↦ e.map (Function.Embedding.subtype _))
          (fun e he ↦ by simpa [HS] using (Finset.mem_filter.mp he).2)
          (fun e₁ _ e₂ _ h ↦ Finset.map_injective _ h)
      let q : ℝ := Real.sqrt ((n : ℝ) / (6 * (f : ℝ)))
      have hq0 : 0 ≤ q := Real.sqrt_nonneg _
      have hq1 : q ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
        rw [one_pow, div_le_one (by positivity)]; exact_mod_cast hn_le⟩
      obtain ⟨I_sub, hI_indep, hI_card⟩ :=
        HS.exists_isStrongIndep_card_ge (by norm_num : 1 ≤ 3) hq0 hq1
      let I : Finset (Fin N) := I_sub.map (Function.Embedding.subtype _)
      have hI_sub_S : I ⊆ S := fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.2
      have hI_strong : H.IsStrongIndep I := by
        rw [isStrongIndep_iff]; intro e heH heI
        let eS : Finset S := e.attach.image fun x ↦ ⟨x.1, hI_sub_S (heI x.2)⟩
        have heS_map : eS.map (Function.Embedding.subtype _) = e := by
          ext x
          simp only [eS, Finset.mem_map, Finset.mem_image, Finset.mem_attach,
            Function.Embedding.coe_subtype, true_and]
          constructor
          · rintro ⟨⟨a, _⟩, ⟨⟨y, hy⟩, h1⟩, rfl⟩
            have hy' : y = a := congrArg Subtype.val h1
            exact hy' ▸ hy
          · intro hx; exact ⟨⟨x, hI_sub_S (heI hx)⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
        have heS_in : eS ∈ HS.edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS_map ▸ heH⟩
        have heS_sub : eS ⊆ I_sub := fun a ha ↦ by
          rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
          have hxI : x.1 ∈ I := heI x.2
          rcases Finset.mem_map.mp hxI with ⟨b, hb, hbx⟩
          have : b = ⟨x.1, hI_sub_S (heI x.2)⟩ := Subtype.ext hbx
          exact this ▸ hb
        exact (isStrongIndep_iff.mp hI_indep) eS heS_in heS_sub
      have hq_sq : q ^ 2 = (n : ℝ) / (6 * (f : ℝ)) := Real.sq_sqrt (by positivity)
      have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
      have hI_lb : (5 / 6 : ℝ) * q * (n : ℝ) ≤ (#I : ℝ) := by
        have hcard_eq : (#I : ℝ) = (#I_sub : ℝ) := by rw [Finset.card_map]
        have hHS_real : (#HS.edges : ℝ) ≤ (f : ℝ) := by exact_mod_cast hHS_edges
        have hFintype : (Fintype.card S : ℝ) = (n : ℝ) := by simp [hSn]
        rw [hcard_eq]
        rw [hFintype] at hI_card
        have h3 : q ^ 3 * (#HS.edges : ℝ) ≤ q ^ 3 * (f : ℝ) :=
          mul_le_mul_of_nonneg_left hHS_real (pow_nonneg hq0 3)
        have hq3f : q ^ 3 * (f : ℝ) = (1 / 6 : ℝ) * q * (n : ℝ) := by
          calc q ^ 3 * (f : ℝ) = q ^ 2 * q * (f : ℝ) := by ring
            _ = ((n : ℝ) / (6 * (f : ℝ))) * q * (f : ℝ) := by rw [hq_sq]
            _ = (1 / 6 : ℝ) * q * (n : ℝ) := by field_simp [hf_pos.ne']
        linarith only [hI_card, h3, hq3f]
      have hI_pos : 0 < #I := by
        have : (0 : ℝ) < (#I : ℝ) := lt_of_lt_of_le (by positivity) hI_lb
        exact_mod_cast this
      let S' := S \ I
      have hS'_card : #S' = n - #I := by
        rw [Finset.card_sdiff_of_subset hI_sub_S, hSn]
      have hlt_n : n - #I < n := Nat.sub_lt hn_pos hI_pos
      have hS'_le : n - #I ≤ 6 * f := (Nat.sub_le n #I).trans hn_le
      obtain ⟨t', col', hcol'_lt, hcol'_prop, ht'_le⟩ := ih (n - #I) hlt_n S' hS'_card hS'_le
      refine ⟨t' + 1, fun x ↦ if x ∈ I then t' else col' x, fun x hx ↦ ?_,
        fun e heF heS ↦ ?_, ?_⟩
      · by_cases hxI : x ∈ I
        · simp only [hxI, ↓reduceIte]; omega
        · simp only [hxI, ↓reduceIte]
          exact (hcol'_lt x (Finset.mem_sdiff.mpr ⟨hx, hxI⟩)).trans (Nat.lt_succ_self t')
      · by_cases heI : ∃ v ∈ e, v ∈ I
        · rcases heI with ⟨v, hv, hvI⟩
          have hnot_sub : ¬ (e ⊆ I) := (isStrongIndep_iff.mp hI_strong) e heF
          rw [Finset.not_subset] at hnot_sub
          rcases hnot_sub with ⟨u, hu, huI⟩
          refine ⟨u, hu, v, hv, ?_⟩
          simp only [huI, hvI, ↓reduceIte]
          exact (hcol'_lt u (Finset.mem_sdiff.mpr ⟨heS hu, huI⟩)).ne
        · push Not at heI
          have heS' : e ⊆ S' := fun x hx ↦ Finset.mem_sdiff.mpr ⟨heS hx, heI x hx⟩
          obtain ⟨u, hu, v, hv, huv⟩ := hcol'_prop e heF heS'
          refine ⟨u, hu, v, hv, ?_⟩
          simp only [heI u hu, heI v hv, ↓reduceIte]
          exact huv
      · have hn'_eq : ((n - #I : ℕ) : ℝ) = (n : ℝ) - (#I : ℝ) := by
          have : #I ≤ n := hSn ▸ Finset.card_le_card hI_sub_S
          push_cast [this]; rfl
        have hsqrt_n_gt : Real.sqrt L < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt hL_pos.le hn_gt_L
        have hsq_pos1 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos_real
        have hsq_L_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
        by_cases hn'L : ((n - #I : ℕ) : ℝ) ≤ L
        · simp only [hn'L, ↓reduceIte] at ht'_le
          simp only [hleL, ↓reduceIte]
          have hrem_pos : 0 < 1 / Real.sqrt L - 1 / Real.sqrt (n : ℝ) :=
            _root_.sub_pos.mpr (div_lt_div_of_pos_left one_pos hsq_L_pos hsqrt_n_gt)
          have hA_nonneg : 0 ≤ A * (1 / Real.sqrt L - 1 / Real.sqrt (n : ℝ)) :=
            mul_nonneg hA_pos.le hrem_pos.le
          push_cast; linarith only [ht'_le, hn'L, hA_nonneg]
        · simp only [hn'L, ↓reduceIte] at ht'_le
          simp only [hleL, ↓reduceIte]
          have hn'_gt_L : L < ((n - #I : ℕ) : ℝ) := lt_of_not_ge hn'L
          have hn'_pos : 0 < ((n - #I : ℕ) : ℝ) := lt_trans hL_pos hn'_gt_L
          have hn'_le_n : ((n - #I : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n #I
          have hsq_le : Real.sqrt ((n - #I : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
            Real.sqrt_le_sqrt hn'_le_n
          have hsq_pos2 : 0 < Real.sqrt ((n - #I : ℕ) : ℝ) := Real.sqrt_pos.mpr hn'_pos
          have hdiff : 1 / Real.sqrt ((n - #I : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
              (#I : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt ((n - #I : ℕ) : ℝ) *
                (Real.sqrt (n : ℝ) + Real.sqrt ((n - #I : ℕ) : ℝ))) := by
            have hsq1 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos_real.le
            have hsq2 : Real.sqrt ((n - #I : ℕ) : ℝ) ^ 2 = ((n - #I : ℕ) : ℝ) :=
              Real.sq_sqrt hn'_pos.le
            field_simp [hsq_pos1.ne', hsq_pos2.ne']
            calc (Real.sqrt (n : ℝ) - Real.sqrt ((n - #I : ℕ) : ℝ)) *
                  (Real.sqrt (n : ℝ) + Real.sqrt ((n - #I : ℕ) : ℝ))
                = Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - #I : ℕ) : ℝ) ^ 2 := by ring
              _ = (n : ℝ) - ((n - #I : ℕ) : ℝ) := by rw [hsq1, hsq2]
              _ = (#I : ℝ) := by rw [hn'_eq]; ring
          have hdenom_le : Real.sqrt (n : ℝ) * Real.sqrt ((n - #I : ℕ) : ℝ) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - #I : ℕ) : ℝ)) ≤
              2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
            have h1 : Real.sqrt (n : ℝ) * Real.sqrt ((n - #I : ℕ) : ℝ) ≤ (n : ℝ) := by
              calc Real.sqrt (n : ℝ) * Real.sqrt ((n - #I : ℕ) : ℝ)
                  ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                    mul_le_mul_of_nonneg_left hsq_le hsq_pos1.le
                _ = (n : ℝ) := Real.mul_self_sqrt hn_pos_real.le
            have h2 : Real.sqrt (n : ℝ) + Real.sqrt ((n - #I : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
              linarith only [hsq_le]
            calc Real.sqrt (n : ℝ) * Real.sqrt ((n - #I : ℕ) : ℝ) *
                  (Real.sqrt (n : ℝ) + Real.sqrt ((n - #I : ℕ) : ℝ))
                ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
                  mul_le_mul h1 h2 (by positivity) hn_pos_real.le
              _ = 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          have hstep : 1 ≤ A * (1 / Real.sqrt ((n - #I : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
            rw [hdiff]
            have hfrac : (#I : ℝ) / (2 * ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
                (#I : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt ((n - #I : ℕ) : ℝ) *
                  (Real.sqrt (n : ℝ) + Real.sqrt ((n - #I : ℕ) : ℝ))) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdenom_le
            have hA_calc :
                A * ((5 / 6 : ℝ) * q * (n : ℝ) / (2 * ((n : ℝ) * Real.sqrt (n : ℝ)))) = 1 := by
              have hqn : q = Real.sqrt (n : ℝ) / Real.sqrt (6 * (f : ℝ)) := by
                dsimp [q]; rw [Real.sqrt_div hn_pos_real.le]
              dsimp [A]; rw [hqn]
              have h6f_pos : 0 < Real.sqrt (6 * (f : ℝ)) := Real.sqrt_pos.mpr (by positivity)
              field_simp [h6f_pos.ne', hn_pos_real.ne', hsq_pos1.ne']; norm_num
            have hI_frac : (5 / 6 : ℝ) * q * (n : ℝ) / (2 * ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
                (#I : ℝ) / (2 * ((n : ℝ) * Real.sqrt (n : ℝ))) :=
              div_le_div_of_nonneg_right hI_lb (by positivity)
            calc (1 : ℝ) = A * ((5 / 6 : ℝ) * q * (n : ℝ) / (2 * ((n : ℝ) * Real.sqrt (n : ℝ)))) :=
                  hA_calc.symm
              _ ≤ A * ((#I : ℝ) / (2 * ((n : ℝ) * Real.sqrt (n : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hI_frac hA_pos.le
              _ ≤ A * ((#I : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt ((n - #I : ℕ) : ℝ) *
                    (Real.sqrt (n : ℝ) + Real.sqrt ((n - #I : ℕ) : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hfrac hA_pos.le
          have h_alg : A * (1 / Real.sqrt L - 1 / Real.sqrt (n : ℝ)) -
              A * (1 / Real.sqrt L - 1 / Real.sqrt ((n - #I : ℕ) : ℝ)) =
              A * (1 / Real.sqrt ((n - #I : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by ring
          push_cast
          linarith only [ht'_le, hstep, h_alg]

/-- Any $3$-uniform hypergraph on `Fin N` admitting no proper `(m - 1)`-coloring (`2 ≤ m`) has
at least `(1 / 2000) * m ^ 3` edges (`main.tex:143`). -/
theorem card_edges_ge_of_not_properColoring {N m : ℕ} (hm : 2 ≤ m)
    (H : TauCeti.UniformHypergraph 3 (Fin N))
    (hcol : ∀ c : Fin N → Fin (m - 1), ¬ H.toHypergraph.IsProperColoring c) :
    (1 / 2000 : ℝ) * (m : ℝ) ^ 3 ≤ (#H.edges : ℝ) := by
  have hf_pos : 1 ≤ #H.edges := by
    by_contra h0; push Not at h0
    have hempty : H.edges = ∅ := Finset.card_eq_zero.mp (by omega)
    have hprop : H.toHypergraph.IsProperColoring (fun _ : Fin N ↦ (⟨0, by omega⟩ : Fin (m -
      1))) := by
      rw [Hypergraph.isProperColoring_def, H.toHypergraph_edgeSet, hempty]
      rintro e ⟨f, hf, _⟩; simp at hf
    exact hcol _ hprop
  obtain ⟨C, hC_le, hC_cov⟩ := exists_vertex_cover_card_le H.edges fun e he ↦
    Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
  have hC_le_6f : #C ≤ 6 * #H.edges := hC_le.trans (by omega)
  obtain ⟨t, col', hcol'_lt, hcol'_prop, ht_le⟩ :=
    exists_coloring_induce_le hf_pos H rfl C hC_le_6f
  have hm_le_t1 : m ≤ t + 1 := by
    by_contra hgt; push Not at hgt
    have ht1_le : t + 1 ≤ m - 1 := by omega
    let col : Fin N → Fin (m - 1) := fun x ↦
      if hx : x ∈ C then ⟨col' x, (hcol'_lt x hx).trans_le (by omega)⟩
      else ⟨t, by omega⟩
    have hprop : H.toHypergraph.IsProperColoring col := by
      rw [Hypergraph.isProperColoring_def, H.toHypergraph_edgeSet]
      rintro _ ⟨e, heF, rfl⟩
      by_cases heC : e ⊆ C
      · obtain ⟨u, hu, v, hv, huv⟩ := hcol'_prop e heF heC
        refine ⟨u, hu, v, hv, ?_⟩
        simp only [col, heC hu, heC hv, ↓reduceDIte]
        intro heq; exact huv (Fin.mk.inj heq)
      · rw [Finset.not_subset] at heC
        rcases heC with ⟨u, hu, huC⟩
        have hnot_sdiff : ¬ (e ⊆ Finset.univ \ C) := hC_cov e heF
        rw [Finset.not_subset] at hnot_sdiff
        rcases hnot_sdiff with ⟨v, hv, hvC⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hvC
        refine ⟨u, hu, v, hv, ?_⟩
        simp only [col, huC, hvC, ↓reduceDIte]
        intro heq
        have := Fin.mk.inj heq
        exact (hcol'_lt v hvC).ne this.symm
    exact hcol col hprop
  let f : ℕ := #H.edges
  have hf_real : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf_pos
  let L : ℝ := (6 * (f : ℝ)) ^ ((1 : ℝ) / 3)
  have hL_gt1 : 1 < L := Real.one_lt_rpow (by linarith only [hf_real]) (by norm_num)
  have hL_pos : 0 < L := by linarith only [hL_gt1]
  have ht_ub : (t : ℝ) ≤ 1 + (17 / 5 : ℝ) * L := by
    by_cases hCL : (#C : ℝ) ≤ L
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hCL h] at ht_le
      linarith only [ht_le, hCL]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hCL] at ht_le
      have h6f_pos : (0 : ℝ) < 6 * (f : ℝ) := by linarith only [hf_real]
      have hA_div : (12 / (5 : ℝ)) * Real.sqrt (6 * (f : ℝ)) * (1 / Real.sqrt L) =
          (12 / 5 : ℝ) * L := by
        have hsqrt1 : Real.sqrt (6 * (f : ℝ)) = (6 * (f : ℝ)) ^ ((1 : ℝ) / 2) :=
          Real.sqrt_eq_rpow _
        have hsqrt2 : Real.sqrt L = (6 * (f : ℝ)) ^ ((1 : ℝ) / 6) := by
          dsimp [L]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h6f_pos.le]; norm_num
        have hrdiv : (6 * (f : ℝ)) ^ ((1 : ℝ) / 2) / (6 * (f : ℝ)) ^ ((1 : ℝ) / 6) = L := by
          dsimp [L]; rw [← Real.rpow_sub h6f_pos]; norm_num
        rw [hsqrt1, hsqrt2, mul_one_div, mul_div_assoc, hrdiv]
      have hC_pos : 0 < (#C : ℝ) := lt_trans hL_pos (lt_of_not_ge hCL)
      have h_drop : (12 / (5 : ℝ)) * Real.sqrt (6 * (f : ℝ)) *
          (1 / Real.sqrt L - 1 / Real.sqrt (#C : ℝ)) ≤ (12 / 5 : ℝ) * L := by
        rw [mul_sub, hA_div]
        have : 0 ≤ (12 / (5 : ℝ)) * Real.sqrt (6 * (f : ℝ)) * (1 / Real.sqrt (#C : ℝ)) := by
          positivity
        linarith only [this]
      linarith only [ht_le, h_drop]
  have hm_real : (m : ℝ) ≤ 6 * L := by
    have hm_le : (m : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hm_le_t1
    linarith only [hm_le, ht_ub, hL_gt1]
  have hm3_le : (m : ℝ) ^ 3 ≤ 1296 * (f : ℝ) := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_real 3
    have hL3 : L ^ 3 = 6 * (f : ℝ) := by
      dsimp [L]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc (m : ℝ) ^ 3 ≤ (6 * L) ^ 3 := hpow
      _ = 216 * L ^ 3 := by ring
      _ = 216 * (6 * (f : ℝ)) := by rw [hL3]
      _ = 1296 * (f : ℝ) := by ring
  linarith only [hm3_le, hf_real]

/-- Whenever the witness set for `minEdgesChromaticAtLeast F m` is nonempty and `2 ≤ m`,
`(1 / 2000) * m ^ 3 ≤ minEdgesChromaticAtLeast F m`. -/
theorem mul_cube_le_minEdgesChromaticAtLeast_of_nonempty {W : Type*}
    (F : TauCeti.UniformHypergraph 3 W) {m : ℕ} (hm : 2 ≤ m)
    (hne : {e : ℕ | ∃ (N : ℕ) (H : TauCeti.UniformHypergraph 3 (Fin N)),
      ¬ F.Embeds H ∧ (∀ c : Fin N → Fin (m - 1), ¬ H.toHypergraph.IsProperColoring c) ∧
      #H.edges = e}.Nonempty) :
    (1 / 2000 : ℝ) * (m : ℝ) ^ 3 ≤ (minEdgesChromaticAtLeast F m : ℝ) := by
  rw [minEdgesChromaticAtLeast_def]
  obtain ⟨N, H, _, hcol, heq⟩ := Nat.sInf_mem hne
  rw [← heq]
  exact card_edges_ge_of_not_properColoring hm H hcol

private lemma exists_hypergraph_not_properColoring_of_ramsey_gt {k m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (F : TauCeti.UniformHypergraph 3 (Fin k))
    (hramsey_gt : m * n < ramsey3 F (Kn3 n)) :
    ∃ H : TauCeti.UniformHypergraph 3 (Fin (m * n)),
      ¬ F.Embeds H ∧
      (∀ c' : Fin (m * n) → Fin (m - 1), ¬ H.toHypergraph.IsProperColoring c') ∧
      #H.edges ≤ (m * n) ^ 3 := by
  have hnot_ramsey : ¬ (Kn3 (m * n)).IsEdgeRamsey₂ F (Kn3 n) := by
    intro hr
    have hle := (edgeRamseyNumber₂_le_iff).mpr hr
    change ramsey3 F (Kn3 n) ≤ m * n at hle
    omega
  rw [isEdgeRamsey₂_iff] at hnot_ramsey
  push Not at hnot_ramsey
  rcases hnot_ramsey with ⟨col, hno_red, hno_blue⟩
  let H : TauCeti.UniformHypergraph 3 (Fin (m * n)) := (Kn3 (m * n)).colorClass col false
  have hH_nocol : ∀ c' : Fin (m * n) → Fin (m - 1), ¬ H.toHypergraph.IsProperColoring c' := by
    intro c' hc'
    have hclass_lt :
        ∀ j : Fin (m - 1), #(Finset.univ.filter fun v : Fin (m * n) ↦ c' v = j) < n := by
      intro j; by_contra hle; push Not at hle
      let S := Finset.univ.filter fun v : Fin (m * n) ↦ c' v = j
      obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
      let φ : Fin n → Fin (m * n) := fun i ↦ (T.orderEmbOfFin hTcard) i
      have hφ_inj : Function.Injective φ := (T.orderEmbOfFin hTcard).injective
      have hφ_hom : (Kn3 n).IsHom ((Kn3 (m * n)).colorClass col true) φ := by
        rw [isHom_iff]; intro e he
        rw [mem_edges_complete] at he
        have he_img_card : #(e.image φ) = 3 := by
          rw [Finset.card_image_of_injective _ hφ_inj, he]
        rw [mem_edges_colorClass_iff, mem_edges_complete]
        refine ⟨he_img_card, ?_⟩
        by_contra hnot_true
        have hfalse : col (e.image φ) = false := by
          cases hce : col (e.image φ)
          · rfl
          · exact absurd hce hnot_true
        have heH : e.image φ ∈ H.edges :=
          mem_edges_colorClass_iff.mpr ⟨mem_edges_complete.mpr he_img_card, hfalse⟩
        rw [Hypergraph.isProperColoring_def, H.toHypergraph_edgeSet] at hc'
        obtain ⟨u, hu, v, hv, huv⟩ := hc' (e.image φ) ⟨e.image φ, heH, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨b, _, rfl⟩
        have haT : φ a ∈ T := Finset.orderEmbOfFin_mem T hTcard a
        have hbT : φ b ∈ T := Finset.orderEmbOfFin_mem T hTcard b
        have hca := (Finset.mem_filter.mp (hTS haT)).2
        have hcb := (Finset.mem_filter.mp (hTS hbT)).2
        exact huv (hca.trans hcb.symm)
      exact hno_blue (embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨hφ_inj, hφ_hom⟩⟩)
    have hsum :
        m * n = ∑ j : Fin (m - 1), #(Finset.univ.filter fun v : Fin (m * n) ↦ c' v = j) := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (m * n))))
        (t := (Finset.univ : Finset (Fin (m - 1)))) (f := c') (fun _ _ ↦ Finset.mem_univ _)
      simpa [Finset.card_univ, Fintype.card_fin] using this
    have hle_sum : ∑ j : Fin (m - 1), #(Finset.univ.filter fun v : Fin (m * n) ↦ c' v = j) ≤
        (m - 1) * (n - 1) := by
      calc ∑ j : Fin (m - 1), #(Finset.univ.filter fun v : Fin (m * n) ↦ c' v = j)
          ≤ ∑ _j : Fin (m - 1), (n - 1) :=
            Finset.sum_le_sum fun j _ ↦ Nat.le_pred_of_lt (hclass_lt j)
        _ = (m - 1) * (n - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hm_sub : m - 1 < m := Nat.sub_lt hm one_pos
    have hn_sub : n - 1 < n := Nat.sub_lt hn one_pos
    have hmul_lt : (m - 1) * (n - 1) < m * n := Nat.mul_lt_mul_of_lt_of_lt hm_sub hn_sub
    omega
  have hH_le : #H.edges ≤ (m * n) ^ 3 := by
    have hsub : H.edges ⊆ (Kn3 (m * n)).edges := fun e he ↦ (mem_edges_colorClass_iff.mp he).1
    have hcard_kn3 : #(Kn3 (m * n)).edges ≤ (m * n) ^ 3 := by
      have hsub_pow : (Kn3 (m * n)).edges ⊆
          (Finset.univ : Finset (Fin (m * n))).powersetCard 3 := by
        intro e he; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          mem_edges_complete.mp he⟩
      exact (Finset.card_le_card hsub_pow).trans <|
        (Finset.card_powersetCard 3 (Finset.univ : Finset (Fin (m * n)))).trans_le <| by
          simpa using Nat.choose_le_pow (m * n) 3
    exact (Finset.card_le_card hsub).trans hcard_kn3
  exact ⟨H, hno_red, hH_nocol, hH_le⟩

private lemma exists_linear_minEdgesChromaticAtLeast_bounds_aux :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ F : TauCeti.UniformHypergraph 3 (Fin k),
      F.IsLinear ∧
      ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℕ, ∀ m ≥ c₀,
        (1 / 2000 : ℝ) * (m : ℝ) ^ 3 ≤ (minEdgesChromaticAtLeast F m : ℝ) ∧
        (minEdgesChromaticAtLeast F m : ℝ) ≤ (m : ℝ) ^ (3 + ε) := by
  obtain ⟨k₀, hk₀⟩ := exists_linear_ramsey3_with_exp_gt
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨hA_ge2, F, hFlin, c, hc, n₀, hn₀⟩ := hk₀ k hk
  refine ⟨F, hFlin, fun ε hε ↦ ?_⟩
  let A : ℝ := Real.sqrt (k : ℝ) / (128 * (Real.log (k : ℝ)) ^ 5)
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have h3δ_le : 3 * δ ≤ ε := by
    have : δ ≤ ε / 4 := min_le_left _ _
    linarith only [this, hε]
  have hm_tend : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hm_log_tend : Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hm_tend
  have hev_m2 : ∀ᶠ m : ℕ in Filter.atTop, 2 ≤ m := Filter.eventually_ge_atTop 2
  have hev_md : ∀ᶠ m : ℕ in Filter.atTop, (max (n₀ : ℝ) 3) + 1 ≤ (m : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ_pos).comp hm_tend).eventually (Filter.eventually_ge_atTop _)
  let κ : ℝ := Real.log 2 * c * δ ^ 2 / 4
  have hκ_pos : 0 < κ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hev_logm : ∀ᶠ m : ℕ in Filter.atTop,
      max (2 * Real.log 2 / δ + 2 / δ) (2 / κ + Real.log 2 / κ + 1) ≤ Real.log (m : ℝ) :=
    hm_log_tend.eventually (Filter.eventually_ge_atTop _)
  obtain ⟨c₀, hc₀⟩ := Filter.eventually_atTop.mp (hev_m2.and (hev_md.and hev_logm))
  refine ⟨c₀, fun m hm ↦ ?_⟩
  obtain ⟨hm2, hmd, hlogm⟩ := hc₀ m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  let n : ℕ := Nat.floor ((m : ℝ) ^ δ)
  have hn_le_md : (n : ℝ) ≤ (m : ℝ) ^ δ := Nat.floor_le (by positivity)
  have hn_gt_sub : (m : ℝ) ^ δ - 1 < (n : ℝ) := Nat.sub_one_lt_floor _
  have hn_ge_max : max (n₀ : ℝ) 3 ≤ (n : ℝ) := by linarith only [hmd, hn_gt_sub]
  have hn_ge_n₀ : n₀ ≤ n := by exact_mod_cast (le_max_left (n₀ : ℝ) 3).trans hn_ge_max
  have hn3 : 3 ≤ n := by exact_mod_cast (le_max_right (n₀ : ℝ) 3).trans hn_ge_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_half : (m : ℝ) ^ δ / 2 ≤ (n : ℝ) := by
    have h2 : (3 : ℝ) ≤ (m : ℝ) ^ δ := by
      have : (3 : ℝ) ≤ max (n₀ : ℝ) 3 := le_max_right _ _
      linarith only [this, hmd]
    linarith only [h2, hn_gt_sub]
  have hlogn_ge : (δ / 2) * Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log ((m : ℝ) ^ δ / 2) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hn_ge_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hm_pos] at h1
    have h2d_nonneg : 0 ≤ 2 / δ := div_nonneg (by norm_num) hδ_pos.le
    have hlog_ge_2d : 2 * Real.log 2 / δ ≤ Real.log (m : ℝ) :=
      (le_trans (by linarith only [h2d_nonneg]) (le_max_left _ _)).trans hlogm
    have hmul : Real.log 2 ≤ (δ / 2) * Real.log (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_ge_2d hδ_pos.le
      rw [mul_div_cancel₀ _ hδ_pos.ne'] at this; linarith only [this]
    linarith only [h1, hmul]
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) :=
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)).le.trans
        (by exact_mod_cast hn3)
    simpa [Real.log_exp] using Real.log_le_log (by positivity) h3
  have hexp_ge_mn : (m : ℝ) * (n : ℝ) < (2 : ℝ) ^ (c * (Real.log (n : ℝ)) ^ A) := by
    have hA_pow : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ A := by
      rw [← Real.rpow_natCast (Real.log (n : ℝ)) 2]
      exact Real.rpow_le_rpow_of_exponent_le hlogn_ge1 hA_ge2
    have hlog_sq : (δ / 2 * Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogn_ge 2
    have hlog_exp : Real.log ((m : ℝ) * (n : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
      have hmn_le : (m : ℝ) * (n : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hmd_le_m : (m : ℝ) ^ δ ≤ (m : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (m : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith only [hδ_le])
        calc (m : ℝ) * (n : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_left hn_le_md hm_pos.le
          _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hmd_le_m hm_pos.le
          _ = (m : ℝ) ^ 2 := by ring
      calc Real.log ((m : ℝ) * (n : ℝ)) ≤ Real.log ((m : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hmn_le
        _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
    have hquad : Real.log ((m : ℝ) * (n : ℝ)) < Real.log ((2 : ℝ) ^ (c * (Real.log (n : ℝ)) ^ A))
      := by
      rw [Real.log_rpow (by norm_num)]
      have h1 : κ * (Real.log (m : ℝ)) ^ 2 ≤ Real.log 2 * (c * (Real.log (n : ℝ)) ^ A) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc κ * (Real.log (m : ℝ)) ^ 2
            = Real.log 2 * c * ((δ / 2 * Real.log (m : ℝ)) ^ 2) := by dsimp [κ]; ring
          _ ≤ Real.log 2 * c * (Real.log (n : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hlog_sq (by positivity)
          _ ≤ Real.log 2 * c * (Real.log (n : ℝ)) ^ A :=
              mul_le_mul_of_nonneg_left hA_pow (by positivity)
          _ = Real.log 2 * (c * (Real.log (n : ℝ)) ^ A) := by ring
      have hlog2k_nonneg : 0 ≤ Real.log 2 / κ :=
        div_nonneg (Real.log_pos (by norm_num)).le hκ_pos.le
      have hlogm_big : 2 / κ + 1 ≤ Real.log (m : ℝ) :=
        (le_trans (by linarith only [hlog2k_nonneg]) (le_max_right _ _)).trans hlogm
      have h2 : 2 * Real.log (m : ℝ) < κ * (Real.log (m : ℝ)) ^ 2 := by
        have hlt : 2 / κ < Real.log (m : ℝ) := by linarith only [hlogm_big]
        have hmul := mul_lt_mul_of_pos_right hlt hlogm_pos
        have hmul2 := mul_lt_mul_of_pos_left hmul hκ_pos
        calc 2 * Real.log (m : ℝ)
            = κ * (2 / κ * Real.log (m : ℝ)) := by field_simp [hκ_pos.ne']
          _ < κ * (Real.log (m : ℝ) * Real.log (m : ℝ)) := hmul2
          _ = κ * (Real.log (m : ℝ)) ^ 2 := by ring
      linarith only [hlog_exp, h1, h2]
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hquad
  have hramsey_gt : m * n < ramsey3 F (Kn3 n) := by
    have hlt := hexp_ge_mn.trans (hn₀ n hn_ge_n₀)
    exact_mod_cast hlt
  obtain ⟨H, hno_red, hH_nocol, hH_le_N1⟩ :=
    exists_hypergraph_not_properColoring_of_ramsey_gt (by omega) (by omega) F hramsey_gt
  have hmem : #H.edges ∈ {e : ℕ | ∃ (N : ℕ) (H' : TauCeti.UniformHypergraph 3 (Fin N)),
      ¬ F.Embeds H' ∧ (∀ c' : Fin N → Fin (m - 1), ¬ H'.toHypergraph.IsProperColoring c') ∧
      #H'.edges = e} := ⟨m * n, H, hno_red, hH_nocol, rfl⟩
  refine ⟨mul_cube_le_minEdgesChromaticAtLeast_of_nonempty F hm2 ⟨#H.edges, hmem⟩, ?_⟩
  have hmin_le : minEdgesChromaticAtLeast F m ≤ #H.edges := by
    rw [minEdgesChromaticAtLeast_def]; exact Nat.sInf_le hmem
  have hmin_real : (minEdgesChromaticAtLeast F m : ℝ) ≤ ((m * n : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast hmin_le.trans hH_le_N1
  have hN1_le : ((m * n : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 + δ) := by
    calc ((m * n : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) := by push_cast; rfl
      _ ≤ (m : ℝ) * (m : ℝ) ^ δ := mul_le_mul_of_nonneg_left hn_le_md hm_pos.le
      _ = (m : ℝ) ^ (1 + δ) := by
          conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hm_pos]
  calc (minEdgesChromaticAtLeast F m : ℝ) ≤ ((m * n : ℕ) : ℝ) ^ 3 := hmin_real
    _ ≤ ((m : ℝ) ^ (1 + δ)) ^ (3 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hN1_le 3
    _ = (m : ℝ) ^ (3 + 3 * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; ring_nf
    _ ≤ (m : ℝ) ^ (3 + ε) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith only [h3δ_le])

/-- **Bohman–Frieze–Mubayi Corollary (`main.tex:143`)**: for all sufficiently large `k`, there
exists a linear $3$-uniform hypergraph `F` on `Fin k` such that
`m_m(F) ≤ m ^ (3 + ε)` for every `ε > 0` and all sufficiently large `m`. -/
theorem exists_linear_minEdgesChromaticAtLeast_le :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ F : TauCeti.UniformHypergraph 3 (Fin k),
      F.IsLinear ∧
      ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℕ, ∀ m ≥ c₀,
        (minEdgesChromaticAtLeast F m : ℝ) ≤ (m : ℝ) ^ (3 + ε) := by
  obtain ⟨k₀, hk₀⟩ := exists_linear_minEdgesChromaticAtLeast_bounds_aux
  exact ⟨k₀, fun k hk ↦ let ⟨F, hFlin, h⟩ := hk₀ k hk
    ⟨F, hFlin, fun ε hε ↦ let ⟨c₀, hc₀⟩ := h ε hε; ⟨c₀, fun m hm ↦ (hc₀ m hm).2⟩⟩⟩

/-- Combined two-sided Bohman–Frieze–Mubayi bound (`main.tex:143`): for all sufficiently large `k`,
there exists a linear $3$-uniform hypergraph `F` on `Fin k` with
`(1 / 2000) * m ^ 3 ≤ m_m(F) ≤ m ^ (3 + ε)` for every `ε > 0` and all sufficiently large `m`. -/
theorem exists_linear_minEdgesChromaticAtLeast_bounds :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ F : TauCeti.UniformHypergraph 3 (Fin k),
      F.IsLinear ∧
      ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℕ, ∀ m ≥ c₀,
        (1 / 2000 : ℝ) * (m : ℝ) ^ 3 ≤ (minEdgesChromaticAtLeast F m : ℝ) ∧
        (minEdgesChromaticAtLeast F m : ℝ) ≤ (m : ℝ) ^ (3 + ε) :=
  exists_linear_minEdgesChromaticAtLeast_bounds_aux

end

end Papers.arxiv_2404_02021
