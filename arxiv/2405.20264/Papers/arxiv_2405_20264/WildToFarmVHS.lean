module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v2),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_20264.TwoSpeciesOnePathogen

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Wild-to-Farm and VHS Regimes (`arXiv:2405.20264v2`, Sections 3.3–3.4)

This module formalizes Sections 3.3–3.4 (`main.tex:806-1085`) for `P = 2` species and `V = 1`
pathogen:

1. **Section 3.3 (Wild-to-Farm, `P₁ → P₂, P₂ ↛ P₁`)**: Under `β 0 1 0 = 0`, closed-form
   identification `wildToFarm_extinctionFixedPt` of `extinctionFixedPt (bpaOffspringLaw p)` across
   all four parameter regimes of `(R_{01}, R_{02})` (`wildToFarm_four_regimes`), full extinction
   and outbreak probability characterization `wildToFarm_extinction_outbreak` (`eq:P_2nonfec1`),
   together with counterexamples refuting `main.tex:915-920`, `922`, `944`, and `950-951`.
2. **Section 3.4 (VHS, `P₁ → P₂, P₂ ↛`)**: Under `β 0 1 0 = 0` and `β 1 1 0 = 0`, proof that
   `z₂ = z₄ = 1` (`vhs_extinctionFixedPt`), extinction and outbreak formula
   `vhs_extinction_outbreak` (`eq:P_2noinfec`), plus `literal_vhs_eq_counterexample` refuting
   `main.tex:1037` and `1050`.

All declarations live in `namespace Papers.arxiv_2405_20264` under standard Lean axioms only.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open PaperLib

public section

/-! ### 3. Section 3.3: Wild-to-Farm (`β₁₂ = 0`) -/

section WildToFarm

/-- Extinction probability `z₄` for species 2 (`I₂`) when `β 0 1 0 = 0` (`P₁ → P₂, P₂ ↛ P₁`):
since species 2 cannot infect species 1, `z₄` decouples and solves `R₀₂ z₄² - (R₀₂ + 1) z₄ + 1 = 0`.
-/
def wildToFarmZ4 (p : ModelParams (Fin 2) (Fin 1)) : ℝ :=
  if R0pv p 1 0 ≤ 1 then 1 else (R0pv p 1 0)⁻¹

lemma wildToFarmZ4_def (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmZ4 p = if R0pv p 1 0 ≤ 1 then 1 else (R0pv p 1 0)⁻¹ := by rfl

@[simp] lemma wildToFarmZ4_apply (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmZ4 p = if R0pv p 1 0 ≤ 1 then 1 else (R0pv p 1 0)⁻¹ := by rfl

/-- Spillover coupling constant `c` in the `z₃` quadratic for wild-to-farm transmission:
`c = β₂₁ ε₂ S₂⁰ (1 - z₄) / ((ε₂ + d₂)(γ₁ + d₁))`. -/
def wildToFarmC (p : ModelParams (Fin 2) (Fin 1)) : ℝ :=
  p.β 1 0 0 * p.ε 1 0 * S0 p 1 * (1 - wildToFarmZ4 p) /
    ((p.ε 1 0 + p.d 1) * (p.γ 0 0 + p.d 0))

lemma wildToFarmC_def (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmC p = p.β 1 0 0 * p.ε 1 0 * S0 p 1 * (1 - wildToFarmZ4 p) /
      ((p.ε 1 0 + p.d 1) * (p.γ 0 0 + p.d 0)) := by rfl

@[simp] lemma wildToFarmC_apply (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmC p = p.β 1 0 0 * p.ε 1 0 * S0 p 1 * (1 - wildToFarmZ4 p) /
      ((p.ε 1 0 + p.d 1) * (p.γ 0 0 + p.d 0)) := by rfl

/-- Extinction probability `z₃` for species 1 (`I₁`) when `β 0 1 0 = 0`, solving
`R₀₁ z₃² - (R₀₁ + c + 1) z₃ + 1 = 0` in all parameter regimes (including `β 0 0 0 = 0`). -/
def wildToFarmZ3 (p : ModelParams (Fin 2) (Fin 1)) : ℝ :=
  if p.β 0 0 0 = 0 then (wildToFarmC p + 1)⁻¹
  else ((R0pv p 0 0 + wildToFarmC p + 1) -
      Real.sqrt ((R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0)) /
    (2 * R0pv p 0 0)

lemma wildToFarmZ3_def (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmZ3 p = if p.β 0 0 0 = 0 then (wildToFarmC p + 1)⁻¹
      else ((R0pv p 0 0 + wildToFarmC p + 1) -
          Real.sqrt ((R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0)) /
        (2 * R0pv p 0 0) := by rfl

@[simp] lemma wildToFarmZ3_apply (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmZ3 p = if p.β 0 0 0 = 0 then (wildToFarmC p + 1)⁻¹
      else ((R0pv p 0 0 + wildToFarmC p + 1) -
          Real.sqrt ((R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0)) /
        (2 * R0pv p 0 0) := by rfl

/-- Latent species-1 extinction probability `z₁` when `β 0 1 0 = 0`. -/
def wildToFarmZ1 (p : ModelParams (Fin 2) (Fin 1)) : ℝ :=
  (p.ε 0 0 * wildToFarmZ3 p + p.d 0) / (p.ε 0 0 + p.d 0)

lemma wildToFarmZ1_def (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmZ1 p = (p.ε 0 0 * wildToFarmZ3 p + p.d 0) / (p.ε 0 0 + p.d 0) := by rfl

@[simp] lemma wildToFarmZ1_apply (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmZ1 p = (p.ε 0 0 * wildToFarmZ3 p + p.d 0) / (p.ε 0 0 + p.d 0) := by rfl

/-- Latent species-2 extinction probability `z₂` when `β 0 1 0 = 0`. -/
def wildToFarmZ2 (p : ModelParams (Fin 2) (Fin 1)) : ℝ :=
  (p.ε 1 0 * wildToFarmZ4 p + p.d 1) / (p.ε 1 0 + p.d 1)

lemma wildToFarmZ2_def (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmZ2 p = (p.ε 1 0 * wildToFarmZ4 p + p.d 1) / (p.ε 1 0 + p.d 1) := by rfl

@[simp] lemma wildToFarmZ2_apply (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmZ2 p = (p.ε 1 0 * wildToFarmZ4 p + p.d 1) / (p.ε 1 0 + p.d 1) := by rfl

/-- Exact extinction fixed-point vector `(z₁, z₂, z₃, z₄)` for `β 0 1 0 = 0`. -/
def wildToFarmVec (p : ModelParams (Fin 2) (Fin 1)) : InfIdx (Fin 2) (Fin 1) → ℝ
  | Sum.inl (0, _) => wildToFarmZ1 p
  | Sum.inl (1, _) => wildToFarmZ2 p
  | Sum.inr (0, _) => wildToFarmZ3 p
  | Sum.inr (1, _) => wildToFarmZ4 p

lemma wildToFarmVec_def (p : ModelParams (Fin 2) (Fin 1)) (idx : InfIdx (Fin 2) (Fin 1)) :
    wildToFarmVec p idx = match idx with
      | Sum.inl (0, _) => wildToFarmZ1 p
      | Sum.inl (1, _) => wildToFarmZ2 p
      | Sum.inr (0, _) => wildToFarmZ3 p
      | Sum.inr (1, _) => wildToFarmZ4 p := by
  cases idx with
  | inl qv => rcases qv with ⟨q, _⟩; fin_cases q <;> rfl
  | inr qv => rcases qv with ⟨q, _⟩; fin_cases q <;> rfl

@[simp] lemma wildToFarmVec_inl_zero (p : ModelParams (Fin 2) (Fin 1)) (v : Fin 1) :
    wildToFarmVec p (Sum.inl (0, v)) = wildToFarmZ1 p := by rfl

@[simp] lemma wildToFarmVec_inl_one (p : ModelParams (Fin 2) (Fin 1)) (v : Fin 1) :
    wildToFarmVec p (Sum.inl (1, v)) = wildToFarmZ2 p := by rfl

@[simp] lemma wildToFarmVec_inr_zero (p : ModelParams (Fin 2) (Fin 1)) (v : Fin 1) :
    wildToFarmVec p (Sum.inr (0, v)) = wildToFarmZ3 p := by rfl

@[simp] lemma wildToFarmVec_inr_one (p : ModelParams (Fin 2) (Fin 1)) (v : Fin 1) :
    wildToFarmVec p (Sum.inr (1, v)) = wildToFarmZ4 p := by rfl

private lemma wildToFarmZ4_eq_one {p : ModelParams (Fin 2) (Fin 1)} (h : R0pv p 1 0 ≤ 1) :
    wildToFarmZ4 p = 1 := by
  rw [wildToFarmZ4_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

private lemma wildToFarmZ4_eq_inv {p : ModelParams (Fin 2) (Fin 1)} (h : 1 < R0pv p 1 0) :
    wildToFarmZ4 p = (R0pv p 1 0)⁻¹ := by
  rw [wildToFarmZ4_apply, ite_eq_right_iff.mpr fun hle ↦ absurd h hle.not_gt]

lemma wildToFarmC_eq_zero_of_le_one {p : ModelParams (Fin 2) (Fin 1)} (h : R0pv p 1 0 ≤ 1) :
    wildToFarmC p = 0 := by
  rw [wildToFarmC_apply, wildToFarmZ4_eq_one h, sub_self, mul_zero, zero_div]

lemma wildToFarmC_eq_of_one_lt {p : ModelParams (Fin 2) (Fin 1)} (h : 1 < R0pv p 1 0) :
    wildToFarmC p =
      p.β 1 0 0 * (R0pv p 1 0 - 1) * (p.γ 1 0 + p.d 1) / (p.β 1 1 0 * (p.γ 0 0 + p.d 0)) := by
  have hβ₂₂ : p.β 1 1 0 ≠ 0 := fun hb ↦ by
    have h0 : R0pv p 1 0 = 0 := by rw [R0pv_def, hb, zero_mul, zero_mul, zero_div]
    linarith
  have he1 : p.ε 1 0 + p.d 1 ≠ 0 := (add_pos (p.hε 1 0) (p.hd 1)).ne'
  have hg0 : p.γ 0 0 + p.d 0 ≠ 0 := (add_pos (p.hγ 0 0) (p.hd 0)).ne'
  have hg1 : p.γ 1 0 + p.d 1 ≠ 0 := (add_pos (p.hγ 1 0) (p.hd 1)).ne'
  have hs0 := (S0_pos p 1).ne'
  have hR : R0pv p 1 0 ≠ 0 := by linarith
  have hterm : p.ε 1 0 * S0 p 1 / ((p.ε 1 0 + p.d 1) * R0pv p 1 0) =
      (p.γ 1 0 + p.d 1) / p.β 1 1 0 := by
    rw [R0pv_def]; field_simp [hβ₂₂, he1, hg1, (p.hε 1 0).ne', hs0]
  rw [wildToFarmC_apply, wildToFarmZ4_eq_inv h]
  calc p.β 1 0 0 * p.ε 1 0 * S0 p 1 * (1 - (R0pv p 1 0)⁻¹) /
        ((p.ε 1 0 + p.d 1) * (p.γ 0 0 + p.d 0))
    _ = p.β 1 0 0 * (p.ε 1 0 * S0 p 1 / ((p.ε 1 0 + p.d 1) * R0pv p 1 0)) *
          (R0pv p 1 0 - 1) / (p.γ 0 0 + p.d 0) := by
        field_simp [hR, he1, hg0]
    _ = p.β 1 0 0 * (R0pv p 1 0 - 1) * (p.γ 1 0 + p.d 1) / (p.β 1 1 0 * (p.γ 0 0 + p.d 0)) := by
        rw [hterm]; field_simp [hβ₂₂, hg0]

private lemma R0pv_zero_nonneg (p : ModelParams (Fin 2) (Fin 1)) (q : Fin 2) :
    0 ≤ R0pv p q 0 := by
  rw [R0pv_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (p.hβ q q 0) (p.hε q 0).le) (S0_pos p q).le)
    (mul_pos (add_pos (p.hε q 0) (p.hd q)) (add_pos (p.hγ q 0) (p.hd q))).le

private lemma R0pv_pos_of_beta_ne_zero {p : ModelParams (Fin 2) (Fin 1)}
    (hβ : p.β 0 0 0 ≠ 0) : 0 < R0pv p 0 0 := by
  rw [R0pv_def]
  exact div_pos (mul_pos (mul_pos (lt_of_le_of_ne (p.hβ 0 0 0) hβ.symm) (p.hε 0 0)) (S0_pos p 0))
    (mul_pos (add_pos (p.hε 0 0) (p.hd 0)) (add_pos (p.hγ 0 0) (p.hd 0)))

private lemma wildToFarmZ4_mem_Ioc (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmZ4 p ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [wildToFarmZ4_apply]
  split_ifs with h
  · exact ⟨zero_lt_one, le_rfl⟩
  · have hlt := not_le.mp h
    exact ⟨inv_pos.mpr (by linarith), inv_le_one_iff₀.mpr (Or.inr hlt.le)⟩

lemma wildToFarmC_nonneg (p : ModelParams (Fin 2) (Fin 1)) : 0 ≤ wildToFarmC p := by
  rw [wildToFarmC_apply]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (p.hβ 1 0 0) (p.hε 1 0).le) (S0_pos p 1).le)
      (sub_nonneg.mpr (wildToFarmZ4_mem_Ioc p).2))
    (mul_pos (add_pos (p.hε 1 0) (p.hd 1)) (add_pos (p.hγ 0 0) (p.hd 0))).le

private lemma wildToFarm_disc_nonneg (p : ModelParams (Fin 2) (Fin 1)) :
    0 ≤ (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0 := by
  have h1 := R0pv_zero_nonneg p 0
  have hc := wildToFarmC_nonneg p
  rw [show (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0 =
    (R0pv p 0 0 - wildToFarmC p - 1) ^ 2 + 4 * R0pv p 0 0 * wildToFarmC p by ring]
  positivity

private lemma wildToFarmZ3_mem_Ioc (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmZ3 p ∈ Set.Ioc (0 : ℝ) 1 := by
  have hc := wildToFarmC_nonneg p
  rw [wildToFarmZ3_apply]
  split_ifs with hb
  · exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  · have hr1 := R0pv_pos_of_beta_ne_zero hb
    have hid : (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0 =
        (R0pv p 0 0 - wildToFarmC p - 1) ^ 2 + 4 * R0pv p 0 0 * wildToFarmC p := by ring
    have hDlt : (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0 <
        (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 := by linarith
    have hsqrt_lt := (Real.sqrt_lt' (by linarith)).mpr hDlt
    have hDge : (wildToFarmC p + 1 - R0pv p 0 0) ^ 2 ≤
        (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0 := by rw [hid]; nlinarith
    have hsqrt_ge := Real.le_sqrt_of_sq_le hDge
    exact ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private lemma wildToFarmVec_mem_Icc (p : ModelParams (Fin 2) (Fin 1)) :
    wildToFarmVec p ∈ Set.Icc (0 : InfIdx (Fin 2) (Fin 1) → ℝ) 1 := by
  have hz3 := wildToFarmZ3_mem_Ioc p; have hz4 := wildToFarmZ4_mem_Ioc p
  have he0 := p.hε 0 0; have hd0 := p.hd 0; have he1 := p.hε 1 0; have hd1 := p.hd 1
  have hz1 : wildToFarmZ1 p ∈ Set.Icc (0 : ℝ) 1 := by
    rw [wildToFarmZ1_apply]
    exact ⟨div_nonneg (by nlinarith [hz3.1]) (by linarith),
      (div_le_one (by linarith)).mpr (by nlinarith [hz3.2])⟩
  have hz2 : wildToFarmZ2 p ∈ Set.Icc (0 : ℝ) 1 := by
    rw [wildToFarmZ2_apply]
    exact ⟨div_nonneg (by nlinarith [hz4.1]) (by linarith),
      (div_le_one (by linarith)).mpr (by nlinarith [hz4.2])⟩
  exact ⟨infIdx_forall_2p1v hz1.1 hz2.1 hz3.1.le hz4.1.le,
    infIdx_forall_2p1v hz1.2 hz2.2 hz3.2 hz4.2⟩

private lemma wildToFarmZ3_quad (p : ModelParams (Fin 2) (Fin 1)) :
    R0pv p 0 0 * wildToFarmZ3 p ^ 2 -
      (R0pv p 0 0 + wildToFarmC p + 1) * wildToFarmZ3 p + 1 = 0 := by
  rw [wildToFarmZ3_apply]
  split_ifs with hb
  · have hr1 : R0pv p 0 0 = 0 := by rw [R0pv_def, hb, zero_mul, zero_mul, zero_div]
    have hne : wildToFarmC p + 1 ≠ 0 := by linarith [wildToFarmC_nonneg p]
    rw [hr1, zero_mul, zero_add, zero_sub]
    linarith [mul_inv_cancel₀ hne]
  · have hr1 := (R0pv_pos_of_beta_ne_zero hb).ne'
    set R := R0pv p 0 0; set c := wildToFarmC p
    set s := Real.sqrt ((R + c + 1) ^ 2 - 4 * R)
    have hs : s ^ 2 = (R + c + 1) ^ 2 - 4 * R := Real.sq_sqrt (wildToFarm_disc_nonneg p)
    calc R * ((R + c + 1 - s) / (2 * R)) ^ 2 - (R + c + 1) * ((R + c + 1 - s) / (2 * R)) + 1
      _ = (s ^ 2 - ((R + c + 1) ^ 2 - 4 * R)) / (4 * R) := by field_simp [hr1]; ring
      _ = 0 := by rw [hs, sub_self, zero_div]

private lemma wildToFarmVec_fixed {p : ModelParams (Fin 2) (Fin 1)} (hβ₁₂ : p.β 0 1 0 = 0) :
    bpaPGF p (wildToFarmVec p) = wildToFarmVec p := by
  rw [ihn_fixedPt_iff]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [wildToFarmVec_inr_zero, wildToFarmVec_inr_one]
    have hq := wildToFarmZ3_quad p
    rw [wildToFarmC_apply, mul_div_right_comm] at hq
    exact hq
  · simp only [wildToFarmVec_inr_one, hβ₁₂, zero_mul, zero_div, add_zero]
    rw [wildToFarmZ4_apply]
    split_ifs with h
    · ring
    · have hr : R0pv p 1 0 ≠ 0 := by linarith [not_le.mp h]
      calc R0pv p 1 0 * (R0pv p 1 0)⁻¹ ^ 2 - (R0pv p 1 0 + 1) * (R0pv p 1 0)⁻¹ + 1
        _ = (R0pv p 1 0 * (R0pv p 1 0)⁻¹ - 1) * ((R0pv p 1 0)⁻¹ - 1) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hr, sub_self, zero_mul]

private lemma wildToFarmVec_le_of_fixed {p : ModelParams (Fin 2) (Fin 1)}
    (hβ₁₂ : p.β 0 1 0 = 0) {x : InfIdx (Fin 2) (Fin 1) → ℝ}
    (hx : x ∈ Set.Icc (0 : InfIdx (Fin 2) (Fin 1) → ℝ) 1) (hfx : bpaPGF p x = x) :
    wildToFarmVec p ≤ x := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := (ihn_fixedPt_iff p x).mp hfx
  rw [hβ₁₂] at hx4; simp only [zero_mul, zero_div, add_zero] at hx4
  have hx4_mem : 0 ≤ x (Sum.inr (1, 0)) ∧ x (Sum.inr (1, 0)) ≤ 1 := ⟨hx.1 _, hx.2 _⟩
  have hz4_le : wildToFarmZ4 p ≤ x (Sum.inr (1, 0)) := by
    have hfac : (R0pv p 1 0 * x (Sum.inr (1, 0)) - 1) * (x (Sum.inr (1, 0)) - 1) = 0 := by
      linarith
    rw [wildToFarmZ4_apply]
    split_ifs with hr2
    · by_contra hlt
      have hxlt : x (Sum.inr (1, 0)) < 1 := not_le.mp hlt
      have hmul : R0pv p 1 0 * x (Sum.inr (1, 0)) < 1 :=
        (mul_le_mul_of_nonneg_right hr2 hx4_mem.1).trans_lt (by simpa using hxlt)
      rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
    · rcases mul_eq_zero.mp hfac with h0 | h0
      · exact (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h0)).symm.le
      · exact (sub_eq_zero.mp h0) ▸ inv_le_one_of_one_le₀ (not_le.mp hr2).le
  have hcx_le : p.β 1 0 0 * p.ε 1 0 * S0 p 1 / ((p.ε 1 0 + p.d 1) * (p.γ 0 0 + p.d 0)) *
      (1 - x (Sum.inr (1, 0))) ≤ wildToFarmC p := by
    have hcoeff : 0 ≤ p.β 1 0 0 * p.ε 1 0 * S0 p 1 /
        ((p.ε 1 0 + p.d 1) * (p.γ 0 0 + p.d 0)) :=
      div_nonneg (mul_nonneg (mul_nonneg (p.hβ 1 0 0) (p.hε 1 0).le) (S0_pos p 1).le)
        (mul_pos (add_pos (p.hε 1 0) (p.hd 1)) (add_pos (p.hγ 0 0) (p.hd 0))).le
    calc p.β 1 0 0 * p.ε 1 0 * S0 p 1 / ((p.ε 1 0 + p.d 1) * (p.γ 0 0 + p.d 0)) *
          (1 - x (Sum.inr (1, 0)))
      _ ≤ p.β 1 0 0 * p.ε 1 0 * S0 p 1 / ((p.ε 1 0 + p.d 1) * (p.γ 0 0 + p.d 0)) *
          (1 - wildToFarmZ4 p) := mul_le_mul_of_nonneg_left (sub_le_sub_left hz4_le 1) hcoeff
      _ = wildToFarmC p := by rw [wildToFarmC_apply]; ring
  have hx3_nonneg : 0 ≤ x (Sum.inr (0, 0)) := hx.1 _
  have hquad_le : R0pv p 0 0 * x (Sum.inr (0, 0)) ^ 2 -
      (R0pv p 0 0 + wildToFarmC p + 1) * x (Sum.inr (0, 0)) + 1 ≤ 0 := by nlinarith [hx3, hcx_le]
  have hz3_le : wildToFarmZ3 p ≤ x (Sum.inr (0, 0)) := by
    rw [wildToFarmZ3_apply]
    split_ifs with hb
    · have hr1 : R0pv p 0 0 = 0 := by rw [R0pv_def, hb, zero_mul, zero_mul, zero_div]
      rw [hr1] at hquad_le
      exact (inv_le_iff_one_le_mul₀' (by linarith [wildToFarmC_nonneg p])).mpr (by linarith)
    · have hr1 := R0pv_pos_of_beta_ne_zero hb
      have hc := wildToFarmC_nonneg p
      set R := R0pv p 0 0; set c := wildToFarmC p; set D := (R + c + 1) ^ 2 - 4 * R
      set r1 := ((R + c + 1) - Real.sqrt D) / (2 * R)
      set r2 := ((R + c + 1) + Real.sqrt D) / (2 * R)
      have hD : Real.sqrt D ^ 2 = D := Real.sq_sqrt (wildToFarm_disc_nonneg p)
      have hfac : R * x (Sum.inr (0, 0)) ^ 2 - (R + c + 1) * x (Sum.inr (0, 0)) + 1 =
          R * (x (Sum.inr (0, 0)) - r1) * (x (Sum.inr (0, 0)) - r2) := by
        calc R * x (Sum.inr (0, 0)) ^ 2 - (R + c + 1) * x (Sum.inr (0, 0)) + 1
          _ = (4 * R * R * x (Sum.inr (0, 0)) ^ 2 - 4 * R * (R + c + 1) * x (Sum.inr (0, 0)) +
                ((R + c + 1) ^ 2 - Real.sqrt D ^ 2)) / (4 * R) := by
              rw [hD]; dsimp only [D]; field_simp [hr1.ne']; ring
          _ = R * (x (Sum.inr (0, 0)) - r1) * (x (Sum.inr (0, 0)) - r2) := by
              dsimp only [r1, r2]; field_simp [hr1.ne']; ring
      have hr2_ge1 : 1 ≤ r2 := by
        have hDge : (R - 1) ^ 2 ≤ D := by dsimp only [D]; nlinarith
        have hsqrt_ge := (le_abs_self (R - 1)).trans
          (Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hDge))
        exact (one_le_div (by linarith)).mpr (by linarith)
      have hr1_le1 : r1 ≤ 1 := by
        have h' := (wildToFarmZ3_mem_Ioc p).2
        rwa [wildToFarmZ3_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb] at h'
      by_contra hlt
      have hxlt1 : x (Sum.inr (0, 0)) < r1 := not_le.mp hlt
      have hxlt2 : x (Sum.inr (0, 0)) < r2 := hxlt1.trans_le (hr1_le1.trans hr2_ge1)
      have hpos := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr1 (sub_neg.mpr hxlt1))
        (sub_neg.mpr hxlt2)
      linarith
  have hz1_le : wildToFarmZ1 p ≤ x (Sum.inl (0, 0)) := by
    rw [wildToFarmZ1_apply, hx1]
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hz3_le (p.hε 0 0).le) le_rfl)
      (add_pos (p.hε 0 0) (p.hd 0)).le
  have hz2_le : wildToFarmZ2 p ≤ x (Sum.inl (1, 0)) := by
    rw [wildToFarmZ2_apply, hx2]
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hz4_le (p.hε 1 0).le) le_rfl)
      (add_pos (p.hε 1 0) (p.hd 1)).le
  exact infIdx_forall_2p1v hz1_le hz2_le hz3_le hz4_le

/-- Exact extinction fixed-point theorem for wild-to-farm transmission (`β 0 1 0 = 0`,
Section 3.3). -/
theorem wildToFarm_extinctionFixedPt {p : ModelParams (Fin 2) (Fin 1)} (hβ₁₂ : p.β 0 1 0 = 0) :
    ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p) = wildToFarmVec p := by
  have hleast :=
    ProbabilityTheory.isLeast_fixedPoints_unitCube_extinctionFixedPt (bpaOffspringLaw p)
  have hmem : wildToFarmVec p ∈ {x : InfIdx (Fin 2) (Fin 1) → ℝ |
      x ∈ Set.Icc (0 : InfIdx (Fin 2) (Fin 1) → ℝ) 1 ∧
        ProbabilityTheory.offspringPGFMap (bpaOffspringLaw p) x = x} :=
    ⟨wildToFarmVec_mem_Icc p, by rw [← bpaPGF_def]; exact wildToFarmVec_fixed hβ₁₂⟩
  have hmin : ∀ x ∈ {x : InfIdx (Fin 2) (Fin 1) → ℝ |
      x ∈ Set.Icc (0 : InfIdx (Fin 2) (Fin 1) → ℝ) 1 ∧
        ProbabilityTheory.offspringPGFMap (bpaOffspringLaw p) x = x},
      wildToFarmVec p ≤ x := fun x hx ↦
    wildToFarmVec_le_of_fixed hβ₁₂ hx.1 (by rw [bpaPGF_def]; exact hx.2)
  exact hleast.unique ⟨hmem, hmin⟩

private lemma wildToFarmZ3_eq_min_of_c0 {p : ModelParams (Fin 2) (Fin 1)}
    (hc0 : wildToFarmC p = 0) :
    wildToFarmZ3 p = if R0pv p 0 0 ≤ 1 then 1 else (R0pv p 0 0)⁻¹ := by
  rw [wildToFarmZ3_apply, hc0]
  split_ifs with hb hr1 hr1
  · norm_num
  · exfalso
    have hr0 : R0pv p 0 0 = 0 := by rw [R0pv_def, hb, zero_mul, zero_mul, zero_div]
    linarith
  · have hpos := (R0pv_pos_of_beta_ne_zero hb).ne'
    have hsq : Real.sqrt ((R0pv p 0 0 + 0 + 1) ^ 2 - 4 * R0pv p 0 0) = 1 - R0pv p 0 0 := by
      rw [show (R0pv p 0 0 + 0 + 1) ^ 2 - 4 * R0pv p 0 0 = (1 - R0pv p 0 0) ^ 2 by ring,
        Real.sqrt_sq (sub_nonneg.mpr hr1)]
    rw [hsq]; field_simp [hpos]; ring
  · have hlt := not_le.mp hr1
    have hsq : Real.sqrt ((R0pv p 0 0 + 0 + 1) ^ 2 - 4 * R0pv p 0 0) = R0pv p 0 0 - 1 := by
      rw [show (R0pv p 0 0 + 0 + 1) ^ 2 - 4 * R0pv p 0 0 = (R0pv p 0 0 - 1) ^ 2 by ring,
        Real.sqrt_sq (sub_nonneg.mpr hlt.le)]
    rw [hsq]; field_simp [(by linarith : R0pv p 0 0 ≠ 0)]; ring

/-- Complete four-regime characterization of the extinction fixed point when `β 0 1 0 = 0` and
`0 < β 1 0 0` (Section 3.3, correcting the omitted mixed regimes of `main.tex:950-951`). -/
theorem wildToFarm_four_regimes {p : ModelParams (Fin 2) (Fin 1)}
    (hβ₁₂ : p.β 0 1 0 = 0) (hβ₂₁ : 0 < p.β 1 0 0) :
    let z := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
    (R0pv p 0 0 ≤ 1 ∧ R0pv p 1 0 ≤ 1 → z = 1) ∧
    (R0pv p 0 0 ≤ 1 ∧ 1 < R0pv p 1 0 →
      z (Sum.inr (1, 0)) = (R0pv p 1 0)⁻¹ ∧ z (Sum.inr (0, 0)) = wildToFarmZ3 p ∧
        z (Sum.inr (0, 0)) < 1 ∧ ∀ idx, z idx ∈ Set.Ioo (0 : ℝ) 1) ∧
    (1 < R0pv p 0 0 ∧ R0pv p 1 0 ≤ 1 →
      z (Sum.inr (1, 0)) = 1 ∧ z (Sum.inl (1, 0)) = 1 ∧
        z (Sum.inr (0, 0)) = (R0pv p 0 0)⁻¹ ∧
        z (Sum.inl (0, 0)) < 1 ∧ z (Sum.inr (0, 0)) < 1) ∧
    (1 < R0pv p 0 0 ∧ 1 < R0pv p 1 0 →
      z (Sum.inr (1, 0)) = (R0pv p 1 0)⁻¹ ∧ z (Sum.inr (0, 0)) = wildToFarmZ3 p ∧
        z (Sum.inr (0, 0)) < (R0pv p 0 0)⁻¹ ∧ ∀ idx, z idx ∈ Set.Ioo (0 : ℝ) 1) := by
  intro z
  have hz : z = wildToFarmVec p := wildToFarm_extinctionFixedPt hβ₁₂
  have hc_pos_of_gt : 1 < R0pv p 1 0 → 0 < wildToFarmC p := fun hr2 ↦ by
    have hz4 : wildToFarmZ4 p < 1 := (wildToFarmZ4_eq_inv hr2) ▸ inv_lt_one_of_one_lt₀ hr2
    rw [wildToFarmC_apply]
    exact div_pos
      (mul_pos (mul_pos (mul_pos hβ₂₁ (p.hε 1 0)) (S0_pos p 1)) (sub_pos.mpr hz4))
      (mul_pos (add_pos (p.hε 1 0) (p.hd 1)) (add_pos (p.hγ 0 0) (p.hd 0)))
  have hz3_lt1_of_cpos : 0 < wildToFarmC p → wildToFarmZ3 p < 1 := fun hc ↦ by
    rw [wildToFarmZ3_apply]
    split_ifs with hb
    · exact inv_lt_one_of_one_lt₀ (by linarith)
    · have hr1 := R0pv_pos_of_beta_ne_zero hb
      have hid : (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0 =
          (wildToFarmC p + 1 - R0pv p 0 0) ^ 2 + 4 * R0pv p 0 0 * wildToFarmC p := by ring
      have hDlt : |wildToFarmC p + 1 - R0pv p 0 0| ^ 2 <
          (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0 := by
        rw [sq_abs, hid]; linarith [mul_pos hr1 hc]
      have hsqrt := (le_abs_self (wildToFarmC p + 1 - R0pv p 0 0)).trans_lt
        (Real.lt_sqrt_of_sq_lt hDlt)
      exact (div_lt_one (by linarith)).mpr (by linarith)
  have hIoo_all : wildToFarmZ3 p < 1 → wildToFarmZ4 p < 1 →
      ∀ idx, z idx ∈ Set.Ioo (0 : ℝ) 1 := by
    intro hz3_lt hz4_lt
    have hz3m := wildToFarmZ3_mem_Ioc p; have hz4m := wildToFarmZ4_mem_Ioc p
    have he0 := p.hε 0 0; have hd0 := p.hd 0; have he1 := p.hε 1 0; have hd1 := p.hd 1
    rw [hz]
    refine infIdx_forall_2p1v ?_ ?_ ⟨hz3m.1, hz3_lt⟩ ⟨hz4m.1, hz4_lt⟩
    · rw [wildToFarmVec_inl_zero, wildToFarmZ1_apply]
      exact ⟨div_pos (by nlinarith [hz3m.1]) (by linarith),
        (div_lt_one (by linarith)).mpr (by nlinarith)⟩
    · rw [wildToFarmVec_inl_one, wildToFarmZ2_apply]
      exact ⟨div_pos (by nlinarith [hz4m.1]) (by linarith),
        (div_lt_one (by linarith)).mpr (by nlinarith)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hr1, hr2⟩
    have hc0 := wildToFarmC_eq_zero_of_le_one hr2
    have hz4 := wildToFarmZ4_eq_one hr2
    have hz3 : wildToFarmZ3 p = 1 := by
      rw [wildToFarmZ3_eq_min_of_c0 hc0, ite_eq_left_iff.mpr fun hn ↦ absurd hr1 hn]
    have hz1 : wildToFarmZ1 p = 1 := by
      rw [wildToFarmZ1_apply, hz3, mul_one, div_self (add_pos (p.hε 0 0) (p.hd 0)).ne']
    have hz2 : wildToFarmZ2 p = 1 := by
      rw [wildToFarmZ2_apply, hz4, mul_one, div_self (add_pos (p.hε 1 0) (p.hd 1)).ne']
    rw [hz]; exact funext <| infIdx_forall_2p1v hz1 hz2 hz3 hz4
  · rintro ⟨_, hr2⟩
    have hz4 := wildToFarmZ4_eq_inv hr2
    have hz3_lt := hz3_lt1_of_cpos (hc_pos_of_gt hr2)
    have hz4_lt : wildToFarmZ4 p < 1 := hz4 ▸ inv_lt_one_of_one_lt₀ hr2
    exact ⟨by rw [hz, wildToFarmVec_inr_one, hz4], by rw [hz, wildToFarmVec_inr_zero],
      by rw [hz, wildToFarmVec_inr_zero]; exact hz3_lt, hIoo_all hz3_lt hz4_lt⟩
  · rintro ⟨hr1, hr2⟩
    have hc0 := wildToFarmC_eq_zero_of_le_one hr2
    have hz4 := wildToFarmZ4_eq_one hr2
    have hz3 : wildToFarmZ3 p = (R0pv p 0 0)⁻¹ := by
      rw [wildToFarmZ3_eq_min_of_c0 hc0, ite_eq_right_iff.mpr fun hle ↦ absurd hr1 hle.not_gt]
    have hz3_lt : wildToFarmZ3 p < 1 := hz3 ▸ inv_lt_one_of_one_lt₀ hr1
    have he0 := p.hε 0 0; have hd0 := p.hd 0
    have hz1_lt : wildToFarmZ1 p < 1 := by
      rw [wildToFarmZ1_apply]; exact (div_lt_one (by linarith)).mpr (by nlinarith)
    have hz2 : wildToFarmZ2 p = 1 := by
      rw [wildToFarmZ2_apply, hz4, mul_one, div_self (add_pos (p.hε 1 0) (p.hd 1)).ne']
    exact ⟨by rw [hz, wildToFarmVec_inr_one, hz4], by rw [hz, wildToFarmVec_inl_one, hz2],
      by rw [hz, wildToFarmVec_inr_zero, hz3], by rw [hz, wildToFarmVec_inl_zero]; exact hz1_lt,
      by rw [hz, wildToFarmVec_inr_zero]; exact hz3_lt⟩
  · rintro ⟨hr1, hr2⟩
    have hc := hc_pos_of_gt hr2
    have hz4 := wildToFarmZ4_eq_inv hr2
    have hz4_lt : wildToFarmZ4 p < 1 := hz4 ▸ inv_lt_one_of_one_lt₀ hr2
    have hb : p.β 0 0 0 ≠ 0 := fun h0 ↦ by
      have hr0 : R0pv p 0 0 = 0 := by rw [R0pv_def, h0, zero_mul, zero_mul, zero_div]
      linarith
    have hz3_lt_inv : wildToFarmZ3 p < (R0pv p 0 0)⁻¹ := by
      rw [wildToFarmZ3_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      have hid : (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0 =
          (R0pv p 0 0 + wildToFarmC p - 1) ^ 2 + 4 * wildToFarmC p := by ring
      have hsq_lt : (R0pv p 0 0 + wildToFarmC p - 1) ^ 2 <
          (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0 := by rw [hid]; linarith
      have hsqrt := Real.lt_sqrt_of_sq_lt hsq_lt
      have hnum : R0pv p 0 0 + wildToFarmC p + 1 -
          Real.sqrt ((R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0) < 2 := by linarith
      calc ((R0pv p 0 0 + wildToFarmC p + 1) -
            Real.sqrt ((R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0)) /
            (2 * R0pv p 0 0)
        _ < 2 / (2 * R0pv p 0 0) := div_lt_div_of_pos_right hnum (by linarith)
        _ = (R0pv p 0 0)⁻¹ := by field_simp [(by linarith : R0pv p 0 0 ≠ 0)]
    have hz3_lt1 : wildToFarmZ3 p < 1 := hz3_lt_inv.trans (inv_lt_one_of_one_lt₀ hr1)
    exact ⟨by rw [hz, wildToFarmVec_inr_one, hz4], by rw [hz, wildToFarmVec_inr_zero],
      by rw [hz, wildToFarmVec_inr_zero]; exact hz3_lt_inv, hIoo_all hz3_lt1 hz4_lt⟩

/-- Concrete counterexample refuting the swapped wild-to-farm fixed-point equations
(`main.tex:915-920`), where `z₃ = 1/R_{01}` and `z₄` was coupled to `z₃`. -/
theorem literal_wildToFarm_eq_counterexample :
    ∃ p : ModelParams (Fin 2) (Fin 1),
      p.β 0 1 0 = 0 ∧ 0 < p.β 1 0 0 ∧ 1 < R0pv p 0 0 ∧ 1 < R0pv p 1 0 ∧
      (let z := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
       let c_lit := p.β 1 0 0 * (R0pv p 0 0 - 1) * (p.γ 0 0 + p.d 0) /
         (p.β 0 0 0 * (p.γ 1 0 + p.d 1))
       z (Sum.inr (0, 0)) ≠ (R0pv p 0 0)⁻¹ ∧
       R0pv p 1 0 * z (Sum.inr (1, 0)) ^ 2 -
         (R0pv p 1 0 + c_lit + 1) * z (Sum.inr (1, 0)) + 1 ≠ 0) := by
  let p := witnessParams2P1V 1 zero_lt_one 8 0 4 8 (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hβ₁₂ : p.β 0 1 0 = 0 := by norm_num [p]
  have hβ₂₁ : 0 < p.β 1 0 0 := by norm_num [p]
  have hr1 : 1 < R0pv p 0 0 := by norm_num [p, R0pv_def, S0_apply]
  have hr2 : 1 < R0pv p 1 0 := by norm_num [p, R0pv_def, S0_apply]
  have h4 := (wildToFarm_four_regimes hβ₁₂ hβ₂₁).2.2.2 ⟨hr1, hr2⟩
  refine ⟨p, hβ₁₂, hβ₂₁, hr1, hr2, h4.2.2.1.ne, ?_⟩
  rw [h4.1]; norm_num [p, R0pv_def, S0_apply]

/-- Concrete counterexample refuting the literal formula for `R_{02}` at `main.tex:922`,
which erroneously uses `d₁` instead of `d₂` in the denominator. -/
theorem literal_wildToFarm_R02_counterexample :
    ∃ p : ModelParams (Fin 2) (Fin 1),
      p.β 1 1 0 * p.ε 1 0 * S0 p 1 / ((p.ε 1 0 + p.d 0) * (p.γ 1 0 + p.d 0)) ≠ R0pv p 1 0 := by
  let p : ModelParams (Fin 2) (Fin 1) :=
    { b := fun _ ↦ 1, d := fun q ↦ if q = 0 then 1 else 2, ε := fun _ _ ↦ 1,
      γ := fun _ _ ↦ 1, β := fun _ _ _ ↦ 1, hb := fun _ ↦ zero_lt_one,
      hd := fun q ↦ by split_ifs <;> norm_num, hε := fun _ _ ↦ zero_lt_one,
      hγ := fun _ _ ↦ zero_lt_one, hβ := fun _ _ _ ↦ zero_le_one }
  exact ⟨p, by norm_num [p, R0pv_def, S0_apply]⟩

/-- Concrete counterexample refuting `main.tex:944` (`z₄` formula omitting `R_{02}` in the
denominator `2 * R_{02}`). -/
theorem literal_wildToFarm_z4_counterexample :
    ∃ p : ModelParams (Fin 2) (Fin 1),
      p.β 0 1 0 = 0 ∧ 0 < p.β 1 0 0 ∧ 1 < R0pv p 0 0 ∧ 1 < R0pv p 1 0 ∧
      (let c_lit := p.β 1 0 0 * (R0pv p 0 0 - 1) * (p.γ 0 0 + p.d 0) /
         (p.β 0 0 0 * (p.γ 1 0 + p.d 1))
       let z4_lit := ((R0pv p 1 0 + c_lit + 1) -
         Real.sqrt ((R0pv p 1 0 + c_lit + 1) ^ 2 - 4 * R0pv p 1 0)) / 2
       z4_lit ≠ ((R0pv p 1 0 + c_lit + 1) -
         Real.sqrt ((R0pv p 1 0 + c_lit + 1) ^ 2 - 4 * R0pv p 1 0)) / (2 * R0pv p 1 0) ∧
       z4_lit ≠ ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p) (Sum.inr (1, 0))) := by
  let p := witnessParams2P1V 1 zero_lt_one 8 0 4 8 (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hβ₁₂ : p.β 0 1 0 = 0 := by norm_num [p]
  have hβ₂₁ : 0 < p.β 1 0 0 := by norm_num [p]
  have hr1 : 1 < R0pv p 0 0 := by norm_num [p, R0pv_def, S0_apply]
  have hr2 : 1 < R0pv p 1 0 := by norm_num [p, R0pv_def, S0_apply]
  have hval : R0pv p 0 0 = 2 ∧ R0pv p 1 0 = 2 ∧
      p.β 1 0 0 * (R0pv p 0 0 - 1) * (p.γ 0 0 + p.d 0) /
        (p.β 0 0 0 * (p.γ 1 0 + p.d 1)) = 1 / 2 := by
    norm_num [p, R0pv_def, S0_apply]
  have h4 := (wildToFarm_four_regimes hβ₁₂ hβ₂₁).2.2.2 ⟨hr1, hr2⟩
  refine ⟨p, hβ₁₂, hβ₂₁, hr1, hr2, ?_, ?_⟩
  · rw [hval.2.2, hval.2.1]
    have hsq : Real.sqrt (17 / 4 : ℝ) < 7 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    intro heq
    have h1 : (7 / 2 - Real.sqrt (17 / 4 : ℝ)) / 2 = (7 / 2 - Real.sqrt (17 / 4 : ℝ)) / 4 := by
      convert heq using 2 <;> norm_num
    linarith
  · rw [h4.1, hval.2.2, hval.2.1]
    intro heq
    have hsq : Real.sqrt ((2 + 1 / 2 + 1 : ℝ) ^ 2 - 4 * 2) = 5 / 2 := by linarith
    have hsq2 := congrArg (· ^ 2) hsq
    rw [Real.sq_sqrt (by norm_num)] at hsq2
    norm_num at hsq2

/-- Concrete counterexample showing that both omitted mixed regimes (`R₀₁ ≤ 1 < R₀₂` and
`R₀₁ > 1 ≥ R₀₂`) in `main.tex:950-951` yield extinction probability `< 1` for suitable initial
conditions (in particular, `R₀₁ ≤ 1 < R₀₂` gives `P_ext < 1` even when starting in species 1). -/
theorem literal_wildToFarm_boundary_counterexample :
    (∃ p₁ : ModelParams (Fin 2) (Fin 1),
      p₁.β 0 1 0 = 0 ∧ 0 < p₁.β 1 0 0 ∧ R0pv p₁ 0 0 ≤ 1 ∧ 1 < R0pv p₁ 1 0 ∧
      extProb (ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p₁)) 0 0 1 0 < 1 ∧
      extProb (ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p₁)) 0 0 0 1 < 1) ∧
    (∃ p₂ : ModelParams (Fin 2) (Fin 1),
      p₂.β 0 1 0 = 0 ∧ 0 < p₂.β 1 0 0 ∧ 1 < R0pv p₂ 0 0 ∧ R0pv p₂ 1 0 ≤ 1 ∧
      extProb (ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p₂)) 0 0 1 0 < 1) := by
  let p₁ := witnessParams2P1V 2 (by norm_num) 0 0 4 8 le_rfl le_rfl (by norm_num) (by norm_num)
  let p₂ := witnessParams2P1V 2 (by norm_num) 8 0 4 0 (by norm_num) le_rfl (by norm_num) le_rfl
  constructor
  · have hβ₁₂ : p₁.β 0 1 0 = 0 := by norm_num [p₁]
    have hβ₂₁ : 0 < p₁.β 1 0 0 := by norm_num [p₁]
    have hr1 : R0pv p₁ 0 0 ≤ 1 := by norm_num [p₁, R0pv_def, S0_apply]
    have hr2 : 1 < R0pv p₁ 1 0 := by norm_num [p₁, R0pv_def, S0_apply]
    have hreg := (wildToFarm_four_regimes hβ₁₂ hβ₂₁).2.1 ⟨hr1, hr2⟩
    exact ⟨p₁, hβ₁₂, hβ₂₁, hr1, hr2,
      by simp [extProb_apply, (hreg.2.2.2 (Sum.inr (0, 0))).2],
      by simp [extProb_apply, (hreg.2.2.2 (Sum.inr (1, 0))).2]⟩
  · have hβ₁₂ : p₂.β 0 1 0 = 0 := by norm_num [p₂]
    have hβ₂₁ : 0 < p₂.β 1 0 0 := by norm_num [p₂]
    have hr1 : 1 < R0pv p₂ 0 0 := by norm_num [p₂, R0pv_def, S0_apply]
    have hr2 : R0pv p₂ 1 0 ≤ 1 := by norm_num [p₂, R0pv_def, S0_apply]
    have hreg := (wildToFarm_four_regimes hβ₁₂ hβ₂₁).2.2.1 ⟨hr1, hr2⟩
    exact ⟨p₂, hβ₁₂, hβ₂₁, hr1, hr2, by simp [extProb_apply, hreg.2.2.2.2]⟩

/-- Extinction and outbreak probability threshold theorem for wild-to-farm transmission
(`eq:P_2nonfec1`, `main.tex:948-958`, `β 0 1 0 = 0`), covering all four `(R_{01}, R_{02})`
regimes. -/
theorem wildToFarm_extinction_outbreak {p : ModelParams (Fin 2) (Fin 1)} (hβ₁₂ : p.β 0 1 0 = 0)
    (α₀ : InfIdx (Fin 2) (Fin 1) → ℕ) :
    let _ : MeasurableSpace (OffspringEvent (Fin 2)) := ⊤
    let z := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
    let P_ext := (ProbabilityTheory.canonicalSubstMeasure (bpaEventPMF p)).real
      {ω | ∃ t : ℕ, ProbabilityTheory.canonicalSubstProcess bpaOffspring α₀ t ω = 0}
    let l₁ := α₀ (Sum.inl (0, 0))
    let l₂ := α₀ (Sum.inl (1, 0))
    let i₁ := α₀ (Sum.inr (0, 0))
    let i₂ := α₀ (Sum.inr (1, 0))
    (z = wildToFarmVec p ∧ P_ext = extProb (wildToFarmVec p) l₁ l₂ i₁ i₂ ∧
      1 - P_ext = 1 - extProb (wildToFarmVec p) l₁ l₂ i₁ i₂) ∧
    (R0pv p 0 0 ≤ 1 ∧ R0pv p 1 0 ≤ 1 → P_ext = 1 ∧ 1 - P_ext = 0) ∧
    (0 < p.β 1 0 0 → R0pv p 0 0 ≤ 1 ∧ 1 < R0pv p 1 0 →
      (∀ idx, z idx ∈ Set.Ioo (0 : ℝ) 1) ∧ (α₀ ≠ 0 → P_ext < 1 ∧ 0 < 1 - P_ext)) ∧
    (1 < R0pv p 0 0 ∧ R0pv p 1 0 ≤ 1 →
      P_ext = wildToFarmZ1 p ^ l₁ * (R0pv p 0 0)⁻¹ ^ i₁ ∧
      (l₁ + i₁ ≠ 0 → P_ext < 1 ∧ 0 < 1 - P_ext)) ∧
    (1 < R0pv p 0 0 ∧ 1 < R0pv p 1 0 →
      (∀ idx, z idx ∈ Set.Ioo (0 : ℝ) 1) ∧ (α₀ ≠ 0 → P_ext < 1 ∧ 0 < 1 - P_ext)) := by
  intro m z P_ext l₁ l₂ i₁ i₂
  have hm : @MeasurableSingletonClass (OffspringEvent (Fin 2)) m := ⟨fun _ ↦ trivial⟩
  have hfix_vec : z = wildToFarmVec p := wildToFarm_extinctionFixedPt hβ₁₂
  have hext0 : P_ext = extProb z l₁ l₂ i₁ i₂ := (ihn_extinction_outbreak p α₀).1.1
  have hext : P_ext = extProb (wildToFarmVec p) l₁ l₂ i₁ i₂ := by rwa [hfix_vec] at hext0
  have hpe_prod (hz_lt : ∀ idx, z idx ∈ Set.Ioo (0 : ℝ) 1) (hαne : α₀ ≠ 0) :
      P_ext < 1 ∧ 0 < 1 - P_ext := by
    obtain ⟨idx₀, hidx₀⟩ := Function.ne_iff.mp hαne
    have hpos₀ : 0 < α₀ idx₀ := Nat.pos_of_ne_zero hidx₀
    have hprod_eq : extProb z l₁ l₂ i₁ i₂ = ∏ idx : InfIdx (Fin 2) (Fin 1), z idx ^ α₀ idx := by
      rw [extProb_apply, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type,
        Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Fin.prod_univ_one, l₁, l₂, i₁, i₂]; ring
    have hlt_prod : ∏ idx : InfIdx (Fin 2) (Fin 1), z idx ^ α₀ idx < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun idx ↦ z idx ^ α₀ idx) (Finset.mem_univ idx₀)]
      have hle1 : ∏ idx ∈ Finset.univ.erase idx₀, z idx ^ α₀ idx ≤ 1 :=
        Finset.prod_le_one₀ (fun idx _ ↦ pow_nonneg (hz_lt idx).1.le _)
          (fun idx _ ↦ pow_le_one₀ (hz_lt idx).1.le (hz_lt idx).2.le)
      have hlt1 : z idx₀ ^ α₀ idx₀ < 1 :=
        pow_lt_one₀ (hz_lt idx₀).1.le (hz_lt idx₀).2 hpos₀.ne'
      nlinarith [pow_nonneg (hz_lt idx₀).1.le (α₀ idx₀)]
    have hpe : P_ext < 1 := by rwa [hext0, hprod_eq]
    exact ⟨hpe, sub_pos.mpr hpe⟩
  refine ⟨⟨hfix_vec, hext, congrArg (1 - ·) hext⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hr1, hr2⟩
    have hc0 := wildToFarmC_eq_zero_of_le_one hr2
    have hz4 := wildToFarmZ4_eq_one hr2
    have hz3 : wildToFarmZ3 p = 1 := by
      rw [wildToFarmZ3_eq_min_of_c0 hc0, ite_eq_left_iff.mpr fun hn ↦ absurd hr1 hn]
    have hz1 : wildToFarmZ1 p = 1 := by
      rw [wildToFarmZ1_apply, hz3, mul_one, div_self (add_pos (p.hε 0 0) (p.hd 0)).ne']
    have hz2 : wildToFarmZ2 p = 1 := by
      rw [wildToFarmZ2_apply, hz4, mul_one, div_self (add_pos (p.hε 1 0) (p.hd 1)).ne']
    have h1 : P_ext = 1 := by
      simp only [hext, extProb_apply, wildToFarmVec_inl_zero, wildToFarmVec_inl_one,
        wildToFarmVec_inr_zero, wildToFarmVec_inr_one, hz1, hz2, hz3, hz4, one_pow, mul_one]
    exact ⟨h1, by rw [h1, sub_self]⟩
  · intro hβ₂₁ hreg
    have hzIoo := ((wildToFarm_four_regimes hβ₁₂ hβ₂₁).2.1 hreg).2.2.2
    exact ⟨hzIoo, hpe_prod hzIoo⟩
  · rintro ⟨hr1, hr2⟩
    have hc0 := wildToFarmC_eq_zero_of_le_one hr2
    have hz4 := wildToFarmZ4_eq_one hr2
    have hz3 : wildToFarmZ3 p = (R0pv p 0 0)⁻¹ := by
      rw [wildToFarmZ3_eq_min_of_c0 hc0, ite_eq_right_iff.mpr fun hle ↦ absurd hr1 hle.not_gt]
    have hz2 : wildToFarmZ2 p = 1 := by
      rw [wildToFarmZ2_apply, hz4, mul_one, div_self (add_pos (p.hε 1 0) (p.hd 1)).ne']
    have hpe_eq : P_ext = wildToFarmZ1 p ^ l₁ * (R0pv p 0 0)⁻¹ ^ i₁ := by
      simp only [hext, extProb_apply, wildToFarmVec_inl_zero, wildToFarmVec_inl_one,
        wildToFarmVec_inr_zero, wildToFarmVec_inr_one, hz2, hz4, hz3, one_pow, mul_one]
    refine ⟨hpe_eq, fun hne ↦ ?_⟩
    have hz3_mem := wildToFarmZ3_mem_Ioc p
    have hz3_lt : (R0pv p 0 0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    have hz3_pos : 0 < (R0pv p 0 0)⁻¹ := inv_pos.mpr (zero_lt_one.trans hr1)
    have hz1_pos : 0 < wildToFarmZ1 p := by
      rw [wildToFarmZ1_apply, hz3]
      exact div_pos (by nlinarith [p.hε 0 0, p.hd 0]) (add_pos (p.hε 0 0) (p.hd 0))
    have hz1_lt : wildToFarmZ1 p < 1 := by
      rw [wildToFarmZ1_apply, hz3]
      exact (div_lt_one (add_pos (p.hε 0 0) (p.hd 0))).mpr (by nlinarith [p.hε 0 0])
    have hpe : P_ext < 1 := by
      rw [hpe_eq]
      by_cases hl1 : l₁ = 0
      · have hi1 : i₁ ≠ 0 := by omega
        rw [hl1, pow_zero, one_mul]
        exact pow_lt_one₀ hz3_pos.le hz3_lt hi1
      · have h1 := pow_lt_one₀ hz1_pos.le hz1_lt hl1
        have h2 : (R0pv p 0 0)⁻¹ ^ i₁ ≤ 1 := pow_le_one₀ hz3_pos.le hz3_lt.le
        nlinarith [pow_nonneg hz1_pos.le l₁]
    exact ⟨hpe, sub_pos.mpr hpe⟩
  · rintro ⟨hr1, hr2⟩
    have hz4 := wildToFarmZ4_eq_inv hr2
    have hz4_lt : wildToFarmZ4 p < 1 := hz4 ▸ inv_lt_one_of_one_lt₀ hr2
    have hz4_mem := wildToFarmZ4_mem_Ioc p
    have hz3_mem := wildToFarmZ3_mem_Ioc p
    have hb0 : p.β 0 0 0 ≠ 0 := fun h0 ↦ by
      have hr0 : R0pv p 0 0 = 0 := by rw [R0pv_def, h0, zero_mul, zero_mul, zero_div]
      linarith
    have hz3_lt : wildToFarmZ3 p < 1 := by
      rw [wildToFarmZ3_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb0]
      have hid : (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0 =
          (R0pv p 0 0 + wildToFarmC p - 1) ^ 2 + 4 * wildToFarmC p := by ring
      have hc := wildToFarmC_nonneg p
      have hsq_le : (R0pv p 0 0 + wildToFarmC p - 1) ^ 2 ≤
          (R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0 := by rw [hid]; linarith
      have hsqrt : R0pv p 0 0 + wildToFarmC p - 1 ≤
          Real.sqrt ((R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0) :=
        Real.le_sqrt_of_sq_le hsq_le
      have hle_inv : ((R0pv p 0 0 + wildToFarmC p + 1) -
          Real.sqrt ((R0pv p 0 0 + wildToFarmC p + 1) ^ 2 - 4 * R0pv p 0 0)) /
          (2 * R0pv p 0 0) ≤ (R0pv p 0 0)⁻¹ := by
        rw [div_le_iff₀ (by linarith)]
        have hmul : (R0pv p 0 0)⁻¹ * (2 * R0pv p 0 0) = 2 := by
          field_simp [(zero_lt_one.trans hr1).ne']
        linarith
      exact hle_inv.trans_lt (inv_lt_one_of_one_lt₀ hr1)
    have hzIoo : ∀ idx, z idx ∈ Set.Ioo (0 : ℝ) 1 := by
      have he0 := p.hε 0 0; have hd0 := p.hd 0; have he1 := p.hε 1 0; have hd1 := p.hd 1
      rw [hfix_vec]
      refine infIdx_forall_2p1v ?_ ?_ ⟨hz3_mem.1, hz3_lt⟩ ⟨hz4_mem.1, hz4_lt⟩
      · rw [wildToFarmVec_inl_zero, wildToFarmZ1_apply]
        exact ⟨div_pos (by nlinarith [hz3_mem.1]) (by linarith),
          (div_lt_one (by linarith)).mpr (by nlinarith)⟩
      · rw [wildToFarmVec_inl_one, wildToFarmZ2_apply]
        exact ⟨div_pos (by nlinarith [hz4_mem.1]) (by linarith),
          (div_lt_one (by linarith)).mpr (by nlinarith)⟩
    exact ⟨hzIoo, hpe_prod hzIoo⟩

end WildToFarm

/-! ### 4. Section 3.4: Viral Hemorrhagic Septicaemia (`β₁₂ = 0`, `β₂₂ = 0`) -/

section VHS

/-- Exact extinction fixed-point vector for VHS (`β 0 1 0 = 0`, `β 1 1 0 = 0`, Section 3.4):
species 2 is a dead-end host (`z₂ = z₄ = 1`) and species 1 follows `z₃ = min(1, 1/R₀₁)`. -/
theorem vhs_extinctionFixedPt {p : ModelParams (Fin 2) (Fin 1)}
    (hβ₁₂ : p.β 0 1 0 = 0) (hβ₂₂ : p.β 1 1 0 = 0) :
    let z := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
    let z₃ := if R0pv p 0 0 ≤ 1 then 1 else (R0pv p 0 0)⁻¹
    z (Sum.inl (0, 0)) = (p.ε 0 0 * z₃ + p.d 0) / (p.ε 0 0 + p.d 0) ∧
    z (Sum.inl (1, 0)) = 1 ∧ z (Sum.inr (0, 0)) = z₃ ∧ z (Sum.inr (1, 0)) = 1 := by
  have hz := wildToFarm_extinctionFixedPt hβ₁₂
  have hr2 : R0pv p 1 0 ≤ 1 := by rw [R0pv_def, hβ₂₂, zero_mul, zero_mul, zero_div]; norm_num
  have hz4 := wildToFarmZ4_eq_one hr2
  have hz3 := wildToFarmZ3_eq_min_of_c0 (wildToFarmC_eq_zero_of_le_one hr2)
  have hz2 : wildToFarmZ2 p = 1 := by
    rw [wildToFarmZ2_apply, hz4, mul_one, div_self (add_pos (p.hε 1 0) (p.hd 1)).ne']
  have hz1 : wildToFarmZ1 p =
      (p.ε 0 0 * (if R0pv p 0 0 ≤ 1 then 1 else (R0pv p 0 0)⁻¹) + p.d 0) /
        (p.ε 0 0 + p.d 0) := by
    rw [wildToFarmZ1_apply, hz3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hz, wildToFarmVec_inl_zero, hz1]
  · rw [hz, wildToFarmVec_inl_one, hz2]
  · rw [hz, wildToFarmVec_inr_zero, hz3]
  · rw [hz, wildToFarmVec_inr_one, hz4]

/-- Concrete counterexample refuting the literal Section 3.4 fixed-point equation
`main.tex:1037` (`β₂₁ S₁⁰ z₁ z₄ + γ₂ + d₂ = (β₂₁ S₁⁰ + γ₂ + d₂) z₄`) and formula
`main.tex:1050` (`z₄ = 1/(c+1)` vs true `z₄ = 1`). -/
theorem literal_vhs_eq_counterexample :
    ∃ p : ModelParams (Fin 2) (Fin 1),
      p.β 0 1 0 = 0 ∧ p.β 1 1 0 = 0 ∧ 0 < p.β 1 0 0 ∧ 1 < R0pv p 0 0 ∧
      (let z := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
       let c_lit := p.β 1 0 0 * (R0pv p 0 0 - 1) * (p.γ 0 0 + p.d 0) /
         (p.β 0 0 0 * (p.γ 1 0 + p.d 1))
       p.β 1 0 0 * S0 p 0 * z (Sum.inl (0, 0)) * z (Sum.inr (1, 0)) + p.γ 1 0 + p.d 1 ≠
         (p.β 1 0 0 * S0 p 0 + p.γ 1 0 + p.d 1) * z (Sum.inr (1, 0)) ∧
       z (Sum.inr (1, 0)) ≠ (c_lit + 1)⁻¹) := by
  let p := witnessParams2P1V 2 (by norm_num) 8 0 4 0 (by norm_num) le_rfl (by norm_num) le_rfl
  have hβ₁₂ : p.β 0 1 0 = 0 := by norm_num [p]
  have hβ₂₂ : p.β 1 1 0 = 0 := by norm_num [p]
  have hβ₂₁ : 0 < p.β 1 0 0 := by norm_num [p]
  have hr1 : 1 < R0pv p 0 0 := by norm_num [p, R0pv_def, S0_apply]
  obtain ⟨hz1, -, -, hz4⟩ := vhs_extinctionFixedPt hβ₁₂ hβ₂₂
  refine ⟨p, hβ₁₂, hβ₂₂, hβ₂₁, hr1, ?_, ?_⟩
  · rw [hz1, hz4]; norm_num [p, R0pv_def, S0_apply]
  · rw [hz4]; norm_num [p, R0pv_def, S0_apply]

/-- Extinction and outbreak probability threshold theorem for VHS (`eq:P_2noinfec`,
`main.tex:1057-1066`, `β 0 1 0 = 0`, `β 1 1 0 = 0`): because species 2 is a dead-end host
(`z₂ = z₄ = 1`), `P_ext` depends only on `R₀₁` and the species-1 initial counts `(l₁, i₁)`. -/
theorem vhs_extinction_outbreak {p : ModelParams (Fin 2) (Fin 1)}
    (hβ₁₂ : p.β 0 1 0 = 0) (hβ₂₂ : p.β 1 1 0 = 0) (α₀ : InfIdx (Fin 2) (Fin 1) → ℕ) :
    let _ : MeasurableSpace (OffspringEvent (Fin 2)) := ⊤
    let z := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
    let P_ext := (ProbabilityTheory.canonicalSubstMeasure (bpaEventPMF p)).real
      {ω | ∃ t : ℕ, ProbabilityTheory.canonicalSubstProcess bpaOffspring α₀ t ω = 0}
    let l₁ := α₀ (Sum.inl (0, 0))
    let i₁ := α₀ (Sum.inr (0, 0))
    (P_ext = z (Sum.inl (0, 0)) ^ l₁ * z (Sum.inr (0, 0)) ^ i₁ ∧
      1 - P_ext = 1 - z (Sum.inl (0, 0)) ^ l₁ * z (Sum.inr (0, 0)) ^ i₁) ∧
    (R0pv p 0 0 ≤ 1 → P_ext = 1 ∧ 1 - P_ext = 0) ∧
    (1 < R0pv p 0 0 →
      z (Sum.inr (0, 0)) = (R0pv p 0 0)⁻¹ ∧
      z (Sum.inl (0, 0)) = (p.ε 0 0 * (R0pv p 0 0)⁻¹ + p.d 0) / (p.ε 0 0 + p.d 0) ∧
      (l₁ + i₁ ≠ 0 → P_ext < 1 ∧ 0 < 1 - P_ext) ∧
      (l₁ = 0 ∧ i₁ = 0 → P_ext = 1 ∧ 1 - P_ext = 0)) := by
  intro m z P_ext l₁ i₁
  have hm : @MeasurableSingletonClass (OffspringEvent (Fin 2)) m := ⟨fun _ ↦ trivial⟩
  have hr2 : R0pv p 1 0 ≤ 1 := by rw [R0pv_def, hβ₂₂, zero_mul, zero_mul, zero_div]; norm_num
  obtain ⟨hz1, hz2, hz3, hz4⟩ := vhs_extinctionFixedPt hβ₁₂ hβ₂₂
  change z (Sum.inl (0, 0)) = _ at hz1
  change z (Sum.inl (1, 0)) = 1 at hz2
  change z (Sum.inr (0, 0)) = _ at hz3
  change z (Sum.inr (1, 0)) = 1 at hz4
  have hwtf := wildToFarm_extinction_outbreak hβ₁₂ α₀
  have hext0 : P_ext = extProb z l₁ (α₀ (Sum.inl (1, 0))) i₁ (α₀ (Sum.inr (1, 0))) :=
    (ihn_extinction_outbreak p α₀).1.1
  have hpe_eq : P_ext = z (Sum.inl (0, 0)) ^ l₁ * z (Sum.inr (0, 0)) ^ i₁ := by
    rw [hext0, extProb_apply, hz2, hz4, one_pow, one_pow, mul_one, mul_one]
  refine ⟨⟨hpe_eq, congrArg (1 - ·) hpe_eq⟩, fun hr1 ↦ hwtf.2.1 ⟨hr1, hr2⟩, fun hr1 ↦ ?_⟩
  have hz3_eq : z (Sum.inr (0, 0)) = (R0pv p 0 0)⁻¹ := by
    rw [hz3, ite_eq_right_iff.mpr fun hle ↦ absurd hr1 hle.not_gt]
  have hz1_eq : z (Sum.inl (0, 0)) =
      (p.ε 0 0 * (R0pv p 0 0)⁻¹ + p.d 0) / (p.ε 0 0 + p.d 0) := by
    rw [hz1, ite_eq_right_iff.mpr fun hle ↦ absurd hr1 hle.not_gt]
  refine ⟨hz3_eq, hz1_eq, fun hne ↦ (hwtf.2.2.2.1 ⟨hr1, hr2⟩).2 hne, ?_⟩
  rintro ⟨hl0, hi0⟩
  have h1 : P_ext = 1 := by rw [hpe_eq, hl0, hi0, pow_zero, pow_zero, mul_one]
  exact ⟨h1, by rw [h1, sub_self]⟩

end VHS
end

end Papers.arxiv_2405_20264
