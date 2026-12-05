module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Kucharski, "Dimension-free estimates
   for positivity-preserving Riesz transforms related to Schr\"odinger operators with certain
   potentials", arXiv:2405.01415, https://arxiv.org/abs/2405.01415 (DOI:
   https://doi.org/10.4064/sm250507-8-1, Studia Mathematica). Original paper copyright (c)
   2026 Maciej Kucharski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2405_01415.Factorization
public import Papers.arxiv_2405_01415.OneDimEstimate

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dimension-Free $L^\infty$ Estimates for Positivity-Preserving Riesz Transforms

This module formalizes Section 4 (`\label{sec:Linf}`, `\label{eq:ectd}`, `\label{eq:xexmax}`,
`\label{thm1'}`, `\label{thm1}`) of Maciej Kucharski, *Dimension-free estimates for
positivity-preserving Riesz transforms related to Schrödinger operators with certain potentials*
(`arXiv:2405.01415`), proved entirely under standard Lean axioms:

1. **Large-time exponential decay (`[KucharskiWrobelSchrodinger, Lemma 4.1]`, `\label{eq:ectd}`)**:
   `oneDimSemigroup_decay_large_t` proved unconditionally by iterating
   `schrodingerSemigroup1D_add_one_le` on the `N = 1` bound from `oneDimSemigroup_decay_small_t`,
   and `semigroup_one_decay_tail` giving prefactor-free exponential decay for `t ≥ 2` and the
   split tail bound for `t ≥ 4`.
2. **Elementary power-sum and peak bounds (`\label{eq:xexmax}`)**:
   `rpow_mul_exp_neg_mul_le`, `sum_rpow_le_rpow_sum` (`0 < a ≤ 1`), and
   `rpow_sum_le_card_mul_sum_rpow` (`1 ≤ a`).
3. **Time integrability and joint measurability**:
   `integrableOn_schrodingerSemigroup_one_mul_rpow`,
   `integrableOn_schrodingerSemigroup_mul_rpow_of_memLp`, and
   `aestronglyMeasurable_rieszTransform_top`.
4. **Main dimension-free $L^\infty$ bounds (`\label{thm1'}`, `\label{thm1}`)**:
   `rieszTransform_one_pointwise_le`, `rieszTransform_one_norm_le`, `rieszTransform_LInf_bounded`,
   and the concrete 3D harmonic oscillator witness `harmonicOscillator_LInf_witness`.

## Main declarations

* `Papers.«arxiv-2405.01415».oneDimSemigroup_decay_large_t`
* `Papers.«arxiv-2405.01415».semigroup_one_decay_tail`
* `Papers.«arxiv-2405.01415».rpow_mul_exp_neg_mul_le`
* `Papers.«arxiv-2405.01415».sum_rpow_le_rpow_sum`
* `Papers.«arxiv-2405.01415».rpow_sum_le_card_mul_sum_rpow`
* `Papers.«arxiv-2405.01415».integrableOn_schrodingerSemigroup_one_mul_rpow`
* `Papers.«arxiv-2405.01415».integrableOn_schrodingerSemigroup_mul_rpow_of_memLp`
* `Papers.«arxiv-2405.01415».aestronglyMeasurable_rieszTransform_top`
* `Papers.«arxiv-2405.01415».rieszTransform_one_pointwise_le`
* `Papers.«arxiv-2405.01415».rieszTransform_one_norm_le`
* `Papers.«arxiv-2405.01415».rieszTransform_LInf_bounded`
* `Papers.«arxiv-2405.01415».harmonicOscillator_LInf_witness`

## Source correspondence

* `schrodinger_dimfree5.tex`:
  `\label{thm1}` (Section 1), `\label{thm1'}` (Section 2), and Section 4 (`\label{sec:Linf}`,
  `\label{eq:ectd}`, `\label{eq:xexmax}`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_01415

section LargeTimeDecay

private lemma isCoordPotential_nonneg_M {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (i : Fin d) : 0 ≤ M := by
  have h1 := hV.lower_bound i (EuclideanSpace.single i 1)
  have h2 := hV.upper_bound i (EuclideanSpace.single i 1)
  simp only [EuclideanSpace.single, PiLp.single_apply, ite_true, abs_one, Real.one_rpow,
    mul_one] at h1 h2
  linarith

private lemma schrodingerSemigroup_one_finZero
    (Vᵢ : Fin 0 → EuclideanSpace ℝ (Fin 0) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x = 1 := by
  rw [schrodingerSemigroup_def]
  have heq : (fun ω : Fin 0 → ℕ → C(unitInterval, ℝ) ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin 0 ↦ x i + piGluedWienerProcess (Fin 0) i s.toNNReal ω))) *
        (1 : ℝ)) = fun _ ↦ 1 := by
    ext ω
    simp [totalPotential_apply]
  rw [heq]
  simp

private lemma exists_oneDimSemigroup_decay_nat {m M α : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ δ₀ > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α →
      ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ),
        schrodingerSemigroup1D Vᵢ i (k : ℝ) (fun _ ↦ 1) x ≤ Real.exp (-δ₀ * (k : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, hsmall⟩ := oneDimSemigroup_decay_small_t (m := m) (M := M) hm hα0 hα2
    (N := (1 : ℝ)) zero_lt_one
  let δ₀ : ℝ := min c₁ (c₁ * m * (4 : ℝ) ^ α)
  have hδ₀_pos : 0 < δ₀ := lt_min hc₁_pos (by positivity)
  refine ⟨δ₀, hδ₀_pos, fun {d} {Vᵢ} hV i x k ↦ ?_⟩
  have hM_nn : 0 ≤ M := isCoordPotential_nonneg_M hV hm.le i
  have hstep1 : ∀ y : EuclideanSpace ℝ (Fin d),
      schrodingerSemigroup1D Vᵢ i 1 (fun _ ↦ 1) y ≤ Real.exp (-δ₀) := fun y ↦ by
    obtain ⟨h1, h2⟩ := hsmall hV i y zero_le_one le_rfl
    rcases le_or_gt |y i| 4 with hy4 | hy4
    · refine (h2 hy4).trans (Real.exp_le_exp.mpr ?_)
      have hVy_nn : 0 ≤ Vᵢ i y := hV.nonneg hm.le i y
      have h1pow : (1 : ℝ) ^ (α / 2 + 1) = 1 := Real.one_rpow _
      rw [h1pow, one_mul]
      have hδ_le : δ₀ ≤ c₁ := min_le_left _ _
      nlinarith
    · refine h1.trans (Real.exp_le_exp.mpr ?_)
      have h4_le : (4 : ℝ) ^ α ≤ |y i| ^ α :=
        Real.rpow_le_rpow (by norm_num) hy4.le hα0.le
      have hm4_le : m * (4 : ℝ) ^ α ≤ Vᵢ i y :=
        (mul_le_mul_of_nonneg_left h4_le hm.le).trans (hV.lower_bound i y)
      have hδ_le : δ₀ ≤ c₁ * m * (4 : ℝ) ^ α := min_le_right _ _
      nlinarith
  induction k generalizing x with
  | zero =>
    simpa using schrodingerSemigroup1D_one_le_one hV hm.le i le_rfl x
  | succ k ih =>
    rw [Nat.cast_succ]
    calc schrodingerSemigroup1D Vᵢ i ((k : ℝ) + 1) (fun _ ↦ 1) x
        ≤ schrodingerSemigroup1D Vᵢ i (k : ℝ) (fun _ ↦ 1) x * Real.exp (-δ₀) :=
          schrodingerSemigroup1D_add_one_le hV hm.le hM_nn hα0 i (Nat.cast_nonneg k) zero_le_one
            hstep1 x
      _ ≤ Real.exp (-δ₀ * (k : ℝ)) * Real.exp (-δ₀) :=
          mul_le_mul_of_nonneg_right (ih x) (Real.exp_pos _).le
      _ = Real.exp (-δ₀ * ((k : ℝ) + 1)) := by rw [← Real.exp_add]; ring_nf

private lemma oneDimSemigroup_decay_floor {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α δ₀ : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 < m) (hα0 : 0 < α)
    {i : Fin d} {x : EuclideanSpace ℝ (Fin d)}
    (hnat : ∀ k : ℕ, schrodingerSemigroup1D Vᵢ i (k : ℝ) (fun _ ↦ 1) x ≤ Real.exp (-δ₀ * (k : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤ Real.exp (-δ₀ * (Nat.floor t : ℝ)) := by
  have hM_nn : 0 ≤ M := isCoordPotential_nonneg_M hV hm.le i
  exact (schrodingerSemigroup1D_one_antitone hV hm.le hM_nn hα0 i
    (Nat.cast_nonneg (Nat.floor t)) (Nat.floor_le ht) x).trans (hnat (Nat.floor t))

/-- **Unconditional large-time 1D exponential decay** (`[KucharskiWrobelSchrodinger, Lemma 4.1]`):
for `0 < m` and `0 < α ≤ 2`, there exist `C > 0` and `δ' > 0` depending only on `(m, M, α)` such
that `e^{-tL_i}(1)(x) ≤ C * exp (-δ' * t)` for all dimensions `d`, coordinate potentials `Vᵢ`,
coordinates `i`, points `x`, and times `t ≥ 0`. -/
theorem oneDimSemigroup_decay_large_t {m M α : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ C > 0, ∃ δ' > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α →
      ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 0 ≤ t →
        schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤ C * Real.exp (-δ' * t) := by
  obtain ⟨δ₀, hδ₀_pos, hnat⟩ := exists_oneDimSemigroup_decay_nat (m := m) (M := M) hm hα0 hα2
  refine ⟨Real.exp δ₀, Real.exp_pos δ₀, δ₀, hδ₀_pos, fun {d} {Vᵢ} hV i x {t} ht ↦ ?_⟩
  have ht_lt : t - 1 < (Nat.floor t : ℝ) := Nat.sub_one_lt_floor t
  calc schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x
      ≤ Real.exp (-δ₀ * (Nat.floor t : ℝ)) :=
        oneDimSemigroup_decay_floor hV hm hα0 (hnat hV i x) ht
    _ ≤ Real.exp (δ₀ + -δ₀ * t) := Real.exp_le_exp.mpr (by nlinarith)
    _ = Real.exp δ₀ * Real.exp (-δ₀ * t) := Real.exp_add δ₀ (-δ₀ * t)

/-- **Prefactor-free tail exponential decay** (`\label{eq:ectd}`): for `0 < m` and `0 < α ≤ 2`,
there exists `δ > 0` depending only on `(m, M, α)` such that for every dimension `d`, coordinate
potential `Vᵢ`, and point `x`:
1. `e^{-tL_i}(1)(x) ≤ exp (-δ * t)` for `t ≥ 2`,
2. `e^{-tL^i}(1)(x) ≤ exp (-(d - 1) * δ * t)` for `t ≥ 2`,
3. `e^{-tL}(1)(x) ≤ exp (-d * δ * t)` for `t ≥ 2`,
4. `e^{-tL}(1)(x) ≤ e^{-2L}(1)(x) * exp (-d * (δ / 2) * t)` for `t ≥ 4`. -/
theorem semigroup_one_decay_tail {m M α : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ δ > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α →
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        (∀ (i : Fin d) {t : ℝ}, 2 ≤ t →
          schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤ Real.exp (-δ * t)) ∧
        (∀ (i : Fin d) {t : ℝ}, 2 ≤ t →
          schrodingerSemigroupCompl Vᵢ i t x ≤ Real.exp (-((d : ℝ) - 1) * δ * t)) ∧
        (∀ {t : ℝ}, 2 ≤ t →
          schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x ≤ Real.exp (-(d : ℝ) * δ * t)) ∧
        (∀ {t : ℝ}, 4 ≤ t →
          schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x ≤
            schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x * Real.exp (-(d : ℝ) * (δ / 2) * t)) := by
  obtain ⟨δ₀, hδ₀_pos, hnat⟩ := exists_oneDimSemigroup_decay_nat (m := m) (M := M) hm hα0 hα2
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have h1D : ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α → ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) {t : ℝ},
        2 ≤ t → schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) y ≤ Real.exp (-δ * t) := by
    intro d Vᵢ hV i y t ht2
    have ht_lt : t - 1 < (Nat.floor t : ℝ) := Nat.sub_one_lt_floor t
    exact (oneDimSemigroup_decay_floor hV hm hα0 (hnat hV i y) (by linarith)).trans
      (Real.exp_le_exp.mpr (by simp only [δ]; nlinarith))
  refine ⟨δ, hδ_pos, fun {d} {Vᵢ} hV x ↦ ⟨fun i {t} ht2 ↦ h1D hV i x ht2, ?_, ?_, ?_⟩⟩
  · intro i t ht2
    rw [schrodingerSemigroupCompl_def]
    calc ∏ j ∈ Finset.univ.erase i, schrodingerSemigroup1D Vᵢ j t (fun _ ↦ 1) x
        ≤ ∏ _j ∈ Finset.univ.erase i, Real.exp (-δ * t) :=
          Finset.prod_le_prod₀
            (fun j _ ↦ schrodingerSemigroup1D_nonneg Vᵢ j t (fun _ ↦ zero_le_one) x)
            (fun j _ ↦ h1D hV j x ht2)
      _ = Real.exp (∑ _j ∈ Finset.univ.erase i, (-δ * t)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-((d : ℝ) - 1) * δ * t) := by
          have hd1 : 1 ≤ d := Fin.pos i
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
          congr 1; ring
  · intro t ht2
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [schrodingerSemigroup_one_finZero]
    · have hM_nn : 0 ≤ M := isCoordPotential_nonneg_M hV hm.le ⟨0, hd⟩
      rw [schrodingerSemigroup_one_eq_prod hV hm.le hM_nn hα0 t x]
      calc ∏ i : Fin d, schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x
          ≤ ∏ _i : Fin d, Real.exp (-δ * t) :=
            Finset.prod_le_prod₀
              (fun i _ ↦ schrodingerSemigroup1D_nonneg Vᵢ i t (fun _ ↦ zero_le_one) x)
              (fun i _ ↦ h1D hV i x ht2)
        _ = Real.exp (∑ _i : Fin d, (-δ * t)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-(d : ℝ) * δ * t) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            congr 1; ring
  · intro t ht4
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [schrodingerSemigroup_one_finZero]
    · have hM_nn : 0 ≤ M := isCoordPotential_nonneg_M hV hm.le ⟨0, hd⟩
      have ht_half2 : 2 ≤ t / 2 := by linarith
      have ht_half0 : 0 ≤ t / 2 := by linarith
      have h1D_split : ∀ i : Fin d,
          schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤
            schrodingerSemigroup1D Vᵢ i 2 (fun _ ↦ 1) x * Real.exp (-(δ / 2) * t) := fun i ↦ by
        have ht_eq : t = t / 2 + t / 2 := by ring
        have hstep := schrodingerSemigroup1D_add_one_le hV hm.le hM_nn hα0 i ht_half0 ht_half0
          (fun y ↦ h1D hV i y ht_half2) x
        rw [← ht_eq] at hstep
        have hanti := schrodingerSemigroup1D_one_antitone hV hm.le hM_nn hα0 i
          (by norm_num : (0 : ℝ) ≤ 2) ht_half2 x
        calc schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x
            ≤ schrodingerSemigroup1D Vᵢ i (t / 2) (fun _ ↦ 1) x * Real.exp (-δ * (t / 2)) := hstep
          _ ≤ schrodingerSemigroup1D Vᵢ i 2 (fun _ ↦ 1) x * Real.exp (-δ * (t / 2)) :=
              mul_le_mul_of_nonneg_right hanti (Real.exp_pos _).le
          _ = schrodingerSemigroup1D Vᵢ i 2 (fun _ ↦ 1) x * Real.exp (-(δ / 2) * t) := by
              congr 2; ring
      rw [schrodingerSemigroup_one_eq_prod hV hm.le hM_nn hα0 t x,
        schrodingerSemigroup_one_eq_prod hV hm.le hM_nn hα0 2 x]
      calc ∏ i : Fin d, schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x
          ≤ ∏ i : Fin d,
              (schrodingerSemigroup1D Vᵢ i 2 (fun _ ↦ 1) x * Real.exp (-(δ / 2) * t)) :=
            Finset.prod_le_prod₀
              (fun i _ ↦ schrodingerSemigroup1D_nonneg Vᵢ i t (fun _ ↦ zero_le_one) x)
              (fun i _ ↦ h1D_split i)
        _ = (∏ i : Fin d, schrodingerSemigroup1D Vᵢ i 2 (fun _ ↦ 1) x) *
              ∏ _i : Fin d, Real.exp (-(δ / 2) * t) := Finset.prod_mul_distrib
        _ = (∏ i : Fin d, schrodingerSemigroup1D Vᵢ i 2 (fun _ ↦ 1) x) *
              Real.exp (-(d : ℝ) * (δ / 2) * t) := by
            rw [← Real.exp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            congr 2; ring

end LargeTimeDecay

section ElementaryBounds

/-- **Exponential-power peak bound** (`\label{eq:xexmax}`):
for `0 ≤ r`, `0 < a`, and `0 < B`, `r ^ a * exp (-B * r) ≤ (a / (B * exp 1)) ^ a`. -/
theorem rpow_mul_exp_neg_mul_le {r a B : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hB : 0 < B) :
    r ^ a * Real.exp (-B * r) ≤ (a / (B * Real.exp 1)) ^ a := by
  have h1 : B * r / a ≤ Real.exp (B * r / a - 1) := by
    have h := Real.add_one_le_exp (B * r / a - 1)
    linarith
  have h2 : r ≤ a / (B * Real.exp 1) * Real.exp (B * r / a) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg ha.le hB.le)
    have hL : a / B * (B * r / a) = r := by field_simp [ha.ne', hB.ne']
    have hR : a / B * Real.exp (B * r / a - 1) =
        a / (B * Real.exp 1) * Real.exp (B * r / a) := by
      rw [Real.exp_sub]
      field_simp [hB.ne', (Real.exp_pos 1).ne']
    linarith
  have hpow : r ^ a ≤ (a / (B * Real.exp 1)) ^ a * Real.exp (B * r) := by
    calc r ^ a
        ≤ (a / (B * Real.exp 1) * Real.exp (B * r / a)) ^ a :=
          Real.rpow_le_rpow hr h2 ha.le
      _ = (a / (B * Real.exp 1)) ^ a * (Real.exp (B * r / a)) ^ a :=
          Real.mul_rpow (by positivity) (Real.exp_pos _).le
      _ = (a / (B * Real.exp 1)) ^ a * Real.exp (B * r) := by
          rw [← Real.exp_mul, div_mul_cancel₀ _ ha.ne']
  calc r ^ a * Real.exp (-B * r)
      ≤ ((a / (B * Real.exp 1)) ^ a * Real.exp (B * r)) * Real.exp (-B * r) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (a / (B * Real.exp 1)) ^ a * (Real.exp (B * r) * Real.exp (-B * r)) := mul_assoc _ _ _
    _ = (a / (B * Real.exp 1)) ^ a := by
        rw [← Real.exp_add, show B * r + -B * r = 0 by ring, Real.exp_zero, mul_one]

/-- **Subadditivity of `t ↦ t ^ a` on finite sums** for `0 < a ≤ 1`:
`(∑ i : Fin d, x i) ^ a ≤ ∑ i : Fin d, (x i) ^ a`. -/
theorem sum_rpow_le_rpow_sum {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (∑ i : Fin d, x i) ^ a ≤ ∑ i : Fin d, x i ^ a := by
  classical
  have hgen : ∀ s : Finset (Fin d), (∑ i ∈ s, x i) ^ a ≤ ∑ i ∈ s, x i ^ a := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow ha0.ne']
    | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his]
      exact (Real.rpow_add_le_add_rpow (hx i) (Finset.sum_nonneg fun j _ ↦ hx j) ha0.le ha1).trans
        (add_le_add le_rfl ih)
  exact hgen Finset.univ

/-- **Convex power-mean sum bound** for `1 ≤ a`:
`(∑ i : Fin d, x i) ^ a ≤ d ^ (a - 1) * ∑ i : Fin d, (x i) ^ a`. -/
theorem rpow_sum_le_card_mul_sum_rpow {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i)
    {a : ℝ} (ha : 1 ≤ a) :
    (∑ i : Fin d, x i) ^ a ≤ (d : ℝ) ^ (a - 1) * ∑ i : Fin d, x i ^ a := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Real.zero_rpow ha0.ne']
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hw_sum : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hd_pos.ne']
    have hmean := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : Fin d ↦ (d : ℝ)⁻¹) x (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) hw_sum
      (fun i _ ↦ hx i) ha
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      Real.mul_rpow (inv_nonneg.mpr hd_pos.le) (Finset.sum_nonneg fun i _ ↦ hx i)] at hmean
    have hmul := mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg hd_pos.le a)
    have hL : (d : ℝ) ^ a * ((d : ℝ)⁻¹ ^ a * (∑ i : Fin d, x i) ^ a) = (∑ i : Fin d, x i) ^ a := by
      rw [← mul_assoc, ← Real.mul_rpow hd_pos.le (inv_nonneg.mpr hd_pos.le),
        mul_inv_cancel₀ hd_pos.ne', Real.one_rpow, one_mul]
    have hR : (d : ℝ) ^ a * ((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ a) =
        (d : ℝ) ^ (a - 1) * ∑ i : Fin d, x i ^ a := by
      rw [← mul_assoc, Real.rpow_sub_one hd_pos.ne', div_eq_mul_inv]
    linarith

end ElementaryBounds

section MeasurabilityAndTimeIntegrability

private lemma measurable_intervalIntegral_upper_left {α : Type*} [MeasurableSpace α]
    {f : ℝ → α → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × α ↦ ∫ s in (0 : ℝ)..p.1, f s p.2) := by
  have hIoc (a b : ℝ × α → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun p : ℝ × α ↦ ∫ s in Ioc (a p) (b p), f s p.2) := by
    let S : Set (ℝ × (ℝ × α)) := {q | a q.2 < q.1} ∩ {q | q.1 ≤ b q.2}
    have hS : MeasurableSet S :=
      (measurableSet_lt (ha.comp measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst (hb.comp measurable_snd))
    have hlift : Measurable (fun q : ℝ × (ℝ × α) ↦ f q.1 q.2.2) :=
      hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have heq : (fun p : ℝ × α ↦ ∫ s in Ioc (a p) (b p), f s p.2) =
        fun p ↦ ∫ s : ℝ, S.indicator (fun q : ℝ × (ℝ × α) ↦ f q.1 q.2.2) (s, p) := by
      ext p
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioc (a p) (b p)
      · have hq : (s, p) ∈ S := ⟨hs.1, hs.2⟩
        simp [Set.indicator_of_mem hs, Set.indicator_of_mem hq]
      · have hq : (s, p) ∉ S := fun h ↦ hs ⟨h.1, h.2⟩
        simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hq]
    rw [heq]
    exact (hlift.indicator hS).stronglyMeasurable.integral_prod_left'.measurable
  exact (hIoc (fun _ ↦ 0) Prod.fst measurable_const measurable_fst).sub
    (hIoc Prod.fst (fun _ ↦ 0) measurable_fst measurable_const)

private lemma measurable_uncurry_schrodingerSemigroup {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ schrodingerSemigroup Vᵢ p.1 f p.2) := by
  have hm_V_joint :
      Measurable (Function.uncurry fun (s : ℝ)
        (q : EuclideanSpace ℝ (Fin d) × (Fin d → ℕ → C(unitInterval, ℝ))) ↦
        totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
          q.1 i + piGluedWienerProcess (Fin d) i s.toNNReal q.2)) := by
    refine hV.measurable_totalPotential.comp
      ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
        (Measurable.of_eval fun i ↦ ?_))
    refine ((EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_fst.comp measurable_snd)).add ?_
    exact (measurable_uncurry_piGluedWienerProcess d i).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
  have hm_int := measurable_intervalIntegral_upper_left hm_V_joint
  have hm_exp : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (Fin d → ℕ → C(unitInterval, ℝ)) ↦
      Real.exp (-(∫ s in (0 : ℝ)..q.1.1, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦
          q.1.2 i + piGluedWienerProcess (Fin d) i s.toNNReal q.2)))) :=
    Real.continuous_exp.measurable.comp
      (hm_int.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).neg
  have hm_f : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (Fin d → ℕ → C(unitInterval, ℝ)) ↦
      f (WithLp.toLp 2 fun i : Fin d ↦
        q.1.2 i + piGluedWienerProcess (Fin d) i q.1.1.toNNReal q.2)) := by
    refine hf.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
      (Measurable.of_eval fun i ↦ ?_))
    refine ((EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_snd.comp measurable_fst)).add ?_
    exact (measurable_uncurry_piGluedWienerProcess d i).comp
      ((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ schrodingerSemigroup Vᵢ p.1 f p.2) =
      fun p ↦ ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..p.1, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦
            p.2 i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        f (WithLp.toLp 2 fun i : Fin d ↦
          p.2 i + piGluedWienerProcess (Fin d) i p.1.toNNReal ω)
        ∂piGluedWienerMeasure (Fin d) := by
    ext p; exact schrodingerSemigroup_def Vᵢ p.1 f p.2
  rw [hfun]
  exact ((hm_exp.mul hm_f).stronglyMeasurable.integral_prod_right').measurable

private lemma schrodingerSemigroup_congr_ae {d : ℕ}
    (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ} (ht : 0 < t)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : f =ᵐ[volume] g)
    (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup Vᵢ t f x = schrodingerSemigroup Vᵢ t g x := by
  let X : (Fin d → ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω
  have hX_meas : Measurable X :=
    (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
      (Measurable.of_eval fun i ↦ measurable_const.add
        ((measurable_uncurry_piGluedWienerProcess d i).comp
          (measurable_const.prodMk measurable_id)))
  have hAC := map_displaced_piGluedWienerProcess_absolutelyContinuous x ht
  have hae : ∀ᵐ ω ∂piGluedWienerMeasure (Fin d), f (X ω) = g (X ω) :=
    ae_of_ae_map hX_meas.aemeasurable (hAC.ae_le hfg)
  rw [schrodingerSemigroup_def, schrodingerSemigroup_def]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  exact congrArg (Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
    (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) * ·) hω

private lemma integrableOn_exp_neg_mul_rpow_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * t ^ (a - 1)) (Set.Ioi 0) := by
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * (r * t) ^ (a - 1)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1)) (0 : ℝ) hr).mpr
      (by simpa only [mul_zero] using Real.GammaIntegral_convergent ha)
  refine IntegrableOn.congr_fun (hcomp.const_mul (r ^ (a - 1))⁻¹) (fun t ht ↦ ?_)
    measurableSet_Ioi
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hrpow_ne : r ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hr (a - 1)).ne'
  rw [Real.mul_rpow hr.le ht0.le]
  field_simp [hrpow_ne]

private lemma setIntegral_exp_neg_mul_rpow_le {S : Set ℝ} (hS : S ⊆ Set.Ioi 0)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ t in S, Real.exp (-(r * t)) * t ^ (a - 1) ≤ (1 / r) ^ a * Real.Gamma a := by
  refine (setIntegral_mono_set (integrableOn_exp_neg_mul_rpow_Ioi ha hr)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
    (Eventually.of_forall fun _ ht ↦ hS ht)).trans_eq ?_
  have hcomm : (fun t : ℝ ↦ Real.exp (-(r * t)) * t ^ (a - 1)) =
      fun t ↦ t ^ (a - 1) * Real.exp (-(r * t)) := by ext t; ring
  rw [hcomm, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]

/-- **Time integrability of `t ↦ e^{-tL}(1)(x) * t ^ (a - 1)` on `(0, ∞)`** for `0 < d`, `0 < m`,
`0 < α ≤ 2`, and `0 < a`. -/
theorem integrableOn_schrodingerSemigroup_one_mul_rpow {d : ℕ} (hd : 0 < d)
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α a : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 < m) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ha : 0 < a) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun t : ℝ ↦ schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1))
      (Set.Ioi 0) := by
  obtain ⟨δ, hδ_pos, htail⟩ := semigroup_one_decay_tail (m := m) (M := M) hm hα0 hα2
  have hmeas : Measurable (fun t : ℝ ↦ schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1)) :=
    ((measurable_uncurry_schrodingerSemigroup hV measurable_const).comp
      (measurable_id.prodMk measurable_const)).mul (measurable_id.pow_const (a - 1))
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1)) (Set.Ioc 0 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1))
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hsem_nn := schrodingerSemigroup_nonneg Vᵢ t (fun _ ↦ zero_le_one) x
    have hpow_nn := Real.rpow_nonneg ht.1.le (a - 1)
    rw [Real.norm_of_nonneg (mul_nonneg hsem_nn hpow_nn)]
    exact (mul_le_mul_of_nonneg_right (schrodingerSemigroup_one_le_one hV hm.le ht.1.le x)
      hpow_nn).trans_eq (one_mul _)
  · have hdr_pos : 0 < (d : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hd) hδ_pos
    have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-((d : ℝ) * δ * t)) * t ^ (a - 1))
        (Set.Ioi 2) :=
      (integrableOn_exp_neg_mul_rpow_Ioi ha hdr_pos).mono_set
        (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := (mem_Ioi.mp ht).le
    have hsem_nn := schrodingerSemigroup_nonneg Vᵢ t (fun _ ↦ zero_le_one) x
    have hpow_nn := Real.rpow_nonneg (by linarith : 0 ≤ t) (a - 1)
    rw [Real.norm_of_nonneg (mul_nonneg hsem_nn hpow_nn)]
    have hdec := (htail hV x).2.2.1 ht2
    rw [show -((d : ℝ) * δ * t) = -(d : ℝ) * δ * t by ring]
    exact mul_le_mul_of_nonneg_right hdec hpow_nn

/-- **Time integrability of `t ↦ e^{-tL} f x * t ^ (a - 1)` on `(0, ∞)`** for `f ∈ L^∞(ℝ^d)`. -/
theorem integrableOn_schrodingerSemigroup_mul_rpow_of_memLp {d : ℕ} (hd : 0 < d)
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α a : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 < m) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ha : 0 < a) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f ⊤ volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun t : ℝ ↦ schrodingerSemigroup Vᵢ t f x * t ^ (a - 1)) (Set.Ioi 0) := by
  let g := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmeas_g : Measurable (fun t : ℝ ↦ schrodingerSemigroup Vᵢ t g x * t ^ (a - 1)) :=
    ((measurable_uncurry_schrodingerSemigroup hV hg_meas).comp
      (measurable_id.prodMk measurable_const)).mul (measurable_id.pow_const (a - 1))
  have haesm : AEStronglyMeasurable
      (fun t : ℝ ↦ schrodingerSemigroup Vᵢ t f x * t ^ (a - 1)) (volume.restrict (Set.Ioi 0)) := by
    refine hmeas_g.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [schrodingerSemigroup_congr_ae Vᵢ (mem_Ioi.mp ht) hf.aestronglyMeasurable.ae_eq_mk x]
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (eLpNorm f ⊤ volume).toReal *
        (schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1))) (Set.Ioi 0) :=
    (integrableOn_schrodingerSemigroup_one_mul_rpow hd hV hm hα0 hα2 ha x).const_mul _
  refine hdom.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hpow_nn := Real.rpow_nonneg ht0.le (a - 1)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nn, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_schrodingerSemigroup_le_eLpNorm_mul hV hm.le ht0 hf x)
    hpow_nn

/-- **Measurability of `rieszTransform Vᵢ a f`** for every `f ∈ L^∞(ℝ^d)`. -/
theorem aestronglyMeasurable_rieszTransform_top {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (a : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f ⊤ volume) :
    AEStronglyMeasurable (rieszTransform Vᵢ a f) volume := by
  let g := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : rieszTransform Vᵢ a f = rieszTransform Vᵢ a g := by
    ext x
    rw [rieszTransform_def, rieszTransform_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [schrodingerSemigroup_congr_ae Vᵢ (mem_Ioi.mp ht) hf.aestronglyMeasurable.ae_eq_mk x]
  rw [hfg]
  have hm_prod : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      schrodingerSemigroup Vᵢ p.1 g p.2 * p.1 ^ (a - 1)) :=
    (measurable_uncurry_schrodingerSemigroup hV hg_meas).mul
      (measurable_fst.pow_const (a - 1))
  have hm_int : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ t in Set.Ioi (0 : ℝ), schrodingerSemigroup Vᵢ t g x * t ^ (a - 1)) :=
    (hm_prod.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Set.Ioi 0))).measurable
  have hm_pref : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      totalPotential Vᵢ x ^ a / Real.Gamma a) :=
    (hV.measurable_totalPotential.pow_const a).div_const (Real.Gamma a)
  have hfun : rieszTransform Vᵢ a g = fun x ↦
      (totalPotential Vᵢ x ^ a / Real.Gamma a) *
        ∫ t in Set.Ioi (0 : ℝ), schrodingerSemigroup Vᵢ t g x * t ^ (a - 1) := by
    ext x; exact rieszTransform_def Vᵢ a g x
  rw [hfun]
  exact (hm_pref.mul hm_int).aestronglyMeasurable

end MeasurabilityAndTimeIntegrability

section MainLInfTheorems

private lemma rieszTransform_one_nonneg {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α a : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rieszTransform Vᵢ a (fun _ ↦ 1) x := by
  rw [rieszTransform_def]
  refine mul_nonneg
    (div_nonneg (Real.rpow_nonneg (hV.totalPotential_nonneg hm x) a) (Real.Gamma_pos_of_pos ha).le)
    (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_)
  exact mul_nonneg (schrodingerSemigroup_nonneg Vᵢ t (fun _ ↦ zero_le_one) x)
    (Real.rpow_nonneg (mem_Ioi.mp ht).le (a - 1))

private lemma abs_rieszTransform_le_eLpNorm_mul {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α a : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 < m) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ha : 0 < a) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f ⊤ volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    |rieszTransform Vᵢ a f x| ≤
      (eLpNorm f ⊤ volume).toReal * rieszTransform Vᵢ a (fun _ ↦ 1) x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [rieszTransform_def, totalPotential_apply, Real.zero_rpow ha.ne']
  · rw [rieszTransform_def, rieszTransform_def]
    have hpref_nn : 0 ≤ totalPotential Vᵢ x ^ a / Real.Gamma a :=
      div_nonneg (Real.rpow_nonneg (hV.totalPotential_nonneg hm.le x) a)
        (Real.Gamma_pos_of_pos ha).le
    rw [abs_mul, abs_of_nonneg hpref_nn, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hpref_nn
    have hint_f := integrableOn_schrodingerSemigroup_mul_rpow_of_memLp hd hV hm hα0 hα2 ha hf x
    have hint_1 := integrableOn_schrodingerSemigroup_one_mul_rpow hd hV hm hα0 hα2 ha x
    calc |∫ t in Set.Ioi (0 : ℝ), schrodingerSemigroup Vᵢ t f x * t ^ (a - 1)|
        = ‖∫ t in Set.Ioi (0 : ℝ), schrodingerSemigroup Vᵢ t f x * t ^ (a - 1)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖schrodingerSemigroup Vᵢ t f x * t ^ (a - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (0 : ℝ),
            (eLpNorm f ⊤ volume).toReal *
              (schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1)) := by
          refine setIntegral_mono_on hint_f.norm (hint_1.const_mul _) measurableSet_Ioi
            fun t ht ↦ ?_
          have ht0 : 0 < t := mem_Ioi.mp ht
          have hpow_nn := Real.rpow_nonneg ht0.le (a - 1)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nn, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (abs_schrodingerSemigroup_le_eLpNorm_mul hV hm.le ht0 hf x) hpow_nn
      _ = (eLpNorm f ⊤ volume).toReal *
            ∫ t in Set.Ioi (0 : ℝ), schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1) :=
          integral_const_mul _ _

/-- **Dimension-free pointwise $L^\infty$ bound on `R_V^a(1)`** (`\label{thm1'}`):
for `0 < m`, `0 < α ≤ 2`, and `0 < a`, there exists `C > 0` depending only on `(m, M, α, a)`
(independent of dimension `d`) such that `R_V^a(1)(x) ≤ C` for every dimension `d`, every
coordinate potential `Vᵢ` satisfying `IsCoordPotential Vᵢ m M α`, and every `x ∈ ℝ^d`. -/
theorem rieszTransform_one_pointwise_le {m M α a : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ha : 0 < a) :
    ∃ C > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α → ∀ (x : EuclideanSpace ℝ (Fin d)),
        rieszTransform Vᵢ a (fun _ ↦ 1) x ≤ C := by
  obtain ⟨δ, hδ_pos, htail⟩ := semigroup_one_decay_tail (m := m) (M := M) hm hα0 hα2
  obtain ⟨c₄, hc₄_pos, hsmall4⟩ := oneDimSemigroup_decay_small_t (m := m) (M := M) hm hα0 hα2
    (N := (4 : ℝ)) (by norm_num)
  let K₁ : ℝ := (a / (2 * c₄ * Real.exp 1)) ^ a
  have hK₁_pos : 0 < K₁ := by positivity
  let C_low : ℝ := (1 / c₄) ^ a * Real.Gamma a
  have hC_low_pos : 0 < C_low := mul_pos (by positivity) (Real.Gamma_pos_of_pos ha)
  let C_up1 : ℝ := 2 * (4 : ℝ) ^ (a - 1) / δ * K₁
  let C_up2 : ℝ := (2 / δ) ^ a * Real.Gamma a * K₁
  let C_up : ℝ := max C_up1 C_up2
  have hC_up_pos : 0 < C_up := lt_of_lt_of_le (by positivity : 0 < C_up1) (le_max_left _ _)
  let C : ℝ := (C_low + C_up) / Real.Gamma a
  have hC_pos : 0 < C := div_pos (add_pos hC_low_pos hC_up_pos) (Real.Gamma_pos_of_pos ha)
  refine ⟨C, hC_pos, fun {d} {Vᵢ} hV x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [rieszTransform_def, totalPotential_apply, Real.zero_rpow ha.ne', hC_pos.le]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hM_nn : 0 ≤ M := isCoordPotential_nonneg_M hV hm.le ⟨0, hd⟩
    have hint := integrableOn_schrodingerSemigroup_one_mul_rpow hd hV hm hα0 hα2 ha x
    have hsplit_int :
        (∫ t in Set.Ioi (0 : ℝ), schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1)) =
        (∫ t in Set.Ioc (0 : ℝ) 4, schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1)) +
          ∫ t in Set.Ioi (4 : ℝ), schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 4),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint.mono_set (Set.Ioc_subset_Ioi_self))
          (hint.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 4)))]
    let V : ℝ := totalPotential Vᵢ x
    have hV_nn : 0 ≤ V := hV.totalPotential_nonneg hm.le x
    have hlow_bound :
        V ^ a * ∫ t in Set.Ioc (0 : ℝ) 4, schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1) ≤
          C_low := by
      rcases hV_nn.eq_or_lt with hV0 | hV_pos
      · rw [← hV0, Real.zero_rpow ha.ne', zero_mul]
        exact hC_low_pos.le
      · have hr_pos : 0 < c₄ * V := mul_pos hc₄_pos hV_pos
        have hint_exp := integrableOn_exp_neg_mul_rpow_Ioi ha hr_pos
        have hsmall_d : ∀ t ∈ Set.Ioc (0 : ℝ) 4,
            schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x ≤ Real.exp (-(c₄ * V * t)) := fun t ht ↦ by
          rw [schrodingerSemigroup_one_eq_prod hV hm.le hM_nn hα0 t x]
          calc ∏ i : Fin d, schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x
              ≤ ∏ i : Fin d, Real.exp (-c₄ * t * Vᵢ i x) :=
                Finset.prod_le_prod₀
                  (fun i _ ↦ schrodingerSemigroup1D_nonneg Vᵢ i t (fun _ ↦ zero_le_one) x)
                  (fun i _ ↦ (hsmall4 hV i x ht.1.le ht.2).1)
            _ = Real.exp (∑ i : Fin d, (-c₄ * t * Vᵢ i x)) := (Real.exp_sum _ _).symm
            _ = Real.exp (-(c₄ * V * t)) := by
                congr 1
                rw [← Finset.mul_sum]
                simp only [V, totalPotential_apply]; ring
        have hint_mono1 :
            (∫ t in Set.Ioc (0 : ℝ) 4, schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1)) ≤
              ∫ t in Set.Ioc (0 : ℝ) 4, Real.exp (-(c₄ * V * t)) * t ^ (a - 1) :=
          setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self)
            (hint_exp.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦
              mul_le_mul_of_nonneg_right (hsmall_d t ht) (Real.rpow_nonneg ht.1.le _)
        calc V ^ a * ∫ t in Set.Ioc (0 : ℝ) 4,
                schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1)
            ≤ V ^ a * ((1 / (c₄ * V)) ^ a * Real.Gamma a) :=
              mul_le_mul_of_nonneg_left
                (hint_mono1.trans
                  (setIntegral_exp_neg_mul_rpow_le Set.Ioc_subset_Ioi_self ha hr_pos))
                (Real.rpow_nonneg hV_nn a)
          _ = (V * (1 / (c₄ * V))) ^ a * Real.Gamma a := by
              rw [← mul_assoc, ← Real.mul_rpow hV_nn (by positivity)]
          _ = C_low := by
              congr 2; field_simp [hV_pos.ne', hc₄_pos.ne']
    have hcoord_peak : ∀ i : Fin d,
        Vᵢ i x ^ a * schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x ≤ K₁ := fun i ↦ by
      have hVi_nn : 0 ≤ Vᵢ i x := hV.nonneg hm.le i x
      have hfac : schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x ≤
          schrodingerSemigroup1D Vᵢ i 2 (fun _ ↦ 1) x := by
        rw [← schrodingerSemigroupCompl_mul_eq hV hm.le hM_nn hα0 i 2 x]
        exact mul_le_of_le_one_left
          (schrodingerSemigroup1D_nonneg Vᵢ i 2 (fun _ ↦ zero_le_one) x)
          (schrodingerSemigroupCompl_le_one hV hm.le i (by norm_num) x)
      have hdec2 : schrodingerSemigroup1D Vᵢ i 2 (fun _ ↦ 1) x ≤
          Real.exp (-(2 * c₄) * Vᵢ i x) := by
        have h := (hsmall4 hV i x (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4)).1
        rw [show -(2 * c₄) * Vᵢ i x = -c₄ * 2 * Vᵢ i x by ring]
        exact h
      calc Vᵢ i x ^ a * schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x
          ≤ Vᵢ i x ^ a * Real.exp (-(2 * c₄) * Vᵢ i x) :=
            mul_le_mul_of_nonneg_left (hfac.trans hdec2) (Real.rpow_nonneg hVi_nn a)
        _ ≤ K₁ := rpow_mul_exp_neg_mul_le hVi_nn ha (by positivity)
    have hr_tail_pos : 0 < (d : ℝ) * (δ / 2) := by positivity
    have hint_tail_exp : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-((d : ℝ) * (δ / 2) * t)) * t ^ (a - 1)) (Set.Ioi 4) :=
      (integrableOn_exp_neg_mul_rpow_Ioi ha hr_tail_pos).mono_set
        (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 4))
    have hup_step1 :
        (∫ t in Set.Ioi (4 : ℝ), schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1)) ≤
          schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x *
            ∫ t in Set.Ioi (4 : ℝ), Real.exp (-((d : ℝ) * (δ / 2) * t)) * t ^ (a - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        (hint.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 4)))
        (hint_tail_exp.const_mul _) measurableSet_Ioi fun t ht ↦ ?_
      have ht4 : 4 ≤ t := (mem_Ioi.mp ht).le
      have hpow_nn := Real.rpow_nonneg (by linarith : 0 ≤ t) (a - 1)
      have hdec4 := (htail hV x).2.2.2 ht4
      rw [show -((d : ℝ) * (δ / 2) * t) = -(d : ℝ) * (δ / 2) * t by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdec4 hpow_nn
    have hsum_peak :
        (∑ i : Fin d, Vᵢ i x ^ a) * schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x ≤ (d : ℝ) * K₁ := by
      calc (∑ i : Fin d, Vᵢ i x ^ a) * schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x
          = ∑ i : Fin d, Vᵢ i x ^ a * schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _i : Fin d, K₁ := Finset.sum_le_sum fun i _ ↦ hcoord_peak i
        _ = (d : ℝ) * K₁ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hup_bound :
        V ^ a * ∫ t in Set.Ioi (4 : ℝ), schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1) ≤
          C_up := by
      have hsem2_nn := schrodingerSemigroup_nonneg Vᵢ 2 (fun _ ↦ zero_le_one) x
      rcases lt_or_ge a 1 with ha_lt1 | ha_ge1
      · have hsum_V : V ^ a * schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x ≤ (d : ℝ) * K₁ :=
          (mul_le_mul_of_nonneg_right
            (sum_rpow_le_rpow_sum (fun i ↦ hV.nonneg hm.le i x) ha ha_lt1.le) hsem2_nn).trans
            hsum_peak
        have hint_exp4 :
            (∫ t in Set.Ioi (4 : ℝ), Real.exp (-((d : ℝ) * (δ / 2) * t)) * t ^ (a - 1)) ≤
              (4 : ℝ) ^ (a - 1) / ((d : ℝ) * (δ / 2)) := by
          have hint_pure := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr_tail_pos) 4
          have h1 :
              (∫ t in Set.Ioi (4 : ℝ), Real.exp (-((d : ℝ) * (δ / 2) * t)) * t ^ (a - 1)) ≤
                (4 : ℝ) ^ (a - 1) *
                  ∫ t in Set.Ioi (4 : ℝ), Real.exp (-((d : ℝ) * (δ / 2)) * t) := by
            rw [← integral_const_mul]
            refine setIntegral_mono_on hint_tail_exp (hint_pure.const_mul _) measurableSet_Ioi
              fun t ht ↦ ?_
            have hpow_le : t ^ (a - 1) ≤ (4 : ℝ) ^ (a - 1) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (mem_Ioi.mp ht).le (by linarith)
            rw [mul_comm ((4 : ℝ) ^ (a - 1)), show -((d : ℝ) * (δ / 2)) * t =
              -((d : ℝ) * (δ / 2) * t) by ring]
            exact mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
          have hexp_le1 : Real.exp (-((d : ℝ) * (δ / 2)) * 4) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith)
          calc (∫ t in Set.Ioi (4 : ℝ), Real.exp (-((d : ℝ) * (δ / 2) * t)) * t ^ (a - 1))
              ≤ (4 : ℝ) ^ (a - 1) *
                  (Real.exp (-((d : ℝ) * (δ / 2)) * 4) / ((d : ℝ) * (δ / 2))) := by
                rwa [integral_exp_mul_Ioi (neg_lt_zero.mpr hr_tail_pos) 4, neg_div_neg_eq] at h1
            _ ≤ (4 : ℝ) ^ (a - 1) * (1 / ((d : ℝ) * (δ / 2))) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hexp_le1 hr_tail_pos.le) (by positivity)
            _ = (4 : ℝ) ^ (a - 1) / ((d : ℝ) * (δ / 2)) := by ring
        calc V ^ a * ∫ t in Set.Ioi (4 : ℝ),
                schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1)
            ≤ V ^ a * (schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x *
                ((4 : ℝ) ^ (a - 1) / ((d : ℝ) * (δ / 2)))) :=
              mul_le_mul_of_nonneg_left
                (hup_step1.trans (mul_le_mul_of_nonneg_left hint_exp4 hsem2_nn))
                (Real.rpow_nonneg hV_nn a)
          _ = (V ^ a * schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x) *
                ((4 : ℝ) ^ (a - 1) / ((d : ℝ) * (δ / 2))) := by ring
          _ ≤ ((d : ℝ) * K₁) * ((4 : ℝ) ^ (a - 1) / ((d : ℝ) * (δ / 2))) :=
              mul_le_mul_of_nonneg_right hsum_V (by positivity)
          _ = C_up1 := by simp only [C_up1]; field_simp [hd_pos.ne', hδ_pos.ne']
          _ ≤ C_up := le_max_left _ _
      · have hsum_V : V ^ a * schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x ≤ (d : ℝ) ^ a * K₁ := by
          calc V ^ a * schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x
              ≤ ((d : ℝ) ^ (a - 1) * ∑ i : Fin d, Vᵢ i x ^ a) *
                  schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x :=
                mul_le_mul_of_nonneg_right
                  (rpow_sum_le_card_mul_sum_rpow (fun i ↦ hV.nonneg hm.le i x) ha_ge1) hsem2_nn
            _ = (d : ℝ) ^ (a - 1) *
                  ((∑ i : Fin d, Vᵢ i x ^ a) * schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x) :=
                mul_assoc _ _ _
            _ ≤ (d : ℝ) ^ (a - 1) * ((d : ℝ) * K₁) :=
                mul_le_mul_of_nonneg_left hsum_peak (Real.rpow_nonneg hd_pos.le _)
            _ = (d : ℝ) ^ a * K₁ := by
                rw [← mul_assoc, Real.rpow_sub_one hd_pos.ne', div_mul_cancel₀ _ hd_pos.ne']
        have hint_gamma := setIntegral_exp_neg_mul_rpow_le
          (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 4)) ha hr_tail_pos
        calc V ^ a * ∫ t in Set.Ioi (4 : ℝ),
                schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1)
            ≤ V ^ a * (schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x *
                ((1 / ((d : ℝ) * (δ / 2))) ^ a * Real.Gamma a)) :=
              mul_le_mul_of_nonneg_left
                (hup_step1.trans (mul_le_mul_of_nonneg_left hint_gamma hsem2_nn))
                (Real.rpow_nonneg hV_nn a)
          _ = (V ^ a * schrodingerSemigroup Vᵢ 2 (fun _ ↦ 1) x) *
                ((1 / ((d : ℝ) * (δ / 2))) ^ a * Real.Gamma a) := by ring
          _ ≤ ((d : ℝ) ^ a * K₁) * ((1 / ((d : ℝ) * (δ / 2))) ^ a * Real.Gamma a) :=
              mul_le_mul_of_nonneg_right hsum_V (by positivity)
          _ = ((d : ℝ) * (1 / ((d : ℝ) * (δ / 2)))) ^ a * Real.Gamma a * K₁ := by
              rw [Real.mul_rpow hd_pos.le (by positivity)]; ring
          _ = C_up2 := by
              simp only [C_up2]
              congr 3
              field_simp [hd_pos.ne', hδ_pos.ne']
          _ ≤ C_up := le_max_right _ _
    rw [rieszTransform_def, hsplit_int]
    let I_low := ∫ t in Set.Ioc (0 : ℝ) 4, schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1)
    let I_up := ∫ t in Set.Ioi (4 : ℝ), schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x * t ^ (a - 1)
    change (V ^ a / Real.Gamma a) * (I_low + I_up) ≤ C
    rw [show (V ^ a / Real.Gamma a) * (I_low + I_up) =
      (V ^ a * I_low + V ^ a * I_up) / Real.Gamma a by ring]
    exact div_le_div_of_nonneg_right (add_le_add hlow_bound hup_bound)
      (Real.Gamma_pos_of_pos ha).le

private lemma rieszTransform_LInf_of_one_le {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α a C : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 < m) (hα0 : 0 < α) (hα2 : α ≤ 2) (ha : 0 < a)
    (hC_nn : 0 ≤ C) (hpt : ∀ x, rieszTransform Vᵢ a (fun _ ↦ 1) x ≤ C)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f ⊤ volume) :
    MemLp (rieszTransform Vᵢ a f) ⊤ volume ∧
      eLpNorm (rieszTransform Vᵢ a f) ⊤ volume ≤ ENNReal.ofReal C * eLpNorm f ⊤ volume ∧
      (eLpNorm (rieszTransform Vᵢ a f) ⊤ volume).toReal ≤ C * (eLpNorm f ⊤ volume).toReal := by
  have haesm := aestronglyMeasurable_rieszTransform_top hV a hf
  have hbound_ae : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖rieszTransform Vᵢ a f x‖ ≤ C * (eLpNorm f ⊤ volume).toReal := fun x ↦ by
    rw [Real.norm_eq_abs, mul_comm C]
    exact (abs_rieszTransform_le_eLpNorm_mul hV hm hα0 hα2 ha hf x).trans
      (mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg)
  have hel : eLpNorm (rieszTransform Vᵢ a f) ⊤ volume ≤ ENNReal.ofReal C * eLpNorm f ⊤ volume := by
    have hbd := eLpNorm_le_of_ae_bound (p := ⊤) haesm (Eventually.of_forall hbound_ae)
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hbd
    exact hbd.trans_eq
      (by rw [ENNReal.ofReal_mul hC_nn, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne])
  have hne : ENNReal.ofReal C * eLpNorm f ⊤ volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne
  refine ⟨memLp_iff.mpr (hel.trans_lt (lt_top_iff_ne_top.mpr hne)), hel, ?_⟩
  have hto := ENNReal.toReal_mono hne hel
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn] at hto

/-- **Dimension-free $L^\infty$ norm bound on `R_V^a(1)`** (`\label{thm1'}`):
for `0 < m`, `0 < α ≤ 2`, and `0 < a`, there exists `C > 0` depending only on `(m, M, α, a)`
(independent of dimension `d`) such that `R_V^a(1) ∈ L^\infty(ℝ^d)` and
`‖R_V^a(1)‖_{L^\infty} ≤ C`. -/
theorem rieszTransform_one_norm_le {m M α a : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ha : 0 < a) :
    ∃ C > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α →
      MemLp (rieszTransform Vᵢ a (fun _ ↦ 1)) ⊤ volume ∧
        eLpNorm (rieszTransform Vᵢ a (fun _ ↦ 1)) ⊤ volume ≤ ENNReal.ofReal C ∧
        (eLpNorm (rieszTransform Vᵢ a (fun _ ↦ 1)) ⊤ volume).toReal ≤ C := by
  obtain ⟨C, hC_pos, hpt⟩ := rieszTransform_one_pointwise_le (m := m) (M := M) hm hα0 hα2 ha
  refine ⟨C, hC_pos, fun {d} {Vᵢ} hV ↦ ?_⟩
  have haesm := aestronglyMeasurable_rieszTransform_top hV a (memLp_top_const (1 : ℝ))
  have hel : eLpNorm (rieszTransform Vᵢ a (fun _ ↦ 1)) ⊤ volume ≤ ENNReal.ofReal C := by
    have hbd := eLpNorm_le_of_ae_bound (p := ⊤) haesm (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (rieszTransform_one_nonneg hV hm.le ha x)]; exact hpt hV x)
    simpa using hbd
  refine ⟨memLp_iff.mpr (hel.trans_lt ENNReal.ofReal_lt_top), hel, ?_⟩
  simpa [ENNReal.toReal_ofReal hC_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hel

/-- **Main dimension-free $L^\infty$ boundedness theorem** (`\label{thm1}`):
for `0 < m`, `0 < α ≤ 2`, and `0 < a`, there exists `C > 0` depending only on `(m, M, α, a)`
(independent of dimension `d`) such that for every dimension `d`, every coordinate potential `Vᵢ`
satisfying `IsCoordPotential Vᵢ m M α`, and every `f ∈ L^\infty(ℝ^d)`,
`R_V^a f ∈ L^\infty(ℝ^d)` and `‖R_V^a f‖_{L^\infty} ≤ C ‖f‖_{L^\infty}`. -/
theorem rieszTransform_LInf_bounded {m M α a : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ha : 0 < a) :
    ∃ C > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α →
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp f ⊤ volume →
        MemLp (rieszTransform Vᵢ a f) ⊤ volume ∧
          eLpNorm (rieszTransform Vᵢ a f) ⊤ volume ≤ ENNReal.ofReal C * eLpNorm f ⊤ volume ∧
          (eLpNorm (rieszTransform Vᵢ a f) ⊤ volume).toReal ≤ C * (eLpNorm f ⊤ volume).toReal := by
  obtain ⟨C, hC_pos, hpt⟩ := rieszTransform_one_pointwise_le (m := m) (M := M) hm hα0 hα2 ha
  exact ⟨C, hC_pos, fun {d} {Vᵢ} hV {f} hf ↦
    rieszTransform_LInf_of_one_le hV hm hα0 hα2 ha hC_pos.le (hpt hV) hf⟩

/-- **Intended-domain non-vacuity witness**: the 3D harmonic oscillator `V_i(x) = x_i^2`
(`α = 2`, `m = M = 1`) with `a = 1/2` satisfies `IsCoordPotential` and obeys both the pointwise
and $L^\infty$ operator bounds of `rieszTransform_one_pointwise_le` and
`rieszTransform_LInf_bounded`. -/
theorem harmonicOscillator_LInf_witness :
    ∃ C > 0,
      IsCoordPotential (harmonicOscillatorPotential 3) 1 1 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        0 ≤ rieszTransform (harmonicOscillatorPotential 3) (1 / 2 : ℝ) (fun _ ↦ 1) x ∧
          rieszTransform (harmonicOscillatorPotential 3) (1 / 2 : ℝ) (fun _ ↦ 1) x ≤ C) ∧
      (∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, MemLp f ⊤ volume →
        MemLp (rieszTransform (harmonicOscillatorPotential 3) (1 / 2 : ℝ) f) ⊤ volume ∧
          eLpNorm (rieszTransform (harmonicOscillatorPotential 3) (1 / 2 : ℝ) f) ⊤ volume ≤
            ENNReal.ofReal C * eLpNorm f ⊤ volume) := by
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hα0 : (0 : ℝ) < 2 := by norm_num
  have hα2 : (2 : ℝ) ≤ 2 := le_rfl
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨C, hC_pos, hpt⟩ := rieszTransform_one_pointwise_le (m := 1) (M := 1) hm hα0 hα2 ha
  have hV : IsCoordPotential (harmonicOscillatorPotential 3) 1 1 2 :=
    harmonicOscillator_isCoordPotential 3
  refine ⟨C, hC_pos, hV,
    fun x ↦ ⟨rieszTransform_one_nonneg hV hm.le ha x, hpt hV x⟩, fun {f} hf ↦ ?_⟩
  have hbd := rieszTransform_LInf_of_one_le hV hm hα0 hα2 ha hC_pos.le (hpt hV) hf
  exact ⟨hbd.1, hbd.2.1⟩

end MainLInfTheorems

end Papers.arxiv_2405_01415
