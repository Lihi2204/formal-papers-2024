module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.EquilibriumExistence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Coercive Minorant Integrability and Partition Function Finiteness

This module establishes single-variable Boltzmann integrability `∫ exp (-h.u x) dx ∈ (0, ∞)` and
positivity and finiteness of the multi-trace eigenvalue partition function `eigenvaluePartition`
for all matrix dimensions `N : ℕ`, supporting the concentration and large-deviation analysis in
Section 3.2 of Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries coupled to
fermions* (`arXiv:2405.05056`). All results are proved under standard Lean axioms.

## Main declarations

* `coe_toReal_minEnergy`: real coercion identity for `minEnergy β k U`.
* `integrable_exp_neg_u`, `integral_exp_neg_u_pos`: positivity and Lebesgue integrability of
  `x ↦ Real.exp (-h.u x)`.
* `eigenvalueWeight_le_prod_exp_neg_u`, `integrable_eigenvalueWeight`: domination of
  `eigenvalueWeight` by product Boltzmann weights and Lebesgue integrability on `ℝ^N`.
* `eigenvaluePartition_ne_top`, `eigenvaluePartition_ne_zero`, `eigenvaluePartition_toReal_pos`:
  strict positivity and finiteness of the partition function `Z_N` for every `N : ℕ`.

## Source correspondence

* Section 3.1 (`eq:abstract_eigenvalue_model`) and Section 3.2
  (`subsec:proof_that_eq_measure_is_spec_density`, `main.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section PartitionFunction

/-- Real coercion identity `((minEnergy β k U).toReal : EReal) = minEnergy β k U`. -/
theorem coe_toReal_minEnergy {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    ((minEnergy β k U).toReal : EReal) = minEnergy β k U :=
  EReal.coe_toReal (minEnergy_ne_top h) (minEnergy_ne_bot h)

/-- Lower bound outside a symmetric compact interval `[-R, R]` from `cocompact ℝ → atTop`. -/
theorem exists_Icc_of_tendsto_cocompact {f : ℝ → ℝ}
    (hf : Tendsto f (cocompact ℝ) atTop) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∉ Set.Icc (-R) R, M ≤ f x := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hf
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.mp (hf.1.eventually (eventually_ge_atTop M))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hf.2.eventually (eventually_ge_atTop M))
  refine ⟨max 0 (max (-R₁) R₂), le_max_left _ _, fun x hx ↦ ?_⟩
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hlt | hgt
  · exact hR₁ x (by linarith [le_max_left (-R₁) R₂, le_max_right 0 (max (-R₁) R₂)])
  · exact hR₂ x (by linarith [le_max_right (-R₁) R₂, le_max_right 0 (max (-R₁) R₂)])

/-- Coercive growth `h.u x - Real.log (1 + x ^ 2) → ∞` along `cocompact ℝ`. -/
theorem tendsto_u_sub_one_log {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    Tendsto (fun x : ℝ ↦ h.u x - Real.log (1 + x ^ 2)) (cocompact ℝ) atTop :=
  Filter.tendsto_atTop_mono (fun x ↦ by
    nlinarith [Real.log_nonneg (by linarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2),
      le_max_right β 2]) h.tendsto_u_sub_log

/-- Under `MultiTraceInteractionAssumptions`, `x ↦ exp (-h.u x)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_exp_neg_u {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    Integrable (fun x : ℝ ↦ Real.exp (-h.u x)) volume := by
  obtain ⟨R, _, hR⟩ := exists_Icc_of_tendsto_cocompact (tendsto_u_sub_one_log h) 0
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-h.u x)) :=
    Real.continuous_exp.comp h.continuous_u.neg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R)
    hcont.continuousOn
  let C : ℝ := max 1 (max 0 M * (1 + R ^ 2))
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hx : x ∈ Set.Icc (-R) R
  · have hexp_le : Real.exp (-h.u x) ≤ max 0 M := by
      have h1 := hM x hx; rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      exact h1.trans (le_max_right 0 M)
    calc Real.exp (-h.u x) = Real.exp (-h.u x) * (1 + R ^ 2) * (1 + R ^ 2)⁻¹ := by
          field_simp [show (1 + R ^ 2 : ℝ) ≠ 0 by positivity]
      _ ≤ (max 0 M * (1 + R ^ 2)) * (1 + x ^ 2)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (by positivity))
            (inv_anti₀ (by positivity) (by nlinarith [hx.1, hx.2])) (by positivity) (by positivity)
      _ ≤ C * (1 + x ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · calc Real.exp (-h.u x) ≤ Real.exp (-Real.log (1 + x ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith [hR x hx])
      _ = 1 * (1 + x ^ 2)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_mul]
      _ ≤ C * (1 + x ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Positivity `0 < ∫ x, Real.exp (-h.u x)` of the 1D Boltzmann normalization integral. -/
theorem integral_exp_neg_u_pos {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    0 < ∫ x : ℝ, Real.exp (-h.u x) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    h.continuous_u.continuousOn
  exact lt_of_lt_of_le (by simp [Real.exp_pos] : 0 < ∫ _ in Set.Icc (0 : ℝ) 1, Real.exp (-M))
    ((setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
      (integrable_exp_neg_u h).integrableOn measurableSet_Icc fun x hx ↦
        Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans (hM x hx)))).trans
      (setIntegral_le_integral (integrable_exp_neg_u h)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)))

/-- Evaluating `symmAvg k N` on a function of a single coordinate yields the 1-coordinate average
`(N : ℝ)⁻¹ * ∑ j, f (x j)`. -/
theorem symmAvg_one_coord {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (f : ℝ → ℝ)
    (x : Fin N → ℝ) :
    symmAvg k N (fun y ↦ f (y ⟨0, hk⟩)) x = (N : ℝ)⁻¹ * ∑ j : Fin N, f (x j) := by
  rcases k with _ | k'
  · omega
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let e : (Fin N × (Fin k' → Fin N)) ≃ (Fin (k' + 1) → Fin N) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun ι ↦ (ι 0, Fin.tail ι)
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ι ↦ Fin.cons_self_tail ι }
    change symmAvg (k' + 1) N (fun y ↦ f (y 0)) x = _
    rw [symmAvg_apply, ← e.sum_comp]
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply, Fin.cons_zero, Fintype.sum_prod_type,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, Nat.cast_pow]; field_simp [hN0]; ring

/-- Coordinatewise minorant bound `(N : ℝ)⁻¹ * ∑ j, h.u (x j) ≤ symmAvg k N U x`. -/
theorem symmAvg_ge_avg_u {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, h.u (x j) ≤ symmAvg k N U x := by
  have hk1 : 1 ≤ k := by have := h.k_ge_two; omega
  exact (symmAvg_one_coord hk1 hN h.u x).symm.trans_le
    (symmAvg_le_symmAvg (fun y ↦ h.U_ge_u ⟨0, hk1⟩ y) x)

/-- Product of univariate Lebesgue-integrable functions on `Fin N → ℝ` is Lebesgue integrable. -/
theorem integrable_prod_pi :
    ∀ (N : ℕ) {f : Fin N → ℝ → ℝ}, (∀ i, Integrable (f i) volume) →
      Integrable (fun x : Fin N → ℝ ↦ ∏ i : Fin N, f i (x i)) volume
  | 0, _, _ => by
      have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
        change IsFiniteMeasure (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)); infer_instance
      simp
  | N + 1, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
      refine ((measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ (volume : Measure ℝ)) 0
        ).integrable_comp_of_integrable ((hf 0).mul_prod (integrable_prod_pi N fun j ↦ hf j.succ))
        ).congr (Eventually.of_forall fun x ↦ ?_)
      conv_rhs =>
        rw [← e.symm_apply_apply x, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      simp [e, Fin.prod_univ_succ, Fin.tail]

/-- Uniform domination of `eigenvalueWeight β k U N` by `exp (-N * (N - 1) * b)` times the product
of single-particle Boltzmann weights `exp (-h.u (x j))`. -/
theorem eigenvalueWeight_le_prod_exp_neg_u {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    ∃ b : ℝ, ∀ (N : ℕ) (x : Fin N → ℝ),
      eigenvalueWeight β k U N x ≤
        Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * b) * ∏ j : Fin N, Real.exp (-h.u (x j)) := by
  obtain ⟨b, hb⟩ := exists_lower_bound_sub_log h.β_pos.le h.continuous_u h.tendsto_u_sub_log
  have hk_ne : k ≠ 0 := by have := h.k_ge_two; omega
  refine ⟨b, fun N x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [eigenvalueWeight_apply, symmAvg_apply, zero_pow hk_ne]
  · by_cases hN2 : N < 2
    · obtain rfl : N = 1 := by omega
      have hemp : Finset.univ.filter (fun p : Fin 1 × Fin 1 ↦ p.1 ≠ p.2) = ∅ := by
        ext ⟨i, j⟩; simp; omega
      have hge := symmAvg_ge_avg_u h le_rfl x
      simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one] at hge
      rw [eigenvalueWeight_apply, hemp, Finset.prod_empty, mul_one, Fin.prod_univ_one,
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by simp only [Nat.cast_one, one_pow, sub_self]; linarith)
    · push Not at hN2
      by_cases hx : x ∈ diagonalPairSet N
      · rw [eigenvalueWeight_eq_zero_of_mem_diagonal h.β_pos k U N hx]
        exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      · rw [eigenvalueWeight_eq_exp_neg_action β k U N hx, ← Real.exp_sum, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
          have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
          linarith
        have h1 : (N : ℝ) * ∑ j : Fin N, h.u (x j) ≤ (N : ℝ) ^ 2 * symmAvg k N U x := by
          have hm := mul_le_mul_of_nonneg_left (symmAvg_ge_avg_u h (by omega) x) (sq_nonneg (N : ℝ))
          have hr : (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ j, h.u (x j)) = (N : ℝ) * ∑ j, h.u (x j) := by
            field_simp [hN0]
          linarith
        have h2 : (N : ℝ) * ((N : ℝ) - 1) * permAvg 2 N (uVdm β) x ≤
            ((N : ℝ) - 1) * ∑ j : Fin N, (β / 2) * Real.log (1 + x j ^ 2) := by
          have hm := mul_le_mul_of_nonneg_left (permAvg_uVdm_le_avg_log h.β_pos.le hN2 hx)
            (mul_nonneg (Nat.cast_nonneg N) hN1_nn)
          have hr : (N : ℝ) * ((N : ℝ) - 1) *
              ((N : ℝ)⁻¹ * ∑ j, (β / 2) * Real.log (1 + x j ^ 2)) =
              ((N : ℝ) - 1) * ∑ j, (β / 2) * Real.log (1 + x j ^ 2) := by field_simp [hN0]
          linarith
        have hmul_b := mul_le_mul_of_nonneg_left
          (by simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hb (x j) :
            (N : ℝ) * b ≤ ∑ j : Fin N, (h.u (x j) - (β / 2) * Real.log (1 + x j ^ 2))) hN1_nn
        rw [Finset.sum_sub_distrib, mul_sub] at hmul_b
        rw [eigenvalueAction_apply, Finset.sum_neg_distrib]; linarith

/-- Under `MultiTraceInteractionAssumptions`, the unnormalized eigenvalue weight is integrable on
`ℝ^N` for every `N : ℕ`. -/
theorem integrable_eigenvalueWeight {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) (N : ℕ) :
    Integrable (eigenvalueWeight β k U N) volume := by
  obtain ⟨b, hb⟩ := eigenvalueWeight_le_prod_exp_neg_u h
  exact ((integrable_prod_pi N fun _ ↦ integrable_exp_neg_u h).const_mul
    (Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * b))).mono'
    (continuous_eigenvalueWeight h.β_pos h.continuous_U N).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (eigenvalueWeight_nonneg β k U N x)]; exact hb N x)

/-- The partition function `Z_N` is finite (`≠ ⊤`) for every `N : ℕ`. -/
theorem eigenvaluePartition_ne_top {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) (N : ℕ) :
    eigenvaluePartition β k U N ≠ ⊤ := by
  rw [eigenvaluePartition_apply]
  exact (lt_of_le_of_lt (lintegral_mono fun x ↦ by
    rw [Real.eNorm_of_nonneg (eigenvalueWeight_nonneg β k U N x)])
    (integrable_eigenvalueWeight h N).hasFiniteIntegral).ne

/-- The partition function `Z_N` is nonzero (`≠ 0`) for every `N : ℕ`. -/
theorem eigenvaluePartition_ne_zero {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) (N : ℕ) :
    eigenvaluePartition β k U N ≠ 0 := by
  let a : Fin N → ℝ := fun i ↦ (i : ℝ)
  let b_pt : Fin N → ℝ := fun i ↦ (i : ℝ) + 1 / 2
  have hB_off : ∀ x ∈ Set.Icc a b_pt, x ∉ diagonalPairSet N := fun x hx hdiag ↦ by
    rcases mem_diagonalPairSet_iff.mp hdiag with ⟨i, j, hij, heq⟩
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    have hij_cast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    have hxi : x i ≤ (i : ℝ) + 1 / 2 := hx.2 i
    have hxj : (j : ℝ) ≤ x j := hx.1 j
    linarith
  obtain ⟨x₀, hx₀B, hx₀_min⟩ := (isCompact_Icc (a := a) (b := b_pt)).exists_isMinOn
    ⟨a, le_rfl, fun i ↦ by dsimp [a, b_pt]; linarith⟩
    (continuous_eigenvalueWeight h.β_pos h.continuous_U N).continuousOn
  have hc_pos := eigenvalueWeight_pos_of_not_mem_diagonal β k U N (hB_off x₀ hx₀B)
  have hvol_ne : volume (Set.Icc a b_pt) ≠ 0 := by
    rw [Real.volume_Icc_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      (ENNReal.ofReal_pos.mpr (by dsimp [a, b_pt]; norm_num)).ne'
  have hge : ENNReal.ofReal (eigenvalueWeight β k U N x₀) * volume (Set.Icc a b_pt) ≤
      eigenvaluePartition β k U N := by
    rw [eigenvaluePartition_apply, ← setLIntegral_const]
    exact (setLIntegral_mono' measurableSet_Icc fun x hx ↦
      ENNReal.ofReal_le_ofReal (hx₀_min hx)).trans (setLIntegral_le_lintegral _ _)
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hvol_ne).trans_le hge |>.ne'

/-- Positivity `0 < (eigenvaluePartition β k U N).toReal` of the real partition function. -/
theorem eigenvaluePartition_toReal_pos {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) (N : ℕ) :
    0 < (eigenvaluePartition β k U N).toReal :=
  ENNReal.toReal_pos (eigenvaluePartition_ne_zero h N) (eigenvaluePartition_ne_top h N)

end PartitionFunction

end Papers.arxiv_2405_05056
