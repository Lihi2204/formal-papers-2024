module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, Cory D. Hauck, Jingwei Hu,
   Jeffrey R. Haack, "A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species
   Collisions", arXiv:2404.11775 (v1), https://arxiv.org/abs/2404.11775. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11775.EntropyHTheorem
public import Papers.arxiv_2404_11775.MaxwellianEvolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Entropy Dissipation Witnesses and H-Theorem Sharpness Counterexamples

Sharpness counterexamples for the multi-species H-theorem equilibrium characterization, bimodal
strict intra-species entropy dissipation witness, and forward-in-time two-species non-equilibrium
M-LB trajectory with strict negative entropy dissipation (`arXiv:2404.11775v1`, Section 4).

## Main declarations

* `Papers.arxiv_2404_11775.counterexample_theorem_HTheorem_no_coupling`: counterexample showing
  zero entropy dissipation without strict inter-species coupling (`α_{i,j} = β_{i,j} = 1`).
* `Papers.arxiv_2404_11775.witness_bimodal_strict_intra_dissipation`: non-Maxwellian bimodal
  density with strictly negative intra-species Fokker-Planck entropy dissipation.
* `Papers.arxiv_2404_11775.witness_twoSpecies_strict_entropy_dissipation`: explicit smooth
  two-species non-equilibrium Maxwellian trajectory solving the M-LB system on `Set.Ici 0` with
  distinct initial velocities and temperatures and strictly negative total entropy derivative.

## Source correspondence

* `main.tex` (`arXiv:2404.11775v1`): Section 4.

## Formalization Notes

* Demonstrates sharpness of the strict off-diagonal coupling assumptions (`α_{i,j} < 1`,
  `β_{i,j} < 1`) omitted from the literal statement of `\label{theorem:HTheorem}`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2404_11775

open EuclideanSpace Filter InnerProductSpace MeasureTheory Real Set
open scoped ContDiff Gradient RealInnerProductSpace

section WitnessesAndCounterexamples

/-- Without strict inter-species coupling (`α_{i,j} < 1`, `β_{i,j} < 1`), physical bounds,
positive rates, and symmetry do not force zero-dissipation states to be global Maxwellians. -/
theorem counterexample_theorem_HTheorem_no_coupling :
    let I : Set ℝ := Set.Ici (0 : ℝ)
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let lam : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
    let α : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
    let β : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
    let γ : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
    let e0 : Vel 1 := single (0 : Fin 1) 1
    let f : Fin 2 → ℝ → Vel 1 → ℝ :=
      fun i _ ↦ if i = 0 then maxwellian 1 0 1 else maxwellian 1 e0 2
    IsSmoothTimeEvolution 1 2 I f ∧ IsMLBSolution I m lam α β γ f ∧
      (∀ i j, 0 < lam 0 i j) ∧ IsPhysicallyAdmissibleParams (α 0) (β 0) (γ 0) ∧
      IsModelSymmetric m (fun k ↦ numberDensity (f k 0)) (lam 0) (α 0) (β 0) (γ 0) ∧
      derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I 0 = 0 ∧
      ¬ (∀ i, f i 0 = maxwellian (numberDensity (f i 0))
        (equilibriumVelocity m (fun k ↦ f k 0))
        (equilibriumTemperature 1 m (fun k ↦ f k 0) / m i)) := by
  intro I m lam α β γ e0 f
  have hfa : ∀ i, IsAdmissibleVelocityDensity 1 (f i 0) := fun i ↦ by
    dsimp only [f]; split_ifs
    exacts [isAdmissibleVelocityDensity_maxwellian one_pos one_pos 0,
      isAdmissibleVelocityDensity_maxwellian one_pos two_pos e0]
  have hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k 0)) (lam 0) (α 0) (β 0) (γ 0) := by
    rw [isModelSymmetric_iff]
    exact ⟨fun _ _ ↦ by simp [deltaParam_def, α], fun _ _ ↦ by simp [β],
      fun _ _ ↦ by simp [deltaParam_def, α, γ]⟩
  have hm0 := moments_maxwellian (d := 1) one_pos one_ne_zero one_pos one_ne_zero 0
  have hm1 := moments_maxwellian (d := 1) one_pos one_ne_zero two_pos one_ne_zero e0
  have hn0 : numberDensity (f 0 0) = 1 := hm0.1
  have hn1 : numberDensity (f 1 0) = 1 := hm1.1
  have hu0 : bulkVelocity (m 0) (f 0 0) = 0 := hm0.2.1
  have hu1 : bulkVelocity (m 1) (f 1 0) = e0 := hm1.2.1
  have hT0 : temperature 1 (m 0) (f 0 0) = 1 := by simpa [m, f] using hm0.2.2.1
  have hT1 : temperature 1 (m 1) (f 1 0) = 2 := by simpa [m, f] using hm1.2.2.1
  refine ⟨isSmoothTimeEvolution_const I hfa, (isMLBSolution_iff I m lam α β γ f).mpr
    fun i t ht v ↦ ?_, fun _ _ ↦ one_pos,
    (isPhysicallyAdmissibleParams_iff (α 0) (β 0) (γ 0)).mpr fun _ _ ↦ by norm_num [α, β, γ],
    hsym, (hasDerivWithinAt_const (0 : ℝ) I (totalEntropy (fun i ↦ f i 0))).derivWithin
      (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl)), fun hcon ↦ ?_⟩
  · rw [(hasDerivWithinAt_const t I (f i 0 v)).derivWithin (uniqueDiffOn_Ici 0 t ht)]; symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hTe : mixtureTemperature 1 (β t) (γ t) (fun k ↦ bulkVelocity (m k) (f k t))
        (fun k ↦ temperature 1 (m k) (f k t)) i j = temperature 1 (m i) (f i t) := by
      simp [mixtureTemperature_def, β, γ]
    have hθp : 0 < mixtureTheta (m i) (mixtureTemperature 1 (β t) (γ t)
        (fun k ↦ bulkVelocity (m k) (f k t)) (fun k ↦ temperature 1 (m k) (f k t)) i j) := by
      rw [mixtureTheta_def, hTe]; exact div_pos ((hfa i).temperature_pos one_pos one_pos) one_pos
    have hmeq : maxwellian 1 (bulkVelocity (m i) (f i t))
        (temperature 1 (m i) (f i t) / m i) = f i t := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [by rw [show f 0 t = f 0 0 from rfl, hu0, hT0]; dsimp only [m, f]; simp,
        by rw [show f 1 t = f 1 0 from rfl, hu1, hT1]; dsimp only [m, f]; simp]
    rw [pairwiseCollisionOp_eq_linearFokkerPlanckOp one_pos hθp (lam t i j) _
      ((hfa i).contDiff.of_le (by simp)), show mixtureBulkVelocity (α t)
        (fun k ↦ bulkVelocity (m k) (f k t)) i j = bulkVelocity (m i) (f i t) by
          simp [mixtureBulkVelocity_def, α],
      mixtureTheta_def, hTe, hmeq,
      linearFokkerPlanckOp_self_eq_zero (fun w ↦ ((hfa i).pos w).ne'), mul_zero]
  · have heqv : equilibriumVelocity m (fun k ↦ f k 0) = (1 / 2 : ℝ) • e0 := by
      rw [equilibriumVelocity_def]
      simp only [Fin.sum_univ_two, massDensity_def, hn0, hn1, m, mul_one, hu0, hu1, smul_zero,
        zero_add, one_smul]
      norm_num
    have hTinf := equilibriumTemperature_pos one_pos two_pos (fun _ ↦ one_pos) hfa
    have hbu := (moments_maxwellian (n := numberDensity (f 0 0)) (hn0.symm ▸ one_pos) one_ne_zero
      (div_pos hTinf one_pos) one_ne_zero (equilibriumVelocity m (fun k ↦ f k 0))).2.1
    have hcalc : bulkVelocity (m 0) (f 0 0) = (1 / 2 : ℝ) • e0 := by
      (conv_lhs => rw [hcon 0]); exact hbu.trans heqv
    rw [hu0] at hcalc
    have hnorm := congrArg norm hcalc.symm
    simp [norm_smul, show ‖e0‖ = 1 by simp [e0]] at hnorm

/-- Non-Maxwellian bimodal witness with strict negative intra-species entropy dissipation. -/
theorem witness_bimodal_strict_intra_dissipation :
    let e0 : Vel 1 := single (0 : Fin 1) 1
    let g : Vel 1 → ℝ := fun v ↦ maxwellian 1 (-e0) (1 / 2) v + maxwellian 1 e0 (1 / 2) v
    IsAdmissibleVelocityDensity 1 g ∧ ∫ v, Real.log (g v) * pairwiseCollisionOp 1
      (temperature 1 1 g) (bulkVelocity 1 g) g v < 0 := by
  intro e0 g
  have hg := isAdmissibleVelocityDensity_add_maxwellian (θ₁ := 1 / 2) (θ₂ := 1 / 2)
    one_pos (by norm_num) one_pos (by norm_num) (-e0) e0
  have hle := integral_log_mul_intraCollisionOp_le_zero hg one_pos one_pos zero_le_one
  rw [div_one] at hle
  refine ⟨hg, lt_of_le_of_ne hle fun h0 ↦ ?_⟩
  have hgm := (integral_log_mul_intraCollisionOp_eq_zero_iff hg one_pos one_pos one_pos).mp
    (by simpa only [div_one] using h0)
  have heven (v : Vel 1) : g (-v) = g v := by
    dsimp only [g]; rw [maxwellian_def, maxwellian_def]; dsimp only
    rw [show ‖-v - (-e0)‖ = ‖v - e0‖ by rw [show -v - (-e0) = -(v - e0) by abel, norm_neg],
      show ‖-v - e0‖ = ‖v - (-e0)‖ by rw [show -v - e0 = -(v - (-e0)) by abel, norm_neg], add_comm]
  have hu0 : bulkVelocity 1 g = 0 := by
    have h2 := (MeasureTheory.integral_neg_eq_self (fun v ↦ g v • v) volume).symm.trans
      (show ∫ v, g (-v) • (-v) = -∫ v, g v • v by simp_rw [heven, smul_neg, integral_neg])
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero, or_iff_right two_ne_zero] at h2
    rw [bulkVelocity_eq_inv_numberDensity_smul one_ne_zero, h2, smul_zero]
  rw [hu0, div_one] at hgm
  have hTpos := hg.temperature_pos one_pos one_pos
  have hMle : maxwellian (numberDensity g) (0 : Vel 1) (temperature 1 1 g) e0 ≤
      maxwellian (numberDensity g) (0 : Vel 1) (temperature 1 1 g) 0 := by
    rw [maxwellian_def]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (div_pos hg.numberDensity_pos (by positivity)).le
    rw [sub_zero, sub_zero, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (mul_pos two_pos hTpos).le
  have hg_lt : g 0 < g e0 := by
    have he1 : (2 : ℝ) < exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hne1 : 2 * exp (-1 : ℝ) < 1 := by rw [exp_neg, mul_inv_lt_iff₀ (exp_pos 1)]; linarith
    have h2e : ‖e0 - (-e0)‖ ^ 2 = 4 := by
      rw [sub_neg_eq_add, ← two_smul ℝ e0, norm_smul, Real.norm_of_nonneg zero_le_two,
        show ‖e0‖ = 1 by simp [e0]]; norm_num
    simp only [g, maxwellian_def, show ‖(0 : Vel 1) - (-e0)‖ ^ 2 = 1 by simp [e0],
      show ‖(0 : Vel 1) - e0‖ ^ 2 = 1 by simp [e0], h2e, show ‖e0 - e0‖ ^ 2 = 0 by simp]
    rw [← mul_add, ← mul_add,
      show exp (-1 / (2 * (1 / 2 : ℝ))) + exp (-1 / (2 * (1 / 2 : ℝ))) = 2 * exp (-1) by
        norm_num; ring,
      show exp (-4 / (2 * (1 / 2 : ℝ))) + exp (-0 / (2 * (1 / 2 : ℝ))) = exp (-4) + 1 by
        norm_num]
    exact mul_lt_mul_of_pos_left (by linarith [exp_pos (-4 : ℝ)]) (by positivity)
  dsimp only [g] at hg_lt; rw [congrFun hgm 0, congrFun hgm e0] at hg_lt; linarith

private lemma speciesEntropy_maxwellian_one_dim (u : Vel 1) {σ : ℝ} (hσ : 0 < σ) :
    speciesEntropy (maxwellian 1 u σ) = -(1 / 2 : ℝ) * Real.log (2 * π * σ) - 3 / 2 := by
  rw [speciesEntropy_def]; let c₀ := -(1 / 2 : ℝ) * log (2 * π * σ) - 1
  have hint (v : Vel 1) : maxwellian 1 u σ v * log (maxwellian 1 u σ v) - maxwellian 1 u σ v =
      c₀ * maxwellian 1 u σ v - (2 * σ)⁻¹ * (‖v - u‖ ^ 2 * maxwellian 1 u σ v) := by
    rw [congrFun (maxwellian_def 1 u σ) v, Real.log_mul (by positivity) (exp_pos _).ne',
      Real.log_exp, Nat.cast_one, one_div, Real.log_inv, Real.log_rpow (by positivity)]
    dsimp only [c₀]; ring
  rw [funext hint, integral_sub ((integrable_maxwellian 1 u hσ).const_mul c₀)
    ((integrable_norm_sub_sq_mul_maxwellian 1 u hσ).const_mul (2 * σ)⁻¹), integral_const_mul,
    integral_const_mul, integral_maxwellian 1 u hσ, integral_norm_sub_sq_mul_maxwellian 1 u hσ,
    Nat.cast_one]
  dsimp only [c₀]; field_simp [hσ.ne']; ring

/-- Forward-in-time non-equilibrium witness on `I = Set.Ici (0 : ℝ)`: two evolving Maxwellians
with `u₀(s) = -(1/2) e^{-s} e₀`, `u₁(s) = (1/2) e^{-s} e₀`, `θ₀(s) = 1 - (1/2) e^{-2s}`, and
`θ₁(s) = 1` inhabit `IsSmoothTimeEvolution 1 2 I`, `IsMLBSolution I`, strict inter-species
coupling, distinct velocities and temperatures at `t = 0`, and strictly negative entropy derivative
`derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I 0 = -1 < 0`. -/
theorem witness_twoSpecies_strict_entropy_dissipation :
    let I : Set ℝ := Set.Ici (0 : ℝ)
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let lam : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
    let α : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2
    let β : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2
    let γ : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 4
    let e0 : Vel 1 := single (0 : Fin 1) 1
    let u : Fin 2 → ℝ → Vel 1 :=
      fun i s ↦ (if i = 0 then -(1 / 2 : ℝ) * exp (-s) else (1 / 2 : ℝ) * exp (-s)) • e0
    let θ : Fin 2 → ℝ → ℝ :=
      fun i s ↦ if i = 0 then 1 - (1 / 2 : ℝ) * exp (-2 * s) else 1
    let f : Fin 2 → ℝ → Vel 1 → ℝ := fun i s ↦ maxwellian 1 (u i s) (θ i s)
    IsSmoothTimeEvolution 1 2 I f ∧
      IsMLBSolution I m lam α β γ f ∧
      IsPhysicallyAdmissibleParams (α 0) (β 0) (γ 0) ∧
      IsModelSymmetric m (fun k ↦ numberDensity (f k 0)) (lam 0) (α 0) (β 0) (γ 0) ∧
      (∀ i j, i ≠ j → 0 < lam 0 i j ∧ α 0 i j < 1 ∧ β 0 i j < 1) ∧
      bulkVelocity (m 0) (f 0 0) ≠ bulkVelocity (m 1) (f 1 0) ∧
      temperature 1 (m 0) (f 0 0) ≠ temperature 1 (m 1) (f 1 0) ∧
      derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I 0 = -1 ∧
      derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I 0 < 0 := by
  intro I m lam α β γ e0 u θ f
  let U : Set ℝ := Set.Ioi (-1 / 4 : ℝ)
  have hIU : I ⊆ U := fun s hs ↦ by
    change (0 : ℝ) ≤ s at hs; change (-1 / 4 : ℝ) < s; linarith
  have hθ_pos : ∀ i, ∀ s ∈ U, 0 < θ i s := fun i s hs ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change (-1 / 4 : ℝ) < s at hs
      have h1 : (1 / 2 : ℝ) < 1 + 2 * s := by linarith
      have h2 : 1 + 2 * s ≤ exp (2 * s) := by linarith [Real.add_one_le_exp (2 * s)]
      have h3 : exp (-2 * s) < 2 := by
        rw [show (-2 * s : ℝ) = -(2 * s) by ring, exp_neg, inv_lt_iff_one_lt_mul₀ (by linarith)]
        linarith
      dsimp only [θ]; simp only [Fin.isValue, ↓reduceIte]; linarith
    · dsimp only [θ]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; exact one_pos
  let u' : Fin 2 → ℝ → Vel 1 :=
    fun i s ↦ (if i = 0 then (1 / 2 : ℝ) * exp (-s) else -(1 / 2 : ℝ) * exp (-s)) • e0
  let θ' : Fin 2 → ℝ → ℝ := fun i s ↦ if i = 0 then exp (-2 * s) else 0
  have hu_deriv : ∀ i, ∀ s ∈ U, HasDerivAt (u i) (u' i s) s := fun i s _ ↦ by
    have hexp_neg : HasDerivAt (fun r : ℝ ↦ exp (-r)) (-exp (-s)) s :=
      ((hasDerivAt_id s).fun_neg).exp.congr_deriv (by simp)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ((hexp_neg.const_mul (-(1 / 2 : ℝ))).smul_const e0).congr_deriv (by
        dsimp only [u']; simp)
    · exact ((hexp_neg.const_mul (1 / 2 : ℝ)).smul_const e0).congr_deriv (by
        dsimp only [u']; simp)
  have hu'_cont : ∀ i, ContinuousOn (u' i) U := fun i ↦ by
    refine Continuous.continuousOn ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).smul continuous_const
    · exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).smul continuous_const
  have hθ_deriv : ∀ i, ∀ s ∈ U, HasDerivAt (θ i) (θ' i s) s := fun i s _ ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have hexp2 : HasDerivAt (fun r : ℝ ↦ exp (-2 * r)) (-2 * exp (-2 * s)) s :=
        ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp.congr_deriv (by simp; ring)
      exact ((hasDerivAt_const s (1 : ℝ)).sub (hexp2.const_mul (1 / 2 : ℝ))).congr_deriv (by
        dsimp only [θ']; simp)
    · simpa [θ, θ'] using hasDerivAt_const s (1 : ℝ)
  have hθ'_cont : ∀ i, ContinuousOn (θ' i) U := fun i ↦ by
    refine Continuous.continuousOn ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
    · exact continuous_const
  have hf_smooth : IsSmoothTimeEvolution 1 2 I f :=
    isSmoothTimeEvolution_maxwellian (uniqueDiffOn_Ici 0) isOpen_Ioi hIU (fun _ ↦ one_pos)
      hθ_pos hu_deriv hu'_cont hθ_deriv hθ'_cont
  have hnorm_diff (s : ℝ) : ‖u 0 s - u 1 s‖ ^ 2 = exp (-2 * s) := by
    have hd : u 0 s - u 1 s = (-exp (-s)) • e0 := by
      dsimp only [u]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [← sub_smul]; congr 1; ring
    rw [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, show ‖e0‖ = 1 by simp [e0],
      one_pow, mul_one, neg_sq, ← Real.exp_nat_mul]
    congr 1; ring
  have hmix01 (s : ℝ) : mixtureTemperature 1 (β s) (γ s) (fun k ↦ u k s)
      (fun k ↦ m k * θ k s) 0 1 = 1 := by
    rw [mixtureTemperature_def, hnorm_diff s]
    dsimp only [m, β, γ, θ]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  have hmix10 (s : ℝ) : mixtureTemperature 1 (β s) (γ s) (fun k ↦ u k s)
      (fun k ↦ m k * θ k s) 1 0 = 1 := by
    rw [mixtureTemperature_def, norm_sub_rev, hnorm_diff s]
    dsimp only [m, β, γ, θ]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  have hθm_ne : ∀ i j, ∀ t ∈ I, mixtureTheta (m i)
      (mixtureTemperature 1 (β t) (γ t) (fun k ↦ u k t) (fun k ↦ m k * θ k t) i j) ≠ 0 := by
    intro i j t ht
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [mixtureTemperature_self, mixtureTheta_def, show m 0 = 1 from rfl, one_mul, div_one]
      exact (hθ_pos 0 t (hIU ht)).ne'
    · rw [mixtureTheta_def, hmix01 t]; norm_num [m]
    · rw [mixtureTheta_def, hmix10 t]; norm_num [m]
    · rw [mixtureTemperature_self, mixtureTheta_def, show m 1 = 1 from rfl, one_mul, div_one]
      exact (hθ_pos 1 t (hIU ht)).ne'
  have hu_ode : ∀ i, ∀ t ∈ I,
      u' i t = ∑ j : Fin 2, lam t i j • (mixtureBulkVelocity (α t) (fun k ↦ u k t) i j - u i t) :=
    fun i t _ ↦ by
      rw [Fin.sum_univ_two]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [mixtureBulkVelocity_self, sub_self, smul_zero, zero_add]
        dsimp only [lam, α, u, u']
        simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mixtureBulkVelocity_def, one_smul,
          smul_smul]
        rw [← add_smul, ← sub_smul]; congr 1; ring
      · rw [mixtureBulkVelocity_self, sub_self, smul_zero, add_zero]
        dsimp only [lam, α, u, u']
        simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mixtureBulkVelocity_def, one_smul,
          smul_smul]
        rw [← add_smul, ← sub_smul]; congr 1; ring
  have hθ_ode : ∀ i, ∀ t ∈ I, θ' i t / 2 = ∑ j : Fin 2, lam t i j * (mixtureTheta (m i)
      (mixtureTemperature 1 (β t) (γ t) (fun k ↦ u k t) (fun k ↦ m k * θ k t) i j) - θ i t) :=
    fun i t _ ↦ by
      rw [Fin.sum_univ_two]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [mixtureTemperature_self, mixtureTheta_def, show m 0 = 1 from rfl, one_mul, div_one,
          mixtureTheta_def, hmix01 t]
        dsimp only [lam, m, θ, θ']; simp only [Fin.isValue, ↓reduceIte]; ring
      · rw [mixtureTemperature_self, mixtureTheta_def, show m 1 = 1 from rfl, one_mul, div_one,
          mixtureTheta_def, hmix10 t]
        dsimp only [lam, m, θ, θ']; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; ring
  have hsol : IsMLBSolution I m lam α β γ f :=
    isMLBSolution_maxwellian (uniqueDiffOn_Ici 0) one_ne_zero (fun _ ↦ one_ne_zero)
      (fun _ ↦ one_pos) (fun i t ht ↦ hθ_pos i t (hIU ht)) (fun i t ht ↦ hu_deriv i t (hIU ht))
      (fun i t ht ↦ hθ_deriv i t (hIU ht)) hθm_ne hu_ode hθ_ode
  have hm_mom (i : Fin 2) : numberDensity (f i 0) = 1 ∧ bulkVelocity (m i) (f i 0) = u i 0 ∧
      temperature 1 (m i) (f i 0) = θ i 0 := by
    have hm' := moments_maxwellian (d := 1) one_pos one_ne_zero
      (hθ_pos i 0 (hIU (mem_Ici.mpr le_rfl))) one_ne_zero (u i 0)
    exact ⟨hm'.1, hm'.2.1, by simpa [m] using hm'.2.2.1⟩
  have hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k 0)) (lam 0) (α 0) (β 0) (γ 0) := by
    rw [isModelSymmetric_iff]
    refine ⟨fun _ _ ↦ by simp [deltaParam_def, fun k ↦ (hm_mom k).1, m, lam, α],
      fun _ _ ↦ by simp [fun k ↦ (hm_mom k).1, lam, β],
      fun _ _ ↦ by simp [deltaParam_def, fun k ↦ (hm_mom k).1, m, lam, α, γ]; norm_num⟩
  have hu_ne : bulkVelocity (m 0) (f 0 0) ≠ bulkVelocity (m 1) (f 1 0) := by
    rw [(hm_mom 0).2.1, (hm_mom 1).2.1]
    intro h_eq
    have h0 := congrArg (fun v : Vel 1 ↦ v 0) h_eq
    dsimp [u, e0] at h0; norm_num at h0
  have hT_ne : temperature 1 (m 0) (f 0 0) ≠ temperature 1 (m 1) (f 1 0) := by
    rw [(hm_mom 0).2.2, (hm_mom 1).2.2]
    dsimp [θ]; norm_num
  have htot_eq : ∀ s ∈ I, totalEntropy (fun i ↦ f i s) =
      -(1 / 2 : ℝ) * log (2 * π * θ 0 s) - 3 / 2 + (-(1 / 2 : ℝ) * log (2 * π * 1) - 3 / 2) :=
    fun s hs ↦ by
      rw [totalEntropy_def, Fin.sum_univ_two]
      dsimp only [f]
      rw [speciesEntropy_maxwellian_one_dim (u 0 s) (hθ_pos 0 s (hIU hs)),
        show θ 1 s = 1 by simp [θ],
        speciesEntropy_maxwellian_one_dim (u 1 s) one_pos]
  have htot_deriv : HasDerivWithinAt (fun s ↦ totalEntropy (fun i ↦ f i s)) (-1 : ℝ) I 0 := by
    have h0U : (0 : ℝ) ∈ U := hIU (mem_Ici.mpr le_rfl)
    have hθ0_pos := hθ_pos 0 0 h0U
    have hθ0_eq : θ 0 0 = 1 / 2 := by dsimp [θ]; norm_num
    have hlog := ((hθ_deriv 0 0 h0U).const_mul (2 * π)).log (mul_pos (by positivity) hθ0_pos).ne'
    have htot1 := (((hlog.const_mul (-(1 / 2 : ℝ))).sub_const (3 / 2 : ℝ)).add_const
      (-(1 / 2 : ℝ) * log (2 * π * 1) - 3 / 2)).hasDerivWithinAt (s := I)
    refine (htot1.congr_of_mem (fun s hs ↦ htot_eq s hs) (mem_Ici.mpr le_rfl)).congr_deriv ?_
    dsimp only [θ']; simp only [Fin.isValue, ↓reduceIte, mul_zero, exp_zero, hθ0_eq]
    field_simp [Real.pi_ne_zero]
  have hdw : derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I 0 = -1 :=
    htot_deriv.derivWithin (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl))
  refine ⟨hf_smooth, hsol, (isPhysicallyAdmissibleParams_iff (α 0) (β 0) (γ 0)).mpr fun _ _ ↦ by
    norm_num [α, β, γ], hsym, fun _ _ _ ↦ ⟨one_pos, by norm_num [α], by norm_num [β]⟩,
    hu_ne, hT_ne, hdw, by linarith⟩

end WitnessesAndCounterexamples
end Papers.arxiv_2404_11775
