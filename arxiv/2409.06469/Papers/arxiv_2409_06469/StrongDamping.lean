module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06469.Defs

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2409_06469.BinomialProduct
import Papers.arxiv_2409_06469.DuhamelSemigroup

/-!
# Quantitative Strong Damping Limit in Strong Topology

This module establishes the quantitative strong-topology strong damping limit theorem for bounded
perturbations of strongly mixing complex-linear contraction `C₀`-semigroups on complex Banach
spaces, proved entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_06469.norm_dampedEvolution_sub_effectiveZenoOp_le_ennreal` and
  `Papers.arxiv_2409_06469.norm_dampedEvolution_sub_effectiveZenoOp_le`: quantitative convergence
  bounds in `ℝ≥0∞` and `ℝ` for `‖exp(t (γ K + L)) x - exp(t P L P) P x‖`.
- `Papers.arxiv_2409_06469.tendsto_dampedEvolution`: strong damping limit
  `lim_{γ → ∞} exp(t (γ K + L)) x = exp(t P L P) P x`.

## Source correspondence

- `General_Bino_Formel_and_Application.tex`, Theorem 4.2 (,
  `\eqref{eq:StrongDampingConv}`, `\eqref{eq:StrongDampSpeed}`, `\eqref{eq:Established}`,
  `\eqref{eq:KgammaBound}`): `norm_dampedEvolution_sub_effectiveZenoOp_le_ennreal`,
  `norm_dampedEvolution_sub_effectiveZenoOp_le`, `tendsto_dampedEvolution`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter TauCeti.Semigroups Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2409_06469

section StrongDamping

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem norm_one_clm_le_one : ‖(1 : X →L[ℂ] X)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound 1 zero_le_one fun z ↦ by simp

private theorem norm_mul_proj_pow_apply_le {P : X →L[ℂ] X} (hP : ‖P‖ ≤ 1) (A : X →L[ℂ] X)
    (l : ℕ) (x : X) : ‖((A * P) ^ l) x‖ ≤ ‖A‖ ^ l * ‖x‖ := by
  have hAP : ‖A * P‖ ≤ ‖A‖ :=
    le_trans (norm_mul_le A P)
      (le_trans (mul_le_mul_of_nonneg_left hP (norm_nonneg A)) (le_of_eq (mul_one ‖A‖)))
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · calc ‖((A * P) ^ l) x‖ ≤ ‖(A * P) ^ l‖ * ‖x‖ := ((A * P) ^ l).le_opNorm x
      _ ≤ ‖A * P‖ ^ l * ‖x‖ := mul_le_mul_of_nonneg_right (norm_pow_le' _ hl) (norm_nonneg x)
      _ ≤ ‖A‖ ^ l * ‖x‖ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hAP l) (norm_nonneg x)

private theorem isUniformlyStronglyPowerConvergentOn_Icc_one_two {S : ContractionSemigroup X}
    (hS : S.IsComplexLinear) {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) :
    IsUniformlyStronglyPowerConvergentOn
      (fun r : ℝ ↦ S.complexLinearOperator hS r.toNNReal) (Set.Icc 1 2) P := by
  rw [isUniformlyStronglyPowerConvergentOn_iff]; intro x
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨Γ, hΓ⟩ := Metric.tendsto_atTop.mp (isStronglyMixingTo_iff.mp hP x) ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 Γ)
  refine eventually_atTop.mpr ⟨N₀, fun n hn r hr ↦ ?_⟩
  have hn1 : 1 ≤ (n : ℝ) := le_trans (le_max_left 1 Γ) (le_trans hN₀ (by exact_mod_cast hn))
  have hnΓ : Γ ≤ (n : ℝ) := le_trans (le_max_right 1 Γ) (le_trans hN₀ (by exact_mod_cast hn))
  have hr0 : 0 ≤ r := le_trans zero_le_one hr.1
  have hnr : (n : ℝ) * r = (n : ℝ) * (r - 1) + (n : ℝ) := by ring
  have hpow : ((S.complexLinearOperator hS r.toNNReal) ^ n) x =
      S.realOperator ((n : ℝ) * (r - 1)) (S.realOperator (n : ℝ) x) := by
    rw [complexLinearOperator_pow_eq, StronglyContinuousSemigroup.complexLinearOperator_apply,
      ← S.realOperator_coe, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal r hr0, hnr,
      S.realOperator_add_apply _ _ (mul_nonneg (by linarith) (sub_nonneg.mpr hr.1))
        (by linarith)]
  rw [dist_comm, dist_eq_norm, hpow,
    ← realOperator_apply_proj_eq hS hP ((n : ℝ) * (r - 1)) x, ← map_sub]
  calc ‖S.realOperator ((n : ℝ) * (r - 1)) (S.realOperator (n : ℝ) x - P x)‖
      ≤ 1 * ‖S.realOperator (n : ℝ) x - P x‖ :=
        le_trans ((S.realOperator _).le_opNorm _)
          (mul_le_mul_of_nonneg_right (S.contracting_real _) (norm_nonneg _))
    _ < ε := by
        rw [one_mul]; simpa [dist_eq_norm] using hΓ (n : ℝ) hnΓ

section Complete

variable [CompleteSpace X]

omit [CompleteSpace X] in
private theorem norm_exp_le_exp_norm (B : X →L[ℂ] X) : ‖NormedSpace.exp B‖ ≤ Real.exp ‖B‖ := by
  rw [congr_fun (NormedSpace.exp_eq_tsum ℝ (𝔸 := X →L[ℂ] X)) B, Real.exp_eq_exp_ℝ,
    congr_fun (NormedSpace.exp_eq_tsum ℝ (𝔸 := ℝ)) ‖B‖]
  have hterm (k : ℕ) : ‖((k.factorial : ℝ)⁻¹) • B ^ k‖ ≤ ((k.factorial : ℝ)⁻¹) • ‖B‖ ^ k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), smul_eq_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, mul_one]
      exact mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg (Nat.factorial 0)))
        (norm_one_clm_le_one (X := X))
    · exact mul_le_mul_of_nonneg_left (norm_pow_le' B hk)
        (inv_nonneg.2 (Nat.cast_nonneg k.factorial))
  have hsum_maj : Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ‖B‖ ^ k := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial ‖B‖
  have hsum : Summable fun k : ℕ ↦ ‖((k.factorial : ℝ)⁻¹) • B ^ k‖ :=
    hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm hsum_maj)

private theorem duhamelLimOp_mul_proj_pow_apply {S : ContractionSemigroup X}
    (hS : S.IsComplexLinear) {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P)
    (A : X →L[ℂ] X) (r : ℝ) (x : X) :
    ∀ k : ℕ, ((duhamelLimOp S hS A r * P) ^ (k + 1)) x =
      ∫ s in (0 : ℝ)..1, S.realOperator (s * r) (((A * P) ^ (k + 1)) x)
  | 0 => by
      simp only [zero_add, pow_one, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        duhamelLimOp_apply]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [realOperator_apply_proj_eq hS hP ((1 - s) * r) x]
  | k + 1 => by
      have ih := duhamelLimOp_mul_proj_pow_apply hS hP A r x k
      have hint : IntervalIntegrable
          (fun s : ℝ ↦ S.realOperator (s * r) (((A * P) ^ (k + 1)) x))
          MeasureTheory.volume 0 1 :=
        (((continuous_contraction_realOperator_uncurry S).comp
          ((continuous_id.mul continuous_const).prodMk continuous_const))).intervalIntegrable 0 1
      have hP_ih : P (((duhamelLimOp S hS A r * P) ^ (k + 1)) x) =
          P (((A * P) ^ (k + 1)) x) := by
        rw [ih, ← P.intervalIntegral_comp_comm hint]
        simp [proj_apply_realOperator_eq hS hP]
      rw [pow_succ' (duhamelLimOp S hS A r * P) (k + 1)]
      change (duhamelLimOp S hS A r) (P (((duhamelLimOp S hS A r * P) ^ (k + 1)) x)) = _
      rw [hP_ih, duhamelLimOp_apply]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [realOperator_apply_proj_eq hS hP ((1 - s) * r), pow_succ' (A * P) (k + 1)]
      rfl

private theorem uniformPowerSpeed_duhamelLimOp_le_mixingSpeed {S : ContractionSemigroup X}
    (hS : S.IsComplexLinear) {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P)
    (A : X →L[ℂ] X) {r : ℝ} (hr : 0 ≤ r) (m l : ℕ) (x : X) :
    uniformPowerSpeed (fun r' : ℝ ↦ S.complexLinearOperator hS r'.toNNReal) (Set.Icc 1 2) P m
      (((duhamelLimOp S hS A r * P) ^ l) x) ≤
        mixingSpeed S P (m : ℝ) (((A * P) ^ l) x) := by
  rw [uniformPowerSpeed_def]
  refine csSup_le (by
    have hne : Nonempty ({n' : ℕ // m ≤ n'} × {r' : ℝ // r' ∈ Set.Icc (1 : ℝ) 2}) :=
      ⟨(⟨m, le_rfl⟩, ⟨1, ⟨le_rfl, by norm_num⟩⟩)⟩
    exact Set.range_nonempty _) ?_
  rintro _ ⟨⟨⟨n', hn'⟩, ⟨r', hr'⟩⟩, rfl⟩
  have hr'0 : 0 ≤ r' := le_trans zero_le_one hr'.1
  have hnr' : (m : ℝ) ≤ (n' : ℝ) * r' := by
    have hm_le : (m : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
    have h1r' : (1 : ℝ) ≤ r' := hr'.1
    nlinarith [show (0 : ℝ) ≤ (n' : ℝ) by positivity]
  have hpow_eq : ∀ z : X,
      (((S.complexLinearOperator hS r'.toNNReal) ^ n' - P) z) =
        S.realOperator ((n' : ℝ) * r') z - P z := fun z ↦ by
    rw [_root_.sub_apply, complexLinearOperator_pow_eq,
      StronglyContinuousSemigroup.complexLinearOperator_apply, ← S.realOperator_coe,
      NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal r' hr'0]
  dsimp only
  rcases l with _ | k
  · simp only [pow_zero, _root_.one_apply_eq_self, hpow_eq]
    rw [mixingSpeed_def]
    exact le_csSup (bddAbove_mixingSpeed_range (m : ℝ) x) ⟨⟨(n' : ℝ) * r', hnr'⟩, rfl⟩
  · let y : X := ((A * P) ^ (k + 1)) x
    let Mop : X →L[ℂ] X := (S.complexLinearOperator hS r'.toNNReal) ^ n' - P
    have hint : IntervalIntegrable (fun s : ℝ ↦ S.realOperator (s * r) y)
        MeasureTheory.volume 0 1 :=
      (((continuous_contraction_realOperator_uncurry S).comp
        ((continuous_id.mul continuous_const).prodMk continuous_const))).intervalIntegrable 0 1
    rw [duhamelLimOp_mul_proj_pow_apply hS hP A r x k, ← Mop.intervalIntegral_comp_comm hint]
    have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ‖Mop (S.realOperator (s * r) y)‖ ≤ mixingSpeed S P (m : ℝ) y := by
      intro s hs
      have hsr : 0 ≤ s * r := mul_nonneg hs.1.le hr
      have hnr'0 : 0 ≤ (n' : ℝ) * r' := mul_nonneg (Nat.cast_nonneg n') hr'0
      have hrew : Mop (S.realOperator (s * r) y) =
          S.realOperator ((n' : ℝ) * r' + s * r) y - P y := by
        dsimp [Mop]; rw [hpow_eq, ← S.realOperator_add_apply _ _ hnr'0 hsr,
          proj_apply_realOperator_eq hS hP (s * r) y]
      rw [hrew, mixingSpeed_def]
      exact le_csSup (bddAbove_mixingSpeed_range (m : ℝ) y)
        ⟨⟨(n' : ℝ) * r' + s * r, by linarith⟩, rfl⟩
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hpt s (by rwa [Set.uIoc_of_le zero_le_one] at hs)).trans_eq (by dsimp only [y]; norm_num)

private def dampBinomSeq (S : ContractionSemigroup X) (hS : S.IsComplexLinear) (A : X →L[ℂ] X)
    (n : ℕ) (r : ℝ) : X →L[ℂ] X :=
  if n = 0 then duhamelLimOp S hS A r
  else (n : ℝ) • (dampedEvolution S hS ((n : ℝ)⁻¹ • A) r 1 -
    S.complexLinearOperator hS r.toNNReal)

private theorem dampBinomSeq_approx {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (A : X →L[ℂ] X) :
    let M_fam : ℝ → X →L[ℂ] X := fun r ↦ S.complexLinearOperator hS r.toNNReal
    let s' : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (1 / (n : ℝ)) * (Real.exp ‖A‖ * ‖A‖ ^ 2)
    (∀ r ∈ Set.Icc (1 : ℝ) 2, IsContraction (M_fam r)) ∧
    IsUniformlyStronglyPowerConvergentOn M_fam (Set.Icc 1 2) P ∧
    (∀ n : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) 2, ‖dampBinomSeq S hS A n r - duhamelLimOp S hS A r‖ ≤ s' n) ∧
    Tendsto s' atTop (𝓝 0) ∧
    supOpNormOn (duhamelLimOp S hS A) (Set.Icc 0 2) ≤ ‖A‖ := by
  intro M_fam s'
  refine ⟨fun r _ ↦ isContraction_complexLinearOperator S hS r.toNNReal,
    isUniformlyStronglyPowerConvergentOn_Icc_one_two hS hP, ?_, ?_, ?_⟩
  · intro n r hr
    by_cases hn0 : n = 0
    · simp [dampBinomSeq, s', hn0]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hexp_le : Real.exp (‖A‖ / (n : ℝ)) ≤ Real.exp ‖A‖ :=
        Real.exp_le_exp.mpr (div_le_self (norm_nonneg A) (by exact_mod_cast hn1))
      simp only [dampBinomSeq, s', hn0, ↓reduceIte]
      calc ‖(n : ℝ) • (dampedEvolution S hS ((n : ℝ)⁻¹ • A) r 1 -
              S.complexLinearOperator hS r.toNNReal) - duhamelLimOp S hS A r‖
          ≤ (1 / (n : ℝ)) * Real.exp (‖A‖ / (n : ℝ)) * ‖A‖ ^ 2 :=
            norm_discreteDeriv_dampedEvolution_sub_duhamelLimOp_le S hS A hn1 hr.1
        _ ≤ (1 / (n : ℝ)) * (Real.exp ‖A‖ * ‖A‖ ^ 2) := by rw [mul_assoc]; gcongr
  · have hdiv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (Real.exp ‖A‖ * ‖A‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        (Real.exp ‖A‖ * ‖A‖ ^ 2)
    refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn0 : n ≠ 0 := by omega
    simp [s', hn0]
  · rw [supOpNormOn_def]
    refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)).image _) ?_
    rintro _ ⟨r, _, rfl⟩; exact norm_duhamelLimOp_le S hS A r

private theorem dampedEvolution_eq_genBinomProd_one (S : ContractionSemigroup X)
    (hS : S.IsComplexLinear) (A : X →L[ℂ] X) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    dampedEvolution S hS A ((n : ℝ) * r) 1 =
      genBinomProd (S.complexLinearOperator hS r.toNNReal) (dampBinomSeq S hS A n r) n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : n ≠ 0 := by omega
  rw [dampedEvolution_natMul_one S hS A hn hr, genBinomProd_def]
  congr 1
  simp only [dampBinomSeq, hn_ne, ↓reduceIte, smul_smul, inv_mul_cancel₀ hn0, one_smul,
    add_sub_cancel]

private theorem norm_dampedEvolution_one_sub_le_ennreal {S : ContractionSemigroup X}
    (hS : S.IsComplexLinear) {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (A : X →L[ℂ] X) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 1 ≤ γ → ∀ x : X, ∀ N : ℕ → ℕ, (∀ l, 1 ≤ N l) →
      ENNReal.ofReal ‖dampedEvolution S hS A γ 1 x - effectiveBinomOp P A x‖ ≤
        ENNReal.ofReal C * vSupDampENNReal S P A γ x N := by
  let M_fam : ℝ → X →L[ℂ] X := fun r ↦ S.complexLinearOperator hS r.toNNReal
  let K : ℝ := Real.exp ‖A‖ * ‖A‖ ^ 2
  let s' : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (1 / (n : ℝ)) * K
  obtain ⟨hM_fam, hP_unif, hs'_bound, hs'_tendsto, hΛ_sup⟩ := dampBinomSeq_approx hS hP A
  obtain ⟨C₀, hC₀1, hbound⟩ := norm_genBinomProd_sub_effectiveBinomOp_le_ennreal_of_le
    (by norm_num : (0 : ℝ) ≤ 2) hM_fam hP_unif
    (Set.Icc_subset_Icc (zero_le_one : (0 : ℝ) ≤ 1) le_rfl) hs'_bound hs'_tendsto
    (continuousOn_duhamelLimOp S hS A) (norm_nonneg A) hΛ_sup
  have hC₀0 : 0 ≤ C₀ := le_trans zero_le_one hC₀1
  refine ⟨C₀ * (K + 1), by nlinarith [show 0 ≤ K by positivity], fun γ hγ x N hN ↦ ?_⟩
  let n : ℕ := ⌊γ⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hγ)
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let r : ℝ := γ / (n : ℝ)
  have hr_mem : r ∈ Set.Icc (1 : ℝ) 2 := by
    have hfl_le : (n : ℝ) ≤ γ := Nat.floor_le (le_trans zero_le_one hγ)
    have hlt_succ : γ < (n : ℝ) + 1 := Nat.lt_floor_add_one γ
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact ⟨(one_le_div hn_pos).mpr hfl_le, (div_le_iff₀ hn_pos).mpr (by linarith)⟩
  have hnr_eq : (n : ℝ) * r = γ := mul_div_cancel₀ γ (ne_of_gt hn_pos)
  have hdamp_eq : dampedEvolution S hS A γ 1 =
      genBinomProd (M_fam r) (dampBinomSeq S hS A n r) n := by
    rw [← hnr_eq]; exact dampedEvolution_eq_genBinomProd_one S hS A hn1 (le_trans zero_le_one
      hr_mem.1)
  have heff : effectiveBinomOp P (duhamelLimOp S hS A r) = effectiveBinomOp P A := by
    rw [effectiveBinomOp_def, effectiveBinomOp_def, comp_duhamelLimOp_comp_eq hS hP A r]
  have hmain := hbound n hn1 r hr_mem x N hN
  rw [← hdamp_eq, heff] at hmain
  have hterm_le : ∀ l : ℕ,
      ‖A‖ ^ (-(l : ℤ)) * uniformPowerSpeed M_fam (Set.Icc 1 2) P (N l)
          (((duhamelLimOp S hS A r * P) ^ l) x) + (N l : ℝ) / (n : ℝ) * ‖x‖ ≤
        dampRateTerm S P A γ x (N l) l := fun l ↦ by
    rw [dampRateTerm_def]
    gcongr
    exact uniformPowerSpeed_duhamelLimOp_le_mixingSpeed hS hP A
      (le_trans zero_le_one hr_mem.1) (N l) l x
  have hiSup_le : (⨆ l : ℕ, ENNReal.ofReal
      (‖A‖ ^ (-(l : ℤ)) * uniformPowerSpeed M_fam (Set.Icc 1 2) P (N l)
          (((duhamelLimOp S hS A r * P) ^ l) x) + (N l : ℝ) / (n : ℝ) * ‖x‖)) ≤
        vSupDampENNReal S P A γ x N := by
    rw [vSupDampENNReal_def]; exact iSup_mono fun l ↦ ENNReal.ofReal_le_ofReal (hterm_le l)
  have hs'_le_rate0 : s' n * ‖x‖ ≤ K * dampRateTerm S P A γ x (N 0) 0 := by
    have hN0 : (1 : ℝ) ≤ (N 0 : ℝ) := by exact_mod_cast hN 0
    have hspd0 := mixingSpeed_nonneg S P (N 0 : ℝ) (((A * P) ^ 0) x)
    have h1n : (1 / (n : ℝ)) * ‖x‖ ≤ (N 0 : ℝ) / (n : ℝ) * ‖x‖ := by gcongr
    simp only [s', hn0, ↓reduceIte, dampRateTerm_def, Int.ofNat_zero, neg_zero, zpow_zero, one_mul]
    change (1 / (n : ℝ)) * K * ‖x‖ ≤ K * (mixingSpeed S P (N 0 : ℝ) (((A * P) ^ 0) x) +
      (N 0 : ℝ) / (n : ℝ) * ‖x‖)
    nlinarith [show 0 ≤ K by positivity]
  have hs'_ennreal : ENNReal.ofReal (s' n * ‖x‖) ≤
      ENNReal.ofReal K * vSupDampENNReal S P A γ x N := by
    calc ENNReal.ofReal (s' n * ‖x‖)
        ≤ ENNReal.ofReal K * ENNReal.ofReal (dampRateTerm S P A γ x (N 0) 0) :=
          le_trans (ENNReal.ofReal_le_ofReal hs'_le_rate0) (le_of_eq (ENNReal.ofReal_mul
            (by positivity)))
      _ ≤ ENNReal.ofReal K * vSupDampENNReal S P A γ x N := by
          rw [vSupDampENNReal_def]
          exact mul_le_mul_right
            (le_iSup (fun l ↦ ENNReal.ofReal (dampRateTerm S P A γ x (N l) l)) 0) _
  calc ENNReal.ofReal ‖dampedEvolution S hS A γ 1 x - effectiveBinomOp P A x‖
      ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal K * vSupDampENNReal S P A γ x N +
          vSupDampENNReal S P A γ x N) :=
        le_trans hmain (mul_le_mul_right (add_le_add hs'_ennreal hiSup_le) _)
    _ = ENNReal.ofReal (C₀ * (K + 1)) * vSupDampENNReal S P A γ x N := by
        rw [ENNReal.ofReal_mul hC₀0, ENNReal.ofReal_add (by positivity) zero_le_one,
          ENNReal.ofReal_one, mul_assoc, add_mul, one_mul]

/-- `ℝ≥0∞` quantitative speed bound for the strong damping limit `exp(t (γ K + L)) x →
exp(t P L P) P x`, valid for all `0 < t`, `1 ≤ γ`, and `N : ℕ → ℕ` with `∀ l, 1 ≤ N l`. -/
theorem norm_dampedEvolution_sub_effectiveZenoOp_le_ennreal {S : ContractionSemigroup X}
    (hS : S.IsComplexLinear) {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (L : X →L[ℂ] X)
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 1 ≤ γ → ∀ x : X, ∀ N : ℕ → ℕ, (∀ l, 1 ≤ N l) →
      ENNReal.ofReal ‖dampedEvolution S hS L γ t x - effectiveZenoOp P L t x‖ ≤
        ENNReal.ofReal C * vSupDampENNReal S P (t • L) γ x N := by
  let A : X →L[ℂ] X := t • L
  obtain ⟨C₁, hC₁1, hbound1⟩ := norm_dampedEvolution_one_sub_le_ennreal hS hP A
  let K_high : ℝ := C₁ * max 1 (2 / t)
  let K_low : ℝ := max 1 (2 * Real.exp (t * ‖L‖) / t)
  let C : ℝ := max K_high K_low
  have hK_high1 : 1 ≤ K_high := by
    dsimp [K_high]; exact one_le_mul_of_one_le_of_one_le hC₁1 (le_max_left 1 (2 / t))
  have hC1 : 1 ≤ C := le_trans hK_high1 (le_max_left _ _)
  refine ⟨C, hC1, fun γ hγ x N hN ↦ ?_⟩
  have hfl_ge1 : 1 ≤ ⌊γ⌋₊ := Nat.le_floor (by simpa using hγ)
  have hfl_pos : (0 : ℝ) < (⌊γ⌋₊ : ℝ) := Nat.cast_pos.mpr hfl_ge1
  have hP_contr : ‖P‖ ≤ 1 := isContraction_iff.mp (isContraction_of_isStronglyMixingTo hS hP)
  by_cases htγ : 1 ≤ t * γ
  · have hscale : dampedEvolution S hS L γ t = dampedEvolution S hS A (t * γ) 1 :=
      dampedEvolution_eq_rescale S hS L ht (le_trans zero_le_one hγ)
    have heff : effectiveZenoOp P L t = effectiveBinomOp P A := by
      rw [effectiveZenoOp_def, effectiveBinomOp_def]
      congr 2; ext y
      simp only [A, ContinuousLinearMap.comp_apply, _root_.smul_apply]
      rw [P.map_smul_of_tower t]
    have hmain := hbound1 (t * γ) htγ x N hN
    rw [← hscale, ← heff] at hmain
    have hfl_tγ_ge1 : 1 ≤ ⌊t * γ⌋₊ := Nat.le_floor (by simpa using htγ)
    have hfl_tγ_pos : (0 : ℝ) < (⌊t * γ⌋₊ : ℝ) := Nat.cast_pos.mpr hfl_tγ_ge1
    have hfl_cmp : (t / 2) * (⌊γ⌋₊ : ℝ) ≤ (⌊t * γ⌋₊ : ℝ) := by
      have h1 : t * γ < (⌊t * γ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t * γ)
      have h2 : (1 : ℝ) ≤ (⌊t * γ⌋₊ : ℝ) := by exact_mod_cast hfl_tγ_ge1
      have h3 : (⌊γ⌋₊ : ℝ) ≤ γ := Nat.floor_le (le_trans zero_le_one hγ)
      nlinarith
    have hdiv_le : ∀ l : ℕ, (N l : ℝ) / (⌊t * γ⌋₊ : ℝ) ≤
        max 1 (2 / t) * ((N l : ℝ) / (⌊γ⌋₊ : ℝ)) := fun l ↦ by
      have hinv : (⌊t * γ⌋₊ : ℝ)⁻¹ ≤ (2 / t) * (⌊γ⌋₊ : ℝ)⁻¹ := by
        calc (⌊t * γ⌋₊ : ℝ)⁻¹ ≤ ((t / 2) * (⌊γ⌋₊ : ℝ))⁻¹ := inv_anti₀ (by positivity) hfl_cmp
          _ = (2 / t) * (⌊γ⌋₊ : ℝ)⁻¹ := by rw [mul_inv]; ring
      calc (N l : ℝ) / (⌊t * γ⌋₊ : ℝ) = (N l : ℝ) * (⌊t * γ⌋₊ : ℝ)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (N l : ℝ) * ((2 / t) * (⌊γ⌋₊ : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
        _ = (2 / t) * ((N l : ℝ) / (⌊γ⌋₊ : ℝ)) := by ring
        _ ≤ max 1 (2 / t) * ((N l : ℝ) / (⌊γ⌋₊ : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right 1 (2 / t)) (by positivity)
    have hterm_le : ∀ l : ℕ, dampRateTerm S P A (t * γ) x (N l) l ≤
        max 1 (2 / t) * dampRateTerm S P A γ x (N l) l := fun l ↦ by
      rw [dampRateTerm_def, dampRateTerm_def]
      have hspd0 := mixingSpeed_nonneg S P (N l : ℝ) (((A * P) ^ l) x)
      have h1 : ‖A‖ ^ (-(l : ℤ)) * mixingSpeed S P (N l : ℝ) (((A * P) ^ l) x) ≤
          max 1 (2 / t) * (‖A‖ ^ (-(l : ℤ)) * mixingSpeed S P (N l : ℝ) (((A * P) ^ l) x)) :=
        le_mul_of_one_le_left (by positivity) (le_max_left 1 (2 / t))
      have h2 : (N l : ℝ) / (⌊t * γ⌋₊ : ℝ) * ‖x‖ ≤
          max 1 (2 / t) * ((N l : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hdiv_le l) (norm_nonneg x)
      linarith
    have hvSup_le : vSupDampENNReal S P A (t * γ) x N ≤
        ENNReal.ofReal (max 1 (2 / t)) * vSupDampENNReal S P A γ x N := by
      rw [vSupDampENNReal_def, vSupDampENNReal_def, ENNReal.mul_iSup]
      refine iSup_mono fun l ↦ ?_
      rw [← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_left 1 (2 / t)))]
      exact ENNReal.ofReal_le_ofReal (hterm_le l)
    calc ENNReal.ofReal ‖dampedEvolution S hS L γ t x - effectiveZenoOp P L t x‖
        ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (max 1 (2 / t)) * vSupDampENNReal S P A γ x N) :=
          le_trans hmain (mul_le_mul_right hvSup_le _)
      _ = ENNReal.ofReal K_high * vSupDampENNReal S P A γ x N := by
          dsimp [K_high]; rw [ENNReal.ofReal_mul (le_trans zero_le_one hC₁1), mul_assoc]
      _ ≤ ENNReal.ofReal C * vSupDampENNReal S P A γ x N := by
          gcongr; exact le_max_left _ _
  · push Not at htγ
    have hfl_le_γ : (⌊γ⌋₊ : ℝ) ≤ γ := Nat.floor_le (le_trans zero_le_one hγ)
    have ht_fl_lt : t * (⌊γ⌋₊ : ℝ) < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hfl_le_γ ht.le)
      htγ
    have h1_le_div : 1 ≤ (1 / t) * ((N 0 : ℝ) / (⌊γ⌋₊ : ℝ)) := by
      have hN0 : (1 : ℝ) ≤ (N 0 : ℝ) := by exact_mod_cast hN 0
      rw [div_mul_div_comm, one_mul, one_le_div (mul_pos ht hfl_pos)]
      linarith
    have heff_le : ‖effectiveZenoOp P L t x‖ ≤ Real.exp (t * ‖L‖) * ‖x‖ := by
      rw [effectiveZenoOp_apply]
      have hPLP : ‖t • P.comp (L.comp P)‖ ≤ t * ‖L‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        refine mul_le_mul_of_nonneg_left ?_ ht.le
        calc ‖P.comp (L.comp P)‖ ≤ ‖P‖ * (‖L‖ * ‖P‖) :=
              le_trans (P.opNorm_comp_le _)
                (mul_le_mul_of_nonneg_left (L.opNorm_comp_le P) (norm_nonneg P))
          _ ≤ 1 * (‖L‖ * 1) :=
              mul_le_mul hP_contr (mul_le_mul_of_nonneg_left hP_contr (norm_nonneg L))
                (by positivity) zero_le_one
          _ = ‖L‖ := by ring
      calc ‖NormedSpace.exp (t • P.comp (L.comp P)) (P x)‖
          ≤ ‖NormedSpace.exp (t • P.comp (L.comp P))‖ * ‖P x‖ :=
            ContinuousLinearMap.le_opNorm _ (P x)
        _ ≤ Real.exp ‖t • P.comp (L.comp P)‖ * (1 * ‖x‖) :=
            mul_le_mul (norm_exp_le_exp_norm _)
              (le_trans (P.le_opNorm x) (mul_le_mul_of_nonneg_right hP_contr (norm_nonneg x)))
              (norm_nonneg _) (Real.exp_nonneg _)
        _ ≤ Real.exp (t * ‖L‖) * ‖x‖ := by rw [one_mul]; gcongr
    have hdiff_le : ‖dampedEvolution S hS L γ t x - effectiveZenoOp P L t x‖ ≤
        K_low * dampRateTerm S P A γ x (N 0) 0 := by
      have hdamp_le : ‖dampedEvolution S hS L γ t x‖ ≤ Real.exp (t * ‖L‖) * ‖x‖ :=
        le_trans ((dampedEvolution S hS L γ t).le_opNorm x)
          (mul_le_mul_of_nonneg_right (norm_dampedEvolution_le S hS L γ ht.le) (norm_nonneg x))
      have hsum : ‖dampedEvolution S hS L γ t x - effectiveZenoOp P L t x‖ ≤
          2 * Real.exp (t * ‖L‖) * ‖x‖ := by
        linarith [norm_sub_le (dampedEvolution S hS L γ t x) (effectiveZenoOp P L t x)]
      have hspd0 := mixingSpeed_nonneg S P (N 0 : ℝ) (((A * P) ^ 0) x)
      calc ‖dampedEvolution S hS L γ t x - effectiveZenoOp P L t x‖
          ≤ (2 * Real.exp (t * ‖L‖)) * (((1 / t) * ((N 0 : ℝ) / (⌊γ⌋₊ : ℝ))) * ‖x‖) :=
            hsum.trans (mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (norm_nonneg x) h1_le_div) (by positivity))
        _ = (2 * Real.exp (t * ‖L‖) / t) * ((N 0 : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖) := by ring
        _ ≤ K_low * dampRateTerm S P A γ x (N 0) 0 := by
            rw [dampRateTerm_def, Int.ofNat_zero, neg_zero, zpow_zero, one_mul]
            exact le_trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
              (mul_le_mul_of_nonneg_left (by linarith) (le_trans zero_le_one (le_max_left 1 _)))
    calc ENNReal.ofReal ‖dampedEvolution S hS L γ t x - effectiveZenoOp P L t x‖
        ≤ ENNReal.ofReal K_low * ENNReal.ofReal (dampRateTerm S P A γ x (N 0) 0) :=
          le_trans (ENNReal.ofReal_le_ofReal hdiff_le)
            (le_of_eq (ENNReal.ofReal_mul (le_trans zero_le_one (le_max_left 1 _))))
      _ ≤ ENNReal.ofReal C * vSupDampENNReal S P A γ x N := by
          rw [vSupDampENNReal_def]
          gcongr
          · exact le_max_right _ _
          · exact le_iSup (fun l ↦ ENNReal.ofReal (dampRateTerm S P A γ x (N l) l)) 0

/-- Real quantitative speed bound for the strong damping limit `exp(t (γ K + L)) x →
exp(t P L P) P x`, valid for `0 < t`, `1 ≤ γ`, and bounded `N : ℕ → ℕ` with `∀ l, 1 ≤ N l`. -/
theorem norm_dampedEvolution_sub_effectiveZenoOp_le {S : ContractionSemigroup X}
    (hS : S.IsComplexLinear) {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (L : X →L[ℂ] X)
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 1 ≤ γ → ∀ x : X,
      ∀ N : ℕ → ℕ, (∀ l, 1 ≤ N l) → BddAbove (Set.range N) →
        ‖dampedEvolution S hS L γ t x - effectiveZenoOp P L t x‖ ≤
          C * vSupDamp S P (t • L) γ x N := by
  obtain ⟨C, hC1, hbound⟩ := norm_dampedEvolution_sub_effectiveZenoOp_le_ennreal hS hP L ht
  refine ⟨C, hC1, fun γ hγ x N hN ⟨M_N, hM_N⟩ ↦ ?_⟩
  let A : X →L[ℂ] X := t • L
  have hP_contr : ‖P‖ ≤ 1 := isContraction_iff.mp (isContraction_of_isStronglyMixingTo hS hP)
  have hbnd : BddAbove (Set.range fun l : ℕ ↦ dampRateTerm S P A γ x (N l) l) := by
    refine ⟨2 * ‖x‖ + (M_N : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖, ?_⟩; rintro _ ⟨l, rfl⟩
    have hNl_le : (N l : ℝ) ≤ (M_N : ℝ) := by exact_mod_cast hM_N ⟨l, rfl⟩
    have h2 : (N l : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖ ≤ (M_N : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖ := by gcongr
    have hspd_le : mixingSpeed S P (N l : ℝ) (((A * P) ^ l) x) ≤ 2 * (‖A‖ ^ l * ‖x‖) :=
      le_trans (mixingSpeed_le_two_mul_norm hS hP (N l : ℝ) _)
        (mul_le_mul_of_nonneg_left (norm_mul_proj_pow_apply_le hP_contr A l x) (by positivity))
    have h1 : ‖A‖ ^ (-(l : ℤ)) * mixingSpeed S P (N l : ℝ) (((A * P) ^ l) x) ≤ 2 * ‖x‖ := by
      calc ‖A‖ ^ (-(l : ℤ)) * mixingSpeed S P (N l : ℝ) (((A * P) ^ l) x)
          ≤ 2 * ((‖A‖ ^ (-(l : ℤ)) * ‖A‖ ^ l) * ‖x‖) :=
            le_trans (mul_le_mul_of_nonneg_left hspd_le (zpow_nonneg (norm_nonneg A) _))
              (le_of_eq (by ring))
        _ ≤ 2 * (1 * ‖x‖) := by
            gcongr; by_cases hA : ‖A‖ = 0
            · cases l <;> simp [hA]
            · rw [zpow_neg, zpow_natCast, inv_mul_cancel₀
                (ne_of_gt (pow_pos (lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)) l))]
        _ = 2 * ‖x‖ := by ring
    dsimp only; rw [dampRateTerm_def]; linarith
  have hiSup_le : vSupDampENNReal S P A γ x N ≤ ENNReal.ofReal (vSupDamp S P A γ x N) := by
    rw [vSupDampENNReal_def, vSupDamp_def]
    exact iSup_le fun l ↦ ENNReal.ofReal_le_ofReal (le_csSup hbnd ⟨l, rfl⟩)
  have hV_nonneg : 0 ≤ vSupDamp S P A γ x N := by
    have h0 : 0 ≤ dampRateTerm S P A γ x (N 0) 0 := by
      rw [dampRateTerm_def]
      have hspd := mixingSpeed_nonneg S P (N 0 : ℝ) (((A * P) ^ 0) x)
      positivity
    rw [vSupDamp_def]; exact le_trans h0 (le_csSup hbnd ⟨0, rfl⟩)
  have henn : ENNReal.ofReal ‖dampedEvolution S hS L γ t x - effectiveZenoOp P L t x‖ ≤
      ENNReal.ofReal (C * vSupDamp S P A γ x N) := by
    calc ENNReal.ofReal ‖dampedEvolution S hS L γ t x - effectiveZenoOp P L t x‖
        ≤ ENNReal.ofReal C * ENNReal.ofReal (vSupDamp S P A γ x N) :=
          le_trans (hbound γ hγ x N hN) (mul_le_mul_right hiSup_le _)
      _ = ENNReal.ofReal (C * vSupDamp S P A γ x N) :=
          (ENNReal.ofReal_mul (le_trans zero_le_one hC1)).symm
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_trans zero_le_one hC1) hV_nonneg)).mp henn

/-- Strong damping limit `exp(t (γ K + L)) x → exp(t P L P) P x` as `γ → ∞` for every strongly
mixing complex-linear contraction `C₀`-semigroup `S`, `L : X →L[ℂ] X`, `t > 0`, and `x : X`. -/
theorem tendsto_dampedEvolution {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    {P : X →L[ℂ] X} (hP : IsStronglyMixingTo S P) (L : X →L[ℂ] X) {t : ℝ} (ht : 0 < t)
    (x : X) :
    Tendsto (fun γ : ℝ ↦ dampedEvolution S hS L γ t x) atTop (𝓝 (effectiveZenoOp P L t x)) := by
  let A : X →L[ℂ] X := t • L
  obtain ⟨hM_fam, hP_unif, hs'_bound, hs'_tendsto, _⟩ := dampBinomSeq_approx hS hP A
  have hunif := tendstoUniformlyOn_genBinomProd (by norm_num : (0 : ℝ) ≤ 2) hM_fam hP_unif
    (Set.Icc_subset_Icc (zero_le_one : (0 : ℝ) ≤ 1) le_rfl) hs'_bound hs'_tendsto
    (continuousOn_duhamelLimOp S hS A) x
  have htend1 : Tendsto (fun γ : ℝ ↦ dampedEvolution S hS A γ 1 x) atTop
      (𝓝 (effectiveBinomOp P A x)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
    refine ⟨max 1 (N₀ : ℝ), fun γ hγ ↦ ?_⟩
    have hγ1 : 1 ≤ γ := le_trans (le_max_left _ _) hγ
    have hγN : (N₀ : ℝ) ≤ γ := le_trans (le_max_right _ _) hγ
    let n : ℕ := ⌊γ⌋₊
    have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hγ1)
    have hnN : N₀ ≤ n := Nat.le_floor hγN
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let r : ℝ := γ / (n : ℝ)
    have hr_mem : r ∈ Set.Icc (1 : ℝ) 2 := by
      have hfl_le : (n : ℝ) ≤ γ := Nat.floor_le (le_trans zero_le_one hγ1)
      have hlt_succ : γ < (n : ℝ) + 1 := Nat.lt_floor_add_one γ
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      exact ⟨(one_le_div hn_pos).mpr hfl_le, (div_le_iff₀ hn_pos).mpr (by linarith)⟩
    have hdamp_eq : dampedEvolution S hS A γ 1 =
        genBinomProd (S.complexLinearOperator hS r.toNNReal) (dampBinomSeq S hS A n r) n := by
      rw [← mul_div_cancel₀ γ (ne_of_gt hn_pos)]
      exact dampedEvolution_eq_genBinomProd_one S hS A hn1 (le_trans zero_le_one hr_mem.1)
    have heff_r : effectiveBinomOp P (duhamelLimOp S hS A r) = effectiveBinomOp P A := by
      rw [effectiveBinomOp_def, effectiveBinomOp_def, comp_duhamelLimOp_comp_eq hS hP A r]
    have hstep := hN₀ n hnN r hr_mem
    rw [dist_comm, ← hdamp_eq, heff_r] at hstep
    exact hstep
  have heff : effectiveZenoOp P L t = effectiveBinomOp P A := by
    rw [effectiveZenoOp_def, effectiveBinomOp_def]; congr 2; ext y
    simp only [A, ContinuousLinearMap.comp_apply, _root_.smul_apply]
    rw [P.map_smul_of_tower t]
  rw [heff]
  have hcomp : Tendsto (fun γ : ℝ ↦ dampedEvolution S hS A (t * γ) 1 x) atTop
      (𝓝 (effectiveBinomOp P A x)) :=
    htend1.comp (Filter.Tendsto.const_mul_atTop ht tendsto_id)
  refine hcomp.congr' (eventually_atTop.mpr ⟨0, fun γ hγ ↦ ?_⟩)
  dsimp only
  rw [← dampedEvolution_eq_rescale S hS L ht hγ]

end Complete

end StrongDamping

end Papers.arxiv_2409_06469
