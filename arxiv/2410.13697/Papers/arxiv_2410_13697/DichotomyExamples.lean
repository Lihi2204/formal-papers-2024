module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević, César M. Silva, Helder
   Vilarinho, "Admissibility and generalized nonuniform dichotomies for nonautonomous random
   dynamical systems", arXiv:2410.13697, https://arxiv.org/abs/2410.13697, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129441. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13697.Dichotomies

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Explicit Cocycles Exhibiting Prescribed $\mu$-Dichotomies

Formalizes the Remark 1 non-invertible cocycle witness and Example 2.4 of
`arXiv:2410.13697`: a diagonalizable linear NRDS exhibiting a $\mu$-dichotomy with respect to a
scaled random norm $\|v\|_{(\ell, \omega)} = K(\ell, \omega) \|v\|$ for any prescribed growth rate
$\mu$ and forward $\Theta$-invariant exponent $\lambda > 0$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_13697.zeroCocycle_hasMuDichotomy_not_bij`: non-invertible nilpotent linear
  NRDS admitting a $\mu$-dichotomy on any nontrivial Banach space (`main.tex` Remark 1).
- `Papers.arxiv_2410_13697.scaledRandomNorm`: random norm
  $\|v\|_{(\ell, \omega)} = K(\ell, \omega) \|v\|$ for measurable $K \ge 1$.
- `Papers.arxiv_2410_13697.prescribedCocycle`,
  `Papers.arxiv_2410_13697.isLinearNRDS_prescribedCocycle`,
  `Papers.arxiv_2410_13697.hasMuDichotomy_prescribedCocycle`: explicit linear NRDS admitting a
  $\mu$-dichotomy with prescribed growth rate.

## Source correspondence

- `main.tex`, lines 296--298: `zeroCocycle_hasMuDichotomy_not_bij`.
- `main.tex`, lines 416--480:
  `scaledRandomNorm`, `prescribedCocycle`, `isLinearNRDS_prescribedCocycle`,
  `hasMuDichotomy_prescribedCocycle`.

## Formalization Notes

In `main.tex` lines 420--448, multiplying $\Phi^s$ by $D(\ell, \omega)$
and $\Phi^u$ by $D(\ell, \omega)^{-1}$ violates $\Phi(0, \ell, \omega) = \mathrm{Id}_X$ whenever
$D(\ell, \omega) \neq 1$, and $\lambda$ must satisfy $\lambda(\ell, \omega) > 0$. Setting unit
prefactor in $\Phi^s, \Phi^u$ and $\lambda > 0$ yields a genuine linear NRDS admitting a
$\mu$-dichotomy with constant $\max(1, \max(\|P\|, \|\mathrm{Id}_X - P\|))$. See
`README.md#formalization-notes` and `Papers/arxiv_2410_13697/Errata.lean`.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set TopologicalSpace Dynamics

section DichotomyExamples

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Non-invertible NRDS witness: the nilpotent cocycle `Φ(0, ℓ, ω) = id`, `Φ(n + 1, ℓ, ω) = 0` is
a non-invertible linear NRDS on any nontrivial Banach space admitting a `μ`-dichotomy with
`P = id`. -/
theorem zeroCocycle_hasMuDichotomy_not_bij [CompleteSpace X] [Nontrivial X]
    {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω} (hMDS : IsMetricDynamicalSystem θ μ_meas)
    {μ_rate : ℕ → ℝ} (hμ : IsGrowthRate μ_rate) :
    let Φ : ℕ → ℕ → Ω → (X →L[ℝ] X) :=
      fun n _ _ ↦ if n = 0 then ContinuousLinearMap.id ℝ X else 0
    IsLinearNRDS θ Φ ∧ HasMuDichotomy θ μ_meas Φ μ_rate (RandomNorm.ofBaseNorm ℝ Ω X) ∧
      ∀ (ℓ : ℕ) (ω : Ω), ¬ Function.Bijective (Φ 1 ℓ ω) := by
  intro Φ
  have _ : IsProbabilityMeasure μ_meas := hMDS.isProbabilityMeasure
  let hs_univ : IsZActionInvariant θ Set.univ := IsZActionInvariant.univ
  let idX : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
  have hid_idem : IsIdempotentElem idX := IsIdempotentElem.one
  have hbij_id : ∀ (n ℓ : ℕ) (ω : Ω), IsUnstableBijective (Φ n ℓ ω) idX idX := fun n ℓ ω ↦
    isUnstableBijective_iff.mpr
      ⟨fun u hu ↦ by
        have hu0 : u = 0 := hu
        rw [hu0, map_zero, map_zero],
       fun _ hu _ ↦ hu,
       fun w hw ↦ ⟨0, map_zero idX, by
        have hw0 : w = 0 := hw
        rw [hw0, map_zero]⟩⟩
  refine ⟨isLinearNRDS_iff.mpr ⟨fun ℓ v ↦ ?_, fun ℓ ω ↦ rfl, fun m n ℓ ω ↦ ?_⟩,
    hasMuDichotomy_iff.mpr ?_, fun ℓ ω hbij ↦ ?_⟩
  · have heq : (fun p : ℕ × Ω ↦ Φ p.1 ℓ p.2 v) =
        ({0} ×ˢ (Set.univ : Set Ω)).indicator (fun _ ↦ v) := by
      ext ⟨n, ω⟩
      by_cases hn : n = 0 <;> simp [Φ, hn]
    rw [heq]
    exact stronglyMeasurable_const.indicator
      ((measurableSet_singleton 0).prod MeasurableSet.univ)
  · by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [Φ, hm, hn]
  · refine ⟨Set.univ, hs_univ, by simp, fun _ _ ↦ idX, fun _ _ ↦ 1, fun _ _ ↦ 1, ?_⟩
    refine ⟨fun _ _ ↦ hid_idem, fun _ _ ↦ stronglyMeasurable_const,
      fun _ _ _ ↦ by ext; simp [idX],
      fun n ℓ ω ↦ hbij_id n ℓ ω.1,
      fun n v ↦ ?_, IsSkewShiftRV.const _ 1, fun _ _ ↦ zero_lt_one,
      IsSkewShiftRV.const _ 1, fun _ _ ↦ le_rfl, fun n ℓ ω v ↦ ?_, fun n ℓ ω v ↦ ?_⟩
    · have hzero : (fun p : ℕ × ↥(Set.univ : Set Ω) ↦
          cocycleBack Φ hs_univ (fun _ _ ↦ idX) n p.1 p.2 v) = fun _ ↦ 0 := by
        ext p
        rw [cocycleBack_def]
        exact proj_unstableBackOp hid_idem (hbij_id n p.1 p.2.1) v
      rw [hzero]
      exact stronglyMeasurable_const
    · by_cases hn : n = 0
      · subst hn
        simp [Φ, idX, div_self (hμ.ne_zero ℓ)]
      · have hΦ0 : Φ n ℓ ω.1 = 0 := by simp [Φ, hn]
        rw [hΦ0, zero_apply, RandomNorm.ofBaseNorm_apply, RandomNorm.ofBaseNorm_apply, norm_zero]
        exact mul_nonneg (mul_nonneg zero_le_one
          (Real.rpow_nonneg (hμ.div_pos (ℓ + n) ℓ).le _)) (norm_nonneg v)
    · have hker : cocycleBack Φ hs_univ (fun _ _ ↦ idX) n ℓ ω v = 0 := by
        rw [cocycleBack_def]
        exact proj_unstableBackOp hid_idem (hbij_id n ℓ ω.1) v
      rw [hker, RandomNorm.ofBaseNorm_apply, RandomNorm.ofBaseNorm_apply, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one
        (Real.rpow_nonneg (hμ.div_pos (ℓ + n) ℓ).le _)) (norm_nonneg v)
  · obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have hΦ1 : Φ 1 ℓ ω = 0 := rfl
    exact hx (hbij.1 (by rw [hΦ1, zero_apply, zero_apply]))

/-- Random norm `‖v‖_{(ℓ, ω)} = K(ℓ, ω) ‖v‖` associated to a measurable scale `K ≥ 1`. -/
def scaledRandomNorm {K : ℕ → Ω → ℝ} (hK_meas : Measurable (Function.uncurry K))
    (hK_ge : ∀ (ℓ : ℕ) (ω : Ω), 1 ≤ K ℓ ω) : RandomNorm ℝ Ω X :=
  ⟨fun ℓ ω v ↦ K ℓ ω * ‖v‖, isRandomNorm_iff.mpr
    ⟨fun ℓ ω v ↦ mul_nonneg (zero_le_one.trans (hK_ge ℓ ω)) (norm_nonneg v),
    fun ℓ ω u v ↦ by
      calc K ℓ ω * ‖u + v‖ ≤ K ℓ ω * (‖u‖ + ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le u v) (zero_le_one.trans (hK_ge ℓ ω))
        _ = K ℓ ω * ‖u‖ + K ℓ ω * ‖v‖ := mul_add _ _ _,
    fun ℓ ω a v ↦ by rw [norm_smul, Real.norm_eq_abs]; ring,
    fun ℓ ω ↦ ⟨K ℓ ω, zero_lt_one.trans_le (hK_ge ℓ ω), K ℓ ω,
      zero_lt_one.trans_le (hK_ge ℓ ω), fun _ ↦ ⟨le_rfl, le_rfl⟩⟩,
    fun _ ↦ hK_meas.mul measurable_const⟩⟩

@[simp, grind =]
theorem scaledRandomNorm_apply {K : ℕ → Ω → ℝ} (hK_meas : Measurable (Function.uncurry K))
    (hK_ge : ∀ (ℓ : ℕ) (ω : Ω), 1 ≤ K ℓ ω) (ℓ : ℕ) (ω : Ω) (v : X) :
    scaledRandomNorm (X := X) hK_meas hK_ge ℓ ω v = K ℓ ω * ‖v‖ := by
  rfl

omit [MeasurableSpace Ω] in
/-- Explicit prescribed-rate linear NRDS defined for projection `P`, scale `K`, and exponent `lam`
by `Φ(n, ℓ, ω) = (K(ℓ, ω) / K(ℓ+n, θ^n ω)) [(μ_{ℓ+n}/μ_ℓ)^{-λ(ℓ, ω)} P +
(μ_{ℓ+n}/μ_ℓ)^{λ(ℓ, ω)} (Id_X - P)]`. -/
noncomputable def prescribedCocycle (θ : ℤ → Ω → Ω) (μ_rate : ℕ → ℝ) (K : ℕ → Ω → ℝ)
    (lam : ℕ → ↥(Set.univ : Set Ω) → ℝ) (P : X →L[ℝ] X) (n ℓ : ℕ) (ω : Ω) : X →L[ℝ] X :=
  ((K ℓ ω / K (ℓ + n) (θ (n : ℤ) ω)) *
      (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ⟨ω, Set.mem_univ ω⟩)) • P +
    ((K ℓ ω / K (ℓ + n) (θ (n : ℤ) ω)) *
      (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ⟨ω, Set.mem_univ ω⟩)) • (ContinuousLinearMap.id ℝ X - P)

omit [MeasurableSpace Ω] in
@[simp, grind =]
theorem prescribedCocycle_apply (θ : ℤ → Ω → Ω) (μ_rate : ℕ → ℝ) (K : ℕ → Ω → ℝ)
    (lam : ℕ → ↥(Set.univ : Set Ω) → ℝ) (P : X →L[ℝ] X) (n ℓ : ℕ) (ω : Ω) (v : X) :
    prescribedCocycle θ μ_rate K lam P n ℓ ω v =
      ((K ℓ ω / K (ℓ + n) (θ (n : ℤ) ω)) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ⟨ω, Set.mem_univ ω⟩)) • P v +
        ((K ℓ ω / K (ℓ + n) (θ (n : ℤ) ω)) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ⟨ω, Set.mem_univ ω⟩)) • (v - P v) := by
  rfl

/-- `prescribedCocycle` is a measurable linear NRDS for any bounded projection `P`, positive scale
`K ≥ 1`, and forward `Θ`-invariant `lam`. -/
theorem isLinearNRDS_prescribedCocycle {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ_meas) {μ_rate : ℕ → ℝ} (hμ : IsGrowthRate μ_rate)
    {K : ℕ → Ω → ℝ} (hK_meas : Measurable (Function.uncurry K))
    (hK_ge : ∀ (ℓ : ℕ) (ω : Ω), 1 ≤ K ℓ ω) {lam : ℕ → ↥(Set.univ : Set Ω) → ℝ}
    (hlam : IsSkewShiftRV (IsZActionInvariant.univ (θ := θ)) lam)
    {P : X →L[ℝ] X} (hP : IsIdempotentElem P) :
    IsLinearNRDS θ (prescribedCocycle θ μ_rate K lam P) := by
  have hK_pos : ∀ ℓ ω, 0 < K ℓ ω := fun ℓ ω ↦ zero_lt_one.trans_le (hK_ge ℓ ω)
  let Q : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - P
  have hPP : P.comp P = P := hP.eq
  have hPQ : P.comp Q = 0 := by
    ext v; have hPPv : P (P v) = P v := DFunLike.congr_fun hP.eq v
    change P (v - P v) = 0; rw [map_sub, hPPv, sub_self]
  have hQP : Q.comp P = 0 := by
    ext v; have hPPv : P (P v) = P v := DFunLike.congr_fun hP.eq v
    change P v - P (P v) = 0; rw [hPPv, sub_self]
  have hQQ : Q.comp Q = Q := by
    ext v
    change (v - P v) - P (v - P v) = v - P v
    have h0 : P (v - P v) = 0 := DFunLike.congr_fun hPQ v
    rw [h0, sub_zero]
  refine isLinearNRDS_iff.mpr ⟨fun ℓ v ↦ ?_, fun ℓ ω ↦ ?_, fun m n ℓ ω ↦ ?_⟩
  · have hm_K0 : Measurable (fun p : ℕ × Ω ↦ K ℓ p.2) :=
      hK_meas.comp (Measurable.prodMk measurable_const measurable_snd)
    have hm_Kn : Measurable (fun p : ℕ × Ω ↦ K (ℓ + p.1) (θ (p.1 : ℤ) p.2)) :=
      hK_meas.comp (Measurable.prodMk (measurable_const.add measurable_fst)
        (hθ.measurable_uncurry.comp
          (Measurable.prodMk (measurable_from_top.comp measurable_fst) measurable_snd)))
    have hm_mu : Measurable (fun p : ℕ × Ω ↦ μ_rate (ℓ + p.1) / μ_rate ℓ) :=
      (measurable_from_top : Measurable fun n : ℕ ↦ μ_rate (ℓ + n) / μ_rate ℓ).comp measurable_fst
    have hm_lam : Measurable (fun p : ℕ × Ω ↦ lam ℓ ⟨p.2, Set.mem_univ p.2⟩) :=
      (hlam.measurable_omega ℓ).comp (measurable_snd.subtype_mk)
    have hm_c1 : Measurable (fun p : ℕ × Ω ↦
        (K ℓ p.2 / K (ℓ + p.1) (θ (p.1 : ℤ) p.2)) *
          (μ_rate (ℓ + p.1) / μ_rate ℓ) ^ (-lam ℓ ⟨p.2, Set.mem_univ p.2⟩)) :=
      (hm_K0.div hm_Kn).mul (hm_mu.pow hm_lam.neg)
    have hm_c2 : Measurable (fun p : ℕ × Ω ↦
        (K ℓ p.2 / K (ℓ + p.1) (θ (p.1 : ℤ) p.2)) *
          (μ_rate (ℓ + p.1) / μ_rate ℓ) ^ (lam ℓ ⟨p.2, Set.mem_univ p.2⟩)) :=
      (hm_K0.div hm_Kn).mul (hm_mu.pow hm_lam)
    exact (hm_c1.stronglyMeasurable.smul stronglyMeasurable_const).add
      (hm_c2.stronglyMeasurable.smul stronglyMeasurable_const)
  · ext v
    simp [prescribedCocycle_apply, hθ.zero_apply, div_self (hK_pos ℓ ω).ne',
      div_self (hμ.ne_zero ℓ)]
  · have hlam_eq :
        lam (ℓ + n) ⟨θ (n : ℤ) ω, Set.mem_univ _⟩ = lam ℓ ⟨ω, Set.mem_univ ω⟩ := by
      simpa [zActionRestrict_def] using hlam.shift_add hθ n ℓ ⟨ω, Set.mem_univ ω⟩
    have hθ_add : θ ((m + n : ℕ) : ℤ) ω = θ (m : ℤ) (θ (n : ℤ) ω) := by
      rw [← hθ.add_apply]; push_cast; rfl
    have hlen : ℓ + (m + n) = (ℓ + n) + m := by omega
    have hK_mul : (K (ℓ + n) (θ (n : ℤ) ω) / K ((ℓ + n) + m) (θ (m : ℤ) (θ (n : ℤ) ω))) *
        (K ℓ ω / K (ℓ + n) (θ (n : ℤ) ω)) =
        K ℓ ω / K ((ℓ + n) + m) (θ (m : ℤ) (θ (n : ℤ) ω)) :=
      div_mul_div_cancel₀' (hK_pos (ℓ + n) (θ (n : ℤ) ω)).ne' _ _
    have hmu_eq : μ_rate ((ℓ + n) + m) / μ_rate ℓ =
        (μ_rate ((ℓ + n) + m) / μ_rate (ℓ + n)) * (μ_rate (ℓ + n) / μ_rate ℓ) :=
      (div_mul_div_cancel₀ (hμ.ne_zero (ℓ + n))).symm
    have hrpow_s :
        (μ_rate ((ℓ + n) + m) / μ_rate (ℓ + n)) ^ (-lam ℓ ⟨ω, Set.mem_univ ω⟩) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ⟨ω, Set.mem_univ ω⟩) =
        (μ_rate ((ℓ + n) + m) / μ_rate ℓ) ^ (-lam ℓ ⟨ω, Set.mem_univ ω⟩) := by
      rw [hmu_eq, Real.mul_rpow (hμ.div_pos _ _).le (hμ.div_pos _ _).le]
    have hrpow_u :
        (μ_rate ((ℓ + n) + m) / μ_rate (ℓ + n)) ^ (lam ℓ ⟨ω, Set.mem_univ ω⟩) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ⟨ω, Set.mem_univ ω⟩) =
        (μ_rate ((ℓ + n) + m) / μ_rate ℓ) ^ (lam ℓ ⟨ω, Set.mem_univ ω⟩) := by
      rw [hmu_eq, Real.mul_rpow (hμ.div_pos _ _).le (hμ.div_pos _ _).le]
    change prescribedCocycle θ μ_rate K lam P (m + n) ℓ ω =
      (prescribedCocycle θ μ_rate K lam P m (ℓ + n) (θ (n : ℤ) ω)).comp
        (prescribedCocycle θ μ_rate K lam P n ℓ ω)
    simp only [prescribedCocycle, hlen, hθ_add, hlam_eq]
    change _ • P + _ • Q = (_ • P + _ • Q).comp (_ • P + _ • Q)
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      hPP, hPQ, hQP, hQQ, smul_zero, add_zero, zero_add]
    congr 1
    · congr 1
      rw [← hK_mul, ← hrpow_s]
      ring
    · congr 1
      rw [← hK_mul, ← hrpow_u]
      ring

/-- `prescribedCocycle` admits a `μ`-dichotomy with respect to `scaledRandomNorm hK_meas hK_ge`
for any positive forward `Θ`-invariant rate `lam > 0`. -/
theorem hasMuDichotomy_prescribedCocycle [CompleteSpace X] {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    (hMDS : IsMetricDynamicalSystem θ μ_meas) {μ_rate : ℕ → ℝ} (hμ : IsGrowthRate μ_rate)
    {K : ℕ → Ω → ℝ} (hK_meas : Measurable (Function.uncurry K))
    (hK_ge : ∀ (ℓ : ℕ) (ω : Ω), 1 ≤ K ℓ ω) {lam : ℕ → ↥(Set.univ : Set Ω) → ℝ}
    (hlam : IsSkewShiftRV (IsZActionInvariant.univ (θ := θ)) lam)
    (hlam_pos : ∀ (ℓ : ℕ) (ω : ↥(Set.univ : Set Ω)), 0 < lam ℓ ω)
    {P : X →L[ℝ] X} (hP : IsIdempotentElem P) :
    HasMuDichotomy θ μ_meas (prescribedCocycle θ μ_rate K lam P) μ_rate
      (scaledRandomNorm hK_meas hK_ge) := by
  have _ : IsProbabilityMeasure μ_meas := hMDS.isProbabilityMeasure
  have hθ := hMDS.zAction
  let hs_univ : IsZActionInvariant θ Set.univ := IsZActionInvariant.univ
  have hK_pos : ∀ ℓ ω, 0 < K ℓ ω := fun ℓ ω ↦ zero_lt_one.trans_le (hK_ge ℓ ω)
  let Dconst : ℝ := max 1 (max ‖P‖ ‖ContinuousLinearMap.id ℝ X - P‖)
  refine hasMuDichotomy_iff.mpr ⟨Set.univ, hs_univ, by simp, fun _ _ ↦ P, lam, fun _ _ ↦ Dconst, ?_⟩
  have hbij : ∀ (n ℓ : ℕ) (ω : ↥(Set.univ : Set Ω)),
      IsUnstableBijective (prescribedCocycle θ μ_rate K lam P n ℓ ω.1) P P := by
    intro n ℓ ω
    set c_u := (K ℓ ω.1 / K (ℓ + n) (θ (n : ℤ) ω.1)) *
      (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ω)
    have hc_u_pos : 0 < c_u := mul_pos (_root_.div_pos (hK_pos ℓ ω.1) (hK_pos _ _))
      (Real.rpow_pos_of_pos (hμ.div_pos _ _) _)
    have hon_ker : ∀ u : X, P u = 0 →
        prescribedCocycle θ μ_rate K lam P n ℓ ω.1 u = c_u • u := by
      intro u hu
      simp [prescribedCocycle_apply, hu, c_u]
    refine isUnstableBijective_iff.mpr
      ⟨fun u hu ↦ by rw [hon_ker u hu, map_smul, hu, smul_zero],
        fun u hu h0 ↦ ?_, fun w hw ↦ ⟨c_u⁻¹ • w, by rw [map_smul, hw, smul_zero], ?_⟩⟩
    · rw [hon_ker u hu, smul_eq_zero] at h0
      exact h0.resolve_left hc_u_pos.ne'
    · rw [hon_ker _ (by rw [map_smul, hw, smul_zero]), smul_smul,
        mul_inv_cancel₀ hc_u_pos.ne', one_smul]
  have hback_eq : ∀ (n ℓ : ℕ) (ω : ↥(Set.univ : Set Ω)) (v : X),
      cocycleBack (prescribedCocycle θ μ_rate K lam P) hs_univ
        (fun _ _ ↦ P) n ℓ ω v =
      ((K (ℓ + n) (θ (n : ℤ) ω.1) / K ℓ ω.1) *
        (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω)) • (v - P v) := by
    intro n ℓ ω v
    symm
    rw [cocycleBack_def, eq_unstableBackOp_iff hP (hbij n ℓ ω)]
    have hPPv : P (P v) = P v := DFunLike.congr_fun hP.eq v
    have hPsub : P (v - P v) = 0 := by rw [map_sub, hPPv, sub_self]
    refine ⟨by rw [map_smul, hPsub, smul_zero], ?_⟩
    rw [prescribedCocycle_apply, map_smul, hPsub, smul_zero, smul_zero, zero_add, sub_zero,
      smul_smul]
    have hprod : ((K ℓ ω.1 / K (ℓ + n) (θ (n : ℤ) ω.1)) *
        (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ω)) *
        ((K (ℓ + n) (θ (n : ℤ) ω.1) / K ℓ ω.1) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω)) = 1 := by
      have hK1 : (K ℓ ω.1 / K (ℓ + n) (θ (n : ℤ) ω.1)) *
          (K (ℓ + n) (θ (n : ℤ) ω.1) / K ℓ ω.1) = 1 := by
        rw [div_mul_div_cancel₀ (hK_pos _ _).ne', div_self (hK_pos _ _).ne']
      have hmu1 : (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ω) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) = 1 := by
        rw [← Real.rpow_add (hμ.div_pos _ _), add_neg_cancel, Real.rpow_zero]
      calc ((K ℓ ω.1 / K (ℓ + n) (θ (n : ℤ) ω.1)) *
            (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ω)) *
            ((K (ℓ + n) (θ (n : ℤ) ω.1) / K ℓ ω.1) *
              (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω))
          = ((K ℓ ω.1 / K (ℓ + n) (θ (n : ℤ) ω.1)) *
              (K (ℓ + n) (θ (n : ℤ) ω.1) / K ℓ ω.1)) *
            ((μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ω) *
              (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω)) := by ring
        _ = 1 := by rw [hK1, hmu1, mul_one]
    change (((K ℓ ω.1 / K (ℓ + n) (θ (n : ℤ) ω.1)) *
        (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ω)) *
        ((K (ℓ + n) (θ (n : ℤ) ω.1) / K ℓ ω.1) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω))) • (v - P v) = v - P v
    rw [hprod, one_smul]
  refine ⟨fun _ _ ↦ hP, fun _ _ ↦ stronglyMeasurable_const,
    fun n ℓ ω ↦ ?_, hbij, fun n v ↦ ?_, hlam, hlam_pos,
    IsSkewShiftRV.const _ Dconst, fun _ _ ↦ le_max_left 1 _, fun n ℓ ω v ↦ ?_,
    fun n ℓ ω v ↦ ?_⟩
  · ext v
    have hPP : P (P v) = P v := DFunLike.congr_fun hP.eq v
    have hPsub : P (v - P v) = 0 := by rw [map_sub, hPP, sub_self]
    simp [prescribedCocycle_apply, hPP, hPsub]
  · have heq : (fun p : ℕ × ↥(Set.univ : Set Ω) ↦
        cocycleBack (prescribedCocycle θ μ_rate K lam P) hs_univ
          (fun _ _ ↦ P) n p.1 p.2 v) =
        fun p ↦ ((K (p.1 + n) (θ (n : ℤ) p.2.1) / K p.1 p.2.1) *
          (μ_rate (p.1 + n) / μ_rate p.1) ^ (-lam p.1 p.2)) • (v - P v) := by
      ext p; exact hback_eq n p.1 p.2 v
    rw [heq]
    have hm_Kn : Measurable (fun p : ℕ × ↥(Set.univ : Set Ω) ↦ K (p.1 + n) (θ (n : ℤ) p.2.1)) :=
      hK_meas.comp (Measurable.prodMk (measurable_fst.add measurable_const)
        ((hθ.measurable (n : ℤ)).comp (measurable_subtype_coe.comp measurable_snd)))
    have hm_K0 : Measurable (fun p : ℕ × ↥(Set.univ : Set Ω) ↦ K p.1 p.2.1) :=
      hK_meas.comp (Measurable.prodMk measurable_fst (measurable_subtype_coe.comp measurable_snd))
    have hm_mu : Measurable (fun p : ℕ × ↥(Set.univ : Set Ω) ↦ μ_rate (p.1 + n) / μ_rate p.1) :=
      (measurable_from_top : Measurable fun k : ℕ ↦ μ_rate (k + n) / μ_rate k).comp measurable_fst
    exact ((hm_Kn.div hm_K0).mul (hm_mu.pow hlam.measurable_uncurry.neg)).stronglyMeasurable.smul
      stronglyMeasurable_const
  · have hPP : P (P v) = P v := DFunLike.congr_fun hP.eq v
    rw [scaledRandomNorm_apply, scaledRandomNorm_apply, prescribedCocycle_apply, hPP, sub_self,
      smul_zero, add_zero, norm_smul, Real.norm_eq_abs, coe_zActionRestrict]
    have hpos_s : 0 ≤ (K ℓ ω.1 / K (ℓ + n) (θ (n : ℤ) ω.1)) *
        (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) :=
      mul_nonneg (_root_.div_pos (hK_pos ℓ ω.1) (hK_pos _ _)).le
        (Real.rpow_nonneg (hμ.div_pos _ _).le _)
    rw [abs_of_nonneg hpos_s]
    have hK_cancel : K (ℓ + n) (θ (n : ℤ) ω.1) *
        ((K ℓ ω.1 / K (ℓ + n) (θ (n : ℤ) ω.1)) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * ‖P v‖) =
        (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * K ℓ ω.1 * ‖P v‖ := by
      calc K (ℓ + n) (θ (n : ℤ) ω.1) *
            ((K ℓ ω.1 / K (ℓ + n) (θ (n : ℤ) ω.1)) *
              (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * ‖P v‖)
          = (K (ℓ + n) (θ (n : ℤ) ω.1) * (K ℓ ω.1 / K (ℓ + n) (θ (n : ℤ) ω.1))) *
              (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * ‖P v‖ := by ring
        _ = (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * K ℓ ω.1 * ‖P v‖ := by
          rw [mul_div_cancel₀ _ (hK_pos _ _).ne']; ring
    rw [hK_cancel]
    have hPv : ‖P v‖ ≤ Dconst * ‖v‖ :=
      (P.le_opNorm v).trans (mul_le_mul_of_nonneg_right
        ((le_max_left ‖P‖ _).trans (le_max_right 1 _)) (norm_nonneg v))
    have hfac_nn : 0 ≤ (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * K ℓ ω.1 :=
      mul_nonneg (Real.rpow_nonneg (hμ.div_pos _ _).le _) (hK_pos ℓ ω.1).le
    calc (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * K ℓ ω.1 * ‖P v‖
        ≤ (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * K ℓ ω.1 * (Dconst * ‖v‖) :=
          mul_le_mul_of_nonneg_left hPv hfac_nn
      _ = Dconst * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * (K ℓ ω.1 * ‖v‖) := by ring
  · rw [hback_eq, scaledRandomNorm_apply, scaledRandomNorm_apply, norm_smul, Real.norm_eq_abs,
      coe_zActionRestrict]
    have hpos_u : 0 ≤ (K (ℓ + n) (θ (n : ℤ) ω.1) / K ℓ ω.1) *
        (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) :=
      mul_nonneg (_root_.div_pos (hK_pos _ _) (hK_pos ℓ ω.1)).le
        (Real.rpow_nonneg (hμ.div_pos _ _).le _)
    rw [abs_of_nonneg hpos_u]
    have hK_cancel : K ℓ ω.1 *
        ((K (ℓ + n) (θ (n : ℤ) ω.1) / K ℓ ω.1) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * ‖v - P v‖) =
        (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * K (ℓ + n) (θ (n : ℤ) ω.1) * ‖v - P v‖ := by
      calc K ℓ ω.1 *
            ((K (ℓ + n) (θ (n : ℤ) ω.1) / K ℓ ω.1) *
              (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * ‖v - P v‖)
          = (K ℓ ω.1 * (K (ℓ + n) (θ (n : ℤ) ω.1) / K ℓ ω.1)) *
              (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * ‖v - P v‖ := by ring
        _ = (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * K (ℓ + n) (θ (n : ℤ) ω.1) *
            ‖v - P v‖ := by
          rw [mul_div_cancel₀ _ (hK_pos ℓ ω.1).ne']; ring
    rw [hK_cancel]
    have hQv : ‖v - P v‖ ≤ Dconst * ‖v‖ := by
      have h1 : ‖(ContinuousLinearMap.id ℝ X - P) v‖ ≤ ‖ContinuousLinearMap.id ℝ X - P‖ * ‖v‖ :=
        (ContinuousLinearMap.id ℝ X - P).le_opNorm v
      have h2 : ‖ContinuousLinearMap.id ℝ X - P‖ ≤ Dconst :=
        (le_max_right ‖P‖ _).trans (le_max_right 1 _)
      simpa only [sub_apply, ContinuousLinearMap.id_apply] using
        h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
    have hfac_nn : 0 ≤ (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * K (ℓ + n) (θ (n : ℤ) ω.1) :=
      mul_nonneg (Real.rpow_nonneg (hμ.div_pos _ _).le _) (hK_pos _ _).le
    calc (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * K (ℓ + n) (θ (n : ℤ) ω.1) * ‖v - P v‖
        ≤ (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * K (ℓ + n) (θ (n : ℤ) ω.1) *
            (Dconst * ‖v‖) :=
          mul_le_mul_of_nonneg_left hQv hfac_nn
      _ = Dconst * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) *
          (K (ℓ + n) (θ (n : ℤ) ω.1) * ‖v‖) := by ring

end DichotomyExamples

end Papers.arxiv_2410_13697
