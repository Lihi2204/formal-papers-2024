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

public import Papers.arxiv_2410_13697.ConverseSplitting
public import Papers.arxiv_2410_13697.DichotomyToAdmissibility
public import Papers.arxiv_2410_13697.MuNuDichotomy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Source Discrepancy Witnesses on Canonical Carriers

Provides machine-checked counterexamples on canonical `Mathlib` and `PaperLib` carriers for the
four mathematical discrepancies recorded in `README.md#formalization-notes` for
`arXiv:2410.13697`, satisfying all standing and local assumptions of each respective statement and
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_13697.not_isGrowthRate_logShiftOne`,
  `Papers.arxiv_2410_13697.not_forall_one_le_logShiftOne`: unshifted $\mu_n = \log(n + 1)$
  vanishes at $n = 0 \in \mathbb{Z}^+$, violating `IsGrowthRate` and $\nu_n \ge 1$.
- `Papers.arxiv_2410_13697.literalPrescribedCocycle`,
  `Papers.arxiv_2410_13697.literalPrescribedCocycle_not_isLinearNRDS_of_D_ne_one`,
  `Papers.arxiv_2410_13697.literalPrescribedCocycle_not_hasMuDichotomy_of_lam_zero`: literal
  Example 2.4 violates the cocycle identity and composition laws when
  $D \neq 1$, and fails to admit a $\mu$-dichotomy when $\lambda = 0$.
- `Papers.arxiv_2410_13697.IndiscreteBool`,
  `Papers.arxiv_2410_13697.indiscreteBool_not_measurableSingletonClass`,
  `Papers.arxiv_2410_13697.indiscrete_lemma34_ker_not_isCompl`: indiscrete two-point metric
  dynamical system satisfying every standing and local hypothesis of Theorem 3.3 and
  Lemma 3.4 on $X = \mathbb{R}$, yet failing
  $X = V_{(0, \omega_0)} \oplus \ker \Pi(0, \omega_0)$ while `isCompl_stable_unstable` holds with
  `effectiveUnstableZero`.
- `Papers.arxiv_2410_13697.remark4_literal_not_equiv`,
  `Papers.arxiv_2410_13697.remark4_unshifted_nu_not_equiv`,
  `Papers.arxiv_2410_13697.example51_sign_typo_counterexample`: genuine-carrier counterexamples to
  literal Remark 4 and the exponential backward display in Example 5.1.

## Source correspondence

- `main.tex`, lines 403--414 and 1448, 1521:
  `not_isGrowthRate_logShiftOne`, `not_forall_one_le_logShiftOne`.
- `main.tex`, lines 416--480:
  `literalPrescribedCocycle`, `literalPrescribedCocycle_not_isLinearNRDS_of_D_ne_one`,
  `literalPrescribedCocycle_not_hasMuDichotomy_of_lam_zero`.
- `main.tex`, lines 777 and 793--878: `IndiscreteBool`,
  `indiscreteBool_not_measurableSingletonClass`,
  `indiscrete_lemma34_ker_not_isCompl`.
- `main.tex`, lines 1463--1469 and 1519:
  `remark4_literal_not_equiv`, `remark4_unshifted_nu_not_equiv`,
  `example51_sign_typo_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full narrative accounts of all four source
discrepancies witnessed formally in this module.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set TopologicalSpace Dynamics

private lemma discreteExpRate_div_rpow (n ℓ : ℕ) (s : ℝ) :
    (discreteExpRate (ℓ + n) / discreteExpRate ℓ) ^ s = Real.exp (s * (n : ℝ)) := by
  rw [discreteExpRate_apply, discreteExpRate_apply, ← Real.exp_sub, ← Real.exp_mul]
  push_cast; ring_nf

private lemma unit_mds :
    IsMetricDynamicalSystem (fun (_ : ℤ) (_ : Unit) ↦ ()) (Measure.dirac ()) :=
  isMetricDynamicalSystem_iff.mpr
    ⟨isMeasurePreservingZAction_iff.mpr ⟨measurable_const, fun _ ↦ MeasurePreserving.id _,
      rfl, fun _ _ ↦ rfl⟩, inferInstance⟩

private lemma isLinearNRDS_expNegId {Ω : Type*} [MeasurableSpace Ω] {θ : ℤ → Ω → Ω} :
    IsLinearNRDS θ (fun (n _ : ℕ) (_ : Ω) ↦ Real.exp (-(n : ℝ)) • ContinuousLinearMap.id ℝ ℝ) :=
  isLinearNRDS_iff.mpr
    ⟨fun _ _ ↦ (((measurable_from_top : Measurable fun n : ℕ ↦ Real.exp (-(n : ℝ))).comp
      measurable_fst).stronglyMeasurable).smul stronglyMeasurable_const,
     fun _ _ ↦ by ext; simp,
     fun _ _ _ _ ↦ by ext; simp [smul_smul, ← Real.exp_add]⟩

/-! ### 1. Unshifted logarithmic sequence `μ_n = log(n + 1)` -/

/-- The unshifted logarithmic sequence `n ↦ log(n + 1)` on `ℕ` is not a growth rate: at `n = 0`,
`log(0 + 1) = 0`, contradicting strict positivity `0 < μ 0`. -/
theorem not_isGrowthRate_logShiftOne :
    ¬ IsGrowthRate (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) := by
  intro hμ
  have hpos : 0 < Real.log (((0 : ℕ) : ℝ) + 1) := hμ.pos 0
  simp at hpos

/-- The unshifted logarithmic sequence `n ↦ log(n + 1)` fails `∀ n : ℕ, 1 ≤ ν_n`, since
`log 1 = 0 < 1` at `n = 0`. -/
theorem not_forall_one_le_logShiftOne :
    ¬ ∀ n : ℕ, 1 ≤ Real.log ((n : ℝ) + 1) := by
  intro hge
  have h0 : (1 : ℝ) ≤ Real.log (((0 : ℕ) : ℝ) + 1) := hge 0
  norm_num at h0

/-! ### 2. Literal prescribed-rate cocycle with prefactors `D^{\pm 1}` -/

/-- Operator family
`Φ_lit(n, ℓ, ω) = D(ℓ, ω) (K(ℓ, ω) / K(ℓ+n, θ^n ω)) (μ_{ℓ+n} / μ_ℓ)^{-λ(ℓ, ω)} P +
D(ℓ, ω)⁻¹ (K(ℓ, ω) / K(ℓ+n, θ^n ω)) (μ_{ℓ+n} / μ_ℓ)^{λ(ℓ, ω)} (Id_X - P)`. -/
noncomputable def literalPrescribedCocycle {Ω X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (θ : ℤ → Ω → Ω) (μ_rate : ℕ → ℝ) (K : ℕ → Ω → ℝ)
    (lam D : ℕ → ↥(Set.univ : Set Ω) → ℝ) (P : X →L[ℝ] X) (n ℓ : ℕ) (ω : Ω) : X →L[ℝ] X :=
  (D ℓ ⟨ω, Set.mem_univ ω⟩ * (K ℓ ω / K (ℓ + n) (θ (n : ℤ) ω)) *
      (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ⟨ω, Set.mem_univ ω⟩)) • P +
    ((D ℓ ⟨ω, Set.mem_univ ω⟩)⁻¹ * (K ℓ ω / K (ℓ + n) (θ (n : ℤ) ω)) *
      (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ⟨ω, Set.mem_univ ω⟩)) •
      (ContinuousLinearMap.id ℝ X - P)

lemma literalPrescribedCocycle_def {Ω X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (θ : ℤ → Ω → Ω) (μ_rate : ℕ → ℝ) (K : ℕ → Ω → ℝ)
    (lam D : ℕ → ↥(Set.univ : Set Ω) → ℝ) (P : X →L[ℝ] X) (n ℓ : ℕ) (ω : Ω) :
    literalPrescribedCocycle θ μ_rate K lam D P n ℓ ω =
      (D ℓ ⟨ω, Set.mem_univ ω⟩ * (K ℓ ω / K (ℓ + n) (θ (n : ℤ) ω)) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ⟨ω, Set.mem_univ ω⟩)) • P +
        ((D ℓ ⟨ω, Set.mem_univ ω⟩)⁻¹ * (K ℓ ω / K (ℓ + n) (θ (n : ℤ) ω)) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ⟨ω, Set.mem_univ ω⟩)) •
          (ContinuousLinearMap.id ℝ X - P) := by rfl

@[simp, grind =]
lemma literalPrescribedCocycle_apply {Ω X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (θ : ℤ → Ω → Ω) (μ_rate : ℕ → ℝ) (K : ℕ → Ω → ℝ)
    (lam D : ℕ → ↥(Set.univ : Set Ω) → ℝ) (P : X →L[ℝ] X) (n ℓ : ℕ) (ω : Ω) (v : X) :
    literalPrescribedCocycle θ μ_rate K lam D P n ℓ ω v =
      (D ℓ ⟨ω, Set.mem_univ ω⟩ * (K ℓ ω / K (ℓ + n) (θ (n : ℤ) ω)) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ⟨ω, Set.mem_univ ω⟩)) • P v +
        ((D ℓ ⟨ω, Set.mem_univ ω⟩)⁻¹ * (K ℓ ω / K (ℓ + n) (θ (n : ℤ) ω)) *
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ⟨ω, Set.mem_univ ω⟩)) • (v - P v) := by rfl

/-- Counterexample showing `literalPrescribedCocycle` fails the NRDS axioms when `D ≠ 1`: on
`Ω = Unit` and `X = ℝ × ℝ` with coordinate projection `P(x, y) = (x, 0)`,
`μ_rate = discreteExpRate`, `K = 1`, `λ = 1`, and constant `D = 2 > 0`,
`Φ_lit 0 0 () (1, 0) = (2, 0) ≠ (1, 0)` and
`Φ_lit (1 + 1) 0 () ≠ Φ_lit 1 1 () ∘ Φ_lit 1 0 ()`, so `¬ IsLinearNRDS θ Φ_lit`. -/
theorem literalPrescribedCocycle_not_isLinearNRDS_of_D_ne_one :
    let θ : ℤ → Unit → Unit := fun _ _ ↦ (); let μ_meas : Measure Unit := Measure.dirac ()
    let P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
    let K : ℕ → Unit → ℝ := fun _ _ ↦ 1; let lam : ℕ → ↥(Set.univ : Set Unit) → ℝ := fun _ _ ↦ 1
    let D : ℕ → ↥(Set.univ : Set Unit) → ℝ := fun _ _ ↦ 2
    let Φ_lit := literalPrescribedCocycle θ discreteExpRate K lam D P
    IsMetricDynamicalSystem θ μ_meas ∧ IsGrowthRate discreteExpRate ∧
      Measurable (Function.uncurry K) ∧ (∀ ℓ ω, 1 ≤ K ℓ ω) ∧ IsIdempotentElem P ∧
      IsSkewShiftRV (IsZActionInvariant.univ (θ := θ)) lam ∧ (∀ ℓ ω, 0 < lam ℓ ω) ∧
      IsSkewShiftRV (IsZActionInvariant.univ (θ := θ)) D ∧ (∀ ℓ ω, 0 < D ℓ ω) ∧
      Φ_lit 0 0 () (1, 0) = (2, 0) ∧
      Φ_lit (1 + 1) 0 () (1, 0) ≠ ((Φ_lit 1 (0 + 1) (θ 1 ())).comp (Φ_lit 1 0 ())) (1, 0) ∧
      ¬ IsLinearNRDS θ Φ_lit := by
  intro θ μ_meas P K lam D Φ_lit
  have hP : IsIdempotentElem P := ContinuousLinearMap.ext fun p ↦ by ext <;> simp [P]
  have hΦ_fst (n ℓ : ℕ) (x : ℝ) : Φ_lit n ℓ () (x, 0) = (2 * Real.exp (-(n : ℝ)) * x, 0) := by
    have hP_x : P (x, 0) = (x, 0) := by ext <;> simp [P]
    simp only [Φ_lit, literalPrescribedCocycle_apply, hP_x, sub_self, smul_zero, add_zero,
      K, lam, D, div_one, mul_one]
    rw [discreteExpRate_div_rpow n ℓ (-1), neg_one_mul]; ext <;> simp [mul_assoc]
  have hΦ0 : Φ_lit 0 0 () (1, 0) = (2, 0) := by simpa using hΦ_fst 0 0 1
  have hcomp_ne :
      Φ_lit (1 + 1) 0 () (1, 0) ≠ ((Φ_lit 1 (0 + 1) (θ 1 ())).comp (Φ_lit 1 0 ())) (1, 0) := by
    intro hEq
    rw [ContinuousLinearMap.comp_apply, show θ 1 () = () from rfl, hΦ_fst, hΦ_fst, hΦ_fst] at hEq
    have h1 := congrArg Prod.fst hEq
    have hexp2 : Real.exp (-((1 + 1 : ℕ) : ℝ)) =
        Real.exp (-((1 : ℕ) : ℝ)) * Real.exp (-((1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    have hpos : 0 < Real.exp (-((1 : ℕ) : ℝ)) * Real.exp (-((1 : ℕ) : ℝ)) := by positivity
    rw [hexp2] at h1; linarith
  refine ⟨unit_mds, isGrowthRateWith_discreteExpRate.isGrowthRate, measurable_const,
    fun _ _ ↦ le_rfl, hP, IsSkewShiftRV.const _ 1, fun _ _ ↦ zero_lt_one,
    IsSkewShiftRV.const _ 2, fun _ _ ↦ zero_lt_two, hΦ0, hcomp_ne, fun hNRDS ↦ ?_⟩
  have hid : Φ_lit 0 0 () (1, 0) = (1, 0) := hNRDS.zero_apply 0 () (1, 0)
  rw [hΦ0] at hid; exact absurd (congrArg Prod.fst hid) (by norm_num)

/-- When `λ = 0` and `D = 1`, `literalPrescribedCocycle` equals the identity linear NRDS on
`X = ℝ`, which does not admit a `μ`-dichotomy with respect to `RandomNorm.ofBaseNorm ℝ Unit ℝ`. -/
theorem literalPrescribedCocycle_not_hasMuDichotomy_of_lam_zero :
    let θ : ℤ → Unit → Unit := fun _ _ ↦ (); let μ_meas : Measure Unit := Measure.dirac ()
    let P : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ; let K : ℕ → Unit → ℝ := fun _ _ ↦ 1
    let lam : ℕ → ↥(Set.univ : Set Unit) → ℝ := fun _ _ ↦ 0
    let D : ℕ → ↥(Set.univ : Set Unit) → ℝ := fun _ _ ↦ 1
    let Φ_lit := literalPrescribedCocycle θ discreteExpRate K lam D P
    IsMetricDynamicalSystem θ μ_meas ∧ IsLinearNRDS θ Φ_lit ∧
      ¬ HasMuDichotomy θ μ_meas Φ_lit discreteExpRate (RandomNorm.ofBaseNorm ℝ Unit ℝ) := by
  intro θ μ_meas P K lam D Φ_lit
  have hΦ_eq : Φ_lit = fun _ _ _ ↦ ContinuousLinearMap.id ℝ ℝ := by
    ext n ℓ ω; simp [Φ_lit, literalPrescribedCocycle_apply, P, K, lam, D]
  have hNRDS : IsLinearNRDS θ Φ_lit := hΦ_eq ▸
    isLinearNRDS_iff.mpr ⟨fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  refine ⟨unit_mds, hNRDS, fun hd ↦ ?_⟩
  obtain ⟨s, hs, hfull, P', lam', D', hd_on⟩ := hasMuDichotomy_iff.mp hd
  have : IsProbabilityMeasure μ_meas := unit_mds.isProbabilityMeasure
  obtain ⟨ω₀⟩ := IsZActionInvariant.nonempty_of_compl_null (s := s) hfull
  have hbound : ∀ n : ℕ, 1 ≤ D' 0 ω₀ * Real.exp (-lam' 0 ω₀ * (n : ℝ)) := fun n ↦ by
    have hidem : P' 0 ω₀ (P' 0 ω₀ 1) = P' 0 ω₀ 1 := DFunLike.congr_fun (hd_on.isProj 0 ω₀).eq 1
    have hlin : P' 0 ω₀ (P' 0 ω₀ 1) = P' 0 ω₀ 1 * P' 0 ω₀ 1 := by
      simpa [smul_eq_mul] using (P' 0 ω₀).map_smul (P' 0 ω₀ 1) (1 : ℝ)
    rcases (mul_eq_zero.mp (by nlinarith [hidem, hlin] : P' 0 ω₀ 1 * (P' 0 ω₀ 1 - 1) = 0) |>.imp
        id sub_eq_zero.mp) with hP0 | hP1
    · have hback : cocycleBack Φ_lit hs P' n 0 ω₀ 1 = 1 := by
        simpa [hΦ_eq, hP0] using hd_on.cocycleBack_apply_comp n 0 ω₀ 1
      simpa [hback] using (exp_muDichotomy_bounds hd_on n 0 ω₀ 1).2
    · simpa [hΦ_eq, hP1] using (exp_muDichotomy_bounds hd_on n 0 ω₀ 1).1
  obtain ⟨n₀, hn₀_gt⟩ := exists_nat_gt (D' 0 ω₀ / lam' 0 ω₀)
  have hD_lt_exp : D' 0 ω₀ < Real.exp (lam' 0 ω₀ * (n₀ : ℝ)) := by
    have hmul := (div_lt_iff₀' (hd_on.lam_pos 0 ω₀)).mp hn₀_gt
    linarith [Real.add_one_le_exp (lam' 0 ω₀ * (n₀ : ℝ))]
  have hlt_one : D' 0 ω₀ * Real.exp (-lam' 0 ω₀ * (n₀ : ℝ)) < 1 := by
    rw [show -lam' 0 ω₀ * (n₀ : ℝ) = -(lam' 0 ω₀ * (n₀ : ℝ)) by ring, Real.exp_neg]
    exact (mul_inv_lt_iff₀ (Real.exp_pos _)).mpr (by simpa using hD_lt_exp)
  exact not_lt_of_ge (hbound n₀) hlt_one

/-! ### 3. Indiscrete sample space counterexample (`Z_ω = ker Π(0, ω)`) -/

/-- Two-point sample space equipped with the indiscrete $\sigma$-algebra `⊥`, witnessing failure of
`Z_{(0, ω)} = ker Π(0, ω)` when singletons are not measurable. -/
structure IndiscreteBool : Type where
  /-- Underlying Boolean coordinate. -/
  toBool : Bool

/-- Indiscrete `σ`-algebra `⊥` on `IndiscreteBool`. -/
instance instMeasurableSpaceIndiscreteBool : MeasurableSpace IndiscreteBool := ⊥

/-- Singletons in `IndiscreteBool` are not measurable, so `MeasurableSingletonClass IndiscreteBool`
does not hold. -/
theorem indiscreteBool_not_measurableSingletonClass :
    ¬ MeasurableSingletonClass IndiscreteBool := by
  intro _
  have hm : MeasurableSet ({IndiscreteBool.mk true} : Set IndiscreteBool) :=
    measurableSet_singleton (IndiscreteBool.mk true)
  rcases MeasurableSpace.measurableSet_bot_iff.mp hm with hEmpty | hUniv
  · exact Set.singleton_ne_empty (IndiscreteBool.mk true) hEmpty
  · have hmem : IndiscreteBool.mk false ∈ ({IndiscreteBool.mk true} : Set IndiscreteBool) :=
      hUniv.symm ▸ Set.mem_univ _
    cases Set.mem_singleton_iff.mp hmem

private lemma stronglyMeasurable_indiscrete_const
    {f : ((ℕ × ↥(Set.univ : Set IndiscreteBool)) × ℕ) → ℝ} (hf : StronglyMeasurable f)
    (ℓ : ℕ) (ω : ↥(Set.univ : Set IndiscreteBool)) (n : ℕ) :
    f ((ℓ, ω), n) = f ((ℓ, ⟨⟨false⟩, Set.mem_univ _⟩), n) := by
  let g : IndiscreteBool → ℝ := fun b ↦ f ((ℓ, ⟨b, Set.mem_univ b⟩), n)
  have hg_meas : Measurable g :=
    hf.measurable.comp ((measurable_const.prodMk measurable_id.subtype_mk).prodMk measurable_const)
  have hpre : MeasurableSet (g ⁻¹' {g ⟨false⟩}) := hg_meas (measurableSet_singleton (g ⟨false⟩))
  rcases MeasurableSpace.measurableSet_bot_iff.mp hpre with hEmpty | hUniv
  · exact absurd (Set.mem_preimage.mpr rfl : (⟨false⟩ : IndiscreteBool) ∈ g ⁻¹' {g ⟨false⟩})
      (hEmpty ▸ Set.notMem_empty _)
  · have hmem : ω.1 ∈ g ⁻¹' {g ⟨false⟩} := hUniv.symm ▸ Set.mem_univ ω.1
    simpa [g, Subtype.ext_iff] using Set.mem_preimage.mp hmem

/-- Genuine-carrier counterexample showing `Z_ω = ker Π(0, ω)` fails without singleton
measurability: on `(IndiscreteBool, ⊥)` and `X = ℝ` with contracting cocycle
`Φ(n, ℓ, ω) = exp(-n) Id_ℝ` and non-measurable projection family `Π_lit ℓ false = Id_ℝ`,
`Π_lit ℓ true = 0`, admissibility, bounded growth, and a ratio-step growth window all hold, yet
at `ω₀ = true` both `stableSubspace ... 0 ω₀ = ⊤` and `ker (Π_lit 0 ω₀) = ⊤`, so they are not
complementary (whereas `isCompl_stable_unstable` holds unconditionally with
`effectiveUnstableZero`). -/
theorem indiscrete_lemma34_ker_not_isCompl :
    let θ : ℤ → IndiscreteBool → IndiscreteBool := fun _ ω ↦ ω
    let μ_meas : Measure IndiscreteBool := Measure.dirac ⟨false⟩
    let hs : IsZActionInvariant θ Set.univ := IsZActionInvariant.univ
    let N : RandomNorm ℝ IndiscreteBool ℝ := RandomNorm.ofBaseNorm ℝ IndiscreteBool ℝ
    let Φ : ℕ → ℕ → IndiscreteBool → (ℝ →L[ℝ] ℝ) :=
      fun n _ _ ↦ Real.exp (-(n : ℝ)) • ContinuousLinearMap.id ℝ ℝ
    let P_bad : ℕ → ↥(Set.univ : Set IndiscreteBool) → (ℝ →L[ℝ] ℝ) :=
      fun _ ω ↦ if ω.1.toBool = false then ContinuousLinearMap.id ℝ ℝ else 0
    let ω₀ : ↥(Set.univ : Set IndiscreteBool) := ⟨⟨true⟩, Set.mem_univ _⟩
    IsMetricDynamicalSystem θ μ_meas ∧ IsLinearNRDS θ Φ ∧ IsGrowthRate discreteExpRate ∧
      HasGrowthWindow discreteExpRate (fun n ↦ n + 1) 2 3 ∧
      μ_meas (Set.univ : Set IndiscreteBool)ᶜ = 0 ∧ (∀ ℓ ω, IsIdempotentElem (P_bad ℓ ω)) ∧
      HasBoundedGrowthOn hs Φ discreteExpRate N (fun _ _ ↦ 1) (fun _ _ ↦ 1) ∧
      ∃ (C : ℕ → ↥(Set.univ : Set IndiscreteBool) → ℝ) (hC : ∀ ℓ ω, 0 < C ℓ ω)
        (hadm : IsAdmissible hs Φ discreteExpRate N P_bad C hC),
        IsSkewShiftRV hs C ∧ stableSubspace hs Φ N 0 ω₀ = ⊤ ∧
        LinearMap.ker (P_bad 0 ω₀).toLinearMap = ⊤ ∧
        ¬ IsCompl (stableSubspace hs Φ N 0 ω₀) (LinearMap.ker (P_bad 0 ω₀).toLinearMap) ∧
        effectiveUnstableZero hadm ω₀ = ⊥ ∧
        IsCompl (stableSubspace hs Φ N 0 ω₀) (unstableSubspace hadm 0 ω₀) := by
  intro θ μ_meas hs N Φ P_bad ω₀
  have hθ : IsMeasurePreservingZAction θ μ_meas := isMeasurePreservingZAction_iff.mpr
    ⟨measurable_snd, fun _ ↦ MeasurePreserving.id _, rfl, fun _ _ ↦ rfl⟩
  have hMDS := isMetricDynamicalSystem_iff.mpr ⟨hθ, (inferInstance : IsProbabilityMeasure μ_meas)⟩
  have hΦ : IsLinearNRDS θ Φ := isLinearNRDS_expNegId
  have hwin : HasGrowthWindow discreteExpRate (fun n ↦ n + 1) 2 3 := by
    refine hasGrowthWindow_iff.mpr ⟨by norm_num, by norm_num, fun n ↦ ⟨le_rfl, ?_, ?_⟩⟩
    all_goals rw [discreteExpRate_apply, discreteExpRate_apply, ← Real.exp_sub,
      show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring]
    exacts [by linarith [Real.add_one_le_exp (1 : ℝ)], Real.exp_one_lt_three.le]
  have hP_bad : ∀ ℓ ω, IsIdempotentElem (P_bad ℓ ω) := fun _ ω ↦ by
    dsimp only [P_bad]; split_ifs <;> [exact IsIdempotentElem.one; exact IsIdempotentElem.zero]
  have hbg : HasBoundedGrowthOn hs Φ discreteExpRate N (fun _ _ ↦ 1) (fun _ _ ↦ 1) :=
    hasBoundedGrowthOn_iff.mpr ⟨IsSkewShiftRV.const hs 1, fun _ _ ↦ zero_lt_one,
      IsSkewShiftRV.const hs 1, fun _ _ ↦ le_rfl, fun n ℓ ω v ↦ by
        rw [discreteExpRate_div_rpow n ℓ 1]
        simp only [N, Φ, RandomNorm.ofBaseNorm_apply, smul_apply, ContinuousLinearMap.id_apply,
          norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])) (norm_nonneg v)⟩
  let P_id : ℕ → ↥(Set.univ : Set IndiscreteBool) → (ℝ →L[ℝ] ℝ) :=
    fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hbij_id : ∀ n ℓ ω, IsUnstableBijective (Φ n ℓ ω) (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.id ℝ ℝ) := fun n ℓ ω ↦
    isUnstableBijective_iff.mpr ⟨fun u hu ↦ by simp [show u = 0 from hu],
      fun _ hu _ ↦ hu, fun w hw ↦ ⟨0, rfl, by simp [show w = 0 from hw]⟩⟩
  have hd_id : HasMuDichotomyOn hs Φ discreteExpRate N P_id (fun _ _ ↦ 1) (fun _ _ ↦ 1) :=
    ⟨fun _ _ ↦ IsIdempotentElem.one, fun _ _ ↦ stronglyMeasurable_const,
      fun _ _ _ ↦ by ext; simp [P_id, Φ], fun n ℓ ω ↦ hbij_id n ℓ ω.1,
      fun n v ↦ by
        have h0 : (fun p : ℕ × ↥(Set.univ : Set IndiscreteBool) ↦
            cocycleBack Φ hs P_id n p.1 p.2 v) = fun _ ↦ 0 := funext fun p ↦ by
          simpa [cocycleBack_def, P_id] using
            proj_unstableBackOp IsIdempotentElem.one (hbij_id n p.1 p.2.1) v
        rw [h0]; exact stronglyMeasurable_const,
      IsSkewShiftRV.const hs 1, fun _ _ ↦ zero_lt_one,
      IsSkewShiftRV.const hs 1, fun _ _ ↦ le_rfl,
      fun n ℓ ω v ↦ by
        rw [discreteExpRate_div_rpow n ℓ (-1)]
        simp [N, Φ, P_id, Real.norm_of_nonneg (Real.exp_nonneg _)],
      fun n ℓ ω v ↦ by
        have h0 : cocycleBack Φ hs P_id n ℓ ω v = 0 := by
          simpa [cocycleBack_def, P_id] using
            proj_unstableBackOp IsIdempotentElem.one (hbij_id n ℓ ω.1) v
        rw [h0, N.norm_zero, discreteExpRate_div_rpow n ℓ (-1)]
        exact mul_nonneg (mul_nonneg zero_le_one (Real.exp_nonneg _)) (by simp [N])⟩
  obtain ⟨C, hC, hC_rv, hadm_id⟩ :=
    hd_id.exists_isAdmissible hθ hΦ isGrowthRateWith_discreteExpRate
  have hker_bad_zero : ∀ (x : AdmissWeightedSpace hs N P_bad C hC) (ℓ : ℕ) (ω : ↥Set.univ),
      x ℓ ω 0 = 0 := fun x ℓ ω ↦ by
    let ω_f : ↥(Set.univ : Set IndiscreteBool) := ⟨⟨false⟩, Set.mem_univ _⟩
    have h0f : x ℓ ω_f 0 = 0 := by simpa [P_bad, ω_f] using x.init_ker ℓ ω_f
    exact (stronglyMeasurable_indiscrete_const x.stronglyMeasurable_toFun ℓ ω 0).trans h0f
  have hadm_bad : IsAdmissible hs Φ discreteExpRate N P_bad C hC :=
    isAdmissible_iff.mpr fun y ↦ by
      obtain ⟨x_id, hsol_id, huniq_id⟩ := isAdmissible_iff.mp hadm_id y
      refine ⟨⟨x_id.toFun, x_id.stronglyMeasurable_toFun, fun ℓ ω ↦ by
          have h0 : x_id ℓ ω 0 = 0 := x_id.init_ker ℓ ω
          change P_bad ℓ ω (x_id ℓ ω 0) = 0; rw [h0, map_zero], x_id.bdd_toFun⟩,
        hsol_id, fun z hz ↦ AdmissWeightedSpace.ext fun ℓ ω n ↦ ?_⟩
      have hz_eq := huniq_id ⟨z.toFun, z.stronglyMeasurable_toFun,
        fun ℓ' ω' ↦ hker_bad_zero z ℓ' ω', z.bdd_toFun⟩ hz
      exact congrFun (congrFun (congrFun (congrArg AdmissWeightedSpace.toFun hz_eq) ℓ) ω) n
  have hV_top : stableSubspace hs Φ N 0 ω₀ = ⊤ := by
    rw [eq_top_iff]; intro v _; rw [mem_stableSubspace]; refine ⟨‖v‖, fun n ↦ ?_⟩
    simp only [N, Φ, RandomNorm.ofBaseNorm_apply, smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg v)
      (Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hker_top : LinearMap.ker (P_bad 0 ω₀).toLinearMap = ⊤ := by ext v; simp [P_bad, ω₀]
  have hnot_compl :
      ¬ IsCompl (stableSubspace hs Φ N 0 ω₀) (LinearMap.ker (P_bad 0 ω₀).toLinearMap) := by
    rw [hV_top, hker_top]; intro hc
    exact one_ne_zero (Submodule.disjoint_def.mp hc.disjoint (1 : ℝ)
      Submodule.mem_top Submodule.mem_top)
  have heff_bot : effectiveUnstableZero hadm_bad ω₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz
    obtain ⟨y, rfl⟩ := mem_effectiveUnstableZero.mp hz
    exact hker_bad_zero (admissSolutionOp hadm_bad y) 0 ω₀
  exact ⟨hMDS, hΦ, isGrowthRateWith_discreteExpRate.isGrowthRate, hwin, by simp, hP_bad, hbg,
    C, hC, hadm_bad, hC_rv, hV_top, hker_top, hnot_compl, heff_bot,
    isCompl_stable_unstable hθ hΦ isGrowthRateWith_discreteExpRate.isGrowthRate hC_rv hadm_bad
      0 ω₀⟩

/-! ### 4. Shifted backward bound and exponential backward sign counterexamples -/

private lemma isUnstableBijective_smul_id_zero {c : ℝ} (hc : 0 < c) :
    IsUnstableBijective (c • ContinuousLinearMap.id ℝ ℝ) 0 0 :=
  isUnstableBijective_iff.mpr ⟨fun _ _ ↦ rfl,
    fun _ _ h0 ↦ (smul_eq_zero.mp h0).resolve_left hc.ne',
    fun w _ ↦ ⟨c⁻¹ • w, rfl, by simp [mul_inv_cancel_left₀ hc.ne']⟩⟩

private lemma unstableBackOp_smul_id_zero {c : ℝ} (hc : 0 < c) :
    unstableBackOp (c • ContinuousLinearMap.id ℝ ℝ) 0 0 = c⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
  ext; symm
  rw [eq_unstableBackOp_iff IsIdempotentElem.zero (isUnstableBijective_smul_id_zero hc)]
  exact ⟨rfl, by simp [mul_inv_cancel₀ hc.ne']⟩

private lemma norm_smul_id_real {c : ℝ} (hc : 0 ≤ c) :
    ‖c • ContinuousLinearMap.id ℝ ℝ‖ = c := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hc]

/-- Counterexample showing `n ≤ ℓ` and unshifted `ν_ℓ^ε` in the shifted backward `(μ, ν)`-bound
fail to imply the unshifted backward estimate: on `Ω = Unit` and `X = ℝ` with `P = 0`,
`μ_n = ν_n = exp n`, `λ = D = ε = 1`, and step multipliers `a_0 = exp(-10)`, `a_{k ≥ 1} = exp 1`,
the bound restricted to `n ≤ ℓ` with factor `ν_ℓ^ε` holds everywhere while `cocycleBackFrom` fails
at `(ℓ, n) = (1, 1)`. -/
theorem remark4_literal_not_equiv :
    let θ : ℤ → Unit → Unit := fun _ _ ↦ (); let hs : IsZActionInvariant θ Set.univ := .univ
    let a : ℕ → ℝ := fun k ↦ if k = 0 then Real.exp (-10) else Real.exp 1
    let Φ : ℕ → ℕ → Unit → (ℝ →L[ℝ] ℝ) :=
      fun n ℓ _ ↦ (∏ k ∈ Finset.range n, a (ℓ + k)) • ContinuousLinearMap.id ℝ ℝ
    let P : ℕ → ↥(Set.univ : Set Unit) → (ℝ →L[ℝ] ℝ) := fun _ _ ↦ 0
    let c1 : ℕ → ↥(Set.univ : Set Unit) → ℝ := fun _ _ ↦ 1
    IsMetricDynamicalSystem θ (Measure.dirac ()) ∧ IsLinearNRDS θ Φ ∧
      (∀ (ℓ n : ℕ), n ≤ ℓ → ∀ (ω : ↥(Set.univ : Set Unit)), ‖cocycleBack Φ hs P n ℓ ω‖ ≤
        c1 ℓ ω * (discreteExpRate (ℓ + n) / discreteExpRate ℓ) ^ (-c1 ℓ ω) *
          (discreteExpRate ℓ) ^ (c1 ℓ ω)) ∧
      ¬ (∀ (ℓ n : ℕ), n ≤ ℓ → ∀ (ω : ↥(Set.univ : Set Unit)), ‖cocycleBackFrom Φ hs P n ℓ ω‖ ≤
        c1 ℓ ω * (discreteExpRate ℓ / discreteExpRate (ℓ - n)) ^ (-c1 ℓ ω) *
          (discreteExpRate ℓ) ^ (c1 ℓ ω)) ∧
      ¬ HasRandomMuNuDichotomyOn hs Φ discreteExpRate discreteExpRate P c1 c1 c1 := by
  intro θ hs a Φ P c1
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by dsimp only [a]; split_ifs <;> positivity
  have hc_pos : ∀ n ℓ : ℕ, 0 < ∏ k ∈ Finset.range n, a (ℓ + k) :=
    fun n ℓ ↦ Finset.prod_pos fun k _ ↦ ha_pos (ℓ + k)
  have hNRDS : IsLinearNRDS θ Φ := isLinearNRDS_iff.mpr
    ⟨fun ℓ _ ↦ (((measurable_from_top :
        Measurable fun n : ℕ ↦ ∏ k ∈ Finset.range n, a (ℓ + k)).comp
        measurable_fst).stronglyMeasurable).smul stronglyMeasurable_const,
     fun _ _ ↦ by ext; simp [Φ],
     fun m n ℓ _ ↦ by
       ext
       have hprod : ∏ k ∈ Finset.range (m + n), a (ℓ + k) =
           (∏ k ∈ Finset.range m, a ((ℓ + n) + k)) * ∏ k ∈ Finset.range n, a (ℓ + k) := by
         rw [Nat.add_comm m n, Finset.prod_range_add, mul_comm]
         exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ ↦ by rw [Nat.add_assoc]) rfl
       simp only [Φ, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
         smul_eq_mul, mul_one, hprod]⟩
  have hlit : ∀ (ℓ n : ℕ), n ≤ ℓ → ∀ (ω : ↥(Set.univ : Set Unit)), ‖cocycleBack Φ hs P n ℓ ω‖ ≤
      c1 ℓ ω * (discreteExpRate (ℓ + n) / discreteExpRate ℓ) ^ (-c1 ℓ ω) *
        (discreteExpRate ℓ) ^ (c1 ℓ ω) := fun ℓ n hn ω ↦ by
    rw [cocycleBack_def]; dsimp only [P, Φ]; rw [unstableBackOp_smul_id_zero (hc_pos n ℓ),
      norm_smul_id_real (inv_nonneg.mpr (hc_pos n ℓ).le)]
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn; simp [c1, discreteExpRate_apply]
    · have hall : ∏ k ∈ Finset.range n, a (ℓ + k) = Real.exp (n : ℝ) := (Finset.prod_congr rfl
        fun k _ ↦ ite_eq_right (by omega)).trans (by simp [← Real.exp_nat_mul])
      rw [hall, ← Real.exp_neg, discreteExpRate_div_rpow n ℓ (-c1 ℓ ω)]
      simp only [c1, discreteExpRate_apply, one_mul, neg_one_mul, Real.rpow_one]
      exact le_mul_of_one_le_right (Real.exp_nonneg _) (Real.one_le_exp (Nat.cast_nonneg ℓ))
  have hnot_est : ¬ (∀ (ℓ n : ℕ), n ≤ ℓ → ∀ (ω : ↥(Set.univ : Set Unit)),
      ‖cocycleBackFrom Φ hs P n ℓ ω‖ ≤
        c1 ℓ ω * (discreteExpRate ℓ / discreteExpRate (ℓ - n)) ^ (-c1 ℓ ω) *
          (discreteExpRate ℓ) ^ (c1 ℓ ω)) := fun hest ↦ by
    have h11 := hest 1 1 le_rfl ⟨(), Set.mem_univ ()⟩
    rw [cocycleBackFrom_def] at h11; dsimp only [P, Φ] at h11
    rw [unstableBackOp_smul_id_zero (hc_pos 1 0),
      norm_smul_id_real (inv_nonneg.mpr (hc_pos 1 0).le)] at h11
    have hval : (∏ k ∈ Finset.range 1, a (0 + k))⁻¹ = Real.exp 10 := by simp [a, ← Real.exp_neg]
    have hrhs11 : c1 1 ⟨(), Set.mem_univ ()⟩ *
        (discreteExpRate 1 / discreteExpRate (1 - 1)) ^ (-c1 1 ⟨(), Set.mem_univ ()⟩) *
          (discreteExpRate 1) ^ (c1 1 ⟨(), Set.mem_univ ()⟩) = 1 := by
      simp [c1, discreteExpRate_apply, ← Real.exp_add]
    rw [hval, hrhs11] at h11
    exact not_lt_of_ge h11 (Real.one_lt_exp_iff.mpr (by norm_num))
  exact ⟨unit_mds, hNRDS, hlit, hnot_est, fun hd ↦ hnot_est hd.unstable_est⟩

/-- Reverse counterexample showing necessity of shifting `ν_ℓ^ε` to `ν_{ℓ+n}^ε`: the identity
cocycle `Φ = Id_ℝ` with `P = 0`, `μ_n = ν_n = exp n`, and `λ = D = ε = 1` satisfies
`HasRandomMuNuDichotomyOn`, yet fails the unshifted `ν_ℓ^ε` bound at `(ℓ, n) = (0, 1)`. -/
theorem remark4_unshifted_nu_not_equiv :
    let θ : ℤ → Unit → Unit := fun _ _ ↦ (); let hs : IsZActionInvariant θ Set.univ := .univ
    let Φ : ℕ → ℕ → Unit → (ℝ →L[ℝ] ℝ) := fun _ _ _ ↦ ContinuousLinearMap.id ℝ ℝ
    let P : ℕ → ↥(Set.univ : Set Unit) → (ℝ →L[ℝ] ℝ) := fun _ _ ↦ 0
    let c1 : ℕ → ↥(Set.univ : Set Unit) → ℝ := fun _ _ ↦ 1
    HasRandomMuNuDichotomyOn hs Φ discreteExpRate discreteExpRate P c1 c1 c1 ∧
      ¬ (∀ (n ℓ : ℕ) (ω : ↥(Set.univ : Set Unit)), ‖cocycleBack Φ hs P n ℓ ω‖ ≤
        c1 ℓ ω * (discreteExpRate (ℓ + n) / discreteExpRate ℓ) ^ (-c1 ℓ ω) *
          (discreteExpRate ℓ) ^ (c1 ℓ ω)) := by
  intro θ hs Φ P c1
  have hback_id : ∀ n ℓ ω, cocycleBack Φ hs P n ℓ ω = ContinuousLinearMap.id ℝ ℝ := fun n ℓ ω ↦ by
    simpa [cocycleBack_def, Φ, P] using unstableBackOp_smul_id_zero zero_lt_one
  have hbackFrom_id : ∀ n ℓ ω, cocycleBackFrom Φ hs P n ℓ ω = ContinuousLinearMap.id ℝ ℝ :=
    fun n ℓ ω ↦ by simpa [cocycleBackFrom_def, Φ, P] using unstableBackOp_smul_id_zero zero_lt_one
  refine ⟨⟨fun _ _ ↦ IsIdempotentElem.zero, fun _ _ ↦ stronglyMeasurable_const,
    fun _ _ _ ↦ by ext; simp [Φ, P], fun _ _ _ ↦ by simp [Φ, P],
    fun n v ↦ by
      have heq : (fun p : ℕ × ↥(Set.univ : Set Unit) ↦ cocycleBack Φ hs P n p.1 p.2 v) =
          fun _ ↦ v := funext fun p ↦ by simp [hback_id]
      rw [heq]; exact stronglyMeasurable_const,
    IsSkewShiftRV.const hs 1, fun _ _ ↦ zero_lt_one, IsSkewShiftRV.const hs 1,
    fun _ _ ↦ zero_lt_one, IsSkewShiftRV.const hs 1, fun _ _ ↦ zero_lt_one,
    fun n ℓ ω ↦ by
      simp only [Φ, P, ContinuousLinearMap.comp_zero, norm_zero, c1, discreteExpRate_apply]
      positivity,
    fun ℓ n hn ω ↦ by
      rw [hbackFrom_id, ContinuousLinearMap.norm_id]
      have hrhs : c1 ℓ ω * (discreteExpRate ℓ / discreteExpRate (ℓ - n)) ^ (-c1 ℓ ω) *
          (discreteExpRate ℓ) ^ (c1 ℓ ω) = Real.exp ((ℓ : ℝ) - (n : ℝ)) := by
        simp only [c1, discreteExpRate_apply, one_mul, Real.rpow_one, ← Real.exp_sub,
          Real.rpow_neg_one, ← Real.exp_neg, ← Real.exp_add, Nat.cast_sub hn]
        ring_nf
      rw [hrhs]; exact Real.one_le_exp (sub_nonneg.mpr (Nat.cast_le.mpr hn))⟩, fun hunsh ↦ ?_⟩
  have h10 := hunsh 1 0 ⟨(), Set.mem_univ ()⟩
  rw [hback_id, ContinuousLinearMap.norm_id] at h10
  simp only [c1, discreteExpRate_apply, zero_add, Nat.cast_zero, Nat.cast_one,
    Real.exp_zero, div_one, one_mul, Real.one_rpow, mul_one, Real.rpow_neg_one,
    ← Real.exp_neg] at h10
  exact not_lt_of_ge h10 (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Counterexample showing `exp (+λ n + ℓ ε)` in the backward exponential bound is strictly weaker
than a random `(μ, ν)`-dichotomy: on `Ω = Unit` and `X = ℝ` with `Φ(n, ℓ, ω) = exp(-n) Id_ℝ`,
`P = 0`, `μ_n = ν_n = exp n`, and `λ = D = ε = 1`, both `exp(-λ n + ℓ ε)` forward and
`exp(+λ n + ℓ ε)` backward hold, yet `HasRandomMuNuDichotomyOn` fails at `(ℓ, n) = (1, 1)`. -/
theorem example51_sign_typo_counterexample :
    let θ : ℤ → Unit → Unit := fun _ _ ↦ (); let hs : IsZActionInvariant θ Set.univ := .univ
    let Φ : ℕ → ℕ → Unit → (ℝ →L[ℝ] ℝ) :=
      fun n _ _ ↦ Real.exp (-(n : ℝ)) • ContinuousLinearMap.id ℝ ℝ
    let P : ℕ → ↥(Set.univ : Set Unit) → (ℝ →L[ℝ] ℝ) := fun _ _ ↦ 0
    let c1 : ℕ → ↥(Set.univ : Set Unit) → ℝ := fun _ _ ↦ 1
    IsLinearNRDS θ Φ ∧
      (∀ (n ℓ : ℕ) (ω : ↥(Set.univ : Set Unit)), ‖(Φ n ℓ ω.1).comp (P ℓ ω)‖ ≤
        c1 ℓ ω * Real.exp (-c1 ℓ ω * (n : ℝ) + (ℓ : ℝ) * c1 ℓ ω)) ∧
      (∀ (ℓ n : ℕ), n ≤ ℓ → ∀ (ω : ↥(Set.univ : Set Unit)), ‖cocycleBackFrom Φ hs P n ℓ ω‖ ≤
        c1 ℓ ω * Real.exp (c1 ℓ ω * (n : ℝ) + (ℓ : ℝ) * c1 ℓ ω)) ∧
      ¬ HasRandomMuNuDichotomyOn hs Φ discreteExpRate discreteExpRate P c1 c1 c1 := by
  intro θ hs Φ P c1
  have hbackFrom : ∀ n ℓ ω, ‖cocycleBackFrom Φ hs P n ℓ ω‖ = Real.exp (n : ℝ) := fun n ℓ ω ↦ by
    rw [cocycleBackFrom_def]; dsimp only [P, Φ]
    rw [unstableBackOp_smul_id_zero (Real.exp_pos _), ← Real.exp_neg, neg_neg,
      norm_smul_id_real (Real.exp_nonneg _)]
  refine ⟨isLinearNRDS_expNegId,
    fun n ℓ ω ↦ by simp only [P, ContinuousLinearMap.comp_zero, norm_zero, c1]; positivity,
    fun ℓ n _ ω ↦ by
      rw [hbackFrom]; simp only [c1, one_mul, mul_one]
      exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]),
    fun hd ↦ ?_⟩
  have h11 := (exp_muNuDichotomy_bounds hd).2 1 1 le_rfl ⟨(), Set.mem_univ ()⟩
  rw [hbackFrom] at h11
  have h11' : Real.exp (1 : ℝ) ≤ 1 := by simpa [c1] using h11
  exact not_lt_of_ge h11' (Real.one_lt_exp_iff.mpr zero_lt_one)

end Papers.arxiv_2410_13697
