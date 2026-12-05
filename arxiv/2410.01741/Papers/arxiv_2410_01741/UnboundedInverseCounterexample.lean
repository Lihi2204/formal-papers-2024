module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwei Wu, Xun Li, Qingxin Meng,
   "Discrete-Time LQ Stochastic Two-Person Nonzero-Sum Difference Games with Random
   Coefficients: Open-Loop Nash Equilibrium", arXiv:2410.01741,
   https://arxiv.org/abs/2410.01741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_01741/README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2410_01741.RiccatiEquations

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexample to Sufficiency Without Bounded Invertibility of the Riccati Control Operator

This module formalizes the infinite-probability-space counterexample to Theorem 4.4 (`thm:4.4`,
lines 941–959) of Yiwei Wu, Xun Li, and Qingxin Meng, *Discrete-Time LQ Stochastic Two-Person
Non-zero-Sum Difference Games with Random Coefficients: Open-Loop Nash Equilibrium*
(`arXiv:2410.01741`, compiled source
`Manuscript-Modified-Version20250620.tex`), under standard Lean
axioms.

Theorem 4.4 states that if the coupled non-symmetric Riccati difference equation (`eq:4.34`) and
offset backward stochastic difference equation (`eq:4.35`) admit adapted solutions
$T \in L^\infty_{\mathbb{F}}(\overline{\mathcal{T}}; \mathbb{R}^{2n \times n})$ and
$\phi \in L^2_{\mathbb{F}}(\overline{\mathcal{T}}; \mathbb{R}^{2n})$, then the feedback law
$\pi_k = -\Upsilon(T_{k+1})^{-1}(\Gamma(T_{k+1})x_k + \Phi(T_{k+1}, \phi_{k+1}))$ (`eq:4.36`)
defines an admissible open-loop Nash equilibrium in $\mathcal{U} \times \mathcal{V}$, without
assuming essential boundedness of $\Upsilon(T_{k+1})^{-1}$.

We construct a two-step stochastic linear-quadratic game (`N = 2, n = 2, m = 1, l = 1`) on the
countable probability space $\Omega = (\mathbb{N} \times \mathrm{Bool}) \times \mathrm{Bool}$
satisfying every standing hypothesis of the paper:
- Exact noise-generated filtration $\mathcal{F}_{-1} = \bot$, $\mathcal{F}_0 = \sigma(\omega_0)$,
  $\mathcal{F}_1 = \sigma(\omega_0, \omega_1)$ (`unboundedInvFiltration_eq_generated`);
- Full martingale-difference fourth-moment noise (`MartingaleDiffNoise` and `UnitCondVarNoise`);
- Assumptions 2.1, 2.2, and 2.3 (`AdmissibleStateCoeffs`, `AdmissibleCostCoeffs`,
  `UniformConvexity`);
- Pointwise everywhere solutions $T \in L^\infty_{\mathbb{F}}$ of (`eq:4.34`) and
  $\phi \in L^2_{\mathbb{F}}$ of (`eq:4.35`) (`unboundedInvT_solves_riccati`,
  `unboundedInvPhi_solves_offset`);
- Pointwise everywhere invertibility of $\Upsilon(T_{k+1})$ (`unboundedInvT_upsilon_isUnit`,
  `unboundedInvT_upsilon_ae_isUnit`);

yet $\Upsilon(T_2)^{-1} \notin L^\infty$ (`unboundedInv_not_hasBoundedInvUpsilon`) and the
resulting feedback control fails $L^2$-admissibility (`unboundedInv_feedbackControl_not_memLp`,
`unboundedInv_feedbackU_not_admissible`).

## Main declarations

- `Papers.arxiv_2410_01741.unboundedInvMeasure`
- `Papers.arxiv_2410_01741.scaleSeq`, `Papers.arxiv_2410_01741.unboundedInvNoise`,
  `Papers.arxiv_2410_01741.unboundedInvFiltration`,
  `Papers.arxiv_2410_01741.unboundedInvFiltration_eq_generated`
- `Papers.arxiv_2410_01741.tSeq`, `Papers.arxiv_2410_01741.unboundedInvGame`,
  `Papers.arxiv_2410_01741.unboundedInvT`, `Papers.arxiv_2410_01741.unboundedInvPhi`
- `Papers.arxiv_2410_01741.unboundedInvGame_martingaleDiffNoise`,
  `Papers.arxiv_2410_01741.unboundedInvGame_admissibleStateCoeffs`,
  `Papers.arxiv_2410_01741.unboundedInvGame_admissibleCostCoeffs`,
  `Papers.arxiv_2410_01741.unboundedInvGame_uniformConvexity`
- `Papers.arxiv_2410_01741.unboundedInvT_bounded`,
  `Papers.arxiv_2410_01741.unboundedInvPhi_admissible`,
  `Papers.arxiv_2410_01741.unboundedInvT_solves_riccati`,
  `Papers.arxiv_2410_01741.unboundedInvPhi_solves_offset`,
  `Papers.arxiv_2410_01741.unboundedInvT_upsilon_isUnit`,
  `Papers.arxiv_2410_01741.unboundedInvT_upsilon_ae_isUnit`
- `Papers.arxiv_2410_01741.unboundedInv_not_hasBoundedInvUpsilon`,
  `Papers.arxiv_2410_01741.unboundedInv_feedbackControl_not_memLp`,
  `Papers.arxiv_2410_01741.unboundedInv_feedbackU_not_admissible`,
  `Papers.arxiv_2410_01741.unboundedInv_riccati_counterexample`

## Source correspondence

- `Manuscript-Modified-Version20250620.tex`:
  - `\label{thm:4.4}`, `\label{eq:4.36}`:
    `unboundedInvT_solves_riccati`, `unboundedInvPhi_solves_offset`,
    `unboundedInv_not_hasBoundedInvUpsilon`, `unboundedInv_feedbackU_not_admissible`,
    `unboundedInv_riccati_counterexample`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2410_01741

open ProbabilityTheory (fairBoolMeasure fairBoolMeasure_def geometricMeasure
  geometricMeasure_singleton integral_geometricMeasure integral_rademacherBool rademacherBool
  rademacherBool_false rademacherBool_true)
open scoped ProbabilityTheory

/-! ### Section 1: Geometric-Rademacher product probability space -/

/-- Product probability measure on `(ℕ × Bool) × Bool` combining one geometric index with parameter
`1 / 2` and two independent Rademacher fair coins. -/
noncomputable def unboundedInvMeasure : Measure ((ℕ × Bool) × Bool) :=
  ((geometricMeasure ⟨1 / 2, by norm_num, by norm_num⟩).prod fairBoolMeasure).prod
    fairBoolMeasure

/-- Definitional unfolding of `unboundedInvMeasure`. -/
theorem unboundedInvMeasure_def :
    unboundedInvMeasure =
      ((geometricMeasure ⟨1 / 2, by norm_num, by norm_num⟩).prod fairBoolMeasure).prod
        fairBoolMeasure := by
  rfl

/-- `unboundedInvMeasure` is a probability measure on `(ℕ × Bool) × Bool`. -/
instance isProbabilityMeasure_unboundedInvMeasure :
    IsProbabilityMeasure unboundedInvMeasure := by
  rw [unboundedInvMeasure_def]
  infer_instance

private theorem fairBoolMeasure_singleton (b : Bool) :
    fairBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fairBoolMeasure_def, smul_apply, add_apply, smul_eq_mul]
  cases b <;> simp [Measure.dirac_apply']

/-- Exact singleton mass `2^{-(j+3)}` under `unboundedInvMeasure`. -/
theorem unboundedInvMeasure_singleton (ω : (ℕ × Bool) × Bool) :
    unboundedInvMeasure {ω} = (2 : ℝ≥0∞)⁻¹ ^ (ω.1.1 + 3) := by
  have hp : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 := by
    simp [Subtype.ext_iff]
  have hgeom : geometricMeasure ⟨1 / 2, by norm_num, by norm_num⟩ {ω.1.1} =
      (2 : ℝ≥0∞)⁻¹ ^ (ω.1.1 + 1) := by
    rw [geometricMeasure_singleton hp]
    have hval : (1 - ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)) ^ ω.1.1 *
        ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) =
        (2 : ℝ)⁻¹ ^ (ω.1.1 + 1) := by
      norm_num [pow_succ]
    rw [hval, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have hset : ({ω} : Set ((ℕ × Bool) × Bool)) = ({ω.1.1} ×ˢ {ω.1.2}) ×ˢ {ω.2} := by
    ext ⟨⟨k, b₁⟩, b₂⟩
    simp [Prod.ext_iff, and_assoc]
  rw [unboundedInvMeasure_def, hset, Measure.prod_prod, Measure.prod_prod,
    hgeom, fairBoolMeasure_singleton, fairBoolMeasure_singleton]
  ring

/-! ### Section 2: Driving noise and exact noise-generated filtration -/

/-- Strictly increasing positive scaling sequence `scaleSeq j = √(4/3 - (1/2) 2⁻ʲ)` normalized so
that `𝔼[ω₀²] = 1`. -/
noncomputable def scaleSeq (j : ℕ) : ℝ :=
  Real.sqrt (4 / 3 - (1 / 2) * (2 : ℝ)⁻¹ ^ j)

/-- Definitional unfolding of `scaleSeq`. -/
theorem scaleSeq_def (j : ℕ) :
    scaleSeq j = Real.sqrt (4 / 3 - (1 / 2) * (2 : ℝ)⁻¹ ^ j) := by
  rfl

private theorem scaleSeq_radicand_bounds (j : ℕ) :
    5 / 6 ≤ 4 / 3 - (1 / 2) * (2 : ℝ)⁻¹ ^ j ∧ 4 / 3 - (1 / 2) * (2 : ℝ)⁻¹ ^ j ≤ 4 / 3 := by
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ j := by positivity
  have hle_one : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Every term of `scaleSeq` is strictly positive. -/
theorem scaleSeq_pos (j : ℕ) : 0 < scaleSeq j := by
  rw [scaleSeq_def]
  exact Real.sqrt_pos.mpr (by linarith [(scaleSeq_radicand_bounds j).1])

/-- Every term of `scaleSeq` is bounded above by `2`. -/
theorem scaleSeq_le_two (j : ℕ) : scaleSeq j ≤ 2 := by
  rw [scaleSeq_def]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [(scaleSeq_radicand_bounds j).2]⟩

/-- Squared scaling identity `(scaleSeq j)² = 4 / 3 - (1 / 2) * 2⁻ʲ`. -/
@[simp]
theorem scaleSeq_sq (j : ℕ) : (scaleSeq j) ^ 2 = 4 / 3 - (1 / 2) * (2 : ℝ)⁻¹ ^ j := by
  rw [scaleSeq_def]
  exact Real.sq_sqrt (by linarith [(scaleSeq_radicand_bounds j).1])

/-- `scaleSeq` is injective on `ℕ`. -/
theorem scaleSeq_injective : Function.Injective scaleSeq := by
  intro i j hij
  have hsq : (scaleSeq i) ^ 2 = (scaleSeq j) ^ 2 := by rw [hij]
  rw [scaleSeq_sq, scaleSeq_sq] at hsq
  have hpow : (2 : ℝ)⁻¹ ^ i = (2 : ℝ)⁻¹ ^ j := by linarith
  exact pow_right_injective₀ (by norm_num) (by norm_num) hpow

private theorem tsum_geom_scaleSeq_sq :
    (∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * (scaleSeq j) ^ 2) = 1 := by
  have h1 : HasSum (fun j : ℕ ↦ (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ j) (4 / 3) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (2 / 3)
    norm_num at hg
    exact hg
  have h2 : HasSum (fun j : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j) (1 / 3) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 4)
    norm_num at hg
    exact hg
  have hdiff : HasSum (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1) * (scaleSeq j) ^ 2) 1 := by
    have hsub := h1.sub h2
    norm_num at hsub
    refine hsub.congr_fun fun j ↦ ?_
    rw [scaleSeq_sq]
    have h2inv : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    have h4 : (1 / 4 : ℝ) ^ j = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j := by
      rw [← mul_pow]
      norm_num
    rw [h2inv, h4, pow_succ]
    ring
  exact hdiff.tsum_eq

/-- Two-step scalar driving noise process `ω₀ = ± scaleSeq j`, `ω₁ = ± 1`. -/
noncomputable def unboundedInvNoise (k : Fin 2) (ω : (ℕ × Bool) × Bool) : ℝ :=
  if k = 0 then rademacherBool ω.1.2 * scaleSeq ω.1.1 else rademacherBool ω.2

/-- Definitional unfolding of `unboundedInvNoise`. -/
theorem unboundedInvNoise_def (k : Fin 2) (ω : (ℕ × Bool) × Bool) :
    unboundedInvNoise k ω =
      if k = 0 then rademacherBool ω.1.2 * scaleSeq ω.1.1 else rademacherBool ω.2 := by
  rfl

/-- Initial noise step `ω₀` of `unboundedInvNoise`. -/
@[simp]
theorem unboundedInvNoise_zero (ω : (ℕ × Bool) × Bool) :
    unboundedInvNoise 0 ω = rademacherBool ω.1.2 * scaleSeq ω.1.1 := by
  rfl

/-- Second noise step `ω₁` of `unboundedInvNoise`. -/
@[simp]
theorem unboundedInvNoise_one (ω : (ℕ × Bool) × Bool) :
    unboundedInvNoise 1 ω = rademacherBool ω.2 := by
  rfl

/-- Exact filtration generated by `unboundedInvNoise`: `ℱ 0 = ⊥`, `ℱ 1 = σ(Prod.fst)`, `ℱ 2 = ⊤`.
-/
def unboundedInvFiltration :
    Filtration (Fin 3) (inferInstance : MeasurableSpace ((ℕ × Bool) × Bool)) where
  seq k :=
    if k = 0 then ⊥
    else if k = 1 then MeasurableSpace.comap Prod.fst inferInstance
    else ⊤
  mono' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  le' := by
    intro i
    fin_cases i
    · exact bot_le
    · exact measurable_fst.comap_le
    · exact fun _ _ ↦ MeasurableSet.of_discrete

/-- Initial σ-algebra `ℱ_{-1} = ⊥` of `unboundedInvFiltration`. -/
@[simp]
theorem unboundedInvFiltration_zero : unboundedInvFiltration 0 = ⊥ := by
  rfl

/-- Intermediate σ-algebra `ℱ_0 = σ(Prod.fst)` of `unboundedInvFiltration`. -/
@[simp]
theorem unboundedInvFiltration_one :
    unboundedInvFiltration 1 = MeasurableSpace.comap Prod.fst inferInstance := by
  rfl

/-- Terminal σ-algebra `ℱ_1 = ⊤` of `unboundedInvFiltration`. -/
@[simp]
theorem unboundedInvFiltration_two : unboundedInvFiltration 2 = ⊤ := by
  rfl

private theorem comap_eq_of_injective {α β : Type*} [Countable α]
    [mα : MeasurableSpace α] [DiscreteMeasurableSpace α]
    [mβ : MeasurableSpace β] [MeasurableSingletonClass β]
    {f : α → β} (hf : Function.Injective f) :
    MeasurableSpace.comap f mβ = mα := by
  refine le_antisymm Measurable.of_discrete.comap_le fun s _ ↦ ?_
  rw [← Set.biUnion_of_singleton s]
  refine MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ ?_
  exact ⟨{f x}, measurableSet_singleton (f x), by ext y; simp [hf.eq_iff]⟩

private noncomputable def noise0FirstFactor (p : ℕ × Bool) : ℝ :=
  rademacherBool p.2 * scaleSeq p.1

private theorem noise0FirstFactor_injective : Function.Injective noise0FirstFactor := by
  intro ⟨i, b₁⟩ ⟨j, b₂⟩ h
  simp only [noise0FirstFactor] at h
  have hb : b₁ = b₂ := by
    have hi := scaleSeq_pos i
    have hj := scaleSeq_pos j
    cases b₁ <;> cases b₂ <;> simp_all <;> linarith
  subst hb
  have hr : rademacherBool b₁ ≠ 0 := by cases b₁ <;> norm_num
  exact Prod.ext (scaleSeq_injective (mul_left_cancel₀ hr h)) rfl

/-- `unboundedInvFiltration` coincides at every step with the exact σ-algebra generated by the
driving noise variables observed so far (`ℱ 0 = ⊥`, `ℱ 1 = σ(ω₀)`, `ℱ 2 = σ(ω₀, ω₁)`). -/
theorem unboundedInvFiltration_eq_generated :
    unboundedInvFiltration 0 = ⊥ ∧
    unboundedInvFiltration 1 = MeasurableSpace.comap (unboundedInvNoise 0) inferInstance ∧
    unboundedInvFiltration 2 =
      MeasurableSpace.comap (fun ω (j : Fin 2) ↦ unboundedInvNoise j ω) inferInstance := by
  refine ⟨rfl, ?_, ?_⟩
  · have hcomp : unboundedInvNoise 0 = noise0FirstFactor ∘ Prod.fst := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp, comap_eq_of_injective noise0FirstFactor_injective,
      unboundedInvFiltration_one]
  · have hinj : Function.Injective (fun ω (j : Fin 2) ↦ unboundedInvNoise j ω) := by
      intro ω ω' h
      have h0 : noise0FirstFactor ω.1 = noise0FirstFactor ω'.1 := congr_fun h 0
      have h1 : rademacherBool ω.2 = rademacherBool ω'.2 := congr_fun h 1
      have hb : ω.2 = ω'.2 := by
        cases hω : ω.2 <;> cases hω' : ω'.2
        · rfl
        · rw [hω, hω'] at h1; norm_num at h1
        · rw [hω, hω'] at h1; norm_num at h1
        · rfl
      exact Prod.ext (noise0FirstFactor_injective h0) hb
    rw [comap_eq_of_injective hinj, unboundedInvFiltration_two]
    exact le_antisymm (fun _ _ ↦ MeasurableSet.of_discrete) le_top

/-! ### Section 3: Game definition and standing assumptions -/

/-- Terminal weight sequence `tSeq j = 2 - 2⁻ʲ` approaching `2` from below. -/
noncomputable def tSeq (j : ℕ) : ℝ :=
  2 - (2 : ℝ)⁻¹ ^ j

/-- Definitional unfolding of `tSeq`. -/
theorem tSeq_def (j : ℕ) : tSeq j = 2 - (2 : ℝ)⁻¹ ^ j := by
  rfl

/-- Every term of `tSeq` satisfies `1 ≤ tSeq j < 2`. -/
theorem tSeq_bounds (j : ℕ) : 1 ≤ tSeq j ∧ tSeq j < 2 := by
  rw [tSeq_def]
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
  have hle : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private noncomputable def unboundedTermG (p : ℕ × Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, tSeq p.1; tSeq p.1, (tSeq p.1) ^ 2]

private noncomputable def unboundedTermH (p : ℕ × Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(tSeq p.1) ^ 2, tSeq p.1; tSeq p.1, 1]

/-- Two-step stochastic linear-quadratic nonzero-sum difference game (`N = 2, n = 2, m = l = 1`)
whose terminal state weights induce a pointwise invertible Riccati control operator with unbounded
inverse. -/
noncomputable def unboundedInvGame :
    LinearQuadraticGame ((ℕ × Bool) × Bool) inferInstance 2 2 1 1 where
  filtration := unboundedInvFiltration
  noise := unboundedInvNoise
  A := 0
  B k _ := if k = 0 then 0 else !![1; 0]
  C k _ := if k = 0 then 0 else !![0; 1]
  D := 0
  E := 0
  F := 0
  b := 0
  σ := 0
  Q := 0
  L := 0
  R _ _ := 1
  G_N ω := unboundedTermG ω.1
  g_N _ := ![1, 0]
  q := 0
  ρ := 0
  P := 0
  M := 0
  S _ _ := 1
  H_N ω := unboundedTermH ω.1
  h_N := 0
  p := 0
  θ := 0

private theorem memLp_of_bounded_discrete {p : ℝ≥0∞} {f : ((ℕ × Bool) × Bool) → ℝ}
    {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C) : MemLp f p unboundedInvMeasure :=
  (memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)).mono_exponent le_top

private theorem norm_unboundedInvNoise_zero_le (ω : (ℕ × Bool) × Bool) :
    ‖unboundedInvNoise 0 ω‖ ≤ 2 := by
  rw [unboundedInvNoise_zero, Real.norm_eq_abs, abs_mul,
    abs_of_pos (scaleSeq_pos ω.1.1)]
  have hr : |rademacherBool ω.1.2| = 1 := by cases ω.1.2 <;> norm_num
  rw [hr, one_mul]
  exact scaleSeq_le_two ω.1.1

private theorem norm_unboundedInvNoise_one_le (ω : (ℕ × Bool) × Bool) :
    ‖unboundedInvNoise 1 ω‖ ≤ 1 := by
  rw [unboundedInvNoise_one, Real.norm_eq_abs]
  cases ω.2 <;> norm_num

/-- `unboundedInvGame` satisfies the full martingale-difference fourth-moment noise assumption
`MartingaleDiffNoise`. -/
theorem unboundedInvGame_martingaleDiffNoise :
    MartingaleDiffNoise unboundedInvMeasure unboundedInvGame := by
  rw [martingaleDiffNoise_iff]
  intro k
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · refine ⟨?_, ?_, ?_, memLp_of_bounded_discrete norm_unboundedInvNoise_zero_le⟩
    · exact (Measurable.of_discrete (f := noise0FirstFactor)).stronglyMeasurable.comp_measurable
        (measurable_iff_comap_le.mpr le_rfl)
    · have hfilt0 : unboundedInvGame.filtration (0 : Fin 2).castSucc = ⊥ := rfl
      have hnoise0 : unboundedInvGame.noise 0 = unboundedInvNoise 0 := rfl
      rw [hfilt0, hnoise0, condExp_bot]
      refine Filter.EventuallyEq.of_eq (funext fun _ ↦ ?_)
      simp only [Pi.zero_apply]
      have heq : unboundedInvNoise 0 = fun z : (ℕ × Bool) × Bool ↦
          noise0FirstFactor z.1 * (1 : Bool → ℝ) z.2 := by
        ext z; simp [noise0FirstFactor]
      rw [heq, unboundedInvMeasure_def, integral_prod_mul]
      have hprod1 : ∫ x : ℕ × Bool, noise0FirstFactor x ∂
          (geometricMeasure ⟨1 / 2, by norm_num, by norm_num⟩).prod fairBoolMeasure =
          (∫ j : ℕ, scaleSeq j ∂geometricMeasure ⟨1 / 2, by norm_num, by norm_num⟩) *
            (∫ b : Bool, rademacherBool b ∂fairBoolMeasure) := by
        have hmul : noise0FirstFactor =
            fun x : ℕ × Bool ↦ scaleSeq x.1 * rademacherBool x.2 := by
          ext x; simp [noise0FirstFactor, mul_comm]
        rw [hmul, integral_prod_mul]
      rw [hprod1, integral_rademacherBool, mul_zero, zero_mul]
    · rw [hasUnitCondVar_iff]
      refine ⟨memLp_of_bounded_discrete norm_unboundedInvNoise_zero_le, ?_⟩
      have hfilt0 : unboundedInvGame.filtration (0 : Fin 2).castSucc = ⊥ := rfl
      have hnoise0 : unboundedInvGame.noise 0 = unboundedInvNoise 0 := rfl
      rw [hfilt0, hnoise0, condExp_bot]
      refine Filter.EventuallyEq.of_eq (funext fun _ ↦ ?_)
      simp only [Pi.one_apply]
      let f₁ : ℕ × Bool → ℝ := fun p ↦ (scaleSeq p.1) ^ 2 * (1 : Bool → ℝ) p.2
      have hsq : (fun ω : (ℕ × Bool) × Bool ↦ (unboundedInvNoise 0 ω) ^ 2) =
          fun ω ↦ f₁ ω.1 * (1 : Bool → ℝ) ω.2 := by
        ext ω
        cases h : ω.1.2 <;> simp [f₁, unboundedInvNoise_zero, h]
      rw [hsq, unboundedInvMeasure_def, integral_prod_mul]
      have hf₁ : ∫ p : ℕ × Bool, f₁ p ∂
          (geometricMeasure ⟨1 / 2, by norm_num, by norm_num⟩).prod fairBoolMeasure =
          (∫ j : ℕ, (scaleSeq j) ^ 2 ∂geometricMeasure ⟨1 / 2, by norm_num, by norm_num⟩) *
            (∫ b : Bool, (1 : Bool → ℝ) b ∂fairBoolMeasure) :=
        integral_prod_mul (fun j : ℕ ↦ (scaleSeq j) ^ 2) (1 : Bool → ℝ)
      rw [hf₁]
      simp only [Pi.one_apply, integral_const, probReal_univ, one_smul, mul_one]
      have hp : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 := by
        simp [Subtype.ext_iff]
      rw [integral_geometricMeasure hp]
      have hsum : (fun j : ℕ ↦
          ((1 - ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)) ^ j *
            ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)) • (scaleSeq j) ^ 2) =
          fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1) * (scaleSeq j) ^ 2 := by
        ext j
        simp only [smul_eq_mul]
        norm_num [pow_succ]
      rw [hsum, tsum_geom_scaleSeq_sq]
  · refine ⟨?_, ?_, ?_, memLp_of_bounded_discrete norm_unboundedInvNoise_one_le⟩
    · have hm2 : unboundedInvGame.filtration (1 : Fin 2).succ =
          (inferInstance : MeasurableSpace ((ℕ × Bool) × Bool)) :=
        (le_antisymm le_top (fun _ _ ↦ MeasurableSet.of_discrete)).symm
      rw [hm2]
      exact Measurable.of_discrete.stronglyMeasurable
    · symm
      refine ae_eq_condExp_of_forall_setIntegral_eq (unboundedInvFiltration.le 1)
        ((memLp_of_bounded_discrete (p := 1) norm_unboundedInvNoise_one_le).integrable le_rfl)
        (fun _ _ _ ↦ integrableOn_zero) ?_ aestronglyMeasurable_zero
      rintro s ⟨A, _, rfl⟩ _
      have hs : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Bool) := by ext z; simp
      have hmul : unboundedInvGame.noise 1 =
          fun z : (ℕ × Bool) × Bool ↦ (1 : (ℕ × Bool) → ℝ) z.1 * rademacherBool z.2 := by
        ext z; simp [unboundedInvGame]
      simp only [Pi.zero_apply, integral_zero]
      rw [hs, hmul, unboundedInvMeasure_def, setIntegral_prod_mul,
        Measure.restrict_univ, integral_rademacherBool, mul_zero]
    · rw [hasUnitCondVar_iff]
      refine ⟨memLp_of_bounded_discrete norm_unboundedInvNoise_one_le, ?_⟩
      have hsq : (fun ω : (ℕ × Bool) × Bool ↦ (unboundedInvGame.noise 1 ω) ^ 2) = 1 := by
        ext ω; cases h : ω.2 <;> simp [unboundedInvGame, h]
      rw [hsq]
      exact Filter.EventuallyEq.of_eq (condExp_const (unboundedInvFiltration.le 1) (1 : ℝ))

/-- `unboundedInvGame` satisfies `UnitCondVarNoise`. -/
theorem unboundedInvGame_unitCondVarNoise :
    UnitCondVarNoise unboundedInvMeasure unboundedInvGame :=
  unboundedInvGame_martingaleDiffNoise.unitCondVarNoise

/-- `unboundedInvGame` has adapted state equation coefficients in `L∞` and `L²`
(`AdmissibleStateCoeffs`). -/
theorem unboundedInvGame_admissibleStateCoeffs :
    AdmissibleStateCoeffs unboundedInvMeasure unboundedInvGame := by
  rw [admissibleStateCoeffs_iff]
  intro k
  refine ⟨⟨stronglyMeasurable_const, MemLp.zero⟩,
    ⟨stronglyMeasurable_const, MemLp.zero⟩,
    ⟨stronglyMeasurable_const, memLp_top_const _⟩,
    ⟨stronglyMeasurable_const, MemLp.zero⟩,
    ⟨stronglyMeasurable_const, memLp_top_const _⟩,
    ⟨stronglyMeasurable_const, MemLp.zero⟩,
    ⟨stronglyMeasurable_const, MemLp.zero⟩,
    ⟨stronglyMeasurable_const, MemLp.zero⟩⟩

private theorem stronglyMeasurable_unboundedTermG_fst :
    StronglyMeasurable[unboundedInvFiltration 1] (fun ω : (ℕ × Bool) × Bool ↦
      unboundedTermG ω.1) := by
  rw [stronglyMeasurable_matrix_iff]
  intro i j
  exact (Measurable.of_discrete (f := fun p : ℕ × Bool ↦
    unboundedTermG p i j)).stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)

private theorem stronglyMeasurable_unboundedTermH_fst :
    StronglyMeasurable[unboundedInvFiltration 1] (fun ω : (ℕ × Bool) × Bool ↦
      unboundedTermH ω.1) := by
  rw [stronglyMeasurable_matrix_iff]
  intro i j
  exact (Measurable.of_discrete (f := fun p : ℕ × Bool ↦
    unboundedTermH p i j)).stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)

private theorem memLp_top_unboundedTermG :
    MemLp (fun ω : (ℕ × Bool) × Bool ↦ unboundedTermG ω.1) ∞ unboundedInvMeasure := by
  rw [memLp_matrix_iff]
  intro i j
  refine memLp_of_bounded_discrete (C := 4) fun ω ↦ ?_
  have ⟨h1, h2⟩ := tSeq_bounds ω.1.1
  fin_cases i <;> fin_cases j <;> dsimp [unboundedTermG]
  · norm_num
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith

private theorem memLp_top_unboundedTermH :
    MemLp (fun ω : (ℕ × Bool) × Bool ↦ unboundedTermH ω.1) ∞ unboundedInvMeasure := by
  rw [memLp_matrix_iff]
  intro i j
  refine memLp_of_bounded_discrete (C := 4) fun ω ↦ ?_
  have ⟨h1, h2⟩ := tSeq_bounds ω.1.1
  fin_cases i <;> fin_cases j <;> dsimp [unboundedTermH]
  · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · norm_num

/-- `unboundedInvGame` has symmetric adapted cost coefficients in `L∞` and `L²`
(`AdmissibleCostCoeffs`). -/
theorem unboundedInvGame_admissibleCostCoeffs :
    AdmissibleCostCoeffs unboundedInvMeasure unboundedInvGame := by
  rw [admissibleCostCoeffs_iff]
  have hle12 : unboundedInvFiltration 1 ≤ unboundedInvFiltration (Fin.last 2) :=
    unboundedInvFiltration.mono (by decide)
  refine ⟨⟨stronglyMeasurable_unboundedTermG_fst.mono hle12, memLp_top_unboundedTermG, ?_⟩,
    ⟨stronglyMeasurable_unboundedTermH_fst.mono hle12, memLp_top_unboundedTermH, ?_⟩,
    ⟨stronglyMeasurable_const, memLp_const _⟩,
    ⟨stronglyMeasurable_const, MemLp.zero⟩,
    fun k ↦ ?_⟩
  · intro ω
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unboundedInvGame, unboundedTermG]
  · intro ω
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unboundedInvGame, unboundedTermH]
  · refine ⟨⟨stronglyMeasurable_const, MemLp.zero, fun _ ↦ Matrix.transpose_zero⟩,
      ⟨stronglyMeasurable_const, MemLp.zero, fun _ ↦ Matrix.transpose_zero⟩,
      ⟨stronglyMeasurable_const, MemLp.zero⟩,
      ⟨stronglyMeasurable_const, MemLp.zero⟩,
      ⟨stronglyMeasurable_const, memLp_top_const _, fun _ ↦ Matrix.transpose_one⟩,
      ⟨stronglyMeasurable_const, memLp_top_const _, fun _ ↦ Matrix.transpose_one⟩,
      ⟨stronglyMeasurable_const, MemLp.zero⟩,
      ⟨stronglyMeasurable_const, MemLp.zero⟩,
      ⟨stronglyMeasurable_const, MemLp.zero⟩,
      ⟨stronglyMeasurable_const, MemLp.zero⟩⟩

/-- `unboundedInvGame` satisfies the uniform convexity condition `UniformConvexity`. -/
theorem unboundedInvGame_uniformConvexity : UniformConvexity unboundedInvGame := by
  rw [uniformConvexity_iff]
  refine ⟨1, one_pos, fun ω ↦ ⟨?_, ?_⟩, fun k ω ↦ ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [unboundedInvGame, unboundedTermG],
      fun x ↦ ?_⟩
    have hquad : star x ⬝ᵥ (unboundedInvGame.G_N ω *ᵥ x) = (x 0 + tSeq ω.1.1 * x 1) ^ 2 := by
      simp only [unboundedInvGame, unboundedTermG, star_trivial, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    exact sq_nonneg _
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [unboundedInvGame, unboundedTermH],
      fun x ↦ ?_⟩
    have hquad : star x ⬝ᵥ (unboundedInvGame.H_N ω *ᵥ x) = (tSeq ω.1.1 * x 0 + x 1) ^ 2 := by
      simp only [unboundedInvGame, unboundedTermH, star_trivial, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    exact sq_nonneg _
  · simp [unboundedInvGame, Matrix.PosSemidef.zero]

/-! ### Section 4: Pointwise Riccati & offset solutions and failure of control admissibility -/

/-- Candidate Riccati matrix process `unboundedInvT`: zero at steps `0, 1` and terminal weight
matrix at step `2`. -/
noncomputable def unboundedInvT (k : Fin 3) (ω : (ℕ × Bool) × Bool) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ :=
  if k = 2 then termWeightMat unboundedInvGame ω else 0

/-- Definitional unfolding of `unboundedInvT`. -/
theorem unboundedInvT_def (k : Fin 3) (ω : (ℕ × Bool) × Bool) :
    unboundedInvT k ω = if k = 2 then termWeightMat unboundedInvGame ω else 0 := by
  rfl

/-- Value of `unboundedInvT` at step `0`. -/
@[simp]
theorem unboundedInvT_zero (ω : (ℕ × Bool) × Bool) : unboundedInvT 0 ω = 0 := by rfl

/-- Value of `unboundedInvT` at step `1`. -/
@[simp]
theorem unboundedInvT_one (ω : (ℕ × Bool) × Bool) : unboundedInvT 1 ω = 0 := by rfl

/-- Terminal value of `unboundedInvT` at step `2`. -/
@[simp]
theorem unboundedInvT_two (ω : (ℕ × Bool) × Bool) :
    unboundedInvT 2 ω = termWeightMat unboundedInvGame ω := by rfl

/-- Candidate Riccati offset process `unboundedInvPhi`: zero at `k = 0, 1` and terminal linear
weight vector at `k = 2`. -/
noncomputable def unboundedInvPhi (k : Fin 3) (ω : (ℕ × Bool) × Bool) : Fin 2 ⊕ Fin 2 → ℝ :=
  if k = 2 then termWeightVec unboundedInvGame ω else 0

/-- Definitional unfolding of `unboundedInvPhi`. -/
theorem unboundedInvPhi_def (k : Fin 3) (ω : (ℕ × Bool) × Bool) :
    unboundedInvPhi k ω = if k = 2 then termWeightVec unboundedInvGame ω else 0 := by
  rfl

/-- Value of `unboundedInvPhi` at step `0`. -/
@[simp]
theorem unboundedInvPhi_zero (ω : (ℕ × Bool) × Bool) : unboundedInvPhi 0 ω = 0 := by rfl

/-- Value of `unboundedInvPhi` at step `1`. -/
@[simp]
theorem unboundedInvPhi_one (ω : (ℕ × Bool) × Bool) : unboundedInvPhi 1 ω = 0 := by rfl

/-- Terminal value of `unboundedInvPhi` at step `2`. -/
@[simp]
theorem unboundedInvPhi_two (ω : (ℕ × Bool) × Bool) :
    unboundedInvPhi 2 ω = termWeightVec unboundedInvGame ω := by rfl

/-- `unboundedInvT` belongs to $L^\infty_{\mathbb{F}}(\overline{\mathcal{T}};
\mathbb{R}^{4 \times 2})$. -/
theorem unboundedInvT_bounded :
    IsBoundedStateMatrix unboundedInvGame.filtration unboundedInvMeasure unboundedInvT := by
  rw [isBoundedStateMatrix_iff]
  intro k
  fin_cases k
  · exact ⟨stronglyMeasurable_const, MemLp.zero⟩
  · exact ⟨stronglyMeasurable_const, MemLp.zero⟩
  · exact ⟨stronglyMeasurable_termWeightMat unboundedInvGame_admissibleCostCoeffs,
      memLp_top_termWeightMat unboundedInvGame_admissibleCostCoeffs⟩

/-- `unboundedInvPhi` belongs to $L^2_{\mathbb{F}}(\overline{\mathcal{T}}; \mathbb{R}^4)$. -/
theorem unboundedInvPhi_admissible :
    IsAdmissibleState unboundedInvGame.filtration unboundedInvMeasure unboundedInvPhi := by
  rw [isAdmissibleState_iff]
  intro k
  fin_cases k
  · exact ⟨stronglyMeasurable_const, MemLp.zero⟩
  · exact ⟨stronglyMeasurable_const, MemLp.zero⟩
  · exact ⟨stronglyMeasurable_termWeightVec unboundedInvGame_admissibleCostCoeffs,
      memLp_two_termWeightVec unboundedInvGame_admissibleCostCoeffs⟩

private theorem riccatiDelta_unboundedInv (k : Fin 2) (ω : (ℕ × Bool) × Bool) :
    riccatiDelta unboundedInvGame unboundedInvMeasure unboundedInvT k ω = 0 := by
  ext (i | i) j <;>
    simp [riccatiDelta_def, lambda5_def, tildeA_def, tildeD_def, unboundedInvGame] <;> rfl

private theorem riccatiScriptL_unboundedInv (k : Fin 2) (ω : (ℕ × Bool) × Bool) :
    riccatiScriptL unboundedInvGame unboundedInvMeasure unboundedInvT k ω = 0 := by
  ext (i | i) (j | j) <;>
    simp [riccatiScriptL_def, lambda6_def, tildeA_def, tildeD_def, unboundedInvGame]

private theorem riccatiGamma_unboundedInv (k : Fin 2) (ω : (ℕ × Bool) × Bool) :
    riccatiGamma unboundedInvGame unboundedInvMeasure unboundedInvT k ω = 0 := by
  ext (i | i) j <;>
    simp [riccatiGamma_def, lambda6_def, unboundedInvGame]

private theorem riccatiTheta_unboundedInv (k : Fin 2) (ω : (ℕ × Bool) × Bool) :
    riccatiTheta unboundedInvGame unboundedInvMeasure unboundedInvT unboundedInvPhi k ω = 0 := by
  ext (i | i) <;>
    simp [riccatiTheta_def, vecLambda1_def, tildeA_def, tildeD_def, unboundedInvGame]

/-- `unboundedInvT` solves the backward Riccati difference equation both pointwise everywhere and
almost everywhere, without boundedness of $\Upsilon(T_{k+1})^{-1}$. -/
theorem unboundedInvT_solves_riccati :
    unboundedInvT (Fin.last 2) =ᵐ[unboundedInvMeasure] termWeightMat unboundedInvGame ∧
    ∀ k : Fin 2, unboundedInvT k.castSucc =ᵐ[unboundedInvMeasure] fun ω ↦
      riccatiDelta unboundedInvGame unboundedInvMeasure unboundedInvT k ω -
        (riccatiScriptL unboundedInvGame unboundedInvMeasure unboundedInvT k ω)ᵀ *
          (riccatiUpsilon unboundedInvGame unboundedInvMeasure unboundedInvT k ω)⁻¹ *
          riccatiGamma unboundedInvGame unboundedInvMeasure unboundedInvT k ω := by
  refine ⟨Filter.EventuallyEq.of_eq rfl, fun k ↦ Filter.EventuallyEq.of_eq (funext fun ω ↦ ?_)⟩
  rw [riccatiDelta_unboundedInv, riccatiScriptL_unboundedInv, riccatiGamma_unboundedInv]
  fin_cases k <;> simp

/-- `unboundedInvPhi` solves the inhomogeneous Riccati offset backward stochastic difference
equation `IsRiccatiOffsetSolution`. -/
theorem unboundedInvPhi_solves_offset :
    IsRiccatiOffsetSolution unboundedInvGame unboundedInvMeasure
      unboundedInvT unboundedInvPhi := by
  rw [isRiccatiOffsetSolution_iff]
  refine ⟨unboundedInvPhi_admissible, Filter.EventuallyEq.of_eq rfl,
    fun k ↦ Filter.EventuallyEq.of_eq (funext fun ω ↦ ?_)⟩
  rw [riccatiTheta_unboundedInv, riccatiScriptL_unboundedInv]
  fin_cases k <;> simp

private theorem condExp_unboundedInvT_two :
    unboundedInvMeasure[unboundedInvT 2 | unboundedInvGame.filtration 1] = unboundedInvT 2 := by
  have hsm : StronglyMeasurable[unboundedInvGame.filtration 1] (unboundedInvT 2) := by
    rw [stronglyMeasurable_matrix_iff]
    rintro (i | i) j
    · have heq : (fun ω ↦ unboundedInvT 2 ω (Sum.inl i) j) = fun ω ↦ unboundedTermG ω.1 i j := by
        ext ω; simp [unboundedInvT_two, termWeightMat_def, unboundedInvGame]; rfl
      rw [heq]
      exact (stronglyMeasurable_matrix_iff.mp stronglyMeasurable_unboundedTermG_fst) i j
    · have heq : (fun ω ↦ unboundedInvT 2 ω (Sum.inr i) j) = fun ω ↦ unboundedTermH ω.1 i j := by
        ext ω; simp [unboundedInvT_two, termWeightMat_def, unboundedInvGame]; rfl
      rw [heq]
      exact (stronglyMeasurable_matrix_iff.mp stronglyMeasurable_unboundedTermH_fst) i j
  have hint : Integrable (unboundedInvT 2) unboundedInvMeasure :=
    (memLp_top_termWeightMat unboundedInvGame_admissibleCostCoeffs).integrable le_top
  exact condExp_of_stronglyMeasurable (unboundedInvFiltration.le 1) hsm hint

private theorem riccatiUpsilon_zero_eq (ω : (ℕ × Bool) × Bool) :
    riccatiUpsilon unboundedInvGame unboundedInvMeasure unboundedInvT 0 ω = 1 := by
  rw [riccatiUpsilon_def]
  have hl1 : lambda1 unboundedInvGame 0 ω = 0 := by
    ext (i | i) (j | j) <;> simp [lambda1_def, unboundedInvGame]
  have hl3 : lambda3 unboundedInvGame 0 ω = 0 := by
    ext (i | i) (j | j) <;> simp [lambda3_def, unboundedInvGame]
  have hl7 : lambda7 unboundedInvGame 0 ω = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [lambda7_def, unboundedInvGame]
  rw [hl1, hl3, hl7]
  simp

private noncomputable def upsilonOneMat (j : ℕ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.submatrix !![2, tSeq j; tSeq j, 2] finSumFinEquiv finSumFinEquiv

private theorem riccatiUpsilon_one_eq (ω : (ℕ × Bool) × Bool) :
    riccatiUpsilon unboundedInvGame unboundedInvMeasure unboundedInvT 1 ω =
      upsilonOneMat ω.1.1 := by
  rw [riccatiUpsilon_def]
  have hl3 : lambda3 unboundedInvGame 1 ω = 0 := by
    ext (i | i) (j | j) <;> simp [lambda3_def, unboundedInvGame]
  have hl4 : lambda4 unboundedInvGame 1 ω = 0 := by
    ext i (j | j) <;> simp [lambda4_def, unboundedInvGame]
  have hsucc : (1 : Fin 2).succ = 2 := rfl
  have hcast : (1 : Fin 2).castSucc = 1 := rfl
  rw [hl3, hl4, hsucc, hcast, condExp_unboundedInvT_two]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [upsilonOneMat, lambda7_def, lambda1_def, lambda2_def, termWeightMat_def,
      unboundedInvGame, unboundedTermG, unboundedTermH, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, finSumFinEquiv] <;> dsimp [Sum.elim] <;> norm_num

private theorem four_sub_tSeq_sq_pos (j : ℕ) : 0 < 4 - (tSeq j) ^ 2 := by
  have ⟨h1, h2⟩ := tSeq_bounds j
  nlinarith

private theorem four_sub_tSeq_sq_le (j : ℕ) : 4 - (tSeq j) ^ 2 ≤ 4 * (2 : ℝ)⁻¹ ^ j := by
  have ⟨h1, h2⟩ := tSeq_bounds j
  have hdiff : 2 - tSeq j = (2 : ℝ)⁻¹ ^ j := by rw [tSeq_def]; ring
  have hfac : 4 - (tSeq j) ^ 2 = (2 - tSeq j) * (2 + tSeq j) := by ring
  rw [hfac, hdiff]
  have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ j := by positivity
  nlinarith

private theorem det_upsilonOneMat (j : ℕ) :
    (upsilonOneMat j).det = 4 - (tSeq j) ^ 2 := by
  rw [upsilonOneMat, Matrix.det_submatrix_equiv_self (@finSumFinEquiv 1 1), Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private noncomputable def upsilonOneInvMat (j : ℕ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  (4 - (tSeq j) ^ 2)⁻¹ •
    Matrix.submatrix !![2, -tSeq j; -tSeq j, 2] finSumFinEquiv finSumFinEquiv

private theorem inv_upsilonOneMat (j : ℕ) :
    (upsilonOneMat j)⁻¹ = upsilonOneInvMat j := by
  have hne : 4 - (tSeq j) ^ 2 ≠ 0 := ne_of_gt (four_sub_tSeq_sq_pos j)
  refine Matrix.inv_eq_right_inv ?_
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [upsilonOneMat, upsilonOneInvMat, Matrix.mul_apply, Fintype.sum_sum_type,
      finSumFinEquiv] <;>
    field_simp [hne] <;> ring

/-- Pointwise everywhere invertibility of $\Upsilon(T_{k+1})$ at every step `k` and sample point
`ω`. -/
theorem unboundedInvT_upsilon_isUnit (k : Fin 2) (ω : (ℕ × Bool) × Bool) :
    IsUnit (riccatiUpsilon unboundedInvGame unboundedInvMeasure unboundedInvT k ω).det := by
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · rw [riccatiUpsilon_zero_eq, Matrix.det_one]
    exact isUnit_one
  · rw [riccatiUpsilon_one_eq, det_upsilonOneMat]
    exact Ne.isUnit (ne_of_gt (four_sub_tSeq_sq_pos ω.1.1))

/-- Almost-sure invertibility of $\Upsilon(T_{k+1})$ at every step `k`. -/
theorem unboundedInvT_upsilon_ae_isUnit (k : Fin 2) :
    ∀ᵐ ω ∂unboundedInvMeasure,
      IsUnit (riccatiUpsilon unboundedInvGame unboundedInvMeasure unboundedInvT k ω).det :=
  Filter.Eventually.of_forall (unboundedInvT_upsilon_isUnit k)

private theorem two_div_four_sub_tSeq_sq_ge (j : ℕ) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ j ≤ 2 / (4 - (tSeq j) ^ 2) := by
  have hpos := four_sub_tSeq_sq_pos j
  have hle := four_sub_tSeq_sq_le j
  have hpow_pos : (0 : ℝ) < 4 * (2 : ℝ)⁻¹ ^ j := by positivity
  have hdiv : 2 / (4 * (2 : ℝ)⁻¹ ^ j) ≤ 2 / (4 - (tSeq j) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) hpos hle
  have hsimp : 2 / (4 * (2 : ℝ)⁻¹ ^ j) = (1 / 2 : ℝ) * (2 : ℝ) ^ j := by
    rw [inv_pow]
    field_simp
    norm_num
  rwa [hsimp] at hdiv

private theorem exists_pow_two_gt (R : ℝ) : ∃ j : ℕ, R < (2 : ℝ) ^ j := by
  refine ⟨Nat.ceil (max R 0) + 1, ?_⟩
  have h1 : R ≤ (Nat.ceil (max R 0) : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
  have h2 : (Nat.ceil (max R 0) + 1 : ℕ) < 2 ^ (Nat.ceil (max R 0) + 1) :=
    Nat.lt_pow_self (by norm_num)
  have h3 : ((Nat.ceil (max R 0) + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.ceil (max R 0) + 1) := by
    exact_mod_cast h2
  push_cast at h3
  linarith

private theorem riccatiPhi_one_eq (ω : (ℕ × Bool) × Bool) :
    riccatiPhi unboundedInvGame unboundedInvMeasure unboundedInvT unboundedInvPhi 1 ω =
      Sum.elim ![1] 0 := by
  rw [riccatiPhi_def]
  have hφ2_const : unboundedInvPhi 2 = fun _ ↦ Sum.elim ![1, 0] (0 : Fin 2 → ℝ) := by
    ext z (i | i) <;>
      simp [unboundedInvPhi_two, termWeightVec_inl, termWeightVec_inr, unboundedInvGame]
  have hsucc : (1 : Fin 2).succ = 2 := rfl
  have hcast : (1 : Fin 2).castSucc = 1 := rfl
  rw [hsucc, hcast]
  have hce : unboundedInvMeasure[unboundedInvPhi 2 | unboundedInvGame.filtration 1] =
      fun _ ↦ Sum.elim ![1, 0] (0 : Fin 2 → ℝ) := by
    rw [hφ2_const]
    exact condExp_const (unboundedInvFiltration.le 1) _
  have hl3 : lambda3 unboundedInvGame 1 ω = 0 := by
    ext (i | i) (j | j) <;> simp [lambda3_def, unboundedInvGame]
  rw [hl3, hce]
  ext (i | i) <;> fin_cases i <;>
    simp [vecLambda2_def, lambda1_transpose_mulVec_elim, unboundedInvGame]

private theorem riccatiFeedbackU_one_apply (ω : (ℕ × Bool) × Bool) :
    riccatiFeedbackU unboundedInvGame unboundedInvMeasure unboundedInvT unboundedInvPhi 0 1 ω 0 =
      -(2 / (4 - (tSeq ω.1.1) ^ 2)) := by
  rw [riccatiFeedbackU_def, Function.comp_apply, riccatiFeedbackControl_def,
    riccatiGamma_unboundedInv, Matrix.zero_mulVec, zero_add, riccatiUpsilon_one_eq,
    inv_upsilonOneMat, riccatiPhi_one_eq]
  simp only [upsilonOneInvMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.neg_apply, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero, Matrix.cons_val_zero, mul_one,
    Matrix.smul_apply, Matrix.submatrix_apply, finSumFinEquiv, Equiv.coe_fn_mk, Matrix.of_apply,
    smul_eq_mul, div_eq_inv_mul]
  rfl

/-- The Player-1 feedback control component at `k = 1` fails to belong to
`L²(unboundedInvMeasure)`. -/
theorem unboundedInv_feedbackU_one_not_memLp :
    ¬ MemLp (riccatiFeedbackU unboundedInvGame unboundedInvMeasure unboundedInvT
      unboundedInvPhi 0 1) 2 unboundedInvMeasure := by
  intro hmem
  have h0 : MemLp (fun ω ↦ riccatiFeedbackU unboundedInvGame unboundedInvMeasure unboundedInvT
      unboundedInvPhi 0 1 ω 0) 2 unboundedInvMeasure :=
    (memLp_pi_iff.mp hmem) 0
  have hint_sq : Integrable (fun ω ↦ (riccatiFeedbackU unboundedInvGame unboundedInvMeasure
      unboundedInvT unboundedInvPhi 0 1 ω 0) ^ 2) unboundedInvMeasure :=
    h0.integrable_sq
  let M : ℝ := ∫ ω, (riccatiFeedbackU unboundedInvGame unboundedInvMeasure unboundedInvT
    unboundedInvPhi 0 1 ω 0) ^ 2 ∂unboundedInvMeasure
  obtain ⟨j, hj⟩ := exists_pow_two_gt (32 * M)
  let ωj : (ℕ × Bool) × Bool := ((j, true), true)
  let c : ℝ := (riccatiFeedbackU unboundedInvGame unboundedInvMeasure unboundedInvT
    unboundedInvPhi 0 1 ωj 0) ^ 2
  have hind_int : Integrable (Set.indicator {ωj} (fun _ ↦ c)) unboundedInvMeasure :=
    (integrable_const c).indicator MeasurableSet.of_discrete
  have hind_le : ∀ ω, Set.indicator {ωj} (fun _ ↦ c) ω ≤
      (riccatiFeedbackU unboundedInvGame unboundedInvMeasure unboundedInvT
        unboundedInvPhi 0 1 ω 0) ^ 2 := by
    intro ω
    by_cases hω : ω = ωj
    · subst hω; simp [c]
    · simp [hω, sq_nonneg]
  have hmono : ∫ ω, Set.indicator {ωj} (fun _ ↦ c) ω ∂unboundedInvMeasure ≤ M :=
    integral_mono hind_int hint_sq hind_le
  rw [integral_indicator_const c MeasurableSet.of_discrete, measureReal_def,
    unboundedInvMeasure_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul] at hmono
  have hc_ge : (1 / 4 : ℝ) * (4 : ℝ) ^ j ≤ c := by
    have hval := riccatiFeedbackU_one_apply ωj
    have hge := two_div_four_sub_tSeq_sq_ge j
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ j := by positivity
    have hsq : ((1 / 2 : ℝ) * (2 : ℝ) ^ j) ^ 2 ≤ c := by
      dsimp only [c, ωj]
      rw [hval, neg_sq]
      nlinarith
    have hpow : ((1 / 2 : ℝ) * (2 : ℝ) ^ j) ^ 2 = (1 / 4 : ℝ) * (4 : ℝ) ^ j := by
      rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    linarith
  have hprod_ge : (1 / 32 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ)⁻¹ ^ (j + 3) * c := by
    have hp : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (j + 3) := by positivity
    have h1 : (2 : ℝ)⁻¹ ^ (j + 3) * ((1 / 4 : ℝ) * (4 : ℝ) ^ j) ≤ (2 : ℝ)⁻¹ ^ (j + 3) * c :=
      mul_le_mul_of_nonneg_left hc_ge hp
    have h2 : (2 : ℝ)⁻¹ ^ (j + 3) * ((1 / 4 : ℝ) * (4 : ℝ) ^ j) = (1 / 32 : ℝ) * (2 : ℝ) ^ j := by
      have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
        rw [← mul_pow]; norm_num
      have hcancel : (2 : ℝ)⁻¹ ^ j * (2 : ℝ) ^ j = 1 := by
        rw [← mul_pow]; norm_num
      rw [pow_add, h4]
      calc (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ 3 * (1 / 4 * ((2 : ℝ) ^ j * (2 : ℝ) ^ j))
          = ((2 : ℝ)⁻¹ ^ j * (2 : ℝ) ^ j) * ((2 : ℝ)⁻¹ ^ 3 * (1 / 4)) * (2 : ℝ) ^ j := by ring
        _ = (1 / 32 : ℝ) * (2 : ℝ) ^ j := by rw [hcancel]; norm_num
    linarith
  linarith

/-- The stacked feedback control `riccatiFeedbackControl` at `k = 1` fails to belong to
`L²(unboundedInvMeasure)`. -/
theorem unboundedInv_feedbackControl_not_memLp :
    ¬ MemLp (riccatiFeedbackControl unboundedInvGame unboundedInvMeasure unboundedInvT
      unboundedInvPhi 0 1) 2 unboundedInvMeasure := by
  intro hmem
  have hsum : (fun ω ↦ Sum.elim
      (riccatiFeedbackU unboundedInvGame unboundedInvMeasure unboundedInvT unboundedInvPhi 0 1 ω)
      (riccatiFeedbackV unboundedInvGame unboundedInvMeasure
        unboundedInvT unboundedInvPhi 0 1 ω)) =
      riccatiFeedbackControl unboundedInvGame unboundedInvMeasure unboundedInvT
        unboundedInvPhi 0 1 :=
    funext (sumElim_riccatiFeedbackUV unboundedInvGame unboundedInvMeasure unboundedInvT
      unboundedInvPhi 0 1)
  rw [← hsum, memLp_two_sumElim_iff] at hmem
  exact unboundedInv_feedbackU_one_not_memLp hmem.1

/-- Player 1's Riccati feedback control fails `IsAdmissibleU` for initial state `ξ = 0`. -/
theorem unboundedInv_feedbackU_not_admissible :
    ¬ IsAdmissibleU unboundedInvGame unboundedInvMeasure
      (riccatiFeedbackU unboundedInvGame unboundedInvMeasure unboundedInvT unboundedInvPhi 0) :=
  fun hadm ↦ unboundedInv_feedbackU_one_not_memLp ((isAdmissibleU_iff.mp hadm) 1).2

/-- Despite pointwise everywhere invertibility, `unboundedInvT` fails `HasBoundedInvUpsilon`
because $\Upsilon(T_2)^{-1}$ is unbounded on `(ℕ × Bool) × Bool`. -/
theorem unboundedInv_not_hasBoundedInvUpsilon :
    ¬ HasBoundedInvUpsilon unboundedInvGame unboundedInvMeasure unboundedInvT := by
  intro h
  have hT : IsRiccatiSolution unboundedInvGame unboundedInvMeasure unboundedInvT :=
    isRiccatiSolution_iff.mpr
      ⟨unboundedInvT_bounded, h, unboundedInvT_solves_riccati.1, unboundedInvT_solves_riccati.2⟩
  exact unboundedInv_feedbackU_not_admissible
    (riccatiFeedbackU_admissible unboundedInvGame_unitCondVarNoise
      unboundedInvGame_admissibleStateCoeffs unboundedInvGame_admissibleCostCoeffs hT
      unboundedInvPhi_solves_offset 0)

/-- Combined counterexample showing that without essential boundedness of $\Upsilon(T_{k+1})^{-1}$,
`unboundedInvGame` satisfies `MartingaleDiffNoise`, exact noise-generated filtration,
`AdmissibleStateCoeffs`, `AdmissibleCostCoeffs`, and `UniformConvexity`, while `unboundedInvT` and
`unboundedInvPhi` solve the Riccati and offset equations with $\Upsilon(T_{k+1})$ invertible
everywhere, yet $\Upsilon(T_2)^{-1} \notin L^\infty$ and `riccatiFeedbackU` is not
$L^2$-admissible. -/
theorem unboundedInv_riccati_counterexample :
    MartingaleDiffNoise unboundedInvMeasure unboundedInvGame ∧
    (unboundedInvFiltration 0 = ⊥ ∧
      unboundedInvFiltration 1 = MeasurableSpace.comap (unboundedInvNoise 0) inferInstance ∧
      unboundedInvFiltration 2 =
        MeasurableSpace.comap (fun ω (j : Fin 2) ↦ unboundedInvNoise j ω) inferInstance) ∧
    AdmissibleStateCoeffs unboundedInvMeasure unboundedInvGame ∧
    AdmissibleCostCoeffs unboundedInvMeasure unboundedInvGame ∧
    UniformConvexity unboundedInvGame ∧
    IsBoundedStateMatrix unboundedInvGame.filtration unboundedInvMeasure unboundedInvT ∧
    IsRiccatiOffsetSolution unboundedInvGame unboundedInvMeasure unboundedInvT unboundedInvPhi ∧
    (unboundedInvT (Fin.last 2) =ᵐ[unboundedInvMeasure] termWeightMat unboundedInvGame ∧
      ∀ k : Fin 2, unboundedInvT k.castSucc =ᵐ[unboundedInvMeasure] fun ω ↦
        riccatiDelta unboundedInvGame unboundedInvMeasure unboundedInvT k ω -
          (riccatiScriptL unboundedInvGame unboundedInvMeasure unboundedInvT k ω)ᵀ *
            (riccatiUpsilon unboundedInvGame unboundedInvMeasure unboundedInvT k ω)⁻¹ *
            riccatiGamma unboundedInvGame unboundedInvMeasure unboundedInvT k ω) ∧
    (∀ (k : Fin 2) (ω : (ℕ × Bool) × Bool),
      IsUnit (riccatiUpsilon unboundedInvGame unboundedInvMeasure unboundedInvT k ω).det) ∧
    ¬ HasBoundedInvUpsilon unboundedInvGame unboundedInvMeasure unboundedInvT ∧
    ¬ IsAdmissibleU unboundedInvGame unboundedInvMeasure
      (riccatiFeedbackU unboundedInvGame unboundedInvMeasure unboundedInvT unboundedInvPhi 0) :=
  ⟨unboundedInvGame_martingaleDiffNoise,
    unboundedInvFiltration_eq_generated,
    unboundedInvGame_admissibleStateCoeffs,
    unboundedInvGame_admissibleCostCoeffs,
    unboundedInvGame_uniformConvexity,
    unboundedInvT_bounded,
    unboundedInvPhi_solves_offset,
    unboundedInvT_solves_riccati,
    unboundedInvT_upsilon_isUnit,
    unboundedInv_not_hasBoundedInvUpsilon,
    unboundedInv_feedbackU_not_admissible⟩

end Papers.arxiv_2410_01741
