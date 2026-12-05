module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Andrea Simonetto, "Flexible Optimization for Cyber-Physical and Human Systems",
   arXiv:2403.03847 (v1), https://arxiv.org/abs/2403.03847. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03847.BuildingExample
public import Papers.arxiv_2403_03847.ChanceConstraints
public import Papers.arxiv_2403_03847.SaddleEquilibrium

import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Human-Adapted Misspecified Primal–Dual Algorithm, FleX-O, and Section 5 Models

Formalizes Section 4 (`\label{br-m}`, Eq. (18)),
Appendix C, Section 4.1, and Section 5
models from Andrea Simonetto, *Flexible Optimization for Cyber-Physical and Human Systems*
(`main-arXiv.tex`, `arXiv:2403.03847v1`).

## Main declarations

- **Truncated shift model & `Assumption2`**:
  `Papers.arxiv_2403_03847.clampUnitInterval`,
  `Papers.arxiv_2403_03847.clampUnitHyperbox`,
  `Papers.arxiv_2403_03847.bestResponseShiftMeasure`,
  `Papers.arxiv_2403_03847.wassersteinEDist_bestResponseShiftMeasure_le`,
  `Papers.arxiv_2403_03847.isEpsilonSensitive_bestResponseShiftMeasure`,
  `Papers.arxiv_2403_03847.errata_eq18_best_response_w1_equality_counterexample`,
  `Papers.arxiv_2403_03847.Assumption2`,
  `Papers.arxiv_2403_03847.wassersteinEDist_le_two_sqrt_of_unitHyperbox`.
- **Misspecified primal–dual algorithm, Appendix C & Theorem 2**:
  `Papers.arxiv_2403_03847.modelPrimalDualStep`,
  `Papers.arxiv_2403_03847.modelPrimalDualSeq`,
  `Papers.arxiv_2403_03847.ap3_three_term_triangle_bound`,
  `Papers.arxiv_2403_03847.ap3_misspecified_drift_le`,
  `Papers.arxiv_2403_03847.ap3_one_step_contraction_le`,
  `Papers.arxiv_2403_03847.th2_misspecified_convergence`,
  `Papers.arxiv_2403_03847.th2_nontrivial_witness`,
  `Papers.arxiv_2403_03847.errata_th2_equality_counterexample`.
- **FleX-O workflow & Section 5 models**:
  `Papers.arxiv_2403_03847.flexoGuardProject`,
  `Papers.arxiv_2403_03847.flexoGuardProject_isMinOn_p4`,
  `Papers.arxiv_2403_03847.flexoInnerRound`,
  `Papers.arxiv_2403_03847.flexoInnerRound_mem_robustIneqSet`,
  `Papers.arxiv_2403_03847.section5Cost`,
  `Papers.arxiv_2403_03847.strongConvexOn_section5Cost`,
  `Papers.arxiv_2403_03847.corridorDiffMatrix`,
  `Papers.arxiv_2403_03847.section5TrueShift`,
  `Papers.arxiv_2403_03847.section5MisspecMap`,
  `Papers.arxiv_2403_03847.maxExpectedConstraintViolation`.

## Source correspondence

Anchored to `main-arXiv.tex` (`arXiv:2403.03847v1`):
- Section 4 (`\label{br-m}`, Eq. (18), L288–317): `clampUnitInterval`,
  `clampUnitHyperbox`, `bestResponseShiftMeasure`, `wassersteinEDist_bestResponseShiftMeasure_le`,
  `isEpsilonSensitive_bestResponseShiftMeasure`, `Assumption2`,
  `wassersteinEDist_le_two_sqrt_of_unitHyperbox`.
- Section 4 (`\label{pd-dm}`, L306–331) & Appendix C (`\label{ap.3}`, L549–575):
  `modelPrimalDualStep`, `modelPrimalDualSeq`, `ap3_three_term_triangle_bound`,
  `ap3_misspecified_drift_le`, `ap3_one_step_contraction_le`, `th2_misspecified_convergence`,
  `th2_nontrivial_witness`.
- Section 4.1 (`\label{robustproject}`, L350–360): `flexoGuardProject`,
  `flexoGuardProject_isMinOn_p4`, `flexoInnerRound`, `flexoInnerRound_mem_robustIneqSet`.
- Section 5 (`\label{truemodel}`, Eq. (20)–(22), L375–410): `section5Cost`,
  `strongConvexOn_section5Cost`, `corridorDiffMatrix`, `section5TrueShift`, `section5MisspecMap`,
  `maxExpectedConstraintViolation`.

## Formalization Notes

- Eq. (18) (`main-arXiv.tex` L315–317): equality fails because truncation is `1`-Lipschitz, not
  isometric (`errata_eq18_best_response_w1_equality_counterexample`); `W₁ ≤ ‖Ψ y - Ψ y'‖` holds
  (`wassersteinEDist_bestResponseShiftMeasure_le`, `isEpsilonSensitive_bestResponseShiftMeasure`).
- Theorem 2 (`\label{th.2}`, L328): only `≤` holds (`th2_misspecified_convergence`); strict
  inequality `<` can hold under all hypotheses (`errata_th2_equality_counterexample`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2403_03847

local notation "FlexY(" n ")" => WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
local notation "SaddleP(" n ", " m ")" =>
  WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
    EuclideanSpace ℝ (Fin m))

/-! ### Best-response truncated shift model -/

/-- Scalar truncation `[t]_{-1}^{+1} = max (-1) (min 1 t)` onto `[-1, 1]`. -/
def clampUnitInterval (t : ℝ) : ℝ := max (-1 : ℝ) (min (1 : ℝ) t)
/-- Definitional unfolding of `clampUnitInterval`. -/
theorem clampUnitInterval_def (t : ℝ) :
    clampUnitInterval t = max (-1 : ℝ) (min (1 : ℝ) t) := by rfl
/-- Evaluation of `clampUnitInterval`. -/
@[simp, grind =] theorem clampUnitInterval_apply (t : ℝ) :
    clampUnitInterval t = max (-1 : ℝ) (min (1 : ℝ) t) := by rfl

/-- `clampUnitInterval t` always belongs to `Set.Icc (-1 : ℝ) 1`. -/
theorem clampUnitInterval_mem_Icc (t : ℝ) : clampUnitInterval t ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Scalar truncation `clampUnitInterval` is `1`-Lipschitz. -/
theorem lipschitzWith_one_clampUnitInterval : LipschitzWith 1 clampUnitInterval := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, clampUnitInterval_apply,
    clampUnitInterval_apply, max_comm (-1), max_comm (-1)]
  refine (abs_max_sub_max_le_abs (min 1 s) (min 1 t) (-1)).trans ?_
  rcases le_total s 1 with hs | hs <;> rcases le_total t 1 with ht | ht <;>
    simp only [min_eq_right, min_eq_left, hs, ht, sub_self, abs_zero, abs_nonneg]
  · exact le_rfl
  · rw [abs_of_nonpos (sub_nonpos.mpr hs), abs_of_nonpos (sub_nonpos.mpr (hs.trans ht))]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr ht), abs_of_nonneg (sub_nonneg.mpr (ht.trans hs))]; linarith

/-- Coordinatewise clamping of `v : EuclideanSpace ℝ (Fin n)` into `↥(unitHyperbox n)`. -/
def clampUnitHyperbox {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ↥(unitHyperbox n) :=
  ⟨WithLp.toLp 2 (fun i ↦ clampUnitInterval (v i)),
    mem_unitHyperbox_iff.mpr fun i ↦ clampUnitInterval_mem_Icc (v i)⟩
/-- Definitional unfolding of `clampUnitHyperbox`. -/
theorem clampUnitHyperbox_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    clampUnitHyperbox v = ⟨WithLp.toLp 2 (fun i ↦ clampUnitInterval (v i)),
      mem_unitHyperbox_iff.mpr fun i ↦ clampUnitInterval_mem_Icc (v i)⟩ := by rfl
/-- Coordinatewise evaluation of `clampUnitHyperbox`. -/
@[simp, grind =] theorem clampUnitHyperbox_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (clampUnitHyperbox v : EuclideanSpace ℝ (Fin n)) i =
      clampUnitInterval (v i) := by rfl

/-- Coordinatewise clamping `clampUnitHyperbox` is `1`-Lipschitz into `↥(unitHyperbox n)`. -/
theorem lipschitzWith_one_clampUnitHyperbox {n : ℕ} :
    LipschitzWith 1 (clampUnitHyperbox (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, clampUnitHyperbox_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using
    lipschitzWith_one_clampUnitInterval.dist_le_mul (u i) (v i)) 2

section ShiftMeasure
variable {n : ℕ} (Ψ : FlexY(n) → EuclideanSpace ℝ (Fin n))
  (μ_noise : Measure (EuclideanSpace ℝ (Fin n)))

/-- Truncated additive shift distribution:
pushforward of `μ_noise` along `ξ ↦ clampUnitHyperbox (Ψ y + ξ)`. -/
noncomputable def bestResponseShiftMeasure (y : FlexY(n)) : Measure ↥(unitHyperbox n) :=
  μ_noise.map (fun ξ ↦ clampUnitHyperbox (Ψ y + ξ))
/-- Definitional unfolding of `bestResponseShiftMeasure`. -/
theorem bestResponseShiftMeasure_def (y : FlexY(n)) : bestResponseShiftMeasure Ψ μ_noise y =
    μ_noise.map (fun ξ ↦ clampUnitHyperbox (Ψ y + ξ)) := by rfl

/-- When `μ_noise` is a probability measure, so is `bestResponseShiftMeasure Ψ μ_noise y`. -/
instance instIsProbabilityMeasureBestResponseShiftMeasure [IsProbabilityMeasure μ_noise]
    (y : FlexY(n)) : IsProbabilityMeasure (bestResponseShiftMeasure Ψ μ_noise y) := by
  have hm : AEMeasurable (fun ξ ↦ clampUnitHyperbox (Ψ y + ξ)) μ_noise :=
    (lipschitzWith_one_clampUnitHyperbox.continuous.comp
      (continuous_const.add continuous_id)).aemeasurable
  rw [bestResponseShiftMeasure_def]
  exact ⟨by rw [Measure.map_apply_of_aemeasurable hm .univ, preimage_univ, measure_univ]⟩

/-- Sharp `W₁` bound for `bestResponseShiftMeasure` (repaired Eq. (18)):
`W₁(D_ms y, D_ms y') ≤ ‖Ψ y - Ψ y'‖`. -/
theorem wassersteinEDist_bestResponseShiftMeasure_le [IsProbabilityMeasure μ_noise]
    (y y' : FlexY(n)) : TauCeti.wassersteinEDist 1 (bestResponseShiftMeasure Ψ μ_noise y)
      (bestResponseShiftMeasure Ψ μ_noise y') ≤ ENNReal.ofReal ‖Ψ y - Ψ y'‖ := by
  rw [bestResponseShiftMeasure_def, bestResponseShiftMeasure_def]
  have hc (w) : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ clampUnitHyperbox (Ψ w + ξ) :=
    lipschitzWith_one_clampUnitHyperbox.continuous.comp (continuous_const.add continuous_id)
  refine (TauCeti.wassersteinEDist_map_le_eLpNorm (p := 1)
    (Measure.isCoupling_diagonalCoupling μ_noise) (hc y).aestronglyMeasurable
    (hc y').aestronglyMeasurable).trans ?_
  have hdiag : eLpNorm (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      edist (clampUnitHyperbox (Ψ y + q.1)) (clampUnitHyperbox (Ψ y' + q.2)))
      1 μ_noise.diagonalCoupling = eLpNorm (fun ξ ↦
        edist (clampUnitHyperbox (Ψ y + ξ)) (clampUnitHyperbox (Ψ y' + ξ))) 1 μ_noise := by
    rw [← μ_noise.measurePreserving_diagonal.map_eq]
    exact eLpNorm_map_measure (continuous_edist.comp
      ((hc y).fst'.prodMk (hc y').snd')).aestronglyMeasurable
      (measurable_id'.prodMk measurable_id').aemeasurable
  rw [hdiag, eLpNorm_one_eq_lintegral_eNorm (show AEStronglyMeasurable (fun ξ ↦
    edist (clampUnitHyperbox (Ψ y + ξ)) (clampUnitHyperbox (Ψ y' + ξ))) μ_noise from
    (continuous_edist.comp ((hc y).prodMk (hc y'))).aestronglyMeasurable)]
  refine (lintegral_mono fun ξ ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  simpa only [eNorm_eq_self, edist_dist, NNReal.coe_one, one_mul, dist_eq_norm,
    add_sub_add_right_eq_sub] using ENNReal.ofReal_le_ofReal
    (lipschitzWith_one_clampUnitHyperbox.dist_le_mul (Ψ y + ξ) (Ψ y' + ξ))
end ShiftMeasure

/-- When `Ψ` is `ε`-Lipschitz (`0 ≤ ε`), `bestResponseShiftMeasure Ψ μ_noise` is `ε`-sensitive
in `W₁` (repaired `≤` form of Eq. (18)). -/
theorem isEpsilonSensitive_bestResponseShiftMeasure {n : ℕ}
    {Ψ : FlexY(n) → EuclideanSpace ℝ (Fin n)} (μ_noise : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ_noise] {ε : ℝ} (hε : 0 ≤ ε)
    (hΨ : ∀ y y', ‖Ψ y - Ψ y'‖ ≤ ε * ‖y - y'‖) :
    Performative.IsEpsilonSensitive (bestResponseShiftMeasure Ψ μ_noise) ε :=
  ⟨hε, fun y y' ↦ (wassersteinEDist_bestResponseShiftMeasure_le Ψ μ_noise y y').trans <| by
    rw [dist_eq_norm]; exact ENNReal.ofReal_le_ofReal (hΨ y y')⟩

/-- **Eq. (18) literal-equality counterexample (`main-arXiv.tex` L315–317, `arXiv:2403.03847v1`)**:
truncation onto `unitHyperbox 1` strictly contracts `W₁`, so `W₁(D y, D y') = ‖Ψ y - Ψ y'‖` need
not hold even for `1`-Lipschitz `Ψ` and Dirac noise on `flexDomain 1`. -/
theorem errata_eq18_best_response_w1_equality_counterexample :
    let Ψ : FlexY(1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ y.fst
    let D := bestResponseShiftMeasure Ψ (Measure.dirac 0)
    let y : FlexY(1) := 0
    let y' : FlexY(1) := WithLp.toLp 2 (WithLp.toLp 2 ![2], 0)
    y ∈ flexDomain 1 ∧ y' ∈ flexDomain 1 ∧
      (∀ w w', ‖Ψ w - Ψ w'‖ ≤ 1 * ‖w - w'‖) ∧
      TauCeti.wassersteinEDist 1 (D y) (D y') < ENNReal.ofReal ‖Ψ y - Ψ y'‖ ∧
      TauCeti.wassersteinEDist 1 (D y) (D y') ≠ ENNReal.ofReal ‖Ψ y - Ψ y'‖ := by
  intro Ψ D y y'
  have hc (w) : Continuous fun ξ : EuclideanSpace ℝ (Fin 1) ↦ clampUnitHyperbox (Ψ w + ξ) :=
    lipschitzWith_one_clampUnitHyperbox.continuous.comp (continuous_const.add continuous_id)
  have hW : TauCeti.wassersteinEDist 1 (D y) (D y') =
      edist (clampUnitHyperbox (Ψ y)) (clampUnitHyperbox (Ψ y')) := by
    dsimp only [D]
    rw [bestResponseShiftMeasure_def, bestResponseShiftMeasure_def,
      Measure.map_dirac' (hc y).measurable, Measure.map_dirac' (hc y').measurable,
      add_zero, add_zero]
    exact TauCeti.wassersteinEDist_dirac_dirac one_ne_zero _ _
  have hdist : dist (clampUnitHyperbox (Ψ y)) (clampUnitHyperbox (Ψ y')) = 1 := by
    rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Ψ, y, y', clampUnitInterval]
  have hnorm : ‖Ψ y - Ψ y'‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by
    rw [EuclideanSpace.norm_sq_eq]; simp [Ψ, y, y'])
  have hlt : TauCeti.wassersteinEDist 1 (D y) (D y') < ENNReal.ofReal ‖Ψ y - Ψ y'‖ := by
    rw [hW, edist_dist, hdist, hnorm]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact ⟨mem_flexDomain_iff.mpr fun _ ↦ le_rfl, mem_flexDomain_iff.mpr fun _ ↦ le_rfl,
    fun w w' ↦ by simpa [Ψ, one_mul, dist_eq_norm] using WithLp.dist_fst_le w w',
    hlt, hlt.ne⟩

/-! ### Misspecification `Assumption2` and hyperbox diameter bound -/

/-- Misspecification assumption: `0 ≤ B` and `W₁(Dms y, D y) ≤ B` on `Yset`. -/
def Assumption2 {n : ℕ} (Yset : Set FlexY(n)) (Dms D : FlexY(n) → Measure ↥(unitHyperbox n))
    (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ y ∈ Yset, TauCeti.wassersteinEDist 1 (Dms y) (D y) ≤ ENNReal.ofReal B
/-- Definitional unfolding of `Assumption2`. -/
theorem assumption2_def {n : ℕ} (Yset : Set FlexY(n))
    (Dms D : FlexY(n) → Measure ↥(unitHyperbox n)) (B : ℝ) : Assumption2 Yset Dms D B =
      (0 ≤ B ∧ ∀ y ∈ Yset, TauCeti.wassersteinEDist 1 (Dms y) (D y) ≤ ENNReal.ofReal B) := by rfl
/-- Equivalence characterization of `Assumption2`. -/
@[simp, grind =] theorem assumption2_iff {n : ℕ} {Yset : Set FlexY(n)}
    {Dms D : FlexY(n) → Measure ↥(unitHyperbox n)} {B : ℝ} : Assumption2 Yset Dms D B ↔
      0 ≤ B ∧ ∀ y ∈ Yset, TauCeti.wassersteinEDist 1 (Dms y) (D y) ≤ ENNReal.ofReal B := by rfl

/-- Euclidean diameter bound on `↥(unitHyperbox n)`: `dist z₁ z₂ ≤ 2 * Real.sqrt n`. -/
theorem dist_unitHyperbox_le_two_sqrt {n : ℕ} (z₁ z₂ : ↥(unitHyperbox n)) :
    dist z₁ z₂ ≤ 2 * Real.sqrt n := by
  rw [Subtype.dist_eq, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  refine le_trans (Finset.sum_le_sum (g := fun _ : Fin n ↦ (2 : ℝ) ^ 2) fun i _ ↦ ?_)
    (by simp [mul_comm])
  have h1 := mem_unitHyperbox_iff.mp z₁.2 i; have h2 := mem_unitHyperbox_iff.mp z₂.2 i
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩) 2

/-- Trivial `1`-Wasserstein diameter bound on `↥(unitHyperbox n)` (Section 4, L304). -/
theorem wassersteinEDist_le_two_sqrt_of_unitHyperbox {n : ℕ}
    (μ ν : Measure ↥(unitHyperbox n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (2 * Real.sqrt n) := by
  refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ ν) 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm continuous_edist.aestronglyMeasurable]
  refine (lintegral_mono fun q ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  simpa only [eNorm_eq_self, edist_dist] using
    ENNReal.ofReal_le_ofReal (dist_unitHyperbox_le_two_sqrt q.1 q.2)

/-! ### Model-based primal–dual dynamics, Appendix C, and Theorem 2 -/

section Explicit
variable {n m : ℕ} (Yset : Set FlexY(n)) (Mset : Set (EuclideanSpace ℝ (Fin m)))
  (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset) (hY_conv : Convex ℝ Yset)
  (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset) (hM_conv : Convex ℝ Mset)
  (Dms : FlexY(n) → Measure ↥(unitHyperbox n))
  (φ : FlexY(n) → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ) (η : ℝ)
  (p q p₀ : SaddleP(n, m))

/-- Model-based primal–dual operator `\mathcal{G}_{\mathrm{ms}}(p; q)`. -/
noncomputable def modelPrimalDualStep : SaddleP(n, m) :=
  detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv Dms φ η p q
/-- Definitional unfolding of `modelPrimalDualStep`. -/
theorem modelPrimalDualStep_def : modelPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne
    hM_comp hM_conv Dms φ η p q = detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp
    hM_conv Dms φ η p q := by rfl
/-- Every output of `modelPrimalDualStep` lies in `Optimization.prodSetLp Yset Mset`. -/
theorem modelPrimalDualStep_mem : modelPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne
    hM_comp hM_conv Dms φ η p q ∈ Optimization.prodSetLp Yset Mset :=
  detPrimalDualMap_mem Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv Dms φ η p q

/-- Sequence `p_k = (y_k, λ_k)` generated by `p_{k+1} = \mathcal{G}_{\mathrm{ms}}(p_k; p_k)`. -/
noncomputable def modelPrimalDualSeq : ℕ → SaddleP(n, m) := Nat.rec p₀ fun _ p' ↦
  modelPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv Dms φ η p' p'
/-- Definitional unfolding of `modelPrimalDualSeq`. -/
theorem modelPrimalDualSeq_def : modelPrimalDualSeq Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp
    hM_conv Dms φ η p₀ = Nat.rec p₀ (fun _ p' ↦ modelPrimalDualStep Yset Mset hY_ne hY_comp
      hY_conv hM_ne hM_comp hM_conv Dms φ η p' p') := by rfl
/-- Initial iterate of `modelPrimalDualSeq`. -/
@[simp] theorem modelPrimalDualSeq_zero : modelPrimalDualSeq Yset Mset hY_ne hY_comp hY_conv
    hM_ne hM_comp hM_conv Dms φ η p₀ 0 = p₀ := by rfl
/-- Successor step of `modelPrimalDualSeq`. -/
@[simp] theorem modelPrimalDualSeq_succ (k : ℕ) : modelPrimalDualSeq Yset Mset hY_ne hY_comp
    hY_conv hM_ne hM_comp hM_conv Dms φ η p₀ (k + 1) = modelPrimalDualStep Yset Mset hY_ne
      hY_comp hY_conv hM_ne hM_comp hM_conv Dms φ η (modelPrimalDualSeq Yset Mset hY_ne hY_comp
        hY_conv hM_ne hM_comp hM_conv Dms φ η p₀ k) (modelPrimalDualSeq Yset Mset hY_ne hY_comp
        hY_conv hM_ne hM_comp hM_conv Dms φ η p₀ k) := by rfl

/-- **Appendix C three-term triangle inequality (`\label{ap.3}`, L557)**. -/
theorem ap3_three_term_triangle_bound (D : FlexY(n) → Measure ↥(unitHyperbox n))
    (p pBar : SaddleP(n, m)) :
    ‖modelPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv Dms φ η p p -
        detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η pBar pBar‖ ≤
      ‖detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p pBar -
          detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv
            hM_ne hM_comp hM_conv D φ η pBar pBar‖ +
        ‖detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p p -
          detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p pBar‖ +
        ‖modelPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv Dms φ η p p -
          detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv
            hM_ne hM_comp hM_conv D φ η p p‖ := by
  let g := detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η
  linarith [norm_sub_le_norm_sub_add_norm_sub (modelPrimalDualStep Yset Mset hY_ne hY_comp hY_conv
    hM_ne hM_comp hM_conv Dms φ η p p) (g p p) (g pBar pBar),
    norm_sub_le_norm_sub_add_norm_sub (g p p) (g p pBar) (g pBar pBar)]
end Explicit

section Implicit
variable {n m : ℕ} {Yset : Set FlexY(n)} {Mset : Set (EuclideanSpace ℝ (Fin m))}
  {Dms D : FlexY(n) → Measure ↥(unitHyperbox n)}
  {φ : FlexY(n) → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}

/-- Coordinatewise primal update of `modelPrimalDualStep`. -/
theorem modelPrimalDualStep_fst (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset)
    (hY_conv : Convex ℝ Yset) (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset)
    (hM_conv : Convex ℝ Mset) {η : ℝ} {p q : SaddleP(n, m)}
    (hgy : Integrable (partialGradY φ p.fst p.snd) (Dms q.fst))
    (hglam : Integrable (partialGradLam φ p.fst p.snd) (Dms q.fst)) :
    (modelPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv Dms φ η p q).fst =
      GameTheory.hilbertProjection Yset hY_ne hY_comp hY_conv
        (p.fst - η • ∫ z, partialGradY φ p.fst p.snd z ∂(Dms q.fst)) :=
  detPrimalDualMap_fst hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv hgy hglam

/-- Coordinatewise dual update of `modelPrimalDualStep`. -/
theorem modelPrimalDualStep_snd (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset)
    (hY_conv : Convex ℝ Yset) (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset)
    (hM_conv : Convex ℝ Mset) {η : ℝ} {p q : SaddleP(n, m)}
    (hgy : Integrable (partialGradY φ p.fst p.snd) (Dms q.fst))
    (hglam : Integrable (partialGradLam φ p.fst p.snd) (Dms q.fst)) :
    (modelPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv Dms φ η p q).snd =
      GameTheory.hilbertProjection Mset hM_ne hM_comp hM_conv
        (p.snd + η • ∫ z, partialGradLam φ p.fst p.snd z ∂(Dms q.fst)) :=
  detPrimalDualMap_snd hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv hgy hglam

section Drift
variable [∀ y, IsProbabilityMeasure (Dms y)] [∀ y, IsProbabilityMeasure (D y)]
  (hY_sub : Yset ⊆ flexDomain n) (hM_sub : Mset ⊆ Performative.nonnegOrthant m)
  (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset) (hY_conv : Convex ℝ Yset)
  (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset) (hM_conv : Convex ℝ Mset)
  {μ L ε B η : ℝ} (hη : 0 ≤ η) (hA : Assumption1 Yset Mset D φ μ L ε)
  (hA2 : Assumption2 Yset Dms D B) {p : SaddleP(n, m)} (hp : p ∈ Optimization.prodSetLp Yset Mset)
include hY_sub hM_sub hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv hη hA hA2 hp

/-- **Sharp Appendix C misspecified drift bound**:
`‖\mathcal{G}_{\mathrm{ms}}(p; p) - \mathcal{G}(p; p)‖ ≤ η * L * B`. -/
theorem ap3_misspecified_drift_le :
    ‖modelPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv Dms φ η p p -
        detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p p‖ ≤
      η * L * B := by
  rcases assumption2_iff.mp hA2 with ⟨hB, hW⟩
  rw [modelPrimalDualStep_def, detPrimalDualMap_def, detPrimalDualMap_def]
  have hproj := (GameTheory.lipschitzWith_one_hilbertProjection (Optimization.prodSetLp Yset Mset)
    (Optimization.nonempty_prodSetLp hY_ne hM_ne)
    (Optimization.isComplete_prodSetLp hY_comp hM_comp)
    (Optimization.convex_prodSetLp hY_conv hM_conv)).dist_le_mul
    (p - η • ∫ z, stochSaddleGrad φ p z ∂(Dms p.fst))
    (p - η • ∫ z, stochSaddleGrad φ p z ∂(D p.fst))
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, show (p - η • ∫ z, stochSaddleGrad φ p z
      ∂(Dms p.fst)) - (p - η • ∫ z, stochSaddleGrad φ p z ∂(D p.fst)) = -η • ((∫ z,
      stochSaddleGrad φ p z ∂(Dms p.fst)) - ∫ z, stochSaddleGrad φ p z ∂(D p.fst)) by
      rw [neg_smul, smul_sub]; abel, norm_smul, norm_neg, Real.norm_of_nonneg hη] at hproj
  have hkr := Performative.norm_integral_sub_integral_le_of_wassersteinEDist_le hA.L_nonneg hB
    (hA.stochSaddleGrad_lip_z p hp)
    (hA.integrable_stochSaddleGrad (Dms p.fst) p (hY_sub hp.1) (hM_sub hp.2))
    (hA.integrable_stochSaddleGrad (D p.fst) p (hY_sub hp.1) (hM_sub hp.2))
    (measurable_edist_unitHyperbox n) (hW p.fst hp.1)
  nlinarith

/-- **Appendix C `√2` misspecified drift bound (`\label{bound1}`, L562–570)**. -/
theorem ap3_misspecified_drift_le_sqrt2 :
    ‖modelPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv Dms φ η p p -
        detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p p‖ ≤
      Real.sqrt 2 * η * L * B := by
  have hB := (assumption2_iff.mp hA2).1
  have h1 := ap3_misspecified_drift_le hY_sub hM_sub hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv
    hη hA hA2 hp
  nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2),
    mul_nonneg (mul_nonneg hη hA.L_nonneg) hB]
end Drift

section Contraction
variable [∀ y, IsProbabilityMeasure (Dms y)] [∀ y, IsProbabilityMeasure (D y)]
  (hY_sub : Yset ⊆ flexDomain n) (hM_sub : Mset ⊆ Performative.nonnegOrthant m)
  (hY_ne : Yset.Nonempty) (hY_closed : IsClosed Yset) (hY_conv : Convex ℝ Yset)
  (hM_ne : Mset.Nonempty) (hM_closed : IsClosed Mset) (hM_conv : Convex ℝ Mset) {μ L ε B η : ℝ}
  (hμ : 0 < μ) (hη : 0 ≤ η) (hrho : 0 ≤ 1 - 2 * η * μ + η ^ 2 * L ^ 2)
  (hA : Assumption1 Yset Mset D φ μ L ε) (hA2 : Assumption2 Yset Dms D B) {p pBar : SaddleP(n, m)}
  (hp : p ∈ Optimization.prodSetLp Yset Mset)
  (hpBar : Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd)
include hY_sub hM_sub hY_ne hY_closed hY_conv hM_ne hM_closed hM_conv hμ hη hrho hA hA2 hp hpBar

/-- **Sharp Appendix C one-step misspecified contraction**:
`‖\mathcal{G}_{\mathrm{ms}}(p; p) - \bar{p}‖ ≤ ϱ ‖p - \bar{p}‖ + η L B`. -/
theorem ap3_one_step_contraction_le :
    ‖modelPrimalDualStep Yset Mset hY_ne hY_closed.isComplete hY_conv
          hM_ne hM_closed.isComplete hM_conv Dms φ η p p - pBar‖ ≤
      Performative.performativeContractionFactor μ L ε η * ‖p - pBar‖ + η * L * B := by
  have hfix : detPrimalDualMap Yset Mset hY_ne hY_closed.isComplete hY_conv
      hM_ne hM_closed.isComplete hM_conv D φ η pBar pBar = pBar := by
    rcases hη.eq_or_lt with rfl | hη_pos
    · rw [detPrimalDualMap_def, zero_smul, sub_zero]
      exact GameTheory.hilbertProjection_eq_self (Optimization.nonempty_prodSetLp hY_ne hM_ne)
        (Optimization.isComplete_prodSetLp hY_closed.isComplete hM_closed.isComplete)
        (Optimization.convex_prodSetLp hY_conv hM_conv) ⟨hpBar.1, hpBar.2.1⟩
    · exact (detPrimalDualMap_fixed_iff_equilibrium hY_sub hM_sub hY_ne hY_closed hY_conv
        hM_ne hM_closed hM_conv hμ hη_pos hA).mpr hpBar
  have htri := ap3_three_term_triangle_bound Yset Mset hY_ne hY_closed.isComplete hY_conv
    hM_ne hM_closed.isComplete hM_conv Dms φ η D p pBar
  have h1 := norm_detPrimalDualMap_sub_at_eqm_le hY_sub hM_sub hY_ne hY_closed.isComplete hY_conv
    hM_ne hM_closed.isComplete hM_conv hη hrho hA hp ⟨hpBar.1, hpBar.2.1⟩
  rw [hfix] at htri h1; rw [Performative.performativeContractionFactor_def]
  linarith [norm_detPrimalDualMap_shift_le hY_sub hM_sub hY_ne hY_closed.isComplete hY_conv
    hM_ne hM_closed.isComplete hM_conv hη hA hp ⟨hpBar.1, hpBar.2.1⟩,
    ap3_misspecified_drift_le hY_sub hM_sub hY_ne hY_closed.isComplete hY_conv
      hM_ne hM_closed.isComplete hM_conv hη hA hA2 hp]

/-- **Appendix C one-step contraction with `√2` factor (`\label{ap.3}`, L573)**. -/
theorem ap3_one_step_contraction_le_sqrt2 :
    ‖modelPrimalDualStep Yset Mset hY_ne hY_closed.isComplete hY_conv
          hM_ne hM_closed.isComplete hM_conv Dms φ η p p - pBar‖ ≤
      Performative.performativeContractionFactor μ L ε η * ‖p - pBar‖ +
        Real.sqrt 2 * η * L * B := by
  have hB := (assumption2_iff.mp hA2).1
  have h1 := ap3_one_step_contraction_le hY_sub hM_sub hY_ne hY_closed hY_conv
    hM_ne hM_closed hM_conv hμ hη hrho hA hA2 hp hpBar
  nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2),
    mul_nonneg (mul_nonneg hη hA.L_nonneg) hB]
end Contraction

/-- **Theorem 2 (`\label{th.2}`, repaired `≤` form)**: under `Assumption1`, `Assumption2`,
`0 < μ`, `ε * L / μ < 1`, nontriviality, compact convex `Yset ⊆ flexDomain n`,
`Mset ⊆ nonnegOrthant m`, and `0 < η < 2 * (μ - ε * L) / (L^2 * (1 - ε^2))`, we obtain
`0 ≤ ϱ < 1`, finite-`k` geometric decay, and `limsup` bounds around `pBar`. -/
theorem th2_misspecified_convergence [∀ y, IsProbabilityMeasure (Dms y)]
    [∀ y, IsProbabilityMeasure (D y)] (hY_sub : Yset ⊆ flexDomain n)
    (hM_sub : Mset ⊆ Performative.nonnegOrthant m) (hY_ne : Yset.Nonempty)
    (hY_compact : IsCompact Yset) (hY_conv : Convex ℝ Yset) (hM_ne : Mset.Nonempty)
    (hM_compact : IsCompact Mset) (hM_conv : Convex ℝ Mset)
    (hnt : (Optimization.prodSetLp Yset Mset).Nontrivial) {μ L ε B η : ℝ} (hμ : 0 < μ)
    (hA : Assumption1 Yset Mset D φ μ L ε) (hA2 : Assumption2 Yset Dms D B)
    (hcontract : ε * L / μ < 1) (hη_pos : 0 < η)
    (hη_lt : η < 2 * (μ - ε * L) / (L ^ 2 * (1 - ε ^ 2)))
    {p₀ : SaddleP(n, m)} (hp₀ : p₀ ∈ Optimization.prodSetLp Yset Mset) :
    let ϱ := Performative.performativeContractionFactor μ L ε η
    let p := modelPrimalDualSeq Yset Mset hY_ne hY_compact.isClosed.isComplete hY_conv
      hM_ne hM_compact.isClosed.isComplete hM_conv Dms φ η p₀
    0 ≤ ϱ ∧ ϱ < 1 ∧ ∃ pBar : SaddleP(n, m),
      IsFlexibleSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd ∧
        (∀ pAlt, IsFlexibleSaddleEquilibrium Yset Mset D φ pAlt.fst pAlt.snd → pAlt = pBar) ∧
        (∀ k : ℕ, ‖p k - pBar‖ ≤ ϱ ^ k * ‖p₀ - pBar‖ + (η * L * B) / (1 - ϱ)) ∧
        (∀ k : ℕ, ‖p k - pBar‖ ≤
          ϱ ^ k * ‖p₀ - pBar‖ + (Real.sqrt 2 * η * L * B) / (1 - ϱ)) ∧
        BddAbove (Set.range fun k ↦ ‖p k - pBar‖) ∧
        Filter.limsup (fun k ↦ ‖p k - pBar‖) Filter.atTop ≤ (η * L * B) / (1 - ϱ) ∧
        Filter.limsup (fun k ↦ ‖p k - pBar‖) Filter.atTop ≤
          (Real.sqrt 2 * η * L * B) / (1 - ϱ) := by
  intro ϱ p
  obtain ⟨hrho, _, hϱ₀, hϱ₁⟩ := Performative.performativeContractionFactor_lt_one hμ
    (hA.mu_le_L hY_sub hY_conv hM_sub hM_conv hnt) hA.eps_nonneg ((div_lt_one hμ).mp hcontract)
    hη_pos hη_lt
  obtain ⟨pBar, hpBar, huniq⟩ := existsUnique_equilibrium_of_assumption1 hY_sub hM_sub hY_ne
    hY_compact.isClosed hY_conv hM_ne hM_compact.isClosed hM_conv hμ hA hcontract
  have hmem : ∀ k : ℕ, p k ∈ Optimization.prodSetLp Yset Mset :=
    Nat.rec hp₀ fun _ _ ↦ modelPrimalDualStep_mem ..
  have hrec1 (k : ℕ) : ‖p (k + 1) - pBar‖ ≤ ϱ * ‖p k - pBar‖ + η * L * B :=
    ap3_one_step_contraction_le hY_sub hM_sub hY_ne hY_compact.isClosed hY_conv hM_ne
      hM_compact.isClosed hM_conv hμ hη_pos.le hrho hA hA2 (hmem k) hpBar
  have hrec2 (k : ℕ) : ‖p (k + 1) - pBar‖ ≤ ϱ * ‖p k - pBar‖ + Real.sqrt 2 * η * L * B :=
    ap3_one_step_contraction_le_sqrt2 hY_sub hM_sub hY_ne hY_compact.isClosed hY_conv hM_ne
      hM_compact.isClosed hM_conv hμ hη_pos.le hrho hA hA2 (hmem k) hpBar
  have hB := (assumption2_iff.mp hA2).1; have hL0 := hA.L_nonneg
  have hc1 : 0 ≤ η * L * B := by positivity
  have hc2 : 0 ≤ Real.sqrt 2 * η * L * B := by positivity
  have h1 := Performative.limsup_le_of_perturbedContraction
    (u := fun k ↦ ‖p k - pBar‖) hϱ₀ hϱ₁ hc1 (fun _ ↦ norm_nonneg _) hrec1
  have h2 := Performative.limsup_le_of_perturbedContraction
    (u := fun k ↦ ‖p k - pBar‖) hϱ₀ hϱ₁ hc2 (fun _ ↦ norm_nonneg _) hrec2
  refine ⟨hϱ₀, hϱ₁, pBar, isFlexibleSaddleEquilibrium_iff.mpr hpBar,
    fun pAlt hpAlt ↦ huniq pAlt (isFlexibleSaddleEquilibrium_iff.mp hpAlt),
    Performative.perturbedContraction_le_of_recurrence hϱ₀ hϱ₁ hc1 hrec1,
    Performative.perturbedContraction_le_of_recurrence hϱ₀ hϱ₁ hc2 hrec2, h1.1, h1.2, h2.2⟩
end Implicit

private lemma ball_domains_props {R : ℝ} (hR : 1 ≤ R) :
    let Yset : Set FlexY(1) := flexDomain 1 ∩ Metric.closedBall 0 R
    let Mset : Set (EuclideanSpace ℝ (Fin 1)) :=
      Performative.nonnegOrthant 1 ∩ Metric.closedBall 0 R
    Yset ⊆ flexDomain 1 ∧ Mset ⊆ Performative.nonnegOrthant 1 ∧ (0 : FlexY(1)) ∈ Yset ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Mset ∧ IsCompact Yset ∧ Convex ℝ Yset ∧ IsCompact Mset ∧
      Convex ℝ Mset ∧ Yset.Nontrivial ∧ Mset.Nontrivial ∧
      (Optimization.prodSetLp Yset Mset).Nontrivial := by
  intro Yset Mset; let y1 : FlexY(1) := WithLp.toLp 2 (WithLp.toLp 2 ![(1 : ℝ)], 0)
  have hY0 : (0 : FlexY(1)) ∈ Yset :=
    ⟨mem_flexDomain_iff.mpr fun _ ↦ le_rfl, Metric.mem_closedBall_self (by positivity)⟩
  have hY1 : y1 ∈ Yset := ⟨mem_flexDomain_iff.mpr fun _ ↦ le_rfl, by
    rw [Metric.mem_closedBall, dist_zero_right, WithLp.prod_norm_eq_of_L2]
    have hn : ‖y1.fst‖ ^ 2 + ‖y1.snd‖ ^ 2 = 1 := by simp [y1, EuclideanSpace.norm_sq_eq]
    simpa [hn] using hR⟩
  have hM0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Mset :=
    ⟨Performative.zero_mem_nonnegOrthant 1, Metric.mem_closedBall_self (by positivity)⟩
  have hM1 : WithLp.toLp 2 ![(1 : ℝ)] ∈ Mset :=
    ⟨Performative.mem_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i; norm_num, by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]; norm_num [hR]⟩
  refine ⟨inter_subset_left, inter_subset_left, hY0, hM0,
    (isCompact_closedBall 0 R).of_isClosed_subset
      ((isClosed_flexDomain 1).inter Metric.isClosed_closedBall) inter_subset_right,
    (convex_flexDomain 1).inter (convex_closedBall 0 R),
    (isCompact_closedBall 0 R).of_isClosed_subset ((Performative.isClosed_nonnegOrthant 1).inter
      Metric.isClosed_closedBall) inter_subset_right,
    (Performative.convex_nonnegOrthant 1).inter (convex_closedBall 0 R),
    ⟨_, hY0, _, hY1, fun h ↦ by have := congrArg (fun y ↦ y.fst 0) h; norm_num [y1] at this⟩,
    ⟨_, hM0, _, hM1, fun h ↦ by have := congrArg (fun v ↦ v 0) h; norm_num at this⟩,
    ⟨0, ⟨hY0, hM0⟩, WithLp.toLp 2 (0, WithLp.toLp 2 ![(1 : ℝ)]), ⟨hY0, hM1⟩,
      fun h ↦ by have := congrArg (fun p ↦ p.snd 0) h; norm_num at this⟩⟩

private lemma quad_saddle_assumption1 {a c ε : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (Yset : Set FlexY(1)) (Mset : Set (EuclideanSpace ℝ (Fin 1)))
    {D : FlexY(1) → Measure ↥(unitHyperbox 1)}
    (hD : ∀ y y', TauCeti.wassersteinEDist 1 (D y) (D y') ≤ ENNReal.ofReal (ε * ‖y - y'‖)) :
    let φ : FlexY(1) → EuclideanSpace ℝ (Fin 1) → ↥(unitHyperbox 1) → ℝ :=
      fun y lam z ↦ (a / 2) * ‖y‖ ^ 2 - (a / 2) * ‖lam‖ ^ 2 + c * (y.fst 0) * (z.1 0)
    Assumption1 Yset Mset D φ a (max a c) ε ∧
      (∀ y lam z, partialGradY φ y lam z =
          a • y + c • WithLp.toLp 2 (z.1, (0 : EuclideanSpace ℝ (Fin 1))) ∧
        partialGradLam φ y lam z = (-a) • lam) := by
  intro φ; let e : ↥(unitHyperbox 1) → FlexY(1) := fun z ↦ WithLp.toLp 2 (z.1, 0)
  have he_cont : Continuous e := by fun_prop
  have hinner (y : FlexY(1)) (z : ↥(unitHyperbox 1)) : ⟪e z, y⟫_ℝ = y.fst 0 * z.1 0 := by
    rw [WithLp.prod_inner_apply]; simp [e, PiLp.inner_apply, mul_comm]
  have hfy (y lam z) : HasFDerivAt (fun y' ↦ φ y' lam z) (innerSL ℝ (a • y + c • e z)) y := by
    convert (((hasFDerivAt_half_norm_sq y).const_smul a).add_const (-(a / 2) * ‖lam‖ ^ 2)).add
      ((innerSL ℝ (c • e z)).hasFDerivAt (x := y)) using 1
    · ext y'; simp [φ, hinner]; ring
    · ext w; simp [innerSL_apply_apply]
  have hflam (y lam z) : HasFDerivAt (fun lam' ↦ φ y lam' z) (innerSL ℝ ((-a) • lam)) lam := by
    convert ((hasFDerivAt_half_norm_sq lam).const_smul (-a)).add_const
      ((a / 2) * ‖y‖ ^ 2 + c * y.fst 0 * z.1 0) using 1
    · ext lam'; simp [φ]; ring
    · ext w; simp
  have hgy (y lam z) := partialGradY_eq_of_hasFDerivAt (hfy y lam z)
  have hglam (y lam z) := partialGradLam_eq_of_hasFDerivAt (hflam y lam z)
  refine ⟨assumption1_iff.mpr ⟨⟨Set.univ, isOpen_univ, subset_univ _, ?_,
      fun y lam _ z ↦ ⟨(hfy y lam z).differentiableAt, (hflam y lam z).differentiableAt⟩,
      ?_, ?_⟩, fun z ↦ ⟨?_, ?_⟩, le_max_of_le_left ha.le, ?_, ?_, hε, fun y _ y' _ ↦ hD y y'⟩,
    fun y lam z ↦ ⟨hgy y lam z, hglam y lam z⟩⟩
  · exact (by dsimp only [φ]; fun_prop :
      Continuous fun q : (FlexY(1) × EuclideanSpace ℝ (Fin 1)) × ↥(unitHyperbox 1) ↦
        φ q.1.1 q.1.2 q.2).continuousOn
  · rw [show (fun q : (FlexY(1) × EuclideanSpace ℝ (Fin 1)) × ↥(unitHyperbox 1) ↦
        partialGradY φ q.1.1 q.1.2 q.2) = fun q ↦ a • q.1.1 + c • e q.2 from
      funext fun _ ↦ hgy ..]
    exact (by fun_prop : Continuous fun q : (FlexY(1) × EuclideanSpace ℝ (Fin 1)) ×
      ↥(unitHyperbox 1) ↦ a • q.1.1 + c • e q.2).continuousOn
  · rw [show (fun q : (FlexY(1) × EuclideanSpace ℝ (Fin 1)) × ↥(unitHyperbox 1) ↦
        partialGradLam φ q.1.1 q.1.2 q.2) = fun q ↦ (-a) • q.1.2 from funext fun _ ↦ hglam ..]
    exact (by fun_prop : Continuous fun q : (FlexY(1) × EuclideanSpace ℝ (Fin 1)) ×
      ↥(unitHyperbox 1) ↦ (-a) • q.1.2).continuousOn
  · intro lam _
    refine strongConvexOn_iff_convex.mpr ⟨convex_flexDomain 1, fun y₁ _ y₂ _ s t _ _ hst ↦ ?_⟩
    simp only [φ, WithLp.add_fst, WithLp.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain rfl := eq_sub_of_add_eq hst; linarith
  · intro y _; rw [strongConcaveOn_iff_convex]
    rw [show (fun lam : EuclideanSpace ℝ (Fin 1) ↦ φ y lam z + a / 2 * ‖lam‖ ^ 2) =
        fun _ ↦ a / 2 * ‖y‖ ^ 2 + c * y.fst 0 * z.1 0 from funext fun _ ↦ by simp only [φ]; ring]
    exact concaveOn_const _ (Performative.convex_nonnegOrthant 1)
  · intro z p₁ _ p₂ _; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_stochSaddleGrad_sub_sq, hgy, hgy, hglam, hglam, mul_pow,
      show ‖p₁ - p₂‖ ^ 2 = ‖p₁.fst - p₂.fst‖ ^ 2 + ‖p₁.snd - p₂.snd‖ ^ 2 by
        simpa only [WithLp.sub_fst, WithLp.sub_snd] using WithLp.prod_norm_sq_eq_of_L2 (p₁ - p₂),
      show (a • p₁.fst + c • e z) - (a • p₂.fst + c • e z) = a • (p₁.fst - p₂.fst) by module,
      show (-a) • p₁.snd - (-a) • p₂.snd = (-a) • (p₁.snd - p₂.snd) by module, norm_smul,
      norm_smul, norm_neg, Real.norm_of_nonneg ha.le, mul_pow, mul_pow]
    nlinarith [pow_le_pow_left₀ ha.le (le_max_left a c) 2,
      sq_nonneg ‖p₁.fst - p₂.fst‖, sq_nonneg ‖p₁.snd - p₂.snd‖]
  · intro p _ z₁ z₂; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_stochSaddleGrad_sub_sq, hgy, hgy, hglam, hglam, sub_self, norm_zero,
      zero_pow two_ne_zero, add_zero, mul_pow,
      show (a • p.fst + c • e z₁) - (a • p.fst + c • e z₂) = c • (e z₁ - e z₂) by module,
      norm_smul, Real.norm_of_nonneg hc, show ‖e z₁ - e z₂‖ = dist z₁ z₂ by
        rw [Subtype.dist_eq, dist_eq_norm, WithLp.prod_norm_eq_of_L2]; simp [e], mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (le_max_right a c) 2) (sq_nonneg _)

/-- **Nontrivial joint satisfiability witness for `th2_misspecified_convergence`**: compact convex
nontrivial domains, `bestResponseShiftMeasure` (`ε = 1 / 2`), `B = 2 > 0`, and `ϱ < 1`. -/
theorem th2_nontrivial_witness :
    let Yset : Set FlexY(1) := flexDomain 1 ∩ Metric.closedBall 0 2
    let Mset : Set (EuclideanSpace ℝ (Fin 1)) :=
      Performative.nonnegOrthant 1 ∩ Metric.closedBall 0 2
    let Ψ : FlexY(1) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ (1 / 2 : ℝ) • y.fst + WithLp.toLp 2 ![1 / 4]
    let D := bestResponseShiftMeasure Ψ (Measure.dirac 0)
    let Dms := bestResponseShiftMeasure (fun _ ↦ WithLp.toLp 2 ![1 / 2]) (Measure.dirac 0)
    let φ : FlexY(1) → EuclideanSpace ℝ (Fin 1) → ↥(unitHyperbox 1) → ℝ :=
      fun y lam z ↦ (2 / 2 : ℝ) * ‖y‖ ^ 2 - (2 / 2 : ℝ) * ‖lam‖ ^ 2 + 1 * (y.fst 0) * (z.1 0)
    let μ : ℝ := 2; let L : ℝ := 2; let ε : ℝ := 1 / 2; let B : ℝ := 2; let η : ℝ := 1 / 2
    0 < ε ∧ 0 < B ∧ 0 < μ ∧ ε * L / μ < 1 ∧ 0 < η ∧ η < 2 * (μ - ε * L) / (L ^ 2 * (1 - ε ^ 2)) ∧
      Yset.Nontrivial ∧ Mset.Nontrivial ∧ (Optimization.prodSetLp Yset Mset).Nontrivial ∧
      Assumption1 Yset Mset D φ μ L ε ∧ Assumption2 Yset Dms D B ∧
      0 ≤ Performative.performativeContractionFactor μ L ε η ∧
      Performative.performativeContractionFactor μ L ε η < 1 := by
  intro Yset Mset Ψ D Dms φ μ L ε B η
  obtain ⟨hY_sub, hM_sub, hY0, hM0, hY_comp, hY_conv, hM_comp, hM_conv, hY_nt, hM_nt, hnt⟩ :=
    ball_domains_props (by norm_num : (1 : ℝ) ≤ 2)
  have hD_sens : Performative.IsEpsilonSensitive D ε :=
    isEpsilonSensitive_bestResponseShiftMeasure (Measure.dirac 0) (by norm_num [ε]) fun y y' ↦ by
      rw [show Ψ y - Ψ y' = (1 / 2 : ℝ) • (y.fst - y'.fst) by ext i; simp [Ψ]; ring,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using WithLp.dist_fst_le y y')
        (by norm_num)
  have hquad := quad_saddle_assumption1 (ε := ε) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num [ε]) Yset Mset
    (fun y y' ↦ by simpa only [dist_eq_norm] using hD_sens.wassersteinEDist_le y y')
  have hA1 : Assumption1 Yset Mset D φ μ L ε := (show max (2 : ℝ) 1 = L by norm_num [L]) ▸ hquad.1
  have hA2 : Assumption2 Yset Dms D B := ⟨by norm_num [B], fun y _ ↦ by
    simpa only [B, show 2 * Real.sqrt (1 : ℕ) = 2 by simp] using
      wassersteinEDist_le_two_sqrt_of_unitHyperbox (Dms y) (D y)⟩
  have hconv := th2_misspecified_convergence hY_sub hM_sub ⟨0, hY0⟩ hY_comp hY_conv ⟨0, hM0⟩
    hM_comp hM_conv hnt (μ := μ) (L := L) (ε := ε) (B := B) (η := η) (by norm_num [μ]) hA1 hA2
    (by norm_num [ε, L, μ]) (by norm_num [η]) (by norm_num [η, μ, L, ε]) (p₀ := 0) ⟨hY0, hM0⟩
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hY_nt, hM_nt, hnt, hA1, hA2, hconv.1, hconv.2.1⟩

/-- **Theorem 2 literal-equality counterexample (`main-arXiv.tex` L328, `arXiv:2403.03847v1`)**:
`B = 1 > 0`, `μ = L = 1`, `ε = 0`, `η = 1`, `Dms = D`, yet `limsup = 0 < √2 η L B / (1 - ϱ)`. -/
theorem errata_th2_equality_counterexample :
    let Yset : Set FlexY(1) := flexDomain 1 ∩ Metric.closedBall 0 1
    let Mset : Set (EuclideanSpace ℝ (Fin 1)) :=
      Performative.nonnegOrthant 1 ∩ Metric.closedBall 0 1
    let z0 : ↥(unitHyperbox 1) := ⟨0, zero_mem_unitHyperbox 1⟩
    let D : FlexY(1) → Measure ↥(unitHyperbox 1) := fun _ ↦ Measure.dirac z0
    let Dms := D
    let φ : FlexY(1) → EuclideanSpace ℝ (Fin 1) → ↥(unitHyperbox 1) → ℝ :=
      fun y lam z ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖lam‖ ^ 2 + 1 * (y.fst 0) * (z.1 0)
    let μ : ℝ := 1; let L : ℝ := 1; let ε : ℝ := 0; let B : ℝ := 1; let η : ℝ := 1
    let ϱ := Performative.performativeContractionFactor μ L ε η; let p₀ : SaddleP(1, 1) := 0
    0 < B ∧ 0 < μ ∧ ε * L / μ < 1 ∧ 0 < η ∧ η < 2 * (μ - ε * L) / (L ^ 2 * (1 - ε ^ 2)) ∧
      Yset ⊆ flexDomain 1 ∧ Mset ⊆ Performative.nonnegOrthant 1 ∧ IsCompact Yset ∧ Convex ℝ Yset ∧
      IsCompact Mset ∧ Convex ℝ Mset ∧ p₀ ∈ Optimization.prodSetLp Yset Mset ∧
      (Optimization.prodSetLp Yset Mset).Nontrivial ∧ Assumption1 Yset Mset D φ μ L ε ∧
      Assumption2 Yset Dms D B ∧
      ∃ pBar, IsFlexibleSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd ∧
        (∀ hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv,
          let p := modelPrimalDualSeq Yset Mset hY_ne hY_comp hY_conv
            hM_ne hM_comp hM_conv Dms φ η p₀
          Filter.limsup (fun k ↦ ‖p k - pBar‖) Filter.atTop = 0 ∧
          Filter.limsup (fun k ↦ ‖p k - pBar‖) Filter.atTop <
            (Real.sqrt 2 * η * L * B) / (1 - ϱ)) := by
  intro Yset Mset z0 D Dms φ μ L ε B η ϱ p₀
  obtain ⟨hY_sub, hM_sub, hY0, hM0, hY_comp, hY_conv, hM_comp, hM_conv, _, _, hnt⟩ :=
    ball_domains_props (le_refl (1 : ℝ))
  have hquad := quad_saddle_assumption1 (ε := ε) (D := D) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num [ε]) Yset Mset
    (fun y y' ↦ by simp [D, ε, TauCeti.wassersteinEDist_self])
  have hA1 : Assumption1 Yset Mset D φ μ L ε := (show max (1 : ℝ) 1 = L by norm_num [L]) ▸ hquad.1
  have hA2 : Assumption2 Yset Dms D B :=
    ⟨by norm_num [B], fun y _ ↦ by simp [Dms, D, TauCeti.wassersteinEDist_self]⟩
  have hgrad0 : stochSaddleGrad φ 0 z0 = 0 := by
    have h0 := hquad.2 0 0 z0; apply WithLp.ofLp_injective 2; ext i
    · rw [WithLp.ofLp_fst, stochSaddleGrad_fst, show (0 : SaddleP(1, 1)).fst = 0 from rfl,
        show (0 : SaddleP(1, 1)).snd = 0 from rfl, h0.1]; simp [z0]
    · rw [WithLp.ofLp_snd, stochSaddleGrad_snd, show (0 : SaddleP(1, 1)).fst = 0 from rfl,
        show (0 : SaddleP(1, 1)).snd = 0 from rfl, h0.2]; simp
  have hint0 : ∫ z, stochSaddleGrad φ 0 z ∂(D 0) = 0 := by simp only [D, integral_dirac, hgrad0]
  have hp0_eq : IsFlexibleSaddleEquilibrium Yset Mset D φ p₀.fst p₀.snd := by
    rw [isFlexibleSaddleEquilibrium_iff, equilibrium_iff_vi hY_sub hM_sub ⟨0, hY0⟩
      hY_comp.isClosed hY_conv ⟨0, hM0⟩ hM_comp.isClosed hM_conv (by norm_num [μ]) hA1,
      GameTheory.isVariationalInequalitySol_iff]
    exact ⟨⟨hY0, hM0⟩, fun q _ ↦ by
      change 0 ≤ ⟪∫ z, stochSaddleGrad φ 0 z ∂(D 0), q - 0⟫_ℝ; simp [hint0]⟩
  have hϱ_zero : ϱ = 0 := by
    simp only [ϱ, μ, L, ε, η, Performative.performativeContractionFactor_def]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hY_sub, hM_sub,
    hY_comp, hY_conv, hM_comp, hM_conv, ⟨hY0, hM0⟩, hnt, hA1, hA2, 0, hp0_eq, ?_⟩
  intro hY_ne hY_c hY_cv hM_ne hM_c hM_cv p
  have hp_zero : ∀ k : ℕ, p k = 0 := Nat.rec rfl fun k ih ↦ by
    change modelPrimalDualStep Yset Mset hY_ne hY_c hY_cv hM_ne hM_c hM_conv Dms φ η (p k) (p k)
      = 0
    rw [ih, modelPrimalDualStep_def, detPrimalDualMap_def,
      show (0 : SaddleP(1, 1)).fst = 0 from rfl, show Dms 0 = D 0 from rfl, hint0, smul_zero,
      sub_zero]
    exact GameTheory.hilbertProjection_eq_self (Optimization.nonempty_prodSetLp hY_ne hM_ne)
      (Optimization.isComplete_prodSetLp hY_c hM_c)
      (Optimization.convex_prodSetLp hY_cv hM_cv) ⟨hY0, hM0⟩
  have hlim : Filter.limsup (fun k ↦ ‖p k - 0‖) Filter.atTop = 0 := by
    rw [show (fun k ↦ ‖p k - 0‖) = fun _ ↦ (0 : ℝ) from funext fun k ↦ by simp [hp_zero k]]
    exact Filter.Tendsto.limsup_eq tendsto_const_nhds
  refine ⟨hlim, ?_⟩; rw [hlim, hϱ_zero, sub_zero, div_one]; norm_num [η, L, B]

/-! ### FleX-O guarding and inner rounding workflow -/

section FlexGuard
variable {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
  (hne : (robustIneqSet h).Nonempty) (hcomp : IsComplete (robustIneqSet h))
  (hconv : Convex ℝ (robustIneqSet h)) (yT : FlexY(n))

/-- **FleX-O guarding projection step (`\label{robustproject}`, L353–357)**. -/
noncomputable def flexoGuardProject : FlexY(n) :=
  GameTheory.hilbertProjection (robustIneqSet h) hne hcomp hconv yT
/-- Definitional unfolding of `flexoGuardProject`. -/
theorem flexoGuardProject_def : flexoGuardProject h hne hcomp hconv yT =
    GameTheory.hilbertProjection (robustIneqSet h) hne hcomp hconv yT := by rfl
/-- The guarded projection `flexoGuardProject` belongs to `robustIneqSet h`. -/
theorem flexoGuardProject_mem : flexoGuardProject h hne hcomp hconv yT ∈ robustIneqSet h :=
  GameTheory.hilbertProjection_mem (robustIneqSet h) hne hcomp hconv yT

/-- **Guarding optimality (`\label{eq.p4}`, `P_{4,d}`)**: `flexoGuardProject h ... yT` minimizes
`(1 / 2) * ‖y - yT‖^2` over `robustIneqSet h`. -/
theorem flexoGuardProject_isMinOn_p4 : IsMinOn (fun y ↦ (1 / 2 : ℝ) * ‖y - yT‖ ^ 2)
    (robustIneqSet h) (flexoGuardProject h hne hcomp hconv yT) := by
  intro y hy; set yStar := flexoGuardProject h hne hcomp hconv yT
  have hle := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv yT hy
  rw [← flexoGuardProject_def] at hle
  have hinner : 0 ≤ ⟪y - yStar, yStar - yT⟫_ℝ := by
    rw [real_inner_comm, show yStar - yT = -(yT - yStar) by abel, inner_neg_left, neg_nonneg]
    exact hle
  have hexp := norm_add_sq_real (y - yStar) (yStar - yT)
  rw [show (y - yStar) + (yStar - yT) = y - yT by abel] at hexp
  change (1 / 2 : ℝ) * ‖yStar - yT‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y - yT‖ ^ 2
  nlinarith [sq_nonneg ‖y - yStar‖]
end FlexGuard

/-- Under `0 ≤ δ` and `unitHyperbox n` support, `flexoGuardProject` is joint-chance-feasible. -/
theorem flexoGuardProject_mem_jointChanceFeasibleSet {n m : ℕ}
    {D : FlexY(n) → Measure (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hsupp : ∀ y ∈ flexDomain n, D y (unitHyperbox n)ᶜ = 0)
    (hne : (robustIneqSet h).Nonempty) (hcomp : IsComplete (robustIneqSet h))
    (hconv : Convex ℝ (robustIneqSet h)) (yT : FlexY(n)) :
    flexoGuardProject h hne hcomp hconv yT ∈ jointChanceFeasibleSet D h δ :=
  robustIneqSet_subset_jointChanceFeasibleSet hδ hsupp
    (flexoGuardProject_mem h hne hcomp hconv yT)

/-- **FleX-O inner rounding step (L358–359)**: replaces `y.snd` with `β'`. -/
def flexoInnerRound {n : ℕ} (y : FlexY(n)) (β' : EuclideanSpace ℝ (Fin n)) : FlexY(n) :=
  WithLp.toLp 2 (y.fst, β')
/-- Definitional unfolding of `flexoInnerRound`. -/
theorem flexoInnerRound_def {n : ℕ} (y : FlexY(n)) (β' : EuclideanSpace ℝ (Fin n)) :
    flexoInnerRound y β' = WithLp.toLp 2 (y.fst, β') := by rfl
/-- Nominal decision coordinate of `flexoInnerRound`. -/
@[simp, grind =] theorem flexoInnerRound_fst {n : ℕ} (y : FlexY(n))
    (β' : EuclideanSpace ℝ (Fin n)) : (flexoInnerRound y β').fst = y.fst := by rfl
/-- Flexibility radius coordinate of `flexoInnerRound`. -/
@[simp, grind =] theorem flexoInnerRound_snd {n : ℕ} (y : FlexY(n))
    (β' : EuclideanSpace ℝ (Fin n)) : (flexoInnerRound y β').snd = β' := by rfl

/-- Inner rounding `β' ≤ y.snd` shrinks the user-choice hyperbox. -/
theorem userChoiceBox_flexoInnerRound_subset {n : ℕ} {y : FlexY(n)}
    {β' : EuclideanSpace ℝ (Fin n)} (hβ : ∀ i, β' i ≤ y.snd i) :
    userChoiceBox (flexoInnerRound y β').fst (flexoInnerRound y β').snd ⊆
      userChoiceBox y.fst y.snd :=
  flexoInnerRound_fst y β' ▸ flexoInnerRound_snd y β' ▸ userChoiceBox_mono hβ

/-- Inner rounding with `0 ≤ β' i ≤ y.snd i` preserves membership in `flexFeasibleSet X`. -/
theorem flexoInnerRound_mem_flexFeasibleSet {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {y : FlexY(n)} {β' : EuclideanSpace ℝ (Fin n)} (hy : y ∈ flexFeasibleSet X)
    (hβ : ∀ i, 0 ≤ β' i ∧ β' i ≤ y.snd i) : flexoInnerRound y β' ∈ flexFeasibleSet X := by
  have hdom : flexoInnerRound y β' ∈ flexDomain n :=
    mem_flexDomain_iff.mpr fun i ↦ flexoInnerRound_snd y β' ▸ (hβ i).1
  rw [mem_flexFeasibleSet_iff_userChoiceBox_subset hdom]
  exact (userChoiceBox_flexoInnerRound_subset fun i ↦ (hβ i).2).trans
    ((mem_flexFeasibleSet_iff_userChoiceBox_subset (mem_flexFeasibleSet_iff.mp hy).1).mp hy)

/-- Inner rounding with `0 ≤ β' i ≤ y.snd i` preserves membership in `robustIneqSet h`. -/
theorem flexoInnerRound_mem_robustIneqSet {n m : ℕ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {y : FlexY(n)} {β' : EuclideanSpace ℝ (Fin n)} (hy : y ∈ robustIneqSet h)
    (hβ : ∀ i, 0 ≤ β' i ∧ β' i ≤ y.snd i) : flexoInnerRound y β' ∈ robustIneqSet h := by
  rw [robustIneqSet_eq_flexFeasibleSet] at hy ⊢; exact flexoInnerRound_mem_flexFeasibleSet hy hβ

/-! ### Section 5 numerical-experiment models -/

/-- Section 5 cost objective (Eq. (20), L377). -/
noncomputable def section5Cost {n : ℕ} (epsX epsBeta : ℝ) (w : Fin n → ℝ) (y : FlexY(n)) : ℝ :=
  (epsX / 2) * ‖y.fst‖ ^ 2 + ∑ i, w i * quadPenalty epsBeta (y.snd i)
/-- Definitional unfolding of `section5Cost`. -/
theorem section5Cost_def {n : ℕ} (epsX epsBeta : ℝ) (w : Fin n → ℝ) (y : FlexY(n)) :
    section5Cost epsX epsBeta w y =
      (epsX / 2) * ‖y.fst‖ ^ 2 + ∑ i, w i * quadPenalty epsBeta (y.snd i) := by rfl
/-- Evaluation of `section5Cost`. -/
@[simp, grind =] theorem section5Cost_apply {n : ℕ} (epsX epsBeta : ℝ) (w : Fin n → ℝ)
    (y : FlexY(n)) : section5Cost epsX epsBeta w y =
      (epsX / 2) * ‖y.fst‖ ^ 2 + ∑ i, w i * quadPenalty epsBeta (y.snd i) := by rfl

/-- Identification of `section5Cost` with `phiFlexObj`. -/
theorem section5Cost_eq_phiFlexObj {n : ℕ} (epsX epsBeta : ℝ) (w : Fin n → ℝ) :
    section5Cost epsX epsBeta w = phiFlexObj w (fun _ ↦ quadPenalty epsBeta)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (epsX / 2) * ‖x‖ ^ 2) := by
  ext y'; simp [section5Cost_apply, phiFlexObj_apply]

/-- Strong convexity of `section5Cost` on any convex set `S`. -/
theorem strongConvexOn_section5Cost {n : ℕ} {S : Set FlexY(n)} (hS : Convex ℝ S)
    {epsX epsBeta w_min : ℝ} {w : Fin n → ℝ} (hβ : 0 ≤ epsBeta) (hw : ∀ i, w_min ≤ w i) :
    StrongConvexOn S (min epsX (w_min * epsBeta)) (section5Cost epsX epsBeta w) := by
  have hf : StrongConvexOn Set.univ epsX
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (epsX / 2) * ‖x‖ ^ 2) :=
    strongConvexOn_iff_convex.mpr (by simpa [sub_self] using convexOn_const (0 : ℝ) convex_univ)
  rw [section5Cost_eq_phiFlexObj]; exact strongConvexOn_phiFlexObj_quadPenalty hS hw hβ hf

/-- Adjacent-office difference matrix `D ∈ ℝ^{6 × 7}` for the `n = 7` corridor (L379). -/
def corridorDiffMatrix : Matrix (Fin 6) (Fin 7) ℝ :=
  Matrix.of fun j i ↦ if i = j.castSucc then (1 : ℝ) else if i = j.succ then -1 else 0
/-- Definitional unfolding of `corridorDiffMatrix`. -/
theorem corridorDiffMatrix_def : corridorDiffMatrix = Matrix.of fun (j : Fin 6) (i : Fin 7) ↦
    if i = j.castSucc then (1 : ℝ) else if i = j.succ then -1 else 0 := by rfl
/-- Entrywise evaluation of `corridorDiffMatrix`. -/
@[simp, grind =] theorem corridorDiffMatrix_apply (j : Fin 6) (i : Fin 7) :
    corridorDiffMatrix j i =
      if i = j.castSucc then (1 : ℝ) else if i = j.succ then -1 else 0 := by rfl

/-- Row action of `corridorDiffMatrix` computes `x j.castSucc - x j.succ`. -/
theorem corridorDiffMatrix_mulVec (x : Fin 7 → ℝ) (j : Fin 6) :
    corridorDiffMatrix.mulVec x j = x j.castSucc - x j.succ := by
  have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ (i := j)).ne
  simp only [Matrix.mulVec, dotProduct, corridorDiffMatrix_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ show (if i = j.castSucc then (1 : ℝ) else
      if i = j.succ then -1 else 0) * x i = (if i = j.castSucc then x i else 0) +
      (if i = j.succ then -x i else 0) by
      by_cases h1 : i = j.castSucc <;> by_cases h2 : i = j.succ <;> simp_all,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [Finset.mem_univ]; ring

/-- True shift `\Psi_{\mathrm{true}}(y)` in Section 5 (`\label{truemodel}`, L382–388). -/
noncomputable def section5TrueShift {n : ℕ} (y : FlexY(n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if y.fst i ≤ 19 then y.snd i * (19 - y.fst i)
    else if (20.5 : ℝ) ≤ y.fst i then -y.snd i * (y.fst i - 20.5) else 0
/-- Definitional unfolding of `section5TrueShift`. -/
theorem section5TrueShift_def {n : ℕ} (y : FlexY(n)) : section5TrueShift y =
    WithLp.toLp 2 fun i ↦ if y.fst i ≤ 19 then y.snd i * (19 - y.fst i)
      else if (20.5 : ℝ) ≤ y.fst i then -y.snd i * (y.fst i - 20.5) else 0 := by rfl
/-- Coordinatewise evaluation of `section5TrueShift`. -/
@[simp, grind =] theorem section5TrueShift_apply {n : ℕ} (y : FlexY(n)) (i : Fin n) :
    section5TrueShift y i = if y.fst i ≤ 19 then y.snd i * (19 - y.fst i)
      else if (20.5 : ℝ) ≤ y.fst i then -y.snd i * (y.fst i - 20.5) else 0 := by rfl

/-- Deterministic misspecified model map in Section 5 (Eq. (22), L391). -/
noncomputable def section5MisspecMap {n : ℕ} (y : FlexY(n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ clampUnitInterval (-y.snd i * (y.fst i - 19.75))
/-- Definitional unfolding of `section5MisspecMap`. -/
theorem section5MisspecMap_def {n : ℕ} (y : FlexY(n)) : section5MisspecMap y =
    WithLp.toLp 2 fun i ↦ clampUnitInterval (-y.snd i * (y.fst i - 19.75)) := by rfl
/-- Coordinatewise evaluation of `section5MisspecMap`. -/
@[simp, grind =] theorem section5MisspecMap_apply {n : ℕ} (y : FlexY(n)) (i : Fin n) :
    section5MisspecMap y i = clampUnitInterval (-y.snd i * (y.fst i - 19.75)) := by rfl

/-- Every output of `section5MisspecMap` lies in `unitHyperbox n`. -/
theorem section5MisspecMap_mem_unitHyperbox {n : ℕ} (y : FlexY(n)) :
    section5MisspecMap y ∈ unitHyperbox n :=
  mem_unitHyperbox_iff.mpr fun i ↦ section5MisspecMap_apply y i ▸ clampUnitInterval_mem_Icc _

/-- Maximum expected constraint violation `max_j E[h_j(y.fst + diagMul z y.snd)]` (L408–410). -/
noncomputable def maxExpectedConstraintViolation {n m : ℕ}
    (D : FlexY(n) → Measure (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (y : FlexY(n)) : ℝ := ⨆ j : Fin m, ∫ z, h (y.fst + diagMul z y.snd) j ∂(D y)
/-- Definitional unfolding of `maxExpectedConstraintViolation`. -/
theorem maxExpectedConstraintViolation_def {n m : ℕ}
    (D : FlexY(n) → Measure (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (y : FlexY(n)) : maxExpectedConstraintViolation D h y =
      ⨆ j : Fin m, ∫ z, h (y.fst + diagMul z y.snd) j ∂(D y) := by rfl

/-- Nonpositivity of `maxExpectedConstraintViolation` iff every component integral is `≤ 0`. -/
theorem maxExpectedConstraintViolation_nonpos_iff {n m : ℕ}
    (D : FlexY(n) → Measure (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (y : FlexY(n)) : maxExpectedConstraintViolation D h y ≤ 0 ↔
      ∀ j : Fin m, ∫ z, h (y.fst + diagMul z y.snd) j ∂(D y) ≤ 0 := by
  rw [maxExpectedConstraintViolation_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    exact ciSup_le_iff (Set.Finite.bddAbove (Set.finite_range _))

end Papers.arxiv_2403_03847
