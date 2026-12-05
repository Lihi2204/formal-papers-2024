module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.CouplingUnconstrained
public import Papers.arxiv_2411_17667.GaussianTail

import Mathlib.Probability.Independence.Basic

/-!
# Constraint Set `B`, Normalizing Function `Z(w)`, and Lemma 1

Formalizes the polygonal constraint set `B` (`\label{B_set_def}`), the log-normalizing function
`Z(w) = log P(ξ ∈ B | w)` (`\label{Z_w_def}`), the constrained densities, the mixture
decomposition identity (`eq. 437`), and **Lemma 1 (`\label{unconstrained_prob}`, eq. 442)** of
Section 4.2 and Appendix Section 7.1 of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 403--450 and 838--861).

## Main declarations

- `Papers.«arxiv-2411.17667».constraintThreshold` and
  `Papers.«arxiv-2411.17667».constraintSetB`.
- `Papers.«arxiv-2411.17667».couplingNormConst` and
  `Papers.«arxiv-2411.17667».logCouplingNormConst`.
- `Papers.«arxiv-2411.17667».one_sub_le_couplingNormConst` and
  `Papers.«arxiv-2411.17667».log_one_sub_le_logCouplingNormConst`: **Lemma 1**.
- `Papers.«arxiv-2411.17667».constrainedForwardDensity`,
  `Papers.«arxiv-2411.17667».constrainedMarginalDensity`,
  `Papers.«arxiv-2411.17667».constrainedReverseDensity`,
  `Papers.«arxiv-2411.17667».constrainedReverseMeasure`,
  `Papers.«arxiv-2411.17667».posteriorDensity_eq_integral_constrained`.

## Source correspondence

- Equations (403)--(437) (`\label{B_set_def}`, `\label{Z_w_def}`) and Lemma 1
  (`\label{unconstrained_prob}`, eq. 442 & lines 838--861).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

/-! ### 3. Constraint Set `B`, Normalizing Constant `Z(w)`, and Lemma 1
(`\label{unconstrained_prob}`) -/

section ConstrainedCoupling

/-- Threshold `N + z_{δ/(2Kd)} * √(N / ρ)` defining the constraint set `B` (`eq. 403`). -/
def constraintThreshold (N K d : ℕ) (ρ δ : ℝ) : ℝ :=
  (N : ℝ) + stdGaussianUpperQuantile (δ / (2 * (K : ℝ) * (d : ℝ))) * √((N : ℝ) / ρ)

theorem constraintThreshold_def (N K d : ℕ) (ρ δ : ℝ) :
    constraintThreshold N K d ρ δ =
      (N : ℝ) + stdGaussianUpperQuantile (δ / (2 * (K : ℝ) * (d : ℝ))) * √((N : ℝ) / ρ) := rfl

theorem constraintThreshold_pos {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < constraintThreshold N K d ρ δ := by
  have hKd : (1 : ℝ) ≤ (K : ℝ) * (d : ℝ) := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have : (1 : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  have hα0 : 0 < δ / (2 * (K : ℝ) * (d : ℝ)) := by positivity
  have hαhalf : δ / (2 * (K : ℝ) * (d : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hz_nn := stdGaussianUpperQuantile_nonneg hα0 hαhalf
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [constraintThreshold_def]
  positivity

/-- Constrained support set `B = {ξ : max_{j,k} |∑_i x_{i,j} ξ_{i,k}| ≤ constraintThreshold}`
(`\label{B_set_def}`, eq. 403). -/
def constraintSetB {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin N × Fin K)) :=
  {ξ : EuclideanSpace ℝ (Fin N × Fin K) |
    ∀ (j : Fin d) (k : Fin K), |∑ i : Fin N, x i j * ξ (i, k)| ≤ constraintThreshold N K d ρ δ}

theorem mem_constraintSetB_iff {N K d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)} {ρ δ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} :
    ξ ∈ constraintSetB x ρ δ ↔
      ∀ (j : Fin d) (k : Fin K),
        |∑ i : Fin N, x i j * ξ (i, k)| ≤ constraintThreshold N K d ρ δ := Iff.rfl

theorem convex_constraintSetB {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ δ : ℝ) :
    Convex ℝ (constraintSetB (K := K) x ρ δ) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab j k
  have hlin : ∑ i : Fin N, x i j * (a • ξ₁ + b • ξ₂) (i, k) =
      a * (∑ i : Fin N, x i j * ξ₁ (i, k)) + b * (∑ i : Fin N, x i j * ξ₂ (i, k)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin]
  calc |a * (∑ i : Fin N, x i j * ξ₁ (i, k)) + b * (∑ i : Fin N, x i j * ξ₂ (i, k))|
      ≤ |a * (∑ i : Fin N, x i j * ξ₁ (i, k))| + |b * (∑ i : Fin N, x i j * ξ₂ (i, k))| :=
        abs_add_le _ _
    _ = a * |∑ i : Fin N, x i j * ξ₁ (i, k)| + b * |∑ i : Fin N, x i j * ξ₂ (i, k)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * constraintThreshold N K d ρ δ + b * constraintThreshold N K d ρ δ := by
        gcongr
        · exact hξ₁ j k
        · exact hξ₂ j k
    _ = constraintThreshold N K d ρ δ := by rw [← add_mul, hab, one_mul]

theorem isClosed_constraintSetB {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ δ : ℝ) :
    IsClosed (constraintSetB (K := K) x ρ δ) := by
  have heq : constraintSetB (K := K) x ρ δ = ⋂ j : Fin d, ⋂ k : Fin K,
      {ξ : EuclideanSpace ℝ (Fin N × Fin K) |
        |∑ i : Fin N, x i j * ξ (i, k)| ≤ constraintThreshold N K d ρ δ} := by
    ext ξ; simp [mem_constraintSetB_iff]
  rw [heq]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
  fun_prop

theorem measurableSet_constraintSetB {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ δ : ℝ) :
    MeasurableSet (constraintSetB (K := K) x ρ δ) :=
  (isClosed_constraintSetB x ρ δ).measurableSet

theorem zero_mem_interior_constraintSetB {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (0 : EuclideanSpace ℝ (Fin N × Fin K)) ∈ interior (constraintSetB x ρ δ) := by
  let U : Set (EuclideanSpace ℝ (Fin N × Fin K)) :=
    ⋂ j : Fin d, ⋂ k : Fin K,
      {ξ : EuclideanSpace ℝ (Fin N × Fin K) |
        |∑ i : Fin N, x i j * ξ (i, k)| < constraintThreshold N K d ρ δ}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦ isOpen_lt
      (by fun_prop) continuous_const
  have hU_sub : U ⊆ constraintSetB x ρ δ := fun ξ hξ j k ↦ by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hξ
    exact (hξ j k).le
  refine interior_mono hU_sub ?_
  rw [hU_open.interior_eq]
  simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, PiLp.zero_apply, mul_zero,
    Finset.sum_const_zero, abs_zero]
  exact fun _ _ ↦ constraintThreshold_pos hN hK h₁ hρ hδ0 hδ1

/-- Normalizing constant `P(ξ ∈ B | w)` (`denominator of eq. 408`). -/
def couplingNormConst {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ δ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  ∫ ξ in constraintSetB x ρ δ, forwardGaussianDensity x ρ w ξ

/-- Log-normalizing function `Z(w) = log P(ξ ∈ B | w)` (`\label{Z_w_def}`, eq. 415). -/
def logCouplingNormConst {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ δ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  Real.log (couplingNormConst x ρ δ w)

theorem couplingNormConst_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ δ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    couplingNormConst x ρ δ w =
      ∫ ξ in constraintSetB x ρ δ, forwardGaussianDensity x ρ w ξ := rfl

theorem logCouplingNormConst_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ δ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    logCouplingNormConst x ρ δ w = Real.log (couplingNormConst x ρ δ w) := rfl

theorem couplingNormConst_eq_measureReal {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    couplingNormConst x ρ δ w = (forwardGaussianMeasure x ρ w).real (constraintSetB x ρ δ) := by
  rw [couplingNormConst, forwardGaussianMeasure_eq_withDensity x hρ w, measureReal_def,
    withDensity_apply _ (measurableSet_constraintSetB x ρ δ)]
  have hnn : ∀ ξ, 0 ≤ forwardGaussianDensity x ρ w ξ := forwardGaussianDensity_nonneg x ρ w
  have hint : IntegrableOn (forwardGaussianDensity x ρ w) (constraintSetB x ρ δ) volume := by
    have huniv := (instIsProbabilityMeasureForwardGaussianMeasure x ρ w).measure_univ
    rw [forwardGaussianMeasure_eq_withDensity x hρ w, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at huniv
    refine ⟨(continuous_forwardGaussianDensity_right x hρ w).aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral]
    calc (∫⁻ ξ in constraintSetB x ρ δ, ‖forwardGaussianDensity x ρ w ξ‖ₑ)
        ≤ ∫⁻ ξ, ‖forwardGaussianDensity x ρ w ξ‖ₑ := setLIntegral_le_lintegral _ _
      _ = 1 := by simpa only [Real.eNorm_eq_ofReal (hnn _)] using huniv
      _ < ⊤ := ENNReal.one_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
  rw [← hof, ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_constraintSetB x ρ δ)
    fun ξ _ ↦ hnn ξ)]

theorem couplingNormConst_le_one {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    couplingNormConst x ρ δ w ≤ 1 := by
  rw [couplingNormConst_eq_measureReal x hρ δ w, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using prob_le_one (μ := forwardGaussianMeasure x ρ w) (s := constraintSetB x ρ δ))

private theorem hasLaw_sum_coord_forwardGaussianMeasure {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (j : Fin d) (k : Fin K) :
    HasLaw (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦
        ∑ i : Fin N, x i j * (ξ (i, k) - ⟪neuronBlock k w, x i⟫))
      (gaussianReal 0 ⟨(∑ i : Fin N, x i j ^ 2) / ρ, by positivity⟩)
      (forwardGaussianMeasure x ρ w) := by
  let P₀ := Measure.pi fun p : Fin N × Fin K ↦
    gaussianReal ⟪neuronBlock p.2 w, x p.1⟫ (Real.toNNReal (1 / ρ))
  have hP₀_ind : iIndepFun (fun p (f : Fin N × Fin K → ℝ) ↦ f p) P₀ :=
    iIndepFun_pi fun p ↦ aemeasurable_id
  have hP₀_law (p : Fin N × Fin K) :
      HasLaw (fun f : Fin N × Fin K → ℝ ↦ f p)
        (gaussianReal ⟪neuronBlock p.2 w, x p.1⟫ (Real.toNNReal (1 / ρ))) P₀ :=
    ⟨(measurable_pi_apply p).aemeasurable, (measurePreserving_eval
      (fun q : Fin N × Fin K ↦ gaussianReal ⟪neuronBlock q.2 w, x q.1⟫ (Real.toNNReal (1 / ρ)))
      p).map_eq⟩
  let Y : Fin N → (Fin N × Fin K → ℝ) → ℝ :=
    fun i f ↦ x i j * (f (i, k) - ⟪neuronBlock k w, x i⟫)
  have hY_ind : iIndepFun Y P₀ := by
    have hinj : Function.Injective (fun i : Fin N ↦ (i, k)) := fun i₁ i₂ h ↦ (Prod.mk.inj h).1
    exact (hP₀_ind.precomp hinj).comp (fun i t ↦ x i j * (t - ⟪neuronBlock k w, x i⟫))
      (fun i ↦ by fun_prop)
  have hY_law (i : Fin N) :
      HasLaw (Y i) (gaussianReal 0 (Real.toNNReal (x i j ^ 2) * Real.toNNReal (1 / ρ))) P₀ := by
    let φ₁ : ℝ → ℝ := fun t ↦ t + (-⟪neuronBlock k w, x i⟫)
    let φ₂ : ℝ → ℝ := fun u ↦ x i j * u
    have hcomp_eq : Y i = φ₂ ∘ (φ₁ ∘ fun f : Fin N × Fin K → ℝ ↦ f (i, k)) := by
      ext f; simp [Y, φ₁, φ₂, sub_eq_add_neg]
    rw [hcomp_eq]
    refine ⟨(by fun_prop : Measurable φ₂).comp
      ((by fun_prop : Measurable φ₁).comp (measurable_pi_apply (i, k))) |>.aemeasurable, ?_⟩
    rw [← Measure.map_map (by fun_prop : Measurable φ₂)
      ((by fun_prop : Measurable φ₁).comp (measurable_pi_apply (i, k))),
      ← Measure.map_map (by fun_prop : Measurable φ₁) (measurable_pi_apply (i, k)),
      (hP₀_law (i, k)).map_eq]
    dsimp only [φ₁, φ₂]
    rw [gaussianReal_map_add_const, add_neg_cancel, gaussianReal_map_const_mul, mul_zero]
    congr 2
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg _)]
  have hsum_law (s : Finset (Fin N)) :
      HasLaw (fun f ↦ ∑ i ∈ s, Y i f)
        (gaussianReal 0 (∑ i ∈ s, Real.toNNReal (x i j ^ 2) * Real.toNNReal (1 / ρ))) P₀ := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨aemeasurable_const, by simp⟩
    | @insert a s ha ih =>
      have hind_as : IndepFun (Y a) (∑ i ∈ s, Y i) P₀ :=
        (hY_ind.indepFun_finsetSum_of_notMem (fun i ↦ by fun_prop) ha).symm
      have hsum_eq : (fun f ↦ ∑ i ∈ insert a s, Y i f) = Y a + ∑ i ∈ s, Y i := by
        ext f; simp [Finset.sum_insert ha]
      have ih' : HasLaw (∑ i ∈ s, Y i)
          (gaussianReal 0 (∑ i ∈ s, Real.toNNReal (x i j ^ 2) * Real.toNNReal (1 / ρ))) P₀ := by
        convert ih using 1; ext f; simp
      have hadd := hind_as.hasLaw_add (hY_law a) ih'
      rw [gaussianReal_conv_gaussianReal, zero_add] at hadd
      rw [hsum_eq, Finset.sum_insert ha]
      exact hadd
  have huniv_var : (∑ i : Fin N, Real.toNNReal (x i j ^ 2) * Real.toNNReal (1 / ρ)) =
      ⟨(∑ i : Fin N, x i j ^ 2) / ρ, by positivity⟩ := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
      Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / ρ)]
    rw [← Finset.sum_mul, one_div]
    rfl
  have hmap : HasLaw (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦ ∑ i : Fin N, Y i (WithLp.ofLp ξ))
      (gaussianReal 0 ⟨(∑ i : Fin N, x i j ^ 2) / ρ, by positivity⟩)
      (P₀.map (WithLp.toLp 2)) := by
    have hm : Measurable (fun f : Fin N × Fin K → ℝ ↦ ∑ i : Fin N, Y i f) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
        ((measurable_pi_apply (i, k)).sub measurable_const)
    have hm' : Measurable (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦ ∑ i : Fin N, Y i
      (WithLp.ofLp ξ)) :=
      hm.comp (MeasurableEquiv.toLp 2 (Fin N × Fin K → ℝ)).symm.measurable
    have hcomp : ((fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦ ∑ i : Fin N, Y i (WithLp.ofLp ξ)) ∘
        WithLp.toLp 2) = fun f ↦ ∑ i : Fin N, Y i f := rfl
    refine ⟨hm'.aemeasurable, ?_⟩
    rw [Measure.map_map hm' (WithLp.measurable_toLp 2 _), hcomp, ← huniv_var]
    exact (hsum_law Finset.univ).map_eq
  exact hmap

/-- **Lemma 1 (`\label{unconstrained_prob}`, eq. 442 & lines 838--861)**: For every `w ∈ (S^d_1)^K`,
`P(ξ ∈ B | w) ≥ 1 - δ`. -/
theorem one_sub_le_couplingNormConst {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d) :
    1 - δ ≤ couplingNormConst x ρ δ w := by
  let P_w := forwardGaussianMeasure x ρ w
  have hcompl_eq : P_w.real (constraintSetB x ρ δ)ᶜ = 1 - P_w.real (constraintSetB x ρ δ) := by
    rw [measureReal_compl (measurableSet_constraintSetB x ρ δ), probReal_univ]
  rw [couplingNormConst_eq_measureReal x hρ δ w]
  suffices hcompl : P_w.real (constraintSetB x ρ δ)ᶜ ≤ δ by linarith
  let α : ℝ := δ / (2 * (K : ℝ) * (d : ℝ))
  let zα : ℝ := stdGaussianUpperQuantile α
  have hKd : (1 : ℝ) ≤ (K : ℝ) * (d : ℝ) := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have : (1 : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  have hα0 : 0 < α := by positivity
  have hαhalf : α ≤ 1 / 2 := by
    dsimp only [α]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hzα_nn : 0 ≤ zα := stdGaussianUpperQuantile_nonneg hα0 hαhalf
  let E_jk (j : Fin d) (k : Fin K) : Set (EuclideanSpace ℝ (Fin N × Fin K)) :=
    {ξ | constraintThreshold N K d ρ δ < |∑ i : Fin N, x i j * ξ (i, k)|}
  have hsub : (constraintSetB x ρ δ)ᶜ ⊆ ⋃ j : Fin d, ⋃ k : Fin K, E_jk j k := by
    intro ξ hξ
    simp only [Set.mem_compl_iff, mem_constraintSetB_iff, not_forall, not_le] at hξ
    obtain ⟨j, k, hjk⟩ := hξ
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, hjk⟩⟩
  have hterm (j : Fin d) (k : Fin K) : P_w.real (E_jk j k) ≤ 2 * α := by
    let S : EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
      fun ξ ↦ ∑ i : Fin N, x i j * (ξ (i, k) - ⟪neuronBlock k w, x i⟫)
    have hmean_le : |∑ i : Fin N, x i j * ⟪neuronBlock k w, x i⟫| ≤ (N : ℝ) := by
      calc |∑ i : Fin N, x i j * ⟪neuronBlock k w, x i⟫|
          ≤ ∑ i : Fin N, |x i j * ⟪neuronBlock k w, x i⟫| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin N, |x i j| * |⟪neuronBlock k w, x i⟫| := by simp_rw [abs_mul]
        _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            nlinarith [hx i j, abs_inner_le_one_of_mem_productL1Ball hw k (hx i),
              abs_nonneg (x i j), abs_nonneg ⟪neuronBlock k w, x i⟫]
        _ = (N : ℝ) := by simp
    have hE_sub : E_jk j k ⊆ {ξ | zα * √((N : ℝ) / ρ) < |S ξ|} := by
      intro ξ hξ
      simp only [E_jk, Set.mem_ofPred_eq, constraintThreshold_def] at hξ ⊢
      have htri : |∑ i : Fin N, x i j * ξ (i, k)| ≤
          |∑ i : Fin N, x i j * ⟪neuronBlock k w, x i⟫| + |S ξ| := by
        have heq : ∑ i : Fin N, x i j * ξ (i, k) =
            (∑ i : Fin N, x i j * ⟪neuronBlock k w, x i⟫) + S ξ := by
          simp only [S, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [heq]
        exact abs_add_le _ _
      change (N : ℝ) + zα * √((N : ℝ) / ρ) < |∑ i : Fin N, x i j * ξ (i, k)| at hξ
      linarith
    have hlawS := hasLaw_sum_coord_forwardGaussianMeasure x hρ w j k
    set σ₂ : ℝ := (∑ i : Fin N, x i j ^ 2) / ρ
    have hσ₂_nn : 0 ≤ σ₂ := by positivity
    have hσ₂_le : σ₂ ≤ (N : ℝ) / ρ := by
      dsimp only [σ₂]
      gcongr
      calc ∑ i : Fin N, x i j ^ 2 ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have := hx i j
            rw [abs_le] at this
            nlinarith
        _ = (N : ℝ) := by simp
    rcases hσ₂_nn.eq_or_lt with hσ₂0 | hσ₂_pos
    · have hv0 : (⟨σ₂, hσ₂_nn⟩ : ℝ≥0) = (0 : ℝ≥0) := Subtype.ext hσ₂0.symm
      have hdirac : P_w.map S = Measure.dirac 0 := by
        rw [hlawS.map_eq, hv0]
        exact gaussianReal_zero_var 0
      have hmeasS : Measurable S :=
        Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
          ((EuclideanSpace.proj (i, k)).continuous.measurable.sub measurable_const)
      have hprob0 : P_w.real {ξ | zα * √((N : ℝ) / ρ) < |S ξ|} = 0 := by
        have hpre : {ξ | zα * √((N : ℝ) / ρ) < |S ξ|} =
          S ⁻¹' {t : ℝ | zα * √((N : ℝ) / ρ) < |t|} := rfl
        rw [hpre, measureReal_def, ← Measure.map_apply hmeasS
          (isOpen_lt continuous_const continuous_abs).measurableSet, hdirac,
          Measure.dirac_apply' _ (isOpen_lt continuous_const continuous_abs).measurableSet,
          Set.indicator_of_notMem]
        · simp
        · simp only [Set.mem_ofPred_eq, abs_zero, not_lt]; positivity
      exact (measureReal_mono hE_sub).trans (hprob0.trans_le (by positivity))
    · have hmeasS : Measurable S :=
        Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
          ((EuclideanSpace.proj (i, k)).continuous.measurable.sub measurable_const)
      have hmeasZ : Measurable (fun ξ ↦ S ξ / √σ₂) := hmeasS.div_const _
      have hstd : HasLaw (fun ξ ↦ S ξ / √σ₂) (gaussianReal 0 1) P_w := by
        let vσ : ℝ≥0 := Real.toNNReal σ₂
        let dσ : ℝ≥0 := ⟨√σ₂ ^ 2, sq_nonneg _⟩
        have hlawS' : HasLaw S (gaussianReal 0 vσ) P_w := by
          convert hlawS using 1
          congr 1
          apply NNReal.eq
          rw [Real.coe_toNNReal _ hσ₂_nn]
          rfl
        have hdiv : HasLaw (fun ξ ↦ S ξ / √σ₂) (gaussianReal (0 / √σ₂) (vσ / dσ)) P_w :=
          HasLaw.comp ⟨by fun_prop, gaussianReal_map_div_const √σ₂⟩ hlawS'
        have hv1 : vσ / dσ = 1 := by
          apply NNReal.eq
          rw [NNReal.coe_div, Real.coe_toNNReal _ hσ₂_nn]
          change σ₂ / (√σ₂ ^ 2) = 1
          rw [Real.sq_sqrt hσ₂_nn]
          exact div_self hσ₂_pos.ne'
        rw [zero_div, hv1] at hdiv
        exact hdiv
      have hsub2 : {ξ | zα * √((N : ℝ) / ρ) < |S ξ|} ⊆
          {ξ | zα < S ξ / √σ₂} ∪ {ξ | S ξ / √σ₂ < -zα} := by
        intro ξ hξ
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hξ ⊢
        have hsqrt_le : zα * √σ₂ ≤ zα * √((N : ℝ) / ρ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hσ₂_le) hzα_nn
        have hlt : zα < |S ξ| / √σ₂ :=
          (lt_div_iff₀ (Real.sqrt_pos.mpr hσ₂_pos)).mpr (hsqrt_le.trans_lt hξ)
        rw [← abs_of_pos (Real.sqrt_pos.mpr hσ₂_pos), ← abs_div, lt_abs] at hlt
        rcases hlt with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by linarith)
      have hupper : P_w.real {ξ | zα < S ξ / √σ₂} = α := by
        have hpre : {ξ | zα < S ξ / √σ₂} = (fun ξ ↦ S ξ / √σ₂) ⁻¹' Set.Ioi zα := rfl
        rw [hpre, measureReal_def, ← Measure.map_apply hmeasZ measurableSet_Ioi, hstd.map_eq,
          ← measureReal_def, measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
        simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
          cdf_gaussianReal_zero_one_neg]
        exact one_sub_cdf_stdGaussianUpperQuantile hα0 (by linarith)
      have hlower : P_w.real {ξ | S ξ / √σ₂ < -zα} ≤ α := by
        have hsub_ic : {ξ | S ξ / √σ₂ < -zα} ⊆ {ξ | S ξ / √σ₂ ≤ -zα} :=
          fun _ (h : _ < _) ↦ le_of_lt h
        refine (measureReal_mono hsub_ic).trans_eq ?_
        have hpre : {ξ | S ξ / √σ₂ ≤ -zα} = (fun ξ ↦ S ξ / √σ₂) ⁻¹' Set.Iic (-zα) := rfl
        rw [hpre, measureReal_def, ← Measure.map_apply hmeasZ measurableSet_Iic, hstd.map_eq,
          ← measureReal_def, ← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
          measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
        simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
          cdf_gaussianReal_zero_one_neg, sub_sub_self]
        exact one_sub_cdf_stdGaussianUpperQuantile hα0 (by linarith)
      calc P_w.real (E_jk j k)
          ≤ P_w.real {ξ | zα * √((N : ℝ) / ρ) < |S ξ|} := measureReal_mono hE_sub
        _ ≤ P_w.real ({ξ | zα < S ξ / √σ₂} ∪ {ξ | S ξ / √σ₂ < -zα}) := measureReal_mono hsub2
        _ ≤ P_w.real {ξ | zα < S ξ / √σ₂} + P_w.real {ξ | S ξ / √σ₂ < -zα} :=
            measureReal_union_le _ _
        _ ≤ 2 * α := by linarith
  calc P_w.real (constraintSetB x ρ δ)ᶜ
      ≤ P_w.real (⋃ j : Fin d, ⋃ k : Fin K, E_jk j k) := measureReal_mono hsub
    _ ≤ ∑ j : Fin d, P_w.real (⋃ k : Fin K, E_jk j k) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ j : Fin d, ∑ k : Fin K, P_w.real (E_jk j k) :=
        Finset.sum_le_sum fun j _ ↦ measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin K, (2 * α) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k
    _ = (d : ℝ) * ((K : ℝ) * (2 * α)) := by simp
    _ = δ := by
        dsimp only [α]
        have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hK0, hd0]

/-- Range bound `log(1 - δ) ≤ Z(w) ≤ 0` (`eq. 1364`). -/
theorem log_one_sub_le_logCouplingNormConst {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d) :
    Real.log (1 - δ) ≤ logCouplingNormConst x ρ δ w ∧ logCouplingNormConst x ρ δ w ≤ 0 := by
  have h1 : 1 - δ ≤ couplingNormConst x ρ δ w :=
    one_sub_le_couplingNormConst hN hK h₁ hx hρ hδ0 hδ1.le hw
  have hpos : 0 < couplingNormConst x ρ δ w := by linarith
  exact ⟨Real.log_le_log (by linarith) h1,
    Real.log_nonpos hpos.le (couplingNormConst_le_one x hρ δ w)⟩

/-- Constrained forward conditional density `p*(ξ | w) = 1_B(ξ) p(ξ | w) / P(ξ ∈ B | w)`
(`eq. 408`). -/
def constrainedForwardDensity {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ δ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (ξ : EuclideanSpace ℝ (Fin N × Fin K)) : ℝ :=
  (constraintSetB x ρ δ).indicator
    (fun ξ' ↦ forwardGaussianDensity x ρ w ξ' / couplingNormConst x ρ δ w) ξ

/-- Constrained marginal density `p*(ξ) = ∫ p(w) p*(ξ | w) dw` (`eq. 423`). -/
def constrainedMarginalDensity {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) : ℝ :=
  ∫ w, posteriorDensity x y c ψ β w * constrainedForwardDensity x ρ δ w ξ

/-- Constrained reverse conditional density `p*(w | ξ) = p(w) p*(ξ | w) / p*(ξ)` (`eq. 427`). -/
def constrainedReverseDensity {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  posteriorDensity x y c ψ β w * constrainedForwardDensity x ρ δ w ξ /
    constrainedMarginalDensity x y c ψ β ρ δ ξ

/-- Constrained reverse conditional probability measure `P*(· | ξ)`. -/
def constrainedReverseMeasure {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) : Measure (EuclideanSpace ℝ (Fin K × Fin d)) :=
  (posteriorMeasure x y c ψ β).tilted
    (fun w ↦ -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2 - logCouplingNormConst x ρ δ w)

theorem constrainedForwardDensity_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ δ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    constrainedForwardDensity x ρ δ w ξ =
      (constraintSetB x ρ δ).indicator
        (fun ξ' ↦ forwardGaussianDensity x ρ w ξ' / couplingNormConst x ρ δ w) ξ := rfl

theorem constrainedMarginalDensity_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    constrainedMarginalDensity x y c ψ β ρ δ ξ =
      ∫ w, posteriorDensity x y c ψ β w * constrainedForwardDensity x ρ δ w ξ := rfl

theorem constrainedReverseDensity_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    constrainedReverseDensity x y c ψ β ρ δ ξ w =
      posteriorDensity x y c ψ β w * constrainedForwardDensity x ρ δ w ξ /
        constrainedMarginalDensity x y c ψ β ρ δ ξ := rfl

theorem constrainedReverseMeasure_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    constrainedReverseMeasure x y c ψ β ρ δ ξ =
      (posteriorMeasure x y c ψ β).tilted
        (fun w ↦ -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2 - logCouplingNormConst x ρ δ w) := rfl

/-- **Mixture decomposition identity (`eq. 437`)**:
`p(w) = ∫ p*(w | ξ) p*(ξ) dξ` for every weight vector `w`. -/
theorem posteriorDensity_eq_integral_constrained {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (y : Fin N → ℝ) (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    posteriorDensity x y c ψ β w =
      ∫ ξ, constrainedReverseDensity x y c ψ β ρ δ ξ w *
        constrainedMarginalDensity x y c ψ β ρ δ ξ := by
  by_cases hw : w ∈ productL1Ball K d
  · have hZ_pos (w' : EuclideanSpace ℝ (Fin K × Fin d)) (hw' : w' ∈ productL1Ball K d) :
        0 < couplingNormConst x ρ δ w' := by
      have := one_sub_le_couplingNormConst hN hK h₁ hx hρ hδ0 hδ1.le hw'
      linarith
    have hm_pos {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ constraintSetB x ρ δ) :
        0 < constrainedMarginalDensity x y c ψ β ρ δ ξ := by
      rw [constrainedMarginalDensity]
      simp_rw [posteriorDensity_def, div_mul_eq_mul_div]
      rw [integral_div]
      refine div_pos ?_ (posteriorNormConst_pos x y c hψ β)
      rw [show (fun w' ↦ posteriorUnnormDensity x y c ψ β w' *
          constrainedForwardDensity x ρ δ w' ξ) = (productL1Ball K d).indicator (fun w' ↦
          (volume.real (productL1Ball K d))⁻¹ * Real.exp (-β * sqLoss x y c ψ w') *
            (forwardGaussianDensity x ρ w' ξ / couplingNormConst x ρ δ w')) from by
        ext w'; by_cases hw' : w' ∈ productL1Ball K d
        · simp [hw', constrainedForwardDensity, hξ]
        · simp [hw']]
      rw [integral_indicator (measurableSet_productL1Ball K d)]
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
      · refine Filter.Eventually.of_forall fun w' ↦ ?_
        by_cases hw' : w' ∈ productL1Ball K d
        · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (Real.exp_pos _).le)
            (div_nonneg (forwardGaussianDensity_nonneg x ρ w' ξ) (hZ_pos w' hw').le)
        · have hZ_nn : 0 ≤ couplingNormConst x ρ δ w' :=
            setIntegral_nonneg (measurableSet_constraintSetB x ρ δ)
              fun _ _ ↦ forwardGaussianDensity_nonneg x ρ w' _
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (Real.exp_pos _).le)
            (div_nonneg (forwardGaussianDensity_nonneg x ρ w' ξ) hZ_nn)
      · refine ContinuousOn.integrableOn_compact (isCompact_productL1Ball K d) ?_
        -- continuity on compact `productL1Ball K d`
        have hcont_Z : ContinuousOn (couplingNormConst x ρ δ) (productL1Ball K d) := by
          -- bounded by `forwardGaussianDensity` on compact set
          refine continuousOn_iff_continuous_domRestrict.mpr ?_
          rw [continuous_iff_seqContinuous]
          intro u v huv
          let B_op : ℝ := √(K : ℝ) * √((N : ℝ) * (d : ℝ))
          let C_dom : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
            Real.exp ((ρ / 2) * B_op ^ 2)
          have hgauss : Integrable (fun ξ' : EuclideanSpace ℝ (Fin N × Fin K) ↦
              Real.exp (-(ρ / 4) * ‖ξ'‖ ^ 2)) volume := by
            have hmp := PiLp.volume_preserving_toLp (Fin N × Fin K)
            rw [← hmp.integrable_comp_emb
              (MeasurableEquiv.toLp 2 (Fin N × Fin K → ℝ)).measurableEmbedding]
            have heq : (fun f : Fin N × Fin K → ℝ ↦
                Real.exp (-(ρ / 4) * ‖WithLp.toLp 2 f‖ ^ 2)) =
                fun f ↦ ∏ p : Fin N × Fin K, Real.exp (-(ρ / 4) * f p ^ 2) := by
              ext f; rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1
              rw [EuclideanSpace.real_norm_sq_eq]
            change Integrable (fun f : Fin N × Fin K → ℝ ↦
              Real.exp (-(ρ / 4) * ‖WithLp.toLp 2 f‖ ^ 2)) volume
            rw [heq, MeasureTheory.volume_pi]
            exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by positivity)
          have hdom : IntegrableOn (fun ξ' : EuclideanSpace ℝ (Fin N × Fin K) ↦
              C_dom * Real.exp (-(ρ / 4) * ‖ξ'‖ ^ 2))
              (constraintSetB x ρ δ) volume :=
            (hgauss.const_mul C_dom).integrableOn
          refine tendsto_integral_of_dominated_convergence _
            (fun n ↦ (continuous_forwardGaussianDensity_right x hρ (u
              n).1).aestronglyMeasurable.restrict)
            hdom
            (fun n ↦ ae_of_all _ fun ξ' ↦ ?_)
            (ae_of_all _ fun ξ' ↦ ((continuous_forwardGaussianDensity_left x hρ ξ').tendsto
              v.1).comp
              (continuous_subtype_val.tendsto v |>.comp huv))
          rw [Real.norm_of_nonneg (forwardGaussianDensity_nonneg x ρ (u n).1 ξ'),
            forwardGaussianDensity_eq_rpow_exp x hρ (u n).1 ξ']
          dsimp only [C_dom]
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hnorm_op : ‖dataLinearMap x (u n).1‖ ≤ B_op := by
            dsimp only [B_op]
            rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_dataLinearMap,
              mul_pow, Real.sq_sqrt (Nat.cast_nonneg K), Real.sq_sqrt (by positivity)]
            calc ∑ i : Fin N, ∑ k : Fin K, ⟪neuronBlock k (u n).1, x i⟫ ^ 2
                ≤ ∑ _ : Fin N, ∑ _ : Fin K, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
                  Finset.sum_le_sum fun k _ ↦ by
                    have := abs_inner_le_one_of_mem_productL1Ball (u n).2 k (hx i)
                    rw [abs_le] at this; nlinarith
              _ = (N : ℝ) * (K : ℝ) := by simp
              _ ≤ (K : ℝ) * ((N : ℝ) * (d : ℝ)) := by
                  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h₁
                  nlinarith [show (0 : ℝ) ≤ (N : ℝ) * (K : ℝ) by positivity]
          have htri : ‖ξ'‖ ≤ ‖ξ' - dataLinearMap x (u n).1‖ + B_op := by
            calc ‖ξ'‖ = ‖(ξ' - dataLinearMap x (u n).1) + dataLinearMap x (u n).1‖ := by
                  rw [sub_add_cancel]
              _ ≤ ‖ξ' - dataLinearMap x (u n).1‖ + ‖dataLinearMap x (u n).1‖ :=
                  norm_add_le _ _
              _ ≤ ‖ξ' - dataLinearMap x (u n).1‖ + B_op := by linarith
          have hsq : ‖ξ'‖ ^ 2 ≤ 2 * ‖ξ' - dataLinearMap x (u n).1‖ ^ 2 + 2 * B_op ^ 2 := by
            nlinarith [norm_nonneg ξ', norm_nonneg (ξ' - dataLinearMap x (u n).1),
              show 0 ≤ B_op by positivity,
              sq_nonneg (‖ξ' - dataLinearMap x (u n).1‖ - B_op)]
          nlinarith
        refine ContinuousOn.mul ?_ ?_
        · exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_sqLoss x y c hψ)))).continuousOn
        · exact (continuous_forwardGaussianDensity_left x hρ ξ).continuousOn.div hcont_Z
            fun w' hw' ↦ (hZ_pos w' hw').ne'
      · refine lt_of_lt_of_le
          (isOpen_interior.measure_pos volume ⟨0, zero_mem_interior_productL1Ball K d⟩)
          (measure_mono fun w' hw' ↦ ⟨?_, interior_subset hw'⟩)
        rw [Function.mem_support]
        exact (mul_pos (mul_pos (inv_pos.mpr (volume_real_pos_productL1Ball K d)) (Real.exp_pos _))
          (div_pos (forwardGaussianDensity_pos x hρ w' ξ)
            (hZ_pos w' (interior_subset hw')))).ne'
    have hprod_eq (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
        constrainedReverseDensity x y c ψ β ρ δ ξ w *
          constrainedMarginalDensity x y c ψ β ρ δ ξ =
        posteriorDensity x y c ψ β w * constrainedForwardDensity x ρ δ w ξ := by
      by_cases hξ : ξ ∈ constraintSetB x ρ δ
      · rw [constrainedReverseDensity, div_mul_cancel₀ _ (hm_pos hξ).ne']
      · simp [constrainedReverseDensity, constrainedForwardDensity, hξ]
    simp_rw [hprod_eq, integral_const_mul]
    have hint_fwd : ∫ ξ, constrainedForwardDensity x ρ δ w ξ = 1 := by
      simp_rw [constrainedForwardDensity]
      rw [integral_indicator (measurableSet_constraintSetB x ρ δ),
        integral_div, ← couplingNormConst, div_self (hZ_pos w hw).ne']
    rw [hint_fwd, mul_one]
  · simp [posteriorDensity_of_notMem x y c ψ β hw, constrainedReverseDensity]

end ConstrainedCoupling

end Papers.arxiv_2411_17667

end
