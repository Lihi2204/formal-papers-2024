module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yali Zheng, Yingqing Xiao, "On the
   spectrality of a class of Moran measures", arXiv:2404.18690,
   https://arxiv.org/abs/2404.18690. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18690.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Preliminaries: Jorgensen–Pedersen, Sign/Shift Invariance, Hadamard Triples, and Towers

Formalizes Section 2 (Lemmas 2.1–2.4 and mask-polynomial zero sets) and the general Hadamard-tower
machinery of Section 3 (Lemmas 3.1–3.2) from `main.tex`.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace BigOperators ComplexConjugate

namespace Papers.arxiv_2404_18690

private lemma vec1_coord (x : EuclideanSpace ℝ (Fin 1)) : vec1 (x 0) = x := by
  rw [← vec1Equiv_apply, ← vec1Equiv_symm_apply]; exact vec1Equiv.apply_symm_apply x

/-! ### 1. Lemma 2.1 (Jorgensen–Pedersen Criterion and Entire Extension) -/

/-- Counterexample to the literal inequality $Q_\Lambda(\xi) \ge 1$ in Lemma 2.1(i): on
$\mu = \delta_0$, $\Lambda = \emptyset$ is orthonormal with $Q_\emptyset(0) = 0 < 1$, whereas
$\Lambda = \{0, 1/2\}$ satisfies $Q_\Lambda(\xi) = 2 \ge 1$ for all $\xi$ yet is not orthonormal. -/
theorem not_orthonormal_iff_spectralSum_ge_one :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    (Orthonormal ℂ (fun l : (∅ : Set (EuclideanSpace ℝ (Fin 1))) ↦ expCharLp μ l.1) ∧
      spectralSum μ ∅ 0 = 0 ∧ ¬ ∀ ξ, 1 ≤ spectralSum μ ∅ ξ) ∧
    ((∀ ξ, 1 ≤ spectralSum μ ({0, vec1 (1 / 2)} : Set (EuclideanSpace ℝ (Fin 1))) ξ) ∧
      ¬ Orthonormal ℂ (fun l : ({0, vec1 (1 / 2)} : Set (EuclideanSpace ℝ (Fin 1))) ↦
        expCharLp μ l.1)) := by
  dsimp only
  set μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  have hne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ vec1 (1 / 2) := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num at h0
  refine ⟨⟨?_, spectralSum_empty μ 0,
      fun h ↦ by have := h 0; rw [spectralSum_empty] at this; linarith⟩,
    ⟨fun ξ ↦ ?_, fun horth ↦ ?_⟩⟩
  · rw [orthonormal_expCharLp_iff]; intro _ hl₁; exact hl₁.elim
  · have hfin : ({0, vec1 (1 / 2)} : Set (EuclideanSpace ℝ (Fin 1))) =
        (({0, vec1 (1 / 2)} : Finset (EuclideanSpace ℝ (Fin 1))) : Set _) := by simp
    rw [hfin, spectralSum_eq_sum_of_finset, Finset.sum_pair hne]; simp
  · have h0 := (orthonormal_expCharLp_iff μ _).mp horth 0 (by simp) (vec1 (1 / 2)) (by simp) hne
    simp [μ] at h0

/-- Sharp `ENNReal` form of Lemma 2.1(i): an exponential family is orthonormal in $L^2(\mu)$ if
and only if the extended-real Parseval sum is bounded by $1$ everywhere. -/
theorem orthonormal_iff_ennreal_spectralSum_le_one {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1) ↔
      ∀ ξ, (∑' l : Λ, ENNReal.ofReal (‖fourierMeasure μ (ξ + l.1)‖ ^ 2)) ≤ 1 := by
  classical
  constructor
  · intro horth ξ
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (summable_norm_fourierMeasure_sq_of_orthonormal horth ξ)]
    exact (ENNReal.ofReal_le_ofReal (spectralSum_le_one_of_orthonormal horth ξ)).trans_eq
      ENNReal.ofReal_one
  · intro h
    rw [orthonormal_expCharLp_iff]
    intro l₁ hl₁ l₂ hl₂ hne
    let a : Λ := ⟨l₁, hl₁⟩; let b : Λ := ⟨l₂, hl₂⟩
    have hab : a ≠ b := fun heq ↦ hne (congrArg Subtype.val heq)
    have hle : ∑ l ∈ ({a, b} : Finset Λ),
        ENNReal.ofReal (‖fourierMeasure μ (-l₁ + l.1)‖ ^ 2) ≤ 1 :=
      (sum_le_tsum ({a, b} : Finset Λ)).trans (h (-l₁))
    rw [Finset.sum_pair hab, show ENNReal.ofReal (‖fourierMeasure μ (-l₁ + a.1)‖ ^ 2) = 1 by
      simp [a]] at hle
    have hb0 : ENNReal.ofReal (‖fourierMeasure μ (-l₁ + b.1)‖ ^ 2) = 0 := by
      rw [← le_zero_iff]
      exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (hle.trans_eq (add_zero 1).symm)
    have hsq : ‖fourierMeasure μ (l₂ - l₁)‖ ^ 2 ≤ 0 := by
      simpa [b, neg_add_eq_sub] using ENNReal.ofReal_eq_zero.mp hb0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- Sharp real-valued form of Lemma 2.1(i): orthonormality is equivalent to summability together
with $Q_\Lambda(\xi) \le 1$ for all $\xi$. -/
theorem orthonormal_iff_summable_and_spectralSum_le_one {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1) ↔
      ∀ ξ, Summable (fun l : Λ ↦ ‖fourierMeasure μ (ξ + l.1)‖ ^ 2) ∧ spectralSum μ Λ ξ ≤ 1 := by
  constructor
  · intro horth ξ
    exact ⟨summable_norm_fourierMeasure_sq_of_orthonormal horth ξ,
      spectralSum_le_one_of_orthonormal horth ξ⟩
  · intro h
    rw [orthonormal_iff_ennreal_spectralSum_le_one]
    intro ξ
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (h ξ).1]
    exact (ENNReal.ofReal_le_ofReal (h ξ).2).trans_eq ENNReal.ofReal_one

/-- Lemma 2.1(ii) (Jorgensen–Pedersen): $(\mu, \Lambda)$ is a spectral pair if and only if
$Q_\Lambda(\xi) = 1$ for all $\xi$. -/
theorem jorgensenPedersen_spectrum_iff {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralPair μ Λ ↔ ∀ ξ, spectralSum μ Λ ξ = 1 :=
  isSpectralPair_iff_spectralSum_eq_one μ Λ

section EntireSpectralSum

private def complexExpKernelD {d : ℕ} (z : EuclideanSpace ℂ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I) * ∑ i : Fin d, z i * (x i : ℂ))

private def complexExpDerivKernelD {d : ℕ} (z₀ h : EuclideanSpace ℂ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (-(2 * Real.pi * Complex.I) * ∑ i : Fin d, h i * (x i : ℂ)) * complexExpKernelD z₀ x

private lemma norm_pairC_le {d : ℕ} {R : ℝ} (z : EuclideanSpace ℂ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ‖∑ i : Fin d, z i * (x i : ℂ)‖ ≤ (d : ℝ) * ‖z‖ * R := by
  calc ‖∑ i : Fin d, z i * (x i : ℂ)‖
      ≤ ∑ i : Fin d, ‖z i * (x i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖z‖ * R := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (PiLp.norm_apply_le z i) ((PiLp.norm_apply_le x i).trans hx)
          (norm_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖z‖ * R := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

private lemma norm_two_pi_I_mul_pairC_le {d : ℕ} {R : ℝ} (z : EuclideanSpace ℂ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ‖-(2 * (Real.pi : ℂ) * Complex.I) * ∑ i : Fin d, z i * (x i : ℂ)‖ ≤
      2 * Real.pi * (d : ℝ) * ‖z‖ * R := by
  rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc 2 * Real.pi * ‖∑ i : Fin d, z i * (x i : ℂ)‖
      ≤ 2 * Real.pi * ((d : ℝ) * ‖z‖ * R) :=
        mul_le_mul_of_nonneg_left (norm_pairC_le z hx) (by positivity)
    _ = 2 * Real.pi * (d : ℝ) * ‖z‖ * R := by ring

private lemma norm_complexExpKernelD_le {d : ℕ} {R : ℝ} (z : EuclideanSpace ℂ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ‖complexExpKernelD z x‖ ≤ Real.exp (2 * Real.pi * (d : ℝ) * ‖z‖ * R) := by
  rw [complexExpKernelD, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  exact (Complex.re_le_norm _).trans (norm_two_pi_I_mul_pairC_le z hx)

private lemma ae_norm_le_of_closedBall_compl_eq_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0) : ∀ᵐ x ∂μ, ‖x‖ ≤ R := by
  filter_upwards [compl_mem_ae_iff.mpr hsupp] with x hx
  rwa [compl_compl, Metric.mem_closedBall, dist_zero_right] at hx

private lemma continuous_pairC {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, z i * (x i : ℂ)) := by
  classical
  have hterm : ∀ i : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ z i * (x i : ℂ)) :=
    fun i ↦ continuous_const.mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hterm a).add ih

private lemma continuous_complexExpKernelD {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    Continuous (complexExpKernelD z) :=
  Complex.continuous_exp.comp (continuous_const.mul (continuous_pairC z))

private lemma memLp_complexExpKernelD {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {R : ℝ} (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (z : EuclideanSpace ℂ (Fin d)) : MemLp (complexExpKernelD z) 2 μ := by
  refine MemLp.of_bound (continuous_complexExpKernelD z).aestronglyMeasurable
    (Real.exp (2 * Real.pi * (d : ℝ) * ‖z‖ * R)) ?_
  filter_upwards [ae_norm_le_of_closedBall_compl_eq_zero hsupp] with x hx
  exact norm_complexExpKernelD_le z hx

private def complexExpLpD {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {R : ℝ} (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (z : EuclideanSpace ℂ (Fin d)) : Lp ℂ 2 μ :=
  (memLp_complexExpKernelD μ hsupp z).toLp (complexExpKernelD z)

private lemma complexExpLpD_ae_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {R : ℝ} (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (z : EuclideanSpace ℂ (Fin d)) :
    (complexExpLpD μ hsupp z : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] complexExpKernelD z :=
  MemLp.coeFn_toLp _

private lemma memLp_complexExpDerivKernelD {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {R : ℝ} (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (z₀ h : EuclideanSpace ℂ (Fin d)) : MemLp (complexExpDerivKernelD z₀ h) 2 μ := by
  have hc : Continuous (complexExpDerivKernelD z₀ h) :=
    (continuous_const.mul (continuous_pairC h)).mul (continuous_complexExpKernelD z₀)
  refine MemLp.of_bound hc.aestronglyMeasurable
    ((2 * Real.pi * (d : ℝ) * ‖h‖ * R) * Real.exp (2 * Real.pi * (d : ℝ) * ‖z₀‖ * R)) ?_
  filter_upwards [ae_norm_le_of_closedBall_compl_eq_zero hsupp] with x hx
  rw [complexExpDerivKernelD, norm_mul]
  exact mul_le_mul (norm_two_pi_I_mul_pairC_le h hx) (norm_complexExpKernelD_le z₀ hx)
    (norm_nonneg _) (by have : 0 ≤ R := (norm_nonneg x).trans hx; positivity)

private def complexExpDerivLpD {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {R : ℝ} (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (z₀ h : EuclideanSpace ℂ (Fin d)) : Lp ℂ 2 μ :=
  (memLp_complexExpDerivKernelD μ hsupp z₀ h).toLp (complexExpDerivKernelD z₀ h)

private lemma complexExpDerivLpD_ae_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {R : ℝ} (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (z₀ h : EuclideanSpace ℂ (Fin d)) :
    (complexExpDerivLpD μ hsupp z₀ h : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ]
      complexExpDerivKernelD z₀ h :=
  MemLp.coeFn_toLp _

private def complexExpDerivCLM {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (z₀ : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := complexExpDerivLpD μ hsupp z₀
      map_add' := fun h₁ h₂ ↦ by
        apply Lp.ext
        filter_upwards [complexExpDerivLpD_ae_eq μ hsupp z₀ (h₁ + h₂),
          Lp.coeFn_add (complexExpDerivLpD μ hsupp z₀ h₁) (complexExpDerivLpD μ hsupp z₀ h₂),
          complexExpDerivLpD_ae_eq μ hsupp z₀ h₁,
          complexExpDerivLpD_ae_eq μ hsupp z₀ h₂] with x h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]
        simp only [complexExpDerivKernelD, PiLp.add_apply, add_mul, Finset.sum_add_distrib,
          mul_add]
      map_smul' := fun c h ↦ by
        apply Lp.ext
        filter_upwards [complexExpDerivLpD_ae_eq μ hsupp z₀ (c • h),
          Lp.coeFn_smul c (complexExpDerivLpD μ hsupp z₀ h),
          complexExpDerivLpD_ae_eq μ hsupp z₀ h] with x hch hsmul hh
        rw [hch, RingHom.id_apply, hsmul, Pi.smul_apply, hh, smul_eq_mul]
        simp only [complexExpDerivKernelD, PiLp.smul_apply, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum]
        ring }
    ((2 * Real.pi * (d : ℝ) * R) * Real.exp (2 * Real.pi * (d : ℝ) * ‖z₀‖ * R)) fun h ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [eLpNorm_congr_ae (complexExpDerivLpD_ae_eq μ hsupp z₀ h)]
      have hpt : ∀ᵐ x ∂μ, ‖complexExpDerivKernelD z₀ h x‖ ≤
          (2 * Real.pi * (d : ℝ) * R) * Real.exp (2 * Real.pi * (d : ℝ) * ‖z₀‖ * R) * ‖h‖ := by
        filter_upwards [ae_norm_le_of_closedBall_compl_eq_zero hsupp] with x hx
        rw [complexExpDerivKernelD, norm_mul]
        calc ‖-(2 * (Real.pi : ℂ) * Complex.I) * ∑ i : Fin d, h i * (x i : ℂ)‖ *
              ‖complexExpKernelD z₀ x‖
            ≤ (2 * Real.pi * (d : ℝ) * ‖h‖ * R) *
                Real.exp (2 * Real.pi * (d : ℝ) * ‖z₀‖ * R) :=
              mul_le_mul (norm_two_pi_I_mul_pairC_le h hx) (norm_complexExpKernelD_le z₀ hx)
                (norm_nonneg _) (by positivity)
          _ = (2 * Real.pi * (d : ℝ) * R) *
                Real.exp (2 * Real.pi * (d : ℝ) * ‖z₀‖ * R) * ‖h‖ := by ring
      refine (eLpNorm_le_of_ae_bound
        (memLp_complexExpDerivKernelD μ hsupp z₀ h).aestronglyMeasurable hpt).trans_eq ?_
      simp [measure_univ]

private lemma norm_cexp_sub_one_sub_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have hexp_bound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1,
      ‖Complex.exp (ζ * w)‖ ≤ Real.exp ‖w‖ := fun ζ hζ ↦ by
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul]
    nlinarith [norm_nonneg w]
  have h1 : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1,
      ‖Complex.exp (ζ * w) - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := fun ζ hζ ↦ by
    have hdiff : ∀ ξ ∈ Metric.closedBall (0 : ℂ) 1,
        DifferentiableAt ℂ (fun t : ℂ ↦ Complex.exp (t * w)) ξ := fun ξ _ ↦
      (Complex.differentiable_exp.comp (differentiable_id.mul_const w)).differentiableAt
    have hderiv : ∀ ξ ∈ Metric.closedBall (0 : ℂ) 1,
        ‖deriv (fun t : ℂ ↦ Complex.exp (t * w)) ξ‖ ≤ ‖w‖ * Real.exp ‖w‖ := fun ξ hξ ↦ by
      have hd : HasDerivAt (fun t : ℂ ↦ Complex.exp (t * w)) (Complex.exp (ξ * w) * w) ξ := by
        simpa [one_mul] using ((hasDerivAt_id ξ).mul_const w).cexp
      rw [hd.deriv, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hexp_bound ξ hξ) (norm_nonneg w)
    have hmvt := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      hdiff hderiv (Metric.mem_closedBall_self zero_le_one) hζ
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    simp only [zero_mul, Complex.exp_zero, sub_zero] at hmvt
    exact hmvt.trans (mul_le_of_le_one_right (by positivity) hζ1)
  have hdiff2 : ∀ ξ ∈ Metric.closedBall (0 : ℂ) 1,
      DifferentiableAt ℂ (fun t : ℂ ↦ Complex.exp (t * w) - t * w) ξ := fun ξ _ ↦
    ((Complex.differentiable_exp.comp (differentiable_id.mul_const w)).sub
      (differentiable_id.mul_const w)).differentiableAt
  have hderiv2 : ∀ ξ ∈ Metric.closedBall (0 : ℂ) 1,
      ‖deriv (fun t : ℂ ↦ Complex.exp (t * w) - t * w) ξ‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ :=
    fun ξ hξ ↦ by
      have hd1 : HasDerivAt (fun t : ℂ ↦ Complex.exp (t * w)) (Complex.exp (ξ * w) * w) ξ := by
        simpa [one_mul] using ((hasDerivAt_id ξ).mul_const w).cexp
      have hd2 : HasDerivAt (fun t : ℂ ↦ t * w) w ξ := by
        simpa [one_mul] using (hasDerivAt_id ξ).mul_const w
      have hd := hd1.fun_sub hd2
      rw [hd.deriv, show Complex.exp (ξ * w) * w - w = (Complex.exp (ξ * w) - 1) * w by ring,
        norm_mul]
      calc ‖Complex.exp (ξ * w) - 1‖ * ‖w‖
          ≤ (‖w‖ * Real.exp ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right (h1 ξ hξ) (norm_nonneg w)
        _ = ‖w‖ ^ 2 * Real.exp ‖w‖ := by ring
  have hmvt2 := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    hdiff2 hderiv2 (Metric.mem_closedBall_self zero_le_one)
    (show (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 by simp [Metric.mem_closedBall])
  simpa [sub_sub, add_comm] using hmvt2

private lemma hasFDerivAt_complexExpLpD {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (z₀ : EuclideanSpace ℂ (Fin d)) :
    HasFDerivAt (complexExpLpD μ hsupp) (complexExpDerivCLM μ hR hsupp z₀) z₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C₁ : ℝ := 2 * Real.pi * (d : ℝ) * R
  let C₂ : ℝ := Real.exp (2 * Real.pi * (d : ℝ) * ‖z₀‖ * R)
  let K : ℝ := C₂ * (C₁ ^ 2 * Real.exp C₁)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hK : 0 ≤ K := by positivity
  have hquad : ∀ h : EuclideanSpace ℂ (Fin d), ‖h‖ ≤ 1 →
      ‖complexExpLpD μ hsupp (z₀ + h) - complexExpLpD μ hsupp z₀ -
        complexExpDerivCLM μ hR hsupp z₀ h‖ ≤ K * ‖h‖ ^ 2 := fun h hh ↦ by
    let rem : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
      complexExpKernelD (z₀ + h) x - complexExpKernelD z₀ x - complexExpDerivKernelD z₀ h x
    have hae : ((complexExpLpD μ hsupp (z₀ + h) - complexExpLpD μ hsupp z₀ -
        complexExpDerivCLM μ hR hsupp z₀ h : Lp ℂ 2 μ) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ]
        rem := by
      filter_upwards [Lp.coeFn_sub (complexExpLpD μ hsupp (z₀ + h) - complexExpLpD μ hsupp z₀)
          (complexExpDerivCLM μ hR hsupp z₀ h),
        Lp.coeFn_sub (complexExpLpD μ hsupp (z₀ + h)) (complexExpLpD μ hsupp z₀),
        complexExpLpD_ae_eq μ hsupp (z₀ + h), complexExpLpD_ae_eq μ hsupp z₀,
        complexExpDerivLpD_ae_eq μ hsupp z₀ h] with x hs1 hs2 h1 h2 h3
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, h1, h2]
      exact congrArg (complexExpKernelD (z₀ + h) x - complexExpKernelD z₀ x - ·) h3
    have hpt : ∀ᵐ x ∂μ, ‖rem x‖ ≤ K * ‖h‖ ^ 2 := by
      filter_upwards [ae_norm_le_of_closedBall_compl_eq_zero hsupp] with x hx
      let w : ℂ := -(2 * Real.pi * Complex.I) * ∑ i : Fin d, h i * (x i : ℂ)
      have hfactor : rem x = complexExpKernelD z₀ x * (Complex.exp w - 1 - w) := by
        have hadd : complexExpKernelD (z₀ + h) x = complexExpKernelD z₀ x * Complex.exp w := by
          simp only [complexExpKernelD, PiLp.add_apply, add_mul, Finset.sum_add_distrib, mul_add,
            Complex.exp_add, w]
        simp only [rem, hadd, complexExpDerivKernelD, w]; ring
      have hw : ‖w‖ ≤ C₁ * ‖h‖ := by
        have := norm_two_pi_I_mul_pairC_le h hx
        simpa only [w, C₁, show 2 * Real.pi * (d : ℝ) * ‖h‖ * R =
          2 * Real.pi * (d : ℝ) * R * ‖h‖ by ring] using this
      have hw1 : ‖w‖ ≤ C₁ := hw.trans (mul_le_of_le_one_right hC₁ hh)
      rw [hfactor, norm_mul]
      calc ‖complexExpKernelD z₀ x‖ * ‖Complex.exp w - 1 - w‖
          ≤ C₂ * (‖w‖ ^ 2 * Real.exp ‖w‖) :=
            mul_le_mul (norm_complexExpKernelD_le z₀ hx) (norm_cexp_sub_one_sub_le w)
              (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ C₂ * ((C₁ * ‖h‖) ^ 2 * Real.exp C₁) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw 2) (Real.exp_le_exp.mpr hw1)
              (Real.exp_pos _).le (by positivity)
        _ = K * ‖h‖ ^ 2 := by dsimp only [K]; ring
    have hmeas : AEStronglyMeasurable rem μ :=
      ((memLp_complexExpKernelD μ hsupp (z₀ + h)).aestronglyMeasurable.sub
        (memLp_complexExpKernelD μ hsupp z₀).aestronglyMeasurable).sub
        (memLp_complexExpDerivKernelD μ hsupp z₀ h).aestronglyMeasurable
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_le_of_ae_bound hmeas hpt).trans_eq ?_
    simp [measure_univ]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := min 1 (c / (K + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc (by linarith))
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : EuclideanSpace ℂ (Fin d)) hδ) ?_
  intro h hh
  have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hh1 : ‖h‖ ≤ 1 := (hh_lt.trans_le (min_le_left _ _)).le
  have hhc : ‖h‖ ≤ c / (K + 1) := (hh_lt.trans_le (min_le_right _ _)).le
  have hKh : K * ‖h‖ ≤ c := by
    calc K * ‖h‖ ≤ (K + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      _ ≤ (K + 1) * (c / (K + 1)) := mul_le_mul_of_nonneg_left hhc (by linarith)
      _ = c := mul_div_cancel₀ c (by linarith)
  calc ‖complexExpLpD μ hsupp (z₀ + h) - complexExpLpD μ hsupp z₀ -
          complexExpDerivCLM μ hR hsupp z₀ h‖
      ≤ K * ‖h‖ ^ 2 := hquad h hh1
    _ = (K * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hKh (norm_nonneg h)

private lemma differentiable_complexExpLpD {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0) :
    Differentiable ℂ (complexExpLpD μ hsupp) :=
  fun z₀ ↦ (hasFDerivAt_complexExpLpD μ hR hsupp z₀).differentiableAt

private lemma complexExpLpD_ofReal {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {R : ℝ} (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexExpLpD μ hsupp (WithLp.toLp 2 fun i ↦ (x i : ℂ)) = expCharLp μ x := by
  apply Lp.ext
  filter_upwards [complexExpLpD_ae_eq μ hsupp (WithLp.toLp 2 fun i ↦ (x i : ℂ)),
    expCharLp_ae_eq μ x] with y hy1 hy2
  rw [hy1, hy2, complexExpKernelD, expChar_def]
  congr 2
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma tsum_sq_norm_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} {e : ι → H}
    (he : Orthonormal ℂ e) (f : H) :
    ∑' i : ι, ‖⟪e i, f⟫_ℂ‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  le_of_tendsto (he.inner_products_summable f).hasSum
    (Filter.Eventually.of_forall fun s ↦ he.sum_inner_products_le f (s := s))

private lemma summable_bessel_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} {e₁ e₂ : ι → H}
    (he₁ : Orthonormal ℂ e₁) (he₂ : Orthonormal ℂ e₂) (f g : H) :
    Summable (fun i : ι ↦ ⟪e₁ i, f⟫_ℂ * ⟪e₂ i, g⟫_ℂ) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (((he₁.inner_products_summable f).add (he₂.inner_products_summable g)).div_const 2)
  rw [norm_mul]
  nlinarith [sq_nonneg (‖⟪e₁ i, f⟫_ℂ‖ - ‖⟪e₂ i, g⟫_ℂ‖)]

private def besselBilinearCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} {e₁ e₂ : ι → H}
    (he₁ : Orthonormal ℂ e₁) (he₂ : Orthonormal ℂ e₂) :
    H →L[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ ∑' i : ι, ⟪e₁ i, f⟫_ℂ * ⟪e₂ i, g⟫_ℂ
          map_add' := fun g₁ g₂ ↦ by
            simp only [inner_add_right, mul_add]
            exact (summable_bessel_pair he₁ he₂ f g₁).tsum_add
              (summable_bessel_pair he₁ he₂ f g₂)
          map_smul' := fun c g ↦ by
            simp only [inner_smul_right, RingHom.id_apply, mul_left_comm, smul_eq_mul]
            exact tsum_mul_left }
      map_add' := fun f₁ f₂ ↦ by
        ext g
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_right, add_mul]
        exact (summable_bessel_pair he₁ he₂ f₁ g).tsum_add
          (summable_bessel_pair he₁ he₂ f₂ g)
      map_smul' := fun c f ↦ by
        ext g
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          inner_smul_right, mul_assoc, smul_eq_mul]
        exact tsum_mul_left }
    1 fun f g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      by_cases hf : f = 0
      · subst hf; simp
      by_cases hg : g = 0
      · subst hg; simp
      have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
      have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
      have hsum_norm : Summable (fun i : ι ↦ ‖⟪e₁ i, f⟫_ℂ * ⟪e₂ i, g⟫_ℂ‖) :=
        (summable_bessel_pair he₁ he₂ f g).norm
      have hsum_rhs : Summable (fun i : ι ↦
          (‖f‖ * ‖g‖) * ((‖⟪e₁ i, f⟫_ℂ‖ ^ 2 / ‖f‖ ^ 2 + ‖⟪e₂ i, g⟫_ℂ‖ ^ 2 / ‖g‖ ^ 2) / 2)) :=
        ((((he₁.inner_products_summable f).div_const (‖f‖ ^ 2)).add
          ((he₂.inner_products_summable g).div_const (‖g‖ ^ 2))).div_const 2).mul_left
          (‖f‖ * ‖g‖)
      have hpt : ∀ i : ι, ‖⟪e₁ i, f⟫_ℂ * ⟪e₂ i, g⟫_ℂ‖ ≤
          (‖f‖ * ‖g‖) * ((‖⟪e₁ i, f⟫_ℂ‖ ^ 2 / ‖f‖ ^ 2 + ‖⟪e₂ i, g⟫_ℂ‖ ^ 2 / ‖g‖ ^ 2) / 2) := by
        intro i
        rw [norm_mul]
        have hsq := sq_nonneg (‖⟪e₁ i, f⟫_ℂ‖ / ‖f‖ - ‖⟪e₂ i, g⟫_ℂ‖ / ‖g‖)
        have hamgm : (‖⟪e₁ i, f⟫_ℂ‖ / ‖f‖) * (‖⟪e₂ i, g⟫_ℂ‖ / ‖g‖) ≤
            (‖⟪e₁ i, f⟫_ℂ‖ ^ 2 / ‖f‖ ^ 2 + ‖⟪e₂ i, g⟫_ℂ‖ ^ 2 / ‖g‖ ^ 2) / 2 := by
          have : (‖⟪e₁ i, f⟫_ℂ‖ / ‖f‖) ^ 2 = ‖⟪e₁ i, f⟫_ℂ‖ ^ 2 / ‖f‖ ^ 2 := div_pow _ _ 2
          have : (‖⟪e₂ i, g⟫_ℂ‖ / ‖g‖) ^ 2 = ‖⟪e₂ i, g⟫_ℂ‖ ^ 2 / ‖g‖ ^ 2 := div_pow _ _ 2
          nlinarith
        calc ‖⟪e₁ i, f⟫_ℂ‖ * ‖⟪e₂ i, g⟫_ℂ‖
            = (‖f‖ * ‖g‖) * ((‖⟪e₁ i, f⟫_ℂ‖ / ‖f‖) * (‖⟪e₂ i, g⟫_ℂ‖ / ‖g‖)) := by
              field_simp
          _ ≤ (‖f‖ * ‖g‖) * ((‖⟪e₁ i, f⟫_ℂ‖ ^ 2 / ‖f‖ ^ 2 + ‖⟪e₂ i, g⟫_ℂ‖ ^ 2 / ‖g‖ ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left hamgm (by positivity)
      calc ‖∑' i : ι, ⟪e₁ i, f⟫_ℂ * ⟪e₂ i, g⟫_ℂ‖
          ≤ ∑' i : ι, ‖⟪e₁ i, f⟫_ℂ * ⟪e₂ i, g⟫_ℂ‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' i : ι, (‖f‖ * ‖g‖) *
              ((‖⟪e₁ i, f⟫_ℂ‖ ^ 2 / ‖f‖ ^ 2 + ‖⟪e₂ i, g⟫_ℂ‖ ^ 2 / ‖g‖ ^ 2) / 2) :=
            hsum_norm.tsum_le_tsum hpt hsum_rhs
        _ = (‖f‖ * ‖g‖) * (((∑' i : ι, ‖⟪e₁ i, f⟫_ℂ‖ ^ 2) / ‖f‖ ^ 2 +
              (∑' i : ι, ‖⟪e₂ i, g⟫_ℂ‖ ^ 2) / ‖g‖ ^ 2) / 2) := by
            rw [tsum_mul_left, tsum_div_const,
              ((he₁.inner_products_summable f).div_const (‖f‖ ^ 2)).tsum_add
                ((he₂.inner_products_summable g).div_const (‖g‖ ^ 2)),
              tsum_div_const, tsum_div_const]
        _ ≤ (‖f‖ * ‖g‖) * ((‖f‖ ^ 2 / ‖f‖ ^ 2 + ‖g‖ ^ 2 / ‖g‖ ^ 2) / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact add_le_add
              (div_le_div_of_nonneg_right (tsum_sq_norm_inner_le he₁ f) (sq_nonneg _))
              (div_le_div_of_nonneg_right (tsum_sq_norm_inner_le he₂ g) (sq_nonneg _))
        _ = ‖f‖ * ‖g‖ := by
            rw [div_self (sq_pos_of_pos hfn).ne', div_self (sq_pos_of_pos hgn).ne']
            ring

end EntireSpectralSum

/-- Lemma 2.1(iii): for any Borel probability measure $\mu$ on $\mathbb{R}^d$
with compact support and any orthonormal exponential family $\Lambda \subset \mathbb{R}^d$, the
spectral sum $Q_\Lambda(\xi)$ extends to an entire (everywhere $\mathbb{C}$-differentiable)
function on $\mathbb{C}^d$. -/
theorem exists_entire_spectralSum_of_compact_support {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1)) :
    ∃ F : EuclideanSpace ℂ (Fin d) → ℂ, Differentiable ℂ F ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        F (WithLp.toLp 2 fun i ↦ (x i : ℂ)) = (spectralSum μ Λ x : ℂ) := by
  classical
  have horth_neg : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ (-l.1)) := by
    rw [orthonormal_iff_ite]; intro l₁ l₂
    by_cases heq : l₁ = l₂
    · subst heq; simp
    · simp only [heq, ↓reduceIte, inner_expCharLp]
      have h0 := (orthonormal_expCharLp_iff μ Λ).mp horth l₂.1 l₂.2 l₁.1 l₁.2
        (fun hv ↦ heq (Subtype.ext hv.symm))
      rwa [show -l₂.1 - -l₁.1 = l₁.1 - l₂.1 by abel]
  let B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ := besselBilinearCLM horth_neg horth
  let u : EuclideanSpace ℂ (Fin d) → Lp ℂ 2 μ := complexExpLpD μ hsupp
  have hu : Differentiable ℂ u := differentiable_complexExpLpD μ hR hsupp
  let F : EuclideanSpace ℂ (Fin d) → ℂ := fun z ↦ B (u z) (u (-z))
  have hF_diff : Differentiable ℂ F :=
    (B.differentiable.comp hu).clm_apply (hu.comp differentiable_id.neg)
  refine ⟨F, hF_diff, fun x ↦ ?_⟩
  have hneg_eq : -(WithLp.toLp 2 fun i : Fin d ↦ (x i : ℂ)) =
      WithLp.toLp 2 fun i : Fin d ↦ ((-x) i : ℂ) := by
    ext i; simp
  have hux : u (WithLp.toLp 2 fun i ↦ (x i : ℂ)) = expCharLp μ x :=
    complexExpLpD_ofReal μ hsupp x
  have huneg : u (-(WithLp.toLp 2 fun i ↦ (x i : ℂ))) = expCharLp μ (-x) := by
    rw [hneg_eq]; exact complexExpLpD_ofReal μ hsupp (-x)
  have hterm : ∀ l : Λ,
      ⟪expCharLp μ (-l.1), expCharLp μ x⟫_ℂ * ⟪expCharLp μ l.1, expCharLp μ (-x)⟫_ℂ =
        ((‖fourierMeasure μ (x + l.1)‖ ^ 2 : ℝ) : ℂ) := fun l ↦ by
    rw [inner_expCharLp, inner_expCharLp, sub_neg_eq_add,
      show -x - l.1 = -(x + l.1) by abel, fourierMeasure_neg, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hFx : F (WithLp.toLp 2 fun i ↦ (x i : ℂ)) =
      ∑' l : Λ, ((‖fourierMeasure μ (x + l.1)‖ ^ 2 : ℝ) : ℂ) := by
    change B (u (WithLp.toLp 2 fun i ↦ (x i : ℂ))) (u (-(WithLp.toLp 2 fun i ↦ (x i : ℂ)))) = _
    rw [hux, huneg]
    change ∑' l : Λ,
      ⟪expCharLp μ (-l.1), expCharLp μ x⟫_ℂ * ⟪expCharLp μ l.1, expCharLp μ (-x)⟫_ℂ = _
    simp only [hterm]
  rw [hFx, spectralSum_def]
  exact (Complex.ofRealCLM.map_tsum
    (summable_norm_fourierMeasure_sq_of_orthonormal horth x)).symm

/-- One-dimensional specialization of `exists_entire_spectralSum_of_compact_support`: the spectral
sum $Q_{\mu,\Lambda}$ of a compactly supported probability measure on $\mathbb{R}$ extends to an
entire function $F : \mathbb{C} \to \mathbb{C}$. -/
theorem exists_entire_spectralSum_of_compact_support_one
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    {Λ : Set (EuclideanSpace ℝ (Fin 1))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ x : ℝ, F (x : ℂ) = (spectralSum μ Λ (vec1 x) : ℂ) := by
  obtain ⟨F, hF_diff, hF_real⟩ := exists_entire_spectralSum_of_compact_support μ hR hsupp horth
  let ι : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ z)
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl }
      1 fun z ↦ by
        rw [one_mul, EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq (norm_nonneg z)]
  refine ⟨F ∘ ι, hF_diff.comp ι.differentiable, fun x ↦ ?_⟩
  simpa [ι, vec1_apply] using hF_real (vec1 x)

/-- Analytic continuation consequence of Lemma 2.1: if $\mu$ is compactly supported on $\mathbb{R}$,
$\Lambda$ is orthogonal for $\mu$, and $Q_{\mu,\Lambda}(\xi) = 1$ on $(-\delta, \delta)$, then
$(\mu, \Lambda)$ is a spectral pair. -/
theorem isSpectralPair_of_spectralSum_eq_one_on_ball
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    {Λ : Set (EuclideanSpace ℝ (Fin 1))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1))
    {δ : ℝ} (hδ : 0 < δ) (hball : ∀ x : ℝ, |x| < δ → spectralSum μ Λ (vec1 x) = 1) :
    IsSpectralPair μ Λ := by
  obtain ⟨F, hF_diff, hF_real⟩ := exists_entire_spectralSum_of_compact_support_one μ hR hsupp horth
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 1 := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let x : ℝ := min (ε / 2) (δ / 2)
    have hx_pos : 0 < x := lt_min (half_pos hε) (half_pos hδ)
    have hx_lt_ε : x < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hx_lt_δ : |x| < δ := by
      rw [abs_of_pos hx_pos]; exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    refine ⟨(x : ℂ),
      hUε ⟨?_, Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr hx_pos.ne')⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      exact hx_lt_ε
    · rw [hF_real x, hball x hx_lt_δ, Complex.ofReal_one]
  have hEq := (hF_diff.differentiableOn.analyticOnNhd
    isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ 0) hfreq
  rw [isSpectralPair_iff_spectralSum_eq_one]; intro ξ
  have hC : (spectralSum μ Λ ξ : ℂ) = 1 := by
    rw [← vec1_coord ξ, ← hF_real (ξ 0)]; exact hEq (Set.mem_univ _)
  exact Complex.ofReal_injective (by simpa using hC)

/-! ### 2. Lemma 2.2 (Sign-Flip and Digit-Shift Invariance) -/

private lemma prod_sign_eq_one_or_neg_one {θ : ℕ → ℤ} (hθ : ∀ k, θ k = 1 ∨ θ k = -1) (n : ℕ) :
    (∏ j ∈ Finset.range n, θ j) = 1 ∨ (∏ j ∈ Finset.range n, θ j) = -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    rcases ih with h1 | h1 <;> rcases hθ n with h2 | h2 <;> simp [h1, h2]

private lemma norm_maskPoly_image_add (D : Finset ℤ) (γ : ℤ) (x : ℝ) :
    ‖maskPoly (D.image (· + γ)) x‖ = ‖maskPoly D x‖ := by
  have himg : finset1 (D.image (· + γ)) = (finset1 D).image (· + fin1 γ) := by
    ext v; simp only [finset1_def, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨fin1 a, ⟨a, ha, rfl⟩, (fin1_add a γ).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a + γ, ⟨a, ha, rfl⟩, fin1_add a γ⟩
  rw [maskPoly_eq_discreteFourierMask, himg, discreteFourierMask_image_add_right, norm_mul,
    norm_expChar, one_mul, ← maskPoly_eq_discreteFourierMask]

private lemma sign_shift_bounds {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C)
    {θ γ : ℕ → ℤ} (hθ : ∀ k, θ k = 1 ∨ θ k = -1)
    (hγ : ∀ k, |(γ k : ℝ)| / |(p k : ℝ)| ≤ C) :
    (∀ k, 2 ≤ |θ k * p k|) ∧ (∀ k, ((D k).image (· + γ k)).Nonempty) ∧
      (∀ k, ∀ d ∈ (D k).image (· + γ k), |(d : ℝ)| / |((θ k * p k : ℤ) : ℝ)| ≤ 2 * C) := by
  have habs_θ : ∀ k, |θ k| = 1 := fun k ↦ by rcases hθ k with h | h <;> simp [h]
  refine ⟨fun k ↦ by rw [abs_mul, habs_θ k, one_mul]; exact hp k, fun k ↦ (hD k).image _,
    fun k d hd ↦ ?_⟩
  rcases Finset.mem_image.mp hd with ⟨d₀, hd₀, rfl⟩
  have hp'_abs : |((θ k * p k : ℤ) : ℝ)| = |(p k : ℝ)| := by
    rw [Int.cast_mul, abs_mul, show |(θ k : ℝ)| = 1 by exact_mod_cast habs_θ k, one_mul]
  rw [hp'_abs, Int.cast_add]
  have hdiv : |(d₀ : ℝ) + (γ k : ℝ)| / |(p k : ℝ)| ≤
      |(d₀ : ℝ)| / |(p k : ℝ)| + |(γ k : ℝ)| / |(p k : ℝ)| := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
  linarith [hbound k d₀ hd₀, hγ k]

/-- Lemma 2.2 (Fourier modulus identity): flipping signs of $p_k$ by $\theta_k \in \{\pm 1\}$ and
translating each digit set $\mathcal{D}_k$ by $\gamma_k$ leaves $|\widehat{\mu}(\xi)|$ invariant. -/
theorem norm_fourierMeasure_moranMeasure_sign_shift {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C)
    {θ γ : ℕ → ℤ} (hθ : ∀ k, θ k = 1 ∨ θ k = -1)
    (hγ : ∀ k, |(γ k : ℝ)| / |(p k : ℝ)| ≤ C) :
    let p' : ℕ → ℤ := fun k ↦ θ k * p k
    let D' : ℕ → Finset ℤ := fun k ↦ (D k).image (· + γ k)
    ∀ ξ, ‖fourierMeasure (moranMeasure p' D') ξ‖ = ‖fourierMeasure (moranMeasure p D) ξ‖ := by
  intro p' D' ξ
  obtain ⟨hp', hD', hbound'⟩ := sign_shift_bounds hp hD hbound hθ hγ
  rw [← vec1_coord ξ]
  have ht1 := (tendsto_prod_maskPoly_moranMeasure hp' hD' (by linarith) hbound' (ξ 0)).norm
  have ht2 := (tendsto_prod_maskPoly_moranMeasure hp hD hC hbound (ξ 0)).norm
  have heq : ∀ n : ℕ,
      ‖∏ k ∈ Finset.range n, maskPoly (D' k) ((ξ 0) / (scaleProd p' (k + 1) : ℝ))‖ =
      ‖∏ k ∈ Finset.range n, maskPoly (D k) ((ξ 0) / (scaleProd p (k + 1) : ℝ))‖ := fun n ↦ by
    rw [norm_prod, norm_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [norm_maskPoly_image_add]
    have hP' : scaleProd p' (k + 1) = (∏ j ∈ Finset.range (k + 1), θ j) * scaleProd p (k + 1) := by
      simp only [scaleProd_def, p', Finset.prod_mul_distrib]
    rw [hP', Int.cast_mul]
    rcases prod_sign_eq_one_or_neg_one hθ (k + 1) with hs | hs
    · rw [hs]; simp
    · rw [hs]; simp [div_neg, norm_maskPoly_neg]
  exact tendsto_nhds_unique ht1 (ht2.congr fun n ↦ (heq n).symm)

/-- Lemma 2.2 (spectral pair invariance): sign flips of $p_k$ and bounded digit shifts of
$\mathcal{D}_k$ preserve the set of spectra of `moranMeasure p D`. -/
theorem isSpectralPair_moranMeasure_sign_shift_iff {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C)
    {θ γ : ℕ → ℤ} (hθ : ∀ k, θ k = 1 ∨ θ k = -1)
    (hγ : ∀ k, |(γ k : ℝ)| / |(p k : ℝ)| ≤ C) (Λ : Set (EuclideanSpace ℝ (Fin 1))) :
    let p' : ℕ → ℤ := fun k ↦ θ k * p k
    let D' : ℕ → Finset ℤ := fun k ↦ (D k).image (· + γ k)
    IsSpectralPair (moranMeasure p D) Λ ↔ IsSpectralPair (moranMeasure p' D') Λ := by
  intro p' D'
  obtain ⟨hp', hD', hbound'⟩ := sign_shift_bounds hp hD hbound hθ hγ
  have := isProbabilityMeasure_moranMeasure hp hD hC hbound
  have := isProbabilityMeasure_moranMeasure hp' hD' (by linarith) hbound'
  have hnorm := norm_fourierMeasure_moranMeasure_sign_shift hp hD hC hbound hθ hγ
  dsimp only at hnorm
  rw [isSpectralPair_iff_spectralSum_eq_one, isSpectralPair_iff_spectralSum_eq_one]
  refine forall_congr' fun ξ ↦ ?_
  have hsum_eq : spectralSum (moranMeasure p D) Λ ξ = spectralSum (moranMeasure p' D') Λ ξ := by
    dsimp only [p', D']; simp only [spectralSum_def, hnorm]
  rw [hsum_eq]

/-- Lemma 2.2 (spectral measure invariance): $\mu_{\{p_n\},\{\mathcal{D}_n\}}$ is a spectral
measure if and only if $\mu_{\{\theta_n p_n\},\{\mathcal{D}_n + \gamma_n\}}$ is. -/
theorem isSpectralMeasure_moranMeasure_sign_shift_iff {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C)
    {θ γ : ℕ → ℤ} (hθ : ∀ k, θ k = 1 ∨ θ k = -1)
    (hγ : ∀ k, |(γ k : ℝ)| / |(p k : ℝ)| ≤ C) :
    let p' : ℕ → ℤ := fun k ↦ θ k * p k
    let D' : ℕ → Finset ℤ := fun k ↦ (D k).image (· + γ k)
    IsSpectralMeasure (moranMeasure p D) ↔ IsSpectralMeasure (moranMeasure p' D') :=
  exists_congr fun Λ ↦ isSpectralPair_moranMeasure_sign_shift_iff hp hD hC hbound hθ hγ Λ

/-! ### 3. Lemma 2.3 (Dutkay–Han–Sun Compatible Pair Equivalence) -/

/-- Sharp `List.TFAE` formulation of Lemma 2.3: for an expansive integer matrix
$P$ and nonempty finite sets $D, L \subset \mathbb{Z}^d$ with $\# D = \# L$, the three conditions
(compatible/Hadamard pair, discrete spectral pair, and pairwise orthogonality of $L$) are
equivalent. -/
theorem dhl_compatiblePair_tfae {d : ℕ} {P : Matrix (Fin d) (Fin d) ℤ}
    (hP : IsExpansiveIntMatrix P) {D L : Finset (Fin d → ℤ)}
    (hD : D.Nonempty) (hcard : D.card = L.card) :
    List.TFAE [
      IsAlgebraicHadamardTriple P D L,
      IsSpectralPair (uniformOn (invMatrixImage P D : Set (EuclideanSpace ℝ (Fin d))))
        (zLatticeVec '' (L : Set (Fin d → ℤ))),
      ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ →
        fourierMeasure (uniformOn (invMatrixImage P D : Set (EuclideanSpace ℝ (Fin d))))
          (zLatticeVec (l₁ - l₂)) = 0] := by
  have hdet : P.det ≠ 0 := hP.det_ne_zero
  tfae_have 1 ↔ 2 := isAlgebraicHadamardTriple_iff_isSpectralPair hdet D L
  tfae_have 1 ↔ 3 := by
    rw [isAlgebraicHadamardTriple_iff_discreteFourierMask_sub_eq_zero]
    simp only [hdet, hD, hcard, true_and, ne_eq, not_false_eq_true]
    refine forall_congr' fun l₁ ↦ forall_congr' fun _ ↦ forall_congr' fun l₂ ↦
      forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
    rw [fourierMeasure_uniformOn_invMatrixImage hdet hD]
  tfae_finish

private lemma toEuclideanCLM_mat1_inv {p : ℤ} (hp : p ≠ 0) (v : EuclideanSpace ℝ (Fin 1)) :
    toEuclideanCLM (𝕜 := ℝ) ((mat1 p)ᵀ.map (Int.castRingHom ℝ))⁻¹ v = ((p : ℝ)⁻¹) • v := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hmap : ((mat1 p)ᵀ.map (Int.castRingHom ℝ)) = (p : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [mat1_def, Matrix.intCast_apply]
  have hinv : ((p : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (p : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hpR, one_mul, one_smul]
  rw [hmap, hinv]; ext i; fin_cases i; simp

/-- Counterexample to the literal phrasing "Then the following statements hold" in Lemma 2.3:
for $P = (2)$, $D = \{0, 1\}$, and $L = \{0, 2\}$, all hypotheses hold while
all three statements fail. -/
theorem not_unconditional_dhl_lemma :
    IsExpansiveIntMatrix (mat1 2) ∧
    (finset1 {0, 1}).Nonempty ∧
    (finset1 {0, 1}).card = (finset1 {0, 2}).card ∧
    ¬ IsAlgebraicHadamardTriple (mat1 2) (finset1 {0, 1}) (finset1 {0, 2}) ∧
    ¬ IsSpectralPair
        (uniformOn (invMatrixImage (mat1 2) (finset1 {0, 1}) : Set (EuclideanSpace ℝ (Fin 1))))
        (zLatticeVec '' (finset1 {0, 2} : Set (Fin 1 → ℤ))) ∧
    ¬ (∀ l₁ ∈ finset1 {0, 2}, ∀ l₂ ∈ finset1 {0, 2}, l₁ ≠ l₂ →
        fourierMeasure
          (uniformOn (invMatrixImage (mat1 2) (finset1 {0, 1}) : Set (EuclideanSpace ℝ (Fin 1))))
          (zLatticeVec (l₁ - l₂)) = 0) := by
  have hP : IsExpansiveIntMatrix (mat1 2) := by
    rw [mat1_def]; exact isExpansiveIntMatrix_two_smul_one 1
  have hD : (finset1 {0, 1}).Nonempty := by simp [finset1_def]
  have hcard : (finset1 {0, 1}).card = (finset1 {0, 2}).card := by
    rw [card_finset1, card_finset1, Finset.card_pair (by norm_num), Finset.card_pair (by norm_num)]
  have hnot3 : ¬ (∀ l₁ ∈ finset1 {0, 2}, ∀ l₂ ∈ finset1 {0, 2}, l₁ ≠ l₂ →
      fourierMeasure
        (uniformOn (invMatrixImage (mat1 2) (finset1 {0, 1}) : Set (EuclideanSpace ℝ (Fin 1))))
        (zLatticeVec (l₁ - l₂)) = 0) := by
    intro h
    have hz := h (fin1 2) (by simp [finset1_def]) (fin1 0) (by simp [finset1_def])
      (fun heq ↦ by have := fin1_injective heq; omega)
    rw [fourierMeasure_uniformOn_invMatrixImage hP.det_ne_zero hD, ← fin1_sub, sub_zero,
      zLatticeVec_fin1, toEuclideanCLM_mat1_inv (by norm_num)] at hz
    have hv : (((2 : ℤ) : ℝ)⁻¹) • vec1 ((2 : ℤ) : ℝ) = vec1 1 := by rw [← vec1_smul]; norm_num
    rw [hv, ← maskPoly_eq_discreteFourierMask, show (1 : ℝ) = 0 + ((1 : ℤ) : ℝ) by norm_num,
      maskPoly_add_int, maskPoly_zero (by simp)] at hz
    exact one_ne_zero hz
  have htfae := dhl_compatiblePair_tfae hP hD hcard
  refine ⟨hP, hD, hcard, fun h1 ↦ hnot3 ((htfae.out 1 3).mp h1),
    fun h2 ↦ hnot3 ((htfae.out 2 3).mp h2), hnot3⟩

/-! ### 4. Zero-Set Formulas for Mask Polynomials (Eq. `(2.2)` / `\eqref{eq1.7}`) -/

private lemma exp_neg_two_pi_I_eq_one_iff (r : ℝ) :
    Complex.exp (-(2 * Real.pi * Complex.I) * (r : ℂ)) = 1 ↔ ∃ k : ℤ, r = (k : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩; refine ⟨-n, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hC := mul_right_cancel₀ hpi
      (by linear_combination hn : (-(r : ℂ)) * (2 * Real.pi * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I))
    exact Complex.ofReal_injective (by push_cast; linear_combination -hC)
  · rintro ⟨k, rfl⟩; exact ⟨-k, by push_cast; ring⟩

/-- Zero set of the **(T1)** mask polynomial $m_{\{0, \dots, N-1\}}(x)$ for $N \ge 1$. -/
theorem maskPoly_t1_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    maskPoly ((Finset.range N).image Int.ofNat) x = 0 ↔
      ∃ k : ℤ, ¬ ((N : ℤ) ∣ k) ∧ x = (k : ℝ) / (N : ℝ) := by
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let ζ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ))
  have hmask : maskPoly ((Finset.range N).image Int.ofNat) x =
      (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, ζ ^ j := by
    rw [maskPoly_def, Finset.card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h),
      Finset.card_range, Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul]; congr 1; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  rw [hmask, mul_eq_zero, inv_eq_zero, or_iff_right hNne]
  by_cases hζ : ζ = 1
  · rw [hζ]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hNne, false_iff]
    rintro ⟨k, hndvd, hxk⟩
    obtain ⟨m, hm⟩ := (exp_neg_two_pi_I_eq_one_iff x).mp hζ
    have hk : (k : ℝ) = ((N : ℤ) * m : ℤ) := by
      have h1 : (k : ℝ) = (N : ℝ) * ((k : ℝ) / (N : ℝ)) := by field_simp
      rw [h1, ← hxk, hm]; push_cast; ring
    exact hndvd ⟨m, by exact_mod_cast hk⟩
  · rw [geom_sum_eq hζ, div_eq_zero_iff, sub_eq_zero, sub_eq_zero, or_iff_left hζ]
    have hpow : ζ ^ N = Complex.exp (-(2 * Real.pi * Complex.I) * (((N : ℝ) * x : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hpow, exp_neg_two_pi_I_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, fun ⟨m, hm⟩ ↦ hζ ((exp_neg_two_pi_I_eq_one_iff x).mpr ⟨m, ?_⟩),
        by field_simp; linarith⟩
      exact mul_left_cancel₀ hNR (by rw [hm] at hk; push_cast at hk; linarith)
    · rintro ⟨k, -, rfl⟩; exact ⟨k, by field_simp⟩

/-- Zero set of the **(T2)** mask polynomial $m_{\{0, a, b\}}(x)$ with $\gcd(a, b) = 1$ and
$\{a, b\} \equiv \{\pm 1\} \pmod 3$. -/
theorem maskPoly_t2_eq_zero_iff {p : ℤ} {D : Finset ℤ} (h : SatisfiesT2Step p D) (x : ℝ) :
    maskPoly D x = 0 ↔ ∃ k : ℤ, ¬ ((3 : ℤ) ∣ k) ∧ x = (k : ℝ) / 3 := by
  rcases satisfiesT2Step_iff.mp h with ⟨a, b, ha, hab, hgcd, hmod, -, rfl⟩
  have hcard : ({0, a, b} : Finset ℤ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hab.ne]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
  let u : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * (((a : ℝ) * x : ℝ) : ℂ))
  let v : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * (((b : ℝ) * x : ℝ) : ℂ))
  have hmask : maskPoly {0, a, b} x = (3 : ℂ)⁻¹ * (1 + u + v) := by
    rw [maskPoly_def, hcard]; congr 1
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      Finset.sum_insert (by simp [hab.ne]), Finset.sum_singleton]
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, u, v]; ring
  rw [hmask, mul_eq_zero, inv_eq_zero, or_iff_right (by norm_num : (3 : ℂ) ≠ 0)]
  have hnorm_u : ‖u‖ = 1 := by
    dsimp only [u]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (((a : ℝ) * x : ℝ) : ℂ) =
      ((-(2 * Real.pi * ((a : ℝ) * x)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm_v : ‖v‖ = 1 := by
    dsimp only [v]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (((b : ℝ) * x : ℝ) : ℂ) =
      ((-(2 * Real.pi * ((b : ℝ) * x)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  constructor
  · intro hsum
    have h1u : ‖1 + u‖ ^ 2 = 1 := by
      rw [show 1 + u = -v by linear_combination hsum, norm_neg, hnorm_v, one_pow]
    have hnsq_u : u.re ^ 2 + u.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using
        (by rw [Complex.normSq_eq_norm_sq, hnorm_u, one_pow] : Complex.normSq u = 1)
    have hre_u : u.re = -(1 / 2 : ℝ) := by
      have h2 : Complex.normSq (1 + u) = 1 := by rw [Complex.normSq_eq_norm_sq, h1u]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add] at h2; nlinarith
    have hu_sq : u ^ 2 + u + 1 = 0 := by
      apply Complex.ext
      · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]; nlinarith
      · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
        rw [hre_u]; ring
    have hu3 : u ^ 3 = 1 := by linear_combination (u - 1) * hu_sq
    have hu_ne1 : u ≠ 1 := fun h1 ↦ by rw [h1, Complex.one_re] at hre_u; norm_num at hre_u
    have hv3 : v ^ 3 = 1 := by
      rw [show v = u ^ 2 by linear_combination hsum - hu_sq, ← pow_mul, mul_comm, pow_mul,
        hu3, one_pow]
    have hu3' : Complex.exp (-(2 * Real.pi * Complex.I) * (((3 * (a : ℝ) * x : ℝ)) : ℂ)) = 1 := by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (((3 * (a : ℝ) * x : ℝ)) : ℂ) =
        (3 : ℕ) * (-(2 * Real.pi * Complex.I) * (((a : ℝ) * x : ℝ) : ℂ)) by push_cast; ring,
        Complex.exp_nat_mul]; exact hu3
    have hv3' : Complex.exp (-(2 * Real.pi * Complex.I) * (((3 * (b : ℝ) * x : ℝ)) : ℂ)) = 1 := by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (((3 * (b : ℝ) * x : ℝ)) : ℂ) =
        (3 : ℕ) * (-(2 * Real.pi * Complex.I) * (((b : ℝ) * x : ℝ) : ℂ)) by push_cast; ring,
        Complex.exp_nat_mul]; exact hv3
    obtain ⟨m₁, hm₁⟩ := (exp_neg_two_pi_I_eq_one_iff _).mp hu3'
    obtain ⟨m₂, hm₂⟩ := (exp_neg_two_pi_I_eq_one_iff _).mp hv3'
    have hbezR : (1 : ℝ) = (a : ℝ) * (Int.gcdA a b : ℝ) + (b : ℝ) * (Int.gcdB a b : ℝ) := by
      have := Int.gcd_eq_gcd_ab a b; rw [hgcd] at this; exact_mod_cast this
    let k : ℤ := Int.gcdA a b * m₁ + Int.gcdB a b * m₂
    have hx_eq : x = (k : ℝ) / 3 := by
      have h3x : 3 * x = (k : ℝ) := by
        calc 3 * x = ((a : ℝ) * (Int.gcdA a b : ℝ) + (b : ℝ) * (Int.gcdB a b : ℝ)) * (3 * x) := by
              rw [← hbezR, one_mul]
          _ = (Int.gcdA a b : ℝ) * (3 * (a : ℝ) * x) + (Int.gcdB a b : ℝ) * (3 * (b : ℝ) * x) := by
              ring
          _ = (k : ℝ) := by rw [hm₁, hm₂]; simp [k]
      linarith
    refine ⟨k, fun ⟨q, hq⟩ ↦ hu_ne1 ((exp_neg_two_pi_I_eq_one_iff _).mpr ⟨a * q, ?_⟩), hx_eq⟩
    rw [hx_eq, hq]; push_cast; ring
  · rintro ⟨k, hndvd, rfl⟩
    let ω : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((1 / 3 : ℝ) : ℂ))
    have hω3 : ω ^ 3 = 1 := by
      rw [← Complex.exp_nat_mul,
        show (3 : ℕ) * (-(2 * (Real.pi : ℂ) * Complex.I) * ((1 / 3 : ℝ) : ℂ)) =
          ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-1)
    have hω_ne1 : ω ≠ 1 := fun h1 ↦ by
      obtain ⟨m, hm⟩ := (exp_neg_two_pi_I_eq_one_iff (1 / 3)).mp h1
      have : (3 : ℤ) * m = 1 := by exact_mod_cast (show (3 : ℝ) * (m : ℝ) = 1 by linarith)
      omega
    have hω_sum : 1 + ω + ω ^ 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hω3 : (ω - 1) * (1 + ω + ω ^ 2) = 0)).resolve_left
        (sub_ne_zero.mpr hω_ne1)
    have hexp_mod : ∀ n : ℤ,
        Complex.exp (-(2 * Real.pi * Complex.I) * (((n : ℝ) * ((k : ℝ) / 3) : ℝ) : ℂ)) =
          ω ^ (n * k % 3).toNat := fun n ↦ by
      have hdiv : n * k = 3 * (n * k / 3) + ((n * k % 3).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
        exact (Int.mul_ediv_add_emod (n * k) 3).symm
      rw [← Complex.exp_nat_mul,
        show -(2 * (Real.pi : ℂ) * Complex.I) * ((((n : ℝ) * ((k : ℝ) / 3)) : ℝ) : ℂ) =
          (((n * k % 3).toNat : ℕ) : ℂ) * (-(2 * Real.pi * Complex.I) * ((1 / 3 : ℝ) : ℂ)) +
            ((-(n * k / 3) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          have hdivC : ((n * k : ℤ) : ℂ) = 3 * ((n * k / 3 : ℤ) : ℂ) +
              (((n * k % 3).toNat : ℕ) : ℂ) := by exact_mod_cast hdiv
          push_cast at hdivC ⊢; linear_combination -(2 * (Real.pi : ℂ) * Complex.I / 3) * hdivC,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hk_mod : k % 3 = 1 ∨ k % 3 = 2 := by
      have h0 : k % 3 ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
      omega
    rw [show u = ω ^ (a * k % 3).toNat from hexp_mod a,
      show v = ω ^ (b * k % 3).toNat from hexp_mod b]
    rcases hmod with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩ <;> rcases hk_mod with hk1 | hk2
    · rw [show (a * k % 3).toNat = 1 by rw [Int.mul_emod, ha1, hk1]; decide,
        show (b * k % 3).toNat = 2 by rw [Int.mul_emod, hb2, hk1]; decide, pow_one]; exact hω_sum
    · rw [show (a * k % 3).toNat = 2 by rw [Int.mul_emod, ha1, hk2]; decide,
        show (b * k % 3).toNat = 1 by rw [Int.mul_emod, hb2, hk2]; decide, pow_one]
      linear_combination hω_sum
    · rw [show (a * k % 3).toNat = 2 by rw [Int.mul_emod, ha2, hk1]; decide,
        show (b * k % 3).toNat = 1 by rw [Int.mul_emod, hb1, hk1]; decide, pow_one]
      linear_combination hω_sum
    · rw [show (a * k % 3).toNat = 1 by rw [Int.mul_emod, ha2, hk2]; decide,
        show (b * k % 3).toNat = 2 by rw [Int.mul_emod, hb1, hk2]; decide, pow_one]; exact hω_sum

/-- Zero set of the **(T3)** mask polynomial $m_{\{0, d\}}(x)$ for $d > 0$. -/
theorem maskPoly_t3_eq_zero_iff {d : ℕ} (hd : 0 < d) (x : ℝ) :
    maskPoly {0, (d : ℤ)} x = 0 ↔ ∃ k : ℤ, x = ((2 * k + 1 : ℤ) : ℝ) / (2 * (d : ℝ)) := by
  have hdZ : (d : ℤ) ≠ 0 := by omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmask : maskPoly {0, (d : ℤ)} x =
      (2 : ℂ)⁻¹ * (Complex.exp (-(2 * Real.pi * Complex.I) * (((d : ℝ) * x : ℝ) : ℂ)) + 1) := by
    rw [maskPoly_def, Finset.card_pair (Ne.symm hdZ), Finset.sum_pair (Ne.symm hdZ)]
    simp [add_comm]
  rw [hmask, mul_eq_zero, inv_eq_zero, or_iff_right (by norm_num : (2 : ℂ) ≠ 0),
    add_eq_zero_iff_eq_neg, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩; refine ⟨-n - 1, ?_⟩
    have hpi : (Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    have hC := mul_right_cancel₀ hpi
      (by push_cast at hn ⊢; linear_combination hn :
        (-(2 * ((d : ℝ) * x : ℝ) : ℝ) : ℂ) * (Real.pi * Complex.I) =
          ((2 * (n : ℝ) + 1 : ℝ) : ℂ) * (Real.pi * Complex.I))
    have hR : -(2 * ((d : ℝ) * x)) = 2 * (n : ℝ) + 1 :=
      Complex.ofReal_injective (by simpa using hC)
    push_cast; field_simp; linarith
  · rintro ⟨k, rfl⟩; refine ⟨-k - 1, ?_⟩
    have hR : -2 * ((d : ℝ) * (((2 * (k : ℝ) + 1) / (2 * (d : ℝ))))) = 1 + 2 * (-(k : ℝ) - 1) := by
      field_simp; ring
    have hC := congrArg (fun r : ℝ ↦ (r : ℂ) * (Real.pi * Complex.I)) hR
    push_cast at hC ⊢; linear_combination hC

/-! ### 5. Lemma 2.4 (Hadamard Triples for Conditions (T1)–(T3)) -/

private lemma isHadamardTriple_mat1_iff {p : ℤ} {D L : Finset ℤ} :
    IsHadamardTriple (mat1 p) (finset1 D) (finset1 L) ↔
      1 < |p| ∧ 2 ≤ D.card ∧ D.card = L.card ∧
        ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → maskPoly D (((l₁ - l₂ : ℤ) : ℝ) / (p : ℝ)) = 0 := by
  rw [isHadamardTriple_iff_discreteFourierMask_sub_eq_zero, card_finset1, card_finset1]
  have hexp : IsExpansiveIntMatrix (mat1 p) ↔ 1 < |p| := by
    constructor
    · intro hP
      have hmap : (mat1 p).map (Int.castRingHom ℂ) = Matrix.diagonal (fun _ : Fin 1 ↦ (p : ℂ)) := by
        ext i j; fin_cases i; fin_cases j; simp [mat1_def, Matrix.intCast_apply]
      have hroot : ((mat1 p).map (Int.castRingHom ℂ)).charpoly.IsRoot (p : ℂ) := by
        rw [hmap, Matrix.charpoly_diagonal]; simp [Polynomial.IsRoot]
      have hnorm := hP (p : ℂ) hroot
      rw [Complex.norm_intCast] at hnorm; exact_mod_cast hnorm
    · intro hp; rw [mat1_def]; exact isExpansiveIntMatrix_smul_one hp
  rw [hexp]
  refine and_congr_right fun hp ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hpne : p ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hp; omega
  constructor
  · intro h l₁ hl₁ l₂ hl₂ hne
    have hz := h (fin1 l₁) (finset1_def L ▸ Finset.mem_image_of_mem _ hl₁)
      (fin1 l₂) (finset1_def L ▸ Finset.mem_image_of_mem _ hl₂) (by simpa using hne)
    rwa [← fin1_sub, zLatticeVec_fin1, toEuclideanCLM_mat1_inv hpne, ← vec1_smul,
      ← maskPoly_eq_discreteFourierMask, inv_mul_eq_div] at hz
  · intro h v₁ hv₁ v₂ hv₂ hne
    rw [finset1_def] at hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨l₁, hl₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨l₂, hl₂, rfl⟩
    rw [← fin1_sub, zLatticeVec_fin1, toEuclideanCLM_mat1_inv hpne, ← vec1_smul,
      ← maskPoly_eq_discreteFourierMask, inv_mul_eq_div]
    exact h l₁ hl₁ l₂ hl₂ (fun heq ↦ hne (by rw [heq]))

/-- Lemma 2.4, **(T1)** case: `(mat1 p, finset1 D, finset1 (centeredDigits N * (p / N)))` is a
Hadamard triple. -/
theorem isHadamardTriple_t1 {p : ℤ} {D : Finset ℤ} (h : SatisfiesT1 p D) :
    let N := D.card
    IsHadamardTriple (mat1 p) (finset1 D)
      (finset1 ((centeredDigits N).image (· * (p / (N : ℤ))))) := by
  intro N
  rcases satisfiesT1_iff.mp h with ⟨N₀, hN₀, rfl, hdvd, hlt⟩
  have hN_eq : N = N₀ := by
    dsimp only [N]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h), Finset.card_range]
  have hcard_eq : (Finset.image Int.ofNat (Finset.range N₀)).card = N₀ := hN_eq
  rw [hN_eq, isHadamardTriple_mat1_iff]
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < p / (N₀ : ℤ) := Int.ediv_pos_of_pos_of_dvd hp_pos (by omega) hdvd
  have hmul_q : (p / (N₀ : ℤ)) * (N₀ : ℤ) = p := Int.ediv_mul_cancel hdvd
  refine ⟨by rw [abs_of_pos hp_pos]; omega, by rw [hcard_eq]; omega,
    by rw [Finset.card_image_of_injective _ (mul_left_injective₀ hq_pos.ne'),
      card_centeredDigits, hcard_eq],
    ?_⟩
  intro l₁ hl₁ l₂ hl₂ hne
  rcases Finset.mem_image.mp hl₁ with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_image.mp hl₂ with ⟨a₂, ha₂, rfl⟩
  have ha_ne : a₁ ≠ a₂ := fun heq ↦ hne (by rw [heq])
  rw [maskPoly_t1_eq_zero_iff (by omega)]
  refine ⟨a₁ - a₂, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    rw [centeredDigits_def, Finset.mem_Ico] at ha₁ ha₂
    have hm_abs : 1 ≤ |m| := Int.one_le_abs (fun h0 ↦ ha_ne (by subst h0; omega))
    have habs : |(a₁ - a₂ : ℤ)| < (N₀ : ℤ) := by rw [abs_lt]; omega
    have hge : (N₀ : ℤ) ≤ |(a₁ - a₂ : ℤ)| := by
      rw [hm, abs_mul, abs_of_pos (show (0 : ℤ) < N₀ by omega)]; nlinarith
    omega
  · have hqR : ((p / (N₀ : ℤ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hNR : (N₀ : ℝ) ≠ 0 := by exact_mod_cast (show N₀ ≠ 0 by omega)
    have hpR : (p : ℝ) = ((p / (N₀ : ℤ) : ℤ) : ℝ) * (N₀ : ℝ) := by exact_mod_cast hmul_q.symm
    rw [hpR]; push_cast; field_simp

/-- Lemma 2.4, **(T2)** case: for `p ≠ 0` and `SatisfiesT2Step p D`,
`(mat1 p, finset1 D, finset1 {0, p / 3, -(p / 3)})` is a Hadamard triple. -/
theorem isHadamardTriple_t2 {p : ℤ} {D : Finset ℤ} (hp : p ≠ 0) (h : SatisfiesT2Step p D) :
    IsHadamardTriple (mat1 p) (finset1 D) (finset1 {0, p / 3, -(p / 3)}) := by
  rw [isHadamardTriple_mat1_iff]
  have ⟨hDcard, h3p⟩ := h.card_eq
  set q : ℤ := p / 3
  have h3q : 3 * q = p := Int.mul_ediv_cancel' h3p
  have hq_ne : q ≠ 0 := fun hq0 ↦ hp (by rw [← h3q, hq0, mul_zero])
  have hp_abs : 1 < |p| := by
    rw [← h3q, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
    have := Int.one_le_abs hq_ne; omega
  have hLcard : ({0, q, -q} : Finset ℤ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
  refine ⟨hp_abs, by omega, by rw [hDcard, hLcard], ?_⟩
  intro l₁ hl₁ l₂ hl₂ hne
  rw [maskPoly_t2_eq_zero_iff h]
  have hpR : (p : ℝ) = 3 * (q : ℝ) := by exact_mod_cast h3q.symm
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
  rcases hl₁ with rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨-1, by decide, by rw [hpR]; push_cast; field_simp; ring⟩
  · exact ⟨1, by decide, by rw [hpR]; push_cast; field_simp; ring⟩
  · exact ⟨1, by decide, by rw [hpR]; push_cast; field_simp; ring⟩
  · exact absurd rfl hne
  · exact ⟨2, by decide, by rw [hpR]; push_cast; field_simp; ring⟩
  · exact ⟨-1, by decide, by rw [hpR]; push_cast; field_simp; ring⟩
  · exact ⟨-2, by decide, by rw [hpR]; push_cast; field_simp; ring⟩
  · exact absurd rfl hne

/-- Lemma 2.4, **(T3)** case: for `SatisfiesT3 p D` and any odd integer `a`,
`(mat1 p, finset1 D, finset1 {0, a * (p / 2 ^ (1 + twoPowVal D))})` is a Hadamard triple. -/
theorem isHadamardTriple_t3_odd {p : ℤ} {D : Finset ℤ} (h : SatisfiesT3 p D)
    {a : ℤ} (ha : Odd a) :
    IsHadamardTriple (mat1 p) (finset1 D)
      (finset1 {0, a * (p / (2 ^ (1 + twoPowVal D) : ℤ))}) := by
  rcases satisfiesT3_iff.mp h with ⟨d, l, d', hd, hdp, hd_eq, hodd, hdvd, rfl⟩
  rw [twoPowVal_pair hd hd_eq hodd, add_comm 1 l, isHadamardTriple_mat1_iff]
  have hp_pos : 0 < p := by omega
  have h2pow_pos : (0 : ℤ) < 2 ^ (l + 1) := pow_pos (by norm_num) (l + 1)
  have h2pow_dvd : (2 ^ (l + 1) : ℤ) ∣ p :=
    (two_dvd_div_gcd_iff_pow_succ_dvd hp_pos hd_eq hodd).mp hdvd
  set q : ℤ := p / (2 ^ (l + 1) : ℤ)
  have hq_pos : 0 < q := Int.ediv_pos_of_pos_of_dvd hp_pos h2pow_pos.le h2pow_dvd
  have hmul_q : q * (2 ^ (l + 1) : ℤ) = p := Int.ediv_mul_cancel h2pow_dvd
  have ha_ne : a ≠ 0 := by rcases ha with ⟨r, rfl⟩; omega
  have haq_ne : a * q ≠ 0 := mul_ne_zero ha_ne hq_pos.ne'
  refine ⟨by rw [abs_of_pos hp_pos]; omega, by rw [Finset.card_pair (by omega)],
    by rw [Finset.card_pair (by omega), Finset.card_pair (Ne.symm haq_ne)], ?_⟩
  intro l₁ hl₁ l₂ hl₂ hne
  rw [maskPoly_t3_eq_zero_iff hd]
  have hodd_prod : Odd (a * (d' : ℤ)) :=
    ha.mul (by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩)
  have hpR : (p : ℝ) = (q : ℝ) * (2 : ℝ) ^ (l + 1) := by exact_mod_cast hmul_q.symm
  have hdR : (d : ℝ) = (2 : ℝ) ^ l * (d' : ℝ) := by exact_mod_cast hd_eq
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hd'_ne : (d' : ℝ) ≠ 0 := by rcases hodd with ⟨m, rfl⟩; positivity
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
  rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl
  · exact absurd rfl hne
  · rcases hodd_prod.neg with ⟨k, hk⟩; refine ⟨k, ?_⟩
    have hkR : -((a : ℝ) * (d' : ℝ)) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    rw [hpR, hdR]; push_cast; rw [pow_succ]; field_simp; rw [← hkR]; ring
  · rcases hodd_prod with ⟨k, hk⟩; refine ⟨k, ?_⟩
    have hkR : (a : ℝ) * (d' : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    rw [hpR, hdR]; push_cast; rw [pow_succ]; field_simp; rw [← hkR]; ring
  · exact absurd rfl hne

/-- Lemma 2.4 applied to the paper's explicit dual sequence `paperDual p D σ`. -/
theorem isHadamardTriple_paperDual {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (h : SatisfiesT123 p D) {σ : ℕ → ℤ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (k : ℕ) :
    IsHadamardTriple (mat1 (p k)) (finset1 (D k)) (finset1 (paperDual p D σ k)) := by
  rcases h.step k with h1 | h2 | h3
  · rw [paperDual_of_card_gt_three h1.card_eq.1]
    exact isHadamardTriple_t1 h1
  · rw [paperDual_of_card_three h2.card_eq.1]
    exact isHadamardTriple_t2 (by linarith [h.one_lt_p k]) h2
  · rw [paperDual_of_card_two h3.card_eq.1]
    have hodd : Odd (σ k) := by
      rcases hσ k with hσk | hσk
      · exact ⟨0, by omega⟩
      · exact ⟨-1, by omega⟩
    exact isHadamardTriple_t3_odd h3 hodd

/-- Lemma 2.4: any pair `(p, D)` satisfying **(T1)–(T3)** admits a sequence
`L : ℕ → Finset ℤ` such that `(p k, D k, L k)` is a Hadamard triple for every `k`. -/
theorem exists_hadamardTriples_of_satisfiesT123 {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (h : SatisfiesT123 p D) :
    ∃ L : ℕ → Finset ℤ, ∀ k, IsHadamardTriple (mat1 (p k)) (finset1 (D k)) (finset1 (L k)) :=
  ⟨paperDual p D (fun _ ↦ 1), isHadamardTriple_paperDual h (fun _ ↦ Or.inl rfl)⟩

/-! ### 6. General Hadamard-Tower Lemmas (Lemmas 3.1 and 3.2) -/

/-- $P_n$-periodicity of the partial Moran Fourier transform $\widehat{\mu}_n$. -/
theorem fourierMeasure_moranPartial_add_scaleProd_mul {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, p k ≠ 0) (hD : ∀ k, (D k).Nonempty) (n : ℕ) (ξ : ℝ) (m : ℤ) :
    fourierMeasure (moranPartial p D n) (vec1 (ξ + (scaleProd p n : ℝ) * (m : ℝ))) =
      fourierMeasure (moranPartial p D n) (vec1 ξ) := by
  rw [fourierMeasure_moranPartial hp hD n, fourierMeasure_moranPartial hp hD n]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  obtain ⟨q, hq⟩ := scaleProd_dvd_scaleProd (p := p) (Finset.mem_range.mp hk)
  have hPk_ne : (scaleProd p (k + 1) : ℝ) ≠ 0 := by exact_mod_cast scaleProd_ne_zero hp (k + 1)
  have hdiv : (ξ + (scaleProd p n : ℝ) * (m : ℝ)) / (scaleProd p (k + 1) : ℝ) =
      ξ / (scaleProd p (k + 1) : ℝ) + ((q * m : ℤ) : ℝ) := by
    have hqR : (scaleProd p n : ℝ) = (scaleProd p (k + 1) : ℝ) * (q : ℝ) := by exact_mod_cast hq
    rw [hqR]; push_cast; field_simp
  rw [hdiv, maskPoly_add_int]

private lemma sum_norm_maskPoly_sq_eq_one_of_isHadamardTriple {p : ℤ} {D L : Finset ℤ}
    (hH : IsHadamardTriple (mat1 p) (finset1 D) (finset1 L)) (y : ℝ) :
    ∑ l ∈ L, ‖maskPoly D ((y + (l : ℝ)) / (p : ℝ))‖ ^ 2 = 1 := by
  have hsp := hH.isAlgebraicHadamardTriple.isSpectralPair_invMatrixImage
  have := hsp.isProbabilityMeasure
  have hQ := (isSpectralPair_iff_spectralSum_eq_one _ _).mp hsp (vec1 y)
  have hpne : p ≠ 0 := fun h0 ↦ by
    have h1 := (isHadamardTriple_mat1_iff.mp hH).1; rw [h0, abs_zero] at h1; omega
  have himg : zLatticeVec '' (finset1 L : Set (Fin 1 → ℤ)) =
      (((L.image fun l : ℤ ↦ vec1 (l : ℝ)) : Finset (EuclideanSpace ℝ (Fin 1))) : Set _) := by
    ext v; simp [finset1_def]
  rw [himg, spectralSum_eq_sum_of_finset,
    Finset.sum_image (fun _ _ _ _ h ↦ Int.cast_injective (vec1_injective h))] at hQ
  rw [← hQ]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [fourierMeasure_uniformOn_invMatrixImage hH.det_ne_zero hH.nonempty_left, ← vec1_add,
    toEuclideanCLM_mat1_inv hpne, ← vec1_smul, ← maskPoly_eq_discreteFourierMask, inv_mul_eq_div]

private lemma hp_abs_of_isHadamardTriple {p : ℕ → ℤ} {D L : ℕ → Finset ℤ}
    (hH : ∀ k, IsHadamardTriple (mat1 (p k)) (finset1 (D k)) (finset1 (L k))) (k : ℕ) :
    2 ≤ |p k| := by
  have := (isHadamardTriple_mat1_iff.mp (hH k)).1; omega

private lemma hp_ne_zero_of_isHadamardTriple {p : ℕ → ℤ} {D L : ℕ → Finset ℤ}
    (hH : ∀ k, IsHadamardTriple (mat1 (p k)) (finset1 (D k)) (finset1 (L k))) (k : ℕ) :
    p k ≠ 0 := fun h0 ↦ by have := hp_abs_of_isHadamardTriple hH k; rw [h0, abs_zero] at this; omega

private lemma hD_nonempty_of_isHadamardTriple {p : ℕ → ℤ} {D L : ℕ → Finset ℤ}
    (hH : ∀ k, IsHadamardTriple (mat1 (p k)) (finset1 (D k)) (finset1 (L k))) (k : ℕ) :
    (D k).Nonempty :=
  Finset.card_pos.mp (by have := (isHadamardTriple_mat1_iff.mp (hH k)).2.1; omega)

/-- Any Hadamard-triple Moran measure with uniformly bounded digit ratios is a probability
measure. -/
lemma isProbabilityMeasure_moranMeasure_of_isHadamardTriple {p : ℕ → ℤ} {D L : ℕ → Finset ℤ}
    (hH : ∀ k, IsHadamardTriple (mat1 (p k)) (finset1 (D k)) (finset1 (L k)))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C) :
    IsProbabilityMeasure (moranMeasure p D) :=
  isProbabilityMeasure_moranMeasure (hp_abs_of_isHadamardTriple hH)
    (hD_nonempty_of_isHadamardTriple hH) hC hbound

/-- General Hadamard-tower spectrality (Lemma 3.1, finite level): for any sequence of 1D Hadamard
triples `(p k, D k, L k)`, `towerSpectrumFinset p L n` is a spectrum of `moranPartial p D n`. -/
theorem isSpectralPair_moranPartial_towerSpectrumFinset {p : ℕ → ℤ} {D L : ℕ → Finset ℤ}
    (hH : ∀ k, IsHadamardTriple (mat1 (p k)) (finset1 (D k)) (finset1 (L k))) (n : ℕ) :
    IsSpectralPair (moranPartial p D n)
      ((fun k : ℤ ↦ vec1 (k : ℝ)) '' (towerSpectrumFinset p L n : Set ℤ)) := by
  have hpne := hp_ne_zero_of_isHadamardTriple hH
  have hDne := hD_nonempty_of_isHadamardTriple hH
  induction n with
  | zero =>
    have himg : (fun k : ℤ ↦ vec1 (k : ℝ)) '' (towerSpectrumFinset p L 0 : Set ℤ) = {0} := by
      ext v; simp
    rw [moranPartial_def, seqConv_zero, himg]; exact isSpectralPair_dirac_singleton 0 0
  | succ n ih =>
    have := isProbabilityMeasure_moranPartial (p := p) hDne n
    have := isProbabilityMeasure_moranPartial (p := p) hDne (n + 1)
    have hPne : scaleProd p n ≠ 0 := scaleProd_ne_zero hpne n
    have hinj_step : ∀ lam₁ ∈ towerSpectrumFinset p L n, ∀ l₁ ∈ L n,
        ∀ lam₂ ∈ towerSpectrumFinset p L n, ∀ l₂ ∈ L n,
        lam₁ + scaleProd p n * l₁ = lam₂ + scaleProd p n * l₂ → lam₁ = lam₂ ∧ l₁ = l₂ := by
      intro lam₁ hlam₁ l₁ _ lam₂ hlam₂ l₂ _ heq
      have hlam_eq : lam₁ = lam₂ := by
        by_contra hne
        have horth := (orthonormal_expCharLp_iff _ _).mp ih.orthonormal
          (vec1 (lam₂ : ℝ)) ⟨lam₂, hlam₂, rfl⟩ (vec1 (lam₁ : ℝ)) ⟨lam₁, hlam₁, rfl⟩
          (fun h ↦ hne (Int.cast_injective (vec1_injective h)).symm)
        rw [← vec1_sub,
          show (lam₁ : ℝ) - (lam₂ : ℝ) = 0 + (scaleProd p n : ℝ) * ((l₂ - l₁ : ℤ) : ℝ) by
            exact_mod_cast (by linarith : lam₁ - lam₂ = 0 + scaleProd p n * (l₂ - l₁)),
          fourierMeasure_moranPartial_add_scaleProd_mul hpne hDne n 0 (l₂ - l₁),
          vec1_zero, fourierMeasure_zero_eq_one] at horth
        exact one_ne_zero horth
      subst hlam_eq; exact ⟨rfl, mul_left_cancel₀ hPne (add_left_cancel heq)⟩
    rw [isSpectralPair_iff_spectralSum_eq_one]; intro ξ; rw [← vec1_coord ξ]
    have hcoe_img : (fun k : ℤ ↦ vec1 (k : ℝ)) '' (towerSpectrumFinset p L (n + 1) : Set ℤ) =
        (((towerSpectrumFinset p L (n + 1)).image (fun k : ℤ ↦ vec1 (k : ℝ)) :
          Finset (EuclideanSpace ℝ (Fin 1))) : Set _) := by rw [Finset.coe_image]
    rw [hcoe_img, spectralSum_eq_sum_of_finset,
      Finset.sum_image (fun _ _ _ _ h ↦ Int.cast_injective (vec1_injective h))]
    have hprod_eq : towerSpectrumFinset p L (n + 1) =
        (towerSpectrumFinset p L n ×ˢ L n).image (fun q : ℤ × ℤ ↦ q.1 + scaleProd p n * q.2) := by
      ext z; simp only [towerSpectrumFinset_succ, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_product, Prod.exists]; tauto
    have hpinj : Set.InjOn (fun q : ℤ × ℤ ↦ q.1 + scaleProd p n * q.2)
        ((towerSpectrumFinset p L n ×ˢ L n : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
      rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      exact Prod.ext_iff.mpr (hinj_step a₁ h₁.1 b₁ h₁.2 a₂ h₂.1 b₂ h₂.2 h)
    rw [hprod_eq, Finset.sum_image hpinj, Finset.sum_product]
    have hinner : ∀ lam ∈ towerSpectrumFinset p L n,
        ∑ l ∈ L n,
          ‖fourierMeasure (moranPartial p D (n + 1))
            (vec1 (ξ 0) + vec1 ((lam + scaleProd p n * l : ℤ) : ℝ))‖ ^ 2 =
        ‖fourierMeasure (moranPartial p D n) (vec1 (ξ 0) + vec1 (lam : ℝ))‖ ^ 2 := fun lam _ ↦ by
      have hterm : ∀ l ∈ L n,
          ‖fourierMeasure (moranPartial p D (n + 1))
            (vec1 (ξ 0) + vec1 ((lam + scaleProd p n * l : ℤ) : ℝ))‖ ^ 2 =
          ‖fourierMeasure (moranPartial p D n) (vec1 (ξ 0) + vec1 (lam : ℝ))‖ ^ 2 *
            ‖maskPoly (D n)
              ((((ξ 0 + (lam : ℝ)) / (scaleProd p n : ℝ)) + (l : ℝ)) / (p n : ℝ))‖ ^ 2 := by
        intro l _
        have harg : vec1 (ξ 0) + vec1 ((lam + scaleProd p n * l : ℤ) : ℝ) =
            vec1 ((ξ 0 + (lam : ℝ)) + (scaleProd p n : ℝ) * (l : ℝ)) := by
          rw [← vec1_add]; congr 1; push_cast; ring
        rw [harg, fourierMeasure_moranPartial hpne hDne (n + 1), Finset.prod_range_succ,
          ← fourierMeasure_moranPartial hpne hDne n,
          fourierMeasure_moranPartial_add_scaleProd_mul hpne hDne n, vec1_add, norm_mul, mul_pow]
        congr 3
        have hPR : (scaleProd p n : ℝ) ≠ 0 := by exact_mod_cast hPne
        rw [scaleProd_succ, Int.cast_mul]; field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_norm_maskPoly_sq_eq_one_of_isHadamardTriple (hH n), mul_one]
    rw [Finset.sum_congr rfl hinner]
    have hQ := (isSpectralPair_iff_spectralSum_eq_one _ _).mp ih (vec1 (ξ 0))
    have hcoe_n : (fun k : ℤ ↦ vec1 (k : ℝ)) '' (towerSpectrumFinset p L n : Set ℤ) =
        (((towerSpectrumFinset p L n).image (fun k : ℤ ↦ vec1 (k : ℝ)) :
          Finset (EuclideanSpace ℝ (Fin 1))) : Set _) := by rw [Finset.coe_image]
    rwa [hcoe_n, spectralSum_eq_sum_of_finset,
      Finset.sum_image (fun _ _ _ _ h ↦ Int.cast_injective (vec1_injective h))] at hQ

/-- General Hadamard-tower orthonormality (Lemma 3.1, infinite level): if $0 \in L_k$ for all $k$,
then `towerSpectrum p L` is an orthogonal set for `moranMeasure p D`. -/
theorem orthonormal_towerSpectrum {p : ℕ → ℤ} {D L : ℕ → Finset ℤ}
    (hH : ∀ k, IsHadamardTriple (mat1 (p k)) (finset1 (D k)) (finset1 (L k)))
    (h0 : ∀ k, (0 : ℤ) ∈ L k)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C) :
    have : IsProbabilityMeasure (moranMeasure p D) :=
      isProbabilityMeasure_moranMeasure_of_isHadamardTriple hH hC hbound
    Orthonormal ℂ (fun l : towerSpectrum p L ↦ expCharLp (moranMeasure p D) l.1) := by
  have hp := hp_abs_of_isHadamardTriple hH
  have hD := hD_nonempty_of_isHadamardTriple hH
  have : IsProbabilityMeasure (moranMeasure p D) :=
    isProbabilityMeasure_moranMeasure_of_isHadamardTriple hH hC hbound
  rw [orthonormal_expCharLp_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  rw [towerSpectrum_def, Set.mem_iUnion] at hx₁ hx₂
  rcases hx₁ with ⟨n₁, k₁, hk₁, rfl⟩; rcases hx₂ with ⟨n₂, k₂, hk₂, rfl⟩
  let n : ℕ := max n₁ n₂
  have := isProbabilityMeasure_moranPartial (p := p) hD n
  have hsp := isSpectralPair_moranPartial_towerSpectrumFinset hH n
  have hzero := (orthonormal_expCharLp_iff _ _).mp hsp.orthonormal
    (vec1 (k₁ : ℝ)) ⟨k₁, towerSpectrumFinset_mono h0 (le_max_left n₁ n₂) hk₁, rfl⟩
    (vec1 (k₂ : ℝ)) ⟨k₂, towerSpectrumFinset_mono h0 (le_max_right n₁ n₂) hk₂, rfl⟩ hne
  rw [fourierMeasure_moranMeasure_eq_mul_tail hp hD hC hbound n, hzero, zero_mul]

/-- Lemma 3.2 (`\label{lem 4.3}`, general Hadamard tower): if $|\widehat{\mu}_{>n_k}(x + \lambda)|
\ge \varepsilon > 0$ uniformly for $|x| < \delta$ and $\lambda \in \Lambda_{n_k}$ along a strictly
increasing sequence $n_k$, then `towerSpectrum p L` is a spectrum of `moranMeasure p D`. -/
theorem isSpectralPair_towerSpectrum_of_tail_lower_bound {p : ℕ → ℤ} {D L : ℕ → Finset ℤ}
    (hH : ∀ k, IsHadamardTriple (mat1 (p k)) (finset1 (D k)) (finset1 (L k)))
    (h0 : ∀ k, (0 : ℤ) ∈ L k)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C)
    {nk : ℕ → ℕ} (hnk : StrictMono nk) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (htail : ∀ k, ∀ x : ℝ, |x| < δ → ∀ lam ∈ towerSpectrumFinset p L (nk k),
      ε ≤ ‖fourierMeasure (moranTail p D (nk k)) (vec1 (x + (lam : ℝ)))‖) :
    IsSpectralPair (moranMeasure p D) (towerSpectrum p L) := by
  classical
  have hp := hp_abs_of_isHadamardTriple hH
  have hD := hD_nonempty_of_isHadamardTriple hH
  have : IsProbabilityMeasure (moranMeasure p D) :=
    isProbabilityMeasure_moranMeasure_of_isHadamardTriple hH hC hbound
  have horth := orthonormal_towerSpectrum hH h0 hC hbound
  have hsupp := moranMeasure_closedBall_compl_eq_zero hp hD hC hbound
  refine isSpectralPair_of_spectralSum_eq_one_on_ball (moranMeasure p D) (by linarith) hsupp
    horth hδ fun x hx ↦ ?_
  set Λ := towerSpectrum p L
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun n ↦
    (fun m : ℤ ↦ vec1 (m : ℝ)) '' (towerSpectrumFinset p L n : Set ℤ)
  let f : ℕ → Λ → ℝ := fun k l ↦
    if l.1 ∈ S (nk k) then ‖fourierMeasure (moranPartial p D (nk k)) (vec1 x + l.1)‖ ^ 2 else 0
  let g : Λ → ℝ := fun l ↦ ‖fourierMeasure (moranMeasure p D) (vec1 x + l.1)‖ ^ 2
  let bd : Λ → ℝ := fun l ↦ (ε ^ 2)⁻¹ * g l
  have hsum_bd : Summable bd :=
    (summable_norm_fourierMeasure_sq_of_orthonormal horth (vec1 x)).mul_left (ε ^ 2)⁻¹
  have hpt : ∀ l : Λ, Tendsto (fun k ↦ f k l) atTop (𝓝 (g l)) := fun l ↦ by
    have hl2 : l.1 ∈ ⋃ n, S n := by
      have hl : l.1 ∈ towerSpectrum p L := l.2
      rwa [towerSpectrum_def] at hl
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hl2
    have hft : Tendsto (fun k ↦ ‖fourierMeasure (moranPartial p D (nk k)) (vec1 x + l.1)‖ ^ 2)
        atTop (𝓝 (g l)) :=
      ((tendsto_fourierMeasure_moranPartial hp hD hC hbound (vec1 x + l.1)).comp
        hnk.tendsto_atTop).norm.pow 2
    refine hft.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    have hmem : l.1 ∈ S (nk k) := by
      rcases hN with ⟨m, hm, hm_eq⟩
      exact ⟨m, towerSpectrumFinset_mono h0 (hk.trans (hnk.id_le k)) hm, hm_eq⟩
    simp [f, hmem]
  have hdom : ∀ k : ℕ, ∀ l : Λ, ‖f k l‖ ≤ bd l := fun k l ↦ by
    rw [Real.norm_of_nonneg (by dsimp only [f]; split_ifs <;> positivity)]
    dsimp only [f]; split_ifs with hmem
    · rcases hmem with ⟨lam, hlam, hlam_eq⟩
      have harg : vec1 x + l.1 = vec1 (x + (lam : ℝ)) := by rw [← hlam_eq, vec1_add]
      have hmul : g l = ‖fourierMeasure (moranPartial p D (nk k)) (vec1 x + l.1)‖ ^ 2 *
          ‖fourierMeasure (moranTail p D (nk k)) (vec1 (x + (lam : ℝ)))‖ ^ 2 := by
        dsimp only [g]
        rw [fourierMeasure_moranMeasure_eq_mul_tail hp hD hC hbound (nk k), norm_mul, mul_pow, harg]
      have hε2 := pow_le_pow_left₀ hε.le (htail k x hx lam hlam) 2
      have hle : ‖fourierMeasure (moranPartial p D (nk k)) (vec1 x + l.1)‖ ^ 2 * ε ^ 2 ≤ g l := by
        rw [hmul]; exact mul_le_mul_of_nonneg_left hε2 (sq_nonneg _)
      dsimp only [bd]; rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hε)]; exact hle
    · dsimp only [bd, g]; positivity
  have htsum_eq_one : ∀ k : ℕ, ∑' l : Λ, f k l = 1 := fun k ↦ by
    have hmk : ∀ m ∈ towerSpectrumFinset p L (nk k), vec1 (m : ℝ) ∈ Λ := fun m hm ↦ by
      dsimp only [Λ]; rw [towerSpectrum_def]; exact Set.mem_iUnion.mpr ⟨nk k, m, hm, rfl⟩
    let Fk : Finset Λ := (towerSpectrumFinset p L (nk k)).attach.image fun m ↦
      ⟨vec1 (m.1 : ℝ), hmk m.1 m.2⟩
    have hsupp_f : ∀ l : Λ, l ∉ Fk → f k l = 0 := fun l hl ↦ by
      dsimp only [f]; refine ite_eq_right ?_; rintro ⟨m, hm, hm_eq⟩
      exact hl (Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, Subtype.ext hm_eq⟩)
    rw [tsum_eq_sum hsupp_f]
    have hinj : Set.InjOn
        (fun m : {m // m ∈ towerSpectrumFinset p L (nk k)} ↦
          (⟨vec1 (m.1 : ℝ), hmk m.1 m.2⟩ : Λ))
        (towerSpectrumFinset p L (nk k)).attach := fun _ _ _ _ h ↦
      Subtype.ext (Int.cast_injective (vec1_injective (congrArg Subtype.val h)))
    rw [Finset.sum_image hinj]
    have hterm : ∀ m ∈ (towerSpectrumFinset p L (nk k)).attach,
        f k ⟨vec1 (m.1 : ℝ), hmk m.1 m.2⟩ =
        ‖fourierMeasure (moranPartial p D (nk k)) (vec1 x + vec1 (m.1 : ℝ))‖ ^ 2 := fun m _ ↦ by
      have hm : vec1 (m.1 : ℝ) ∈ S (nk k) := ⟨m.1, m.2, rfl⟩
      simp [f, hm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_attach (towerSpectrumFinset p L (nk k))
      (fun m ↦ ‖fourierMeasure (moranPartial p D (nk k)) (vec1 x + vec1 (m : ℝ))‖ ^ 2)]
    have := isProbabilityMeasure_moranPartial (p := p) hD (nk k)
    have hQ := (isSpectralPair_iff_spectralSum_eq_one _ _).mp
      (isSpectralPair_moranPartial_towerSpectrumFinset hH (nk k)) (vec1 x)
    have hcoe : S (nk k) =
        (((towerSpectrumFinset p L (nk k)).image (fun m : ℤ ↦ vec1 (m : ℝ)) :
          Finset (EuclideanSpace ℝ (Fin 1))) : Set _) := by rw [Finset.coe_image]
    rwa [show ((fun m : ℤ ↦ vec1 (m : ℝ)) '' (towerSpectrumFinset p L (nk k) : Set ℤ)) =
        S (nk k) from rfl, hcoe, spectralSum_eq_sum_of_finset,
      Finset.sum_image (fun _ _ _ _ h ↦ Int.cast_injective (vec1_injective h))] at hQ
  have htend := tendsto_tsum_of_dominated_convergence hsum_bd hpt (Eventually.of_forall hdom)
  simp_rw [htsum_eq_one] at htend
  rw [spectralSum_def]
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma hbound_of_satisfiesT123 {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT123 p D) :
    ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ 1 := fun k d hd ↦ by
  have ⟨hd0, hdp⟩ := h.digit_mem_bounds k hd
  have hp0 : (0 : ℝ) < (p k : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < p k by linarith [h.one_lt_p k])
  rwa [abs_of_nonneg (by exact_mod_cast hd0), abs_of_pos hp0]

/-- Lemma 3.1, finite level: under **(T1)–(T3)**, `paperLambdaFinset p D σ n`
is a spectrum of `moranPartial p D n`. -/
theorem isSpectralPair_moranPartial_paperLambdaFinset {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (h : SatisfiesT123 p D) {σ : ℕ → ℤ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (n : ℕ) :
    IsSpectralPair (moranPartial p D n)
      ((fun k : ℤ ↦ vec1 (k : ℝ)) '' (paperLambdaFinset p D σ n : Set ℤ)) := by
  rw [paperLambdaFinset_def]
  exact isSpectralPair_moranPartial_towerSpectrumFinset (isHadamardTriple_paperDual h hσ) n

/-- Lemma 3.1, infinite level: under **(T1)–(T3)**, `paperLambda p D σ` is an
orthogonal set of `moranMeasure p D`. -/
theorem orthonormal_paperLambda {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (h : SatisfiesT123 p D) {σ : ℕ → ℤ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    have : IsProbabilityMeasure (moranMeasure p D) := by
      rw [moranMeasure_def]; exact isProbabilityMeasure_infiniteConv h.infiniteConvExists
    Orthonormal ℂ (fun l : paperLambda p D σ ↦ expCharLp (moranMeasure p D) l.1) := by
  have : IsProbabilityMeasure (moranMeasure p D) := by
    rw [moranMeasure_def]; exact isProbabilityMeasure_infiniteConv h.infiniteConvExists
  have horth := orthonormal_towerSpectrum (isHadamardTriple_paperDual h hσ)
    (zero_mem_paperDual h.nonempty σ) zero_le_one (hbound_of_satisfiesT123 h)
  rw [orthonormal_expCharLp_iff] at horth ⊢
  simpa only [paperLambda_def] using horth

/-- Lemma 3.2 specialized to **(T1)–(T3)** and `paperLambda p D σ`. -/
theorem isSpectralPair_paperLambda_of_tail_lower_bound {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (h : SatisfiesT123 p D) {σ : ℕ → ℤ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    {nk : ℕ → ℕ} (hnk : StrictMono nk) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (htail : ∀ k, ∀ x : ℝ, |x| < δ → ∀ lam ∈ paperLambdaFinset p D σ (nk k),
      ε ≤ ‖fourierMeasure (moranTail p D (nk k)) (vec1 (x + (lam : ℝ)))‖) :
    IsSpectralPair (moranMeasure p D) (paperLambda p D σ) := by
  rw [paperLambda_def]
  exact isSpectralPair_towerSpectrum_of_tail_lower_bound (isHadamardTriple_paperDual h hσ)
    (zero_mem_paperDual h.nonempty σ) zero_le_one (hbound_of_satisfiesT123 h) hnk hε hδ
    (by simpa only [paperLambdaFinset_def] using htail)

end Papers.arxiv_2404_18690
