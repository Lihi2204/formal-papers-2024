module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radial-Axial Power-Law Integral Bounds and Divergence Regime for $\mathcal{N}_\beta$

Measurability of the asymptotic kinetic profile $\mathcal{N}_\beta$, orthogonal coordinate
splitting into axial and radial components, elementary one-dimensional and Euclidean power-law
integral bounds, the weighted spatial moment divergence regime ($q \ge 2\beta - d$),
and the lower moment bounds for Haojie Hou and Xicheng Zhang, *"Heat kernel estimates for nonlocal
kinetic operators"* (`arXiv:2410.18614`), proved in Lean with standard Lean axioms.

## Main declarations

* **Orthogonal alignment and coordinate splitting**: `exists_linearIsometryEquiv_e0_eq_unitDir`,
  `eucSplitEquiv`, `integral_comp_eucSplitEquiv_symm`, `integral_comp_linearIsometryEquiv`.
* **Radial and one-dimensional power-law integral bounds**: `integral_radial_euclidean`,
  `integrable_norm_rpow_mul_add_euclidean`, `integrableOn_rpow_mul_add_mul_add_Ioi`,
  `integral_Ioc_rpow_mul_one_add_le`, `rpow_neg_le_const_mul`.
* **Weighted spatial moment divergence (`q ≥ 2β - d`)**:
  `lintegral_norm_rpow_mul_kineticKernelN_eq_top` and
  `not_integrable_norm_rpow_mul_kineticKernelN` (Lemma 1.5 / `\label{Le11}` / `\label{AG6}`).
* **Lower moment bounds (`q < 2β - d`)**: `integral_norm_rpow_mul_kineticKernelN_lower_small` and
  `integral_norm_rpow_mul_kineticKernelN_lower_large`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.2: Lemma 1.5.
  * Section 3: Orthogonal alignment, radial-axial splitting, divergence regime, and lower bounds.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

/-! ### Measurability, orthogonal alignment, and coordinate splitting -/

theorem measurable_kineticKernelN {d : ℕ} (β : ℝ) :
    Measurable (fun z : PhaseSpace d ↦ kineticKernelN β z) := by
  have h1 : Measurable (fun z : PhaseSpace d ↦ ⟪phasePos z, phaseVel z⟫) :=
    (continuous_phasePos.inner continuous_phaseVel).measurable
  have h2 : Measurable (fun z : PhaseSpace d ↦ ‖phaseVel z‖ ^ 2) :=
    (continuous_phaseVel.norm.pow 2).measurable
  have hofLp : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    WithLp.measurable_ofLp 2 (Fin d → ℝ)
  have h3 : Measurable (fun z : PhaseSpace d ↦
      (1 + Real.sqrt (‖phasePos z‖ ^ 2 - ⟪phasePos z, unitDir (phaseVel z)⟫ ^ 2)) ^ (1 - β)) := by
    have hu : Measurable (fun z : PhaseSpace d ↦ unitDir (phaseVel z)) :=
      measurable_phaseVel.norm.inv.smul measurable_phaseVel
    have hinner : Measurable (fun z : PhaseSpace d ↦ ⟪phasePos z, unitDir (phaseVel z)⟫) := by
      have hsum : (fun z : PhaseSpace d ↦ ⟪phasePos z, unitDir (phaseVel z)⟫) =
          fun z ↦ ∑ i : Fin d, (WithLp.ofLp (phasePos z)) i *
            (WithLp.ofLp (unitDir (phaseVel z))) i := by
        ext z; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
      rw [hsum]
      exact Finset.measurable_sum _ fun i _ ↦
        ((measurable_pi_apply i).comp (hofLp.comp measurable_phasePos)).mul
          ((measurable_pi_apply i).comp (hofLp.comp hu))
    exact (measurable_const.add
      (((continuous_phasePos.norm.pow 2).measurable).sub (hinner.pow_const 2)).sqrt).pow_const _
  have hpiece : Measurable (fun z : PhaseSpace d ↦
      if ⟪phasePos z, phaseVel z⟫ ≤ 0 then (1 + ‖phasePos z‖) ^ (1 - β)
      else if ⟪phasePos z, phaseVel z⟫ ≤ ‖phaseVel z‖ ^ 2 then
        (1 + Real.sqrt (‖phasePos z‖ ^ 2 - ⟪phasePos z, unitDir (phaseVel z)⟫ ^ 2)) ^ (1 - β)
      else (1 + ‖phasePos z - phaseVel z‖) ^ (1 - β)) :=
    Measurable.ite (measurableSet_le h1 measurable_const)
      ((measurable_const.add measurable_phasePos.norm).pow_const _)
      (Measurable.ite (measurableSet_le h1 h2) h3
        ((measurable_const.add (measurable_phasePos.sub measurable_phaseVel).norm).pow_const _))
  have hN : (fun z : PhaseSpace d ↦ kineticKernelN β z) = _ :=
    funext (kineticKernelN_eq_piecewise β)
  rw [hN]
  exact ((measurable_const.add continuous_norm.measurable).pow_const _).mul hpiece

theorem measurable_norm_rpow_mul_kineticKernelN {d : ℕ} (β q : ℝ) (hq0 : 0 ≤ q)
    (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q * kineticKernelN β (phaseVec x v)) :=
  (continuous_norm.rpow_const fun _ ↦ Or.inr hq0).measurable.mul
    ((measurable_kineticKernelN β).comp (Measurable.phaseVec measurable_id measurable_const))

theorem integrable_iff_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hf_nn : ∀ x, 0 ≤ f x) :
    Integrable f μ ↔ ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ := by
  refine ⟨fun h ↦ h.lintegral_lt_top, fun h ↦ ⟨hf_meas, ?_⟩⟩
  rw [HasFiniteIntegral]
  have heq : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) := by
    ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x)]
  simpa [heq] using h

theorem lintegral_ofReal_eq_top_of_not_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (h_not : ¬ Integrable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ⊤ := by
  by_contra hlt
  exact h_not ((integrable_iff_lintegral_ofReal_lt_top hf_meas.aestronglyMeasurable hf_nn).2
    (lt_top_iff_ne_top.2 hlt))

theorem exists_linearIsometryEquiv_e0_eq_unitDir {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ∃ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      Q (EuclideanSpace.single ⟨0, hd⟩ 1) = unitDir v := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let w : EuclideanSpace ℝ (Fin d) := unitDir v
  have he₀ : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  have hnorm : ‖e₀‖ = ‖w‖ := by rw [he₀, norm_unitDir_of_ne_zero hv]
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ (e₀ - w))ᗮ
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  exact ⟨K.reflection, Submodule.reflection_sub hnorm⟩

theorem integral_comp_linearIsometryEquiv {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f (Q x) = ∫ x, f x :=
  Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding f

private lemma integrable_comp_linearIsometryEquiv_iff {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Integrable (fun x ↦ f (Q x)) volume ↔ Integrable f volume :=
  Q.measurePreserving.integrable_comp_emb Q.toHomeomorph.measurableEmbedding

/-- Measurable equivalence splitting $\mathbb{R}^{m+1}$ into its first coordinate and the
orthogonal complement $\mathbb{R}^m$. -/
def eucSplitEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))))

theorem measurePreserving_eucSplitEquiv (m : ℕ) :
    MeasurePreserving (eucSplitEquiv m) volume (volume.prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))))

theorem integral_comp_eucSplitEquiv_symm (m : ℕ)
    (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    ∫ p : ℝ × EuclideanSpace ℝ (Fin m), f ((eucSplitEquiv m).symm p) =
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)), f x :=
  (measurePreserving_eucSplitEquiv m).symm.integral_comp
    (eucSplitEquiv m).symm.measurableEmbedding f

theorem integrable_comp_eucSplitEquiv_symm_iff (m : ℕ)
    (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ f ((eucSplitEquiv m).symm p))
      (volume.prod volume) ↔ Integrable f volume :=
  (measurePreserving_eucSplitEquiv m).symm.integrable_comp_emb
    (eucSplitEquiv m).symm.measurableEmbedding

theorem eucSplitEquiv_symm_apply {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (eucSplitEquiv m).symm (t, y) = WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y)) := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

theorem norm_eucSplitEquiv_symm_sq {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖(eucSplitEquiv m).symm (t, y)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [eucSplitEquiv_symm_apply, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ]
  simp [sq]

theorem inner_eucSplitEquiv_symm_e0 {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪(eucSplitEquiv m).symm (t, y), EuclideanSpace.single (0 : Fin (m + 1)) 1⟫ = t := by
  rw [EuclideanSpace.inner_single_right]; simp [eucSplitEquiv_symm_apply]

theorem norm_eucSplitEquiv_symm_sub_e0_sq {m : ℕ} (t c : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖(eucSplitEquiv m).symm (t, y) - c • EuclideanSpace.single (0 : Fin (m + 1)) 1‖ ^ 2 =
      (t - c) ^ 2 + ‖y‖ ^ 2 := by
  have heq : (eucSplitEquiv m).symm (t, y) - c • EuclideanSpace.single (0 : Fin (m + 1)) 1 =
      (eucSplitEquiv m).symm (t - c, y) := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [eucSplitEquiv_symm_apply]
  rw [heq, norm_eucSplitEquiv_symm_sq]

theorem norm_eucSplitEquiv_symm_le {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖(eucSplitEquiv m).symm (t, y)‖ ≤ |t| + ‖y‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (abs_nonneg t) (norm_nonneg y)) ?_
  rw [norm_eucSplitEquiv_symm_sq]; nlinarith [abs_nonneg t, norm_nonneg y, sq_abs t]

theorem abs_le_norm_eucSplitEquiv_symm {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    |t| ≤ ‖(eucSplitEquiv m).symm (t, y)‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_eucSplitEquiv_symm_sq, sq_abs]; nlinarith [sq_nonneg ‖y‖]

theorem norm_snd_le_norm_eucSplitEquiv_symm {m : ℕ} (t : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ≤ ‖(eucSplitEquiv m).symm (t, y)‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_eucSplitEquiv_symm_sq]; nlinarith [sq_nonneg t]

/-! ### Power-law inequalities and one-dimensional / radial integral bounds -/

theorem mul_rpow_self {a : ℝ} (ha : 0 < a) (x : ℝ) : a * a ^ x = a ^ (1 + x) := by
  calc a * a ^ x = a ^ (1 : ℝ) * a ^ x := by rw [Real.rpow_one]
    _ = a ^ (1 + x) := (Real.rpow_add ha _ _).symm

private lemma rpow_le_two_pow_abs_mul {u w : ℝ} (hu : 0 < u) (huw : u ≤ w) (hw2 : w ≤ 2 * u)
    (γ : ℝ) : w ^ γ ≤ (2 : ℝ) ^ |γ| * u ^ γ := by
  rcases le_or_gt 0 γ with hγ | hγ
  · rw [abs_of_nonneg hγ, ← Real.mul_rpow (by norm_num) hu.le]
    exact Real.rpow_le_rpow (by linarith) hw2 hγ
  · rw [abs_of_neg hγ]
    have h1 : w ^ γ ≤ u ^ γ := Real.rpow_le_rpow_of_nonpos hu huw hγ.le
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-γ) := Real.one_le_rpow (by norm_num) (by linarith)
    calc w ^ γ ≤ 1 * u ^ γ := by simpa using h1
      _ ≤ (2 : ℝ) ^ (-γ) * u ^ γ :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hu _).le

theorem rpow_neg_le_const_mul {x y c p : ℝ} (hy : 0 < y) (hc : 0 < c) (hp : 0 ≤ p)
    (hxy : y ≤ c * x) : x ^ (-p) ≤ c ^ p * y ^ (-p) := by
  have hx : 0 < x := by nlinarith
  have h1 : (c * x) ^ (-p) ≤ y ^ (-p) := Real.rpow_le_rpow_of_nonpos hy hxy (by linarith)
  rw [Real.mul_rpow hc.le hx.le, Real.rpow_neg hc.le] at h1
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  calc x ^ (-p) = c ^ p * ((c ^ p)⁻¹ * x ^ (-p)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul]
    _ ≤ c ^ p * y ^ (-p) := mul_le_mul_of_nonneg_left h1 hcp.le

theorem continuousOn_rpow_id_Ioi (p : ℝ) :
    ContinuousOn (fun r : ℝ ↦ r ^ p) (Ioi (0 : ℝ)) :=
  continuousOn_id.rpow_const fun _ hr ↦ Or.inl (mem_Ioi.1 hr).ne'

theorem continuousOn_rpow_const_add_Ioi {c : ℝ} (hc : 0 ≤ c) (p : ℝ) :
    ContinuousOn (fun r : ℝ ↦ (c + r) ^ p) (Ioi (0 : ℝ)) :=
  (continuous_const.add continuous_id).continuousOn.rpow_const fun r hr ↦
    Or.inl (by dsimp; linarith [mem_Ioi.1 hr])

private lemma integrableOn_rpow_Ioc_zero (p a : ℝ) (hp : -1 < p) (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ ↦ r ^ p) (Ioc (0 : ℝ) a) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1
    (intervalIntegral.intervalIntegrable_rpow' hp)

private lemma integral_rpow_Ioc_zero (p a : ℝ) (hp : -1 < p) (ha : 0 < a) :
    ∫ r in Ioc (0 : ℝ) a, r ^ p = a ^ (p + 1) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith), sub_zero]

theorem integrableOn_Ioi_rpow_exp (p a : ℝ) (hp : p < -1) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ p) (Ioi a) volume :=
  integrableOn_Ioi_rpow_of_lt hp ha

private lemma integrableOn_Ioi_zero_of_Ioc_Ioi {f g₁ g₂ : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hcont : ContinuousOn f (Ioi 0))
    (hg₁ : IntegrableOn g₁ (Ioc 0 a) volume) (hg₂ : IntegrableOn g₂ (Ioi a) volume)
    (h1 : ∀ r ∈ Ioc 0 a, 0 ≤ f r ∧ f r ≤ g₁ r)
    (h2 : ∀ r ∈ Ioi a, 0 ≤ f r ∧ f r ≤ g₂ r) :
    IntegrableOn f (Ioi 0) volume ∧
    ∫ r in Ioi (0 : ℝ), f r ≤ (∫ r in Ioc 0 a, g₁ r) + ∫ r in Ioi a, g₂ r := by
  have hf₁ : IntegrableOn f (Ioc 0 a) volume := by
    refine hg₁.mono' ((hcont.mono fun r hr ↦ (mem_Ioc.1 hr).1).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (h1 r hr).1]; exact (h1 r hr).2
  have hf₂ : IntegrableOn f (Ioi a) volume := by
    refine hg₂.mono' ((hcont.mono fun r hr ↦ lt_trans ha (mem_Ioi.1 hr)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (h2 r hr).1]; exact (h2 r hr).2
  rw [← Ioc_union_Ioi_eq_Ioi ha.le]
  refine ⟨hf₁.union hf₂, ?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf₁ hf₂]
  exact add_le_add (setIntegral_mono_on hf₁ hg₁ measurableSet_Ioc fun r hr ↦ (h1 r hr).2)
    (setIntegral_mono_on hf₂ hg₂ measurableSet_Ioi fun r hr ↦ (h2 r hr).2)

theorem integrableOn_rpow_mul_one_add_rpow_Ioi (k : ℕ) {γ : ℝ}
    (hγ : ((k + 1 : ℕ) : ℝ) + 1 < γ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (k : ℝ) * (1 + r) ^ (1 - γ)) (Ioi (0 : ℝ)) volume ∧
    ∫ r in Ioi (0 : ℝ), r ^ (k : ℝ) * (1 + r) ^ (1 - γ) ≤
      1 / ((k + 1 : ℕ) : ℝ) + 1 / (γ - (((k + 1 : ℕ) : ℝ) + 1)) := by
  have hk_neg1 : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (k : ℝ) * (1 + r) ^ (1 - γ)) (Ioi (0 : ℝ)) :=
    (continuousOn_rpow_id_Ioi k).mul (continuousOn_rpow_const_add_Ioi zero_le_one (1 - γ))
  have htail : (k : ℝ) + (1 - γ) < -1 := by push_cast at hγ ⊢; linarith
  obtain ⟨hint, hval⟩ := integrableOn_Ioi_zero_of_Ioc_Ioi zero_lt_one hcont
    (integrableOn_rpow_Ioc_zero k 1 hk_neg1 zero_le_one)
    (integrableOn_Ioi_rpow_exp ((k : ℝ) + (1 - γ)) 1 htail zero_lt_one)
    (fun r hr ↦ by
      obtain ⟨hr0, _⟩ := mem_Ioc.1 hr
      refine ⟨mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg (by linarith) _), ?_⟩
      calc r ^ (k : ℝ) * (1 + r) ^ (1 - γ) ≤ r ^ (k : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
              (Real.rpow_nonneg hr0.le _)
        _ = r ^ (k : ℝ) := mul_one _)
    (fun r hr ↦ by
      have hr1 : 1 < r := mem_Ioi.1 hr; have hr0 : 0 < r := by linarith
      refine ⟨mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg (by linarith) _), ?_⟩
      calc r ^ (k : ℝ) * (1 + r) ^ (1 - γ) ≤ r ^ (k : ℝ) * r ^ (1 - γ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith))
              (Real.rpow_nonneg hr0.le _)
        _ = r ^ ((k : ℝ) + (1 - γ)) := (Real.rpow_add hr0 _ _).symm)
  rw [integral_rpow_Ioc_zero k 1 hk_neg1 zero_lt_one,
    integral_Ioi_rpow_of_lt htail zero_lt_one, Real.one_rpow, Real.one_rpow,
    show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    show (k : ℝ) + (1 - γ) + 1 = -(γ - (((k + 1 : ℕ) : ℝ) + 1)) by push_cast; ring,
    neg_div_neg_eq] at hval
  exact ⟨hint, hval⟩

theorem integral_Ioc_rpow_mul_one_add_le {α δ δ' a : ℝ}
    (ha : 0 < a) (hδ : δ ≤ δ') (hδ' : δ' ≤ 0) (hp : -1 < α + δ')
    (hint : IntegrableOn (fun r : ℝ ↦ r ^ α * (1 + r) ^ δ) (Ioc (0 : ℝ) a) volume) :
    ∫ r in Ioc (0 : ℝ) a, r ^ α * (1 + r) ^ δ ≤ a ^ (α + δ' + 1) / (α + δ' + 1) := by
  calc ∫ r in Ioc (0 : ℝ) a, r ^ α * (1 + r) ^ δ
      ≤ ∫ r in Ioc (0 : ℝ) a, r ^ (α + δ') := by
        refine setIntegral_mono_on hint (integrableOn_rpow_Ioc_zero (α + δ') a hp ha.le)
          measurableSet_Ioc fun r hr ↦ ?_
        obtain ⟨hr0, _⟩ := mem_Ioc.1 hr
        have h1 : (1 + r) ^ δ ≤ r ^ δ' :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hδ).trans
            (Real.rpow_le_rpow_of_nonpos hr0 (by linarith) hδ')
        calc r ^ α * (1 + r) ^ δ ≤ r ^ α * r ^ δ' :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr0.le _)
          _ = r ^ (α + δ') := (Real.rpow_add hr0 _ _).symm
    _ = a ^ (α + δ' + 1) / (α + δ' + 1) := integral_rpow_Ioc_zero (α + δ') a hp ha

/-- Split `∫_{Ioi 0} r^α ((a + r)^γ (b + r)^δ)` across `(0, a]` and `(a, ∞)`. -/
theorem integrableOn_rpow_mul_add_mul_add_Ioi {α γ δ a b : ℝ}
    (hα : 0 ≤ α) (ha : 0 < a) (hb : 0 < b) (hδ : δ ≤ 0) (htail : α + γ + δ < -1) :
    IntegrableOn (fun r : ℝ ↦ r ^ α * (b + r) ^ δ) (Ioc (0 : ℝ) a) volume ∧
    IntegrableOn (fun r : ℝ ↦ r ^ α * ((a + r) ^ γ * (b + r) ^ δ)) (Ioi (0 : ℝ)) volume ∧
    ∫ r in Ioi (0 : ℝ), r ^ α * ((a + r) ^ γ * (b + r) ^ δ) ≤
      (2 : ℝ) ^ |γ| * a ^ γ * (∫ r in Ioc (0 : ℝ) a, r ^ α * (b + r) ^ δ) +
      (2 : ℝ) ^ |γ| * (1 / (-(α + γ + δ + 1))) * a ^ (α + γ + δ + 1) := by
  have hcont_b : ContinuousOn (fun r : ℝ ↦ r ^ α * (b + r) ^ δ) (Ioi (0 : ℝ)) :=
    (continuousOn_rpow_id_Ioi α).mul (continuousOn_rpow_const_add_Ioi hb.le δ)
  have hint_b : IntegrableOn (fun r : ℝ ↦ r ^ α * (b + r) ^ δ) (Ioc (0 : ℝ) a) volume := by
    refine ((integrableOn_rpow_Ioc_zero α a (by linarith) ha.le).const_mul (b ^ δ)).mono'
      ((hcont_b.mono fun r hr ↦ (mem_Ioc.1 hr).1).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    obtain ⟨hr0, _⟩ := mem_Ioc.1 hr
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg (by linarith) _))]
    calc r ^ α * (b + r) ^ δ ≤ r ^ α * b ^ δ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb (by linarith) hδ)
            (Real.rpow_nonneg hr0.le _)
      _ = b ^ δ * r ^ α := mul_comm _ _
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ α * ((a + r) ^ γ * (b + r) ^ δ)) (Ioi (0 : ℝ)) :=
    (continuousOn_rpow_id_Ioi α).mul
      ((continuousOn_rpow_const_add_Ioi ha.le γ).mul (continuousOn_rpow_const_add_Ioi hb.le δ))
  obtain ⟨hint_all, hval⟩ := integrableOn_Ioi_zero_of_Ioc_Ioi ha hcont
    (hint_b.const_mul ((2 : ℝ) ^ |γ| * a ^ γ))
    ((integrableOn_Ioi_rpow_exp (α + γ + δ) a htail ha).const_mul ((2 : ℝ) ^ |γ|))
    (fun r hr ↦ by
      obtain ⟨hr0, hra⟩ := mem_Ioc.1 hr
      have hnn : 0 ≤ r ^ α * ((a + r) ^ γ * (b + r) ^ δ) :=
        mul_nonneg (Real.rpow_nonneg hr0.le _)
          (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
      refine ⟨hnn, ?_⟩
      have h1 := rpow_le_two_pow_abs_mul (w := a + r) ha (by linarith) (by linarith) γ
      calc r ^ α * ((a + r) ^ γ * (b + r) ^ δ)
          ≤ r ^ α * (((2 : ℝ) ^ |γ| * a ^ γ) * (b + r) ^ δ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _))
              (Real.rpow_nonneg hr0.le _)
        _ = ((2 : ℝ) ^ |γ| * a ^ γ) * (r ^ α * (b + r) ^ δ) := by ring)
    (fun r hr ↦ by
      have hra : a < r := mem_Ioi.1 hr; have hr0 : 0 < r := by linarith
      have hnn : 0 ≤ r ^ α * ((a + r) ^ γ * (b + r) ^ δ) :=
        mul_nonneg (Real.rpow_nonneg hr0.le _)
          (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
      refine ⟨hnn, ?_⟩
      have h1 := rpow_le_two_pow_abs_mul (w := a + r) hr0 (by linarith) (by linarith) γ
      have h2 : (b + r) ^ δ ≤ r ^ δ := Real.rpow_le_rpow_of_nonpos hr0 (by linarith) hδ
      calc r ^ α * ((a + r) ^ γ * (b + r) ^ δ)
          ≤ r ^ α * (((2 : ℝ) ^ |γ| * r ^ γ) * r ^ δ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _)
                (mul_nonneg (by positivity) (Real.rpow_nonneg hr0.le _)))
              (Real.rpow_nonneg hr0.le _)
        _ = (2 : ℝ) ^ |γ| * (r ^ α * r ^ γ * r ^ δ) := by ring
        _ = (2 : ℝ) ^ |γ| * r ^ (α + γ + δ) := by
            rw [← Real.rpow_add hr0, ← Real.rpow_add hr0])
  rw [integral_const_mul, integral_const_mul, integral_Ioi_rpow_of_lt htail ha] at hval
  have hIoi : (2 : ℝ) ^ |γ| * (-a ^ (α + γ + δ + 1) / (α + γ + δ + 1)) =
      (2 : ℝ) ^ |γ| * (1 / (-(α + γ + δ + 1))) * a ^ (α + γ + δ + 1) := by
    have hne : α + γ + δ + 1 ≠ 0 := by linarith
    field_simp [hne]
  rw [hIoi] at hval
  exact ⟨hint_b, hint_all, hval⟩

private lemma integrableOn_rpow_mul_add_Ioi {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q - p < -1) (a : ℝ)
    (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ q * (a + r) ^ (-p)) (Ioi (0 : ℝ)) volume := by
  have hp_pos : 0 < p := by linarith
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ q * (a + r) ^ (-p)) (Ioi (0 : ℝ)) :=
    (continuousOn_rpow_id_Ioi q).mul (continuousOn_rpow_const_add_Ioi ha.le (-p))
  refine (integrableOn_Ioi_zero_of_Ioc_Ioi zero_lt_one hcont
    (integrableOn_const (C := a ^ (-p)) (by simp))
    (integrableOn_Ioi_rpow_exp (q - p) 1 hqp zero_lt_one) ?_ ?_).1
  · intro r hr; obtain ⟨hr0, hr1⟩ := mem_Ioc.1 hr
    refine ⟨mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg (by linarith) _), ?_⟩
    calc r ^ q * (a + r) ^ (-p) ≤ 1 * a ^ (-p) :=
          mul_le_mul (Real.rpow_le_one hr0.le hr1 hq0)
            (Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith))
            (Real.rpow_nonneg (by linarith) _) zero_le_one
      _ = a ^ (-p) := one_mul _
  · intro r hr; have hr1 : 1 < r := mem_Ioi.1 hr; have hr0 : 0 < r := by linarith
    refine ⟨mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg (by linarith) _), ?_⟩
    calc r ^ q * (a + r) ^ (-p) ≤ r ^ q * r ^ (-p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith))
            (Real.rpow_nonneg hr0.le _)
      _ = r ^ (q - p) := by rw [← Real.rpow_add hr0, sub_eq_add_neg]

private lemma integrable_rpow_mul_add_Ioi_const {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q - p < -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      IntegrableOn (fun r : ℝ ↦ r ^ q * (a + r) ^ (-p)) (Ioi (0 : ℝ)) volume ∧
      (∫ r in Ioi (0 : ℝ), r ^ q * (a + r) ^ (-p)) ≤ C * a ^ (q + 1 - p) ∧
      C⁻¹ * a ^ (q + 1 - p) ≤ ∫ r in Ioi (0 : ℝ), r ^ q * (a + r) ^ (-p) := by
  have h1 := integrableOn_rpow_mul_add_Ioi hq0 hqp 1 zero_lt_one
  let I₀ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ q * (1 + u) ^ (-p)
  have hI₀_pos : 0 < I₀ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.1 hu).le _)
          (Real.rpow_pos_of_pos (by linarith [mem_Ioi.1 hu]) _).le) h1]
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u : ℝ ↦ u ^ q * (1 + u) ^ (-p)) := by
      intro u hu; have hu' : 0 < u := mem_Ioi.1 hu
      exact (mul_pos (Real.rpow_pos_of_pos hu' _) (Real.rpow_pos_of_pos (by linarith) _)).ne'
    rw [inter_eq_self_of_subset_right hsub]; simp
  refine ⟨max I₀ I₀⁻¹, lt_of_lt_of_le hI₀_pos (le_max_left _ _), fun a ha ↦ ?_⟩
  have ha0 : 0 < a := by linarith
  have heq : ∫ r in Ioi (0 : ℝ), r ^ q * (a + r) ^ (-p) = I₀ * a ^ (q + 1 - p) := by
    have hsc := MeasureTheory.integral_comp_mul_left_Ioi
      (fun r : ℝ ↦ r ^ q * (a + r) ^ (-p)) 0 ha0
    rw [mul_zero, smul_eq_mul] at hsc
    have hsc' : ∫ r in Ioi (0 : ℝ), r ^ q * (a + r) ^ (-p) =
        a * ∫ u in Ioi (0 : ℝ), (a * u) ^ q * (a + a * u) ^ (-p) := by
      rw [hsc, ← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
    rw [hsc']
    have hfun : ∀ u ∈ Ioi (0 : ℝ),
        (a * u) ^ q * (a + a * u) ^ (-p) = a ^ (q - p) * (u ^ q * (1 + u) ^ (-p)) := by
      intro u hu; have hu0 : 0 < u := mem_Ioi.1 hu
      rw [Real.mul_rpow ha0.le hu0.le, show a + a * u = a * (1 + u) by ring,
        Real.mul_rpow ha0.le (by linarith),
        show a ^ q * u ^ q * (a ^ (-p) * (1 + u) ^ (-p)) =
          (a ^ q * a ^ (-p)) * (u ^ q * (1 + u) ^ (-p)) by ring,
        ← Real.rpow_add ha0, sub_eq_add_neg]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul]
    calc a * (a ^ (q - p) * I₀) = I₀ * (a * a ^ (q - p)) := by ring
      _ = I₀ * a ^ (q + 1 - p) := by rw [mul_rpow_self ha0]; ring_nf
  have hC2 : (max I₀ I₀⁻¹)⁻¹ ≤ I₀ := by
    have h2' := inv_anti₀ (inv_pos.2 hI₀_pos) (le_max_right I₀ I₀⁻¹); rwa [inv_inv] at h2'
  have hap : 0 ≤ a ^ (q + 1 - p) := (Real.rpow_pos_of_pos ha0 _).le
  refine ⟨integrableOn_rpow_mul_add_Ioi hq0 hqp a ha0, ?_, ?_⟩
  · rw [heq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hap
  · rw [heq]; exact mul_le_mul_of_nonneg_right hC2 hap

private lemma lintegral_rpow_mul_add_Ioi_eq_top {p q : ℝ} (hqp : -1 ≤ q - p)
    (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ q * (a + r) ^ (-p)) = ⊤ := by
  by_contra hlt
  have hsub : ∫⁻ r in Ioi (max a 1), ENNReal.ofReal (r ^ q * (a + r) ^ (-p)) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set (Ioi_subset_Ioi (by positivity))) (lt_top_iff_ne_top.2 hlt)
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ q * (a + r) ^ (-p)) (Ioi (max a 1)) :=
    ((continuousOn_rpow_id_Ioi q).mul (continuousOn_rpow_const_add_Ioi ha (-p))).mono
      fun r hr ↦ lt_of_lt_of_le (by positivity) (mem_Ioi.1 hr).le
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ q * (a + r) ^ (-p)) (Ioi (max a 1)) volume := by
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∀ᵐ r ∂volume.restrict (Ioi (max a 1)),
        ‖r ^ q * (a + r) ^ (-p)‖ₑ = ENNReal.ofReal (r ^ q * (a + r) ^ (-p)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := by linarith [le_max_right a 1, mem_Ioi.1 hr]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (Real.rpow_pos_of_pos (by linarith) _).le)]
    rw [lintegral_congr_ae heq]; exact hsub
  have hcont_low : ContinuousOn (fun r : ℝ ↦ (2 : ℝ) ^ (-|p|) * r ^ (q - p)) (Ioi (max a 1)) :=
    (continuousOn_const.mul (continuousOn_rpow_id_Ioi (q - p))).mono
      fun r hr ↦ lt_of_lt_of_le (by positivity) (mem_Ioi.1 hr).le
  have hlow : IntegrableOn (fun r : ℝ ↦ (2 : ℝ) ^ (-|p|) * r ^ (q - p)) (Ioi (max a 1)) volume := by
    refine hint.mono' (hcont_low.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have har : a + r ≤ 2 * r := by linarith [le_max_left a 1, le_max_right a 1, mem_Ioi.1 hr]
    have hr0 : 0 < r := by linarith [le_max_right a 1, mem_Ioi.1 hr]
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : (2 : ℝ) ^ (-|p|) * r ^ (-p) ≤ (a + r) ^ (-p) := by
      rcases le_or_gt 0 p with hp | hp
      · rw [abs_of_nonneg hp]
        have h1 : (2 * r) ^ (-p) ≤ (a + r) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) har (by linarith)
        rw [Real.mul_rpow (by norm_num) hr0.le] at h1; exact h1
      · rw [abs_of_neg hp, neg_neg]
        have h2 : r ^ (-p) ≤ (a + r) ^ (-p) := Real.rpow_le_rpow hr0.le (by linarith) (by linarith)
        have h2' : (2 : ℝ) ^ p ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        calc (2 : ℝ) ^ p * r ^ (-p) ≤ 1 * r ^ (-p) := mul_le_mul_of_nonneg_right h2' (by positivity)
          _ = r ^ (-p) := one_mul _
          _ ≤ (a + r) ^ (-p) := h2
    calc (2 : ℝ) ^ (-|p|) * r ^ (q - p)
        = r ^ q * ((2 : ℝ) ^ (-|p|) * r ^ (-p)) := by
          rw [sub_eq_add_neg, Real.rpow_add hr0]; ring
      _ ≤ r ^ q * (a + r) ^ (-p) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ (q - p)) (Ioi (max a 1)) volume := by
    refine IntegrableOn.congr_fun (hlow.const_mul ((2 : ℝ) ^ |p|)) (fun r _ ↦ ?_) measurableSet_Ioi
    rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
  exact (not_integrableOn_Ioi_rpow_of_neg_one_le hqp) hrpow

theorem volume_euclidean_fin_zero_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
  have h1 : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
    change (Measure.pi fun _ : Fin 0 ↦ volume) univ = 1
    rw [Measure.pi_univ]; simp
  rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
    MeasurableSet.univ.nullMeasurableSet]
  simpa using h1

private lemma volume_ball_euclidean_pos (d : ℕ) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  cases d with
  | zero =>
    have huniv : ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = univ := by
      ext x; rw [Subsingleton.eq_zero x]; simp
    rw [huniv, Measure.real, volume_euclidean_fin_zero_univ]; simp
  | succ n =>
    have : Nonempty (Fin (n + 1)) := ⟨0⟩
    rw [Measure.real, EuclideanSpace.volume_ball]
    have hfin : (volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ≠ ⊤ := by
      rw [EuclideanSpace.volume_ball]; finiteness
    rw [ENNReal.toReal_pos_iff]
    refine ⟨?_, ?_⟩
    · simp only [Fintype.card_fin]
      have hp1 : (0 : ℝ≥0∞) < ENNReal.ofReal 1 ^ (n + 1) := by positivity
      have hpi : 0 < Real.sqrt Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) :=
        div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))
      exact ENNReal.mul_pos hp1.ne' (ENNReal.ofReal_pos.2 hpi).ne'
    · rw [← EuclideanSpace.volume_ball]; exact lt_top_iff_ne_top.2 hfin

theorem toSphere_real_univ_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (sphereSurfaceMeasure d).real univ := by
  rw [sphereSurfaceMeasure_def, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  exact mul_pos (Nat.cast_pos.2 hd) (volume_ball_euclidean_pos d)

theorem integral_radial_euclidean {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun r : ℝ ↦ r ^ ((m - 1 : ℕ) : ℝ) * f r) (Ioi (0 : ℝ)) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ f ‖y‖) volume ∧
    ∫ y : EuclideanSpace ℝ (Fin m), f ‖y‖ =
      (sphereSurfaceMeasure m).real univ *
        ∫ r in Ioi (0 : ℝ), r ^ ((m - 1 : ℕ) : ℝ) * f r := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : (volume : Measure (EuclideanSpace ℝ (Fin m))).IsAddHaarMeasure := inferInstance
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ f ‖y‖) volume := by
    refine (integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (f := f)).2 ?_
    simp_rw [hdim]
    refine hf.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    simp [smul_eq_mul]
  refine ⟨hint, ?_⟩
  rw [integral_eq_integral_sphereSurfaceMeasure hm hint]
  have hinner : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ∫ r in Ioi (0 : ℝ), r ^ (m - 1) • f ‖r • θ.1‖ =
        ∫ r in Ioi (0 : ℝ), r ^ ((m - 1 : ℕ) : ℝ) * f r := by
    intro θ
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.1 hr
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
    have hnr : ‖r • θ.1‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hθ, mul_one]
    rw [hnr, smul_eq_mul, ← Real.rpow_natCast]
  simp_rw [hinner, integral_const, smul_eq_mul]

theorem integrable_norm_rpow_mul_add_euclidean {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hq0 : 0 ≤ q) (hqp : (d : ℝ) + q - p < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q * (a + ‖x‖) ^ (-p)) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q * (a + ‖x‖) ^ (-p)) ≤
        C * a ^ ((d : ℝ) + q - p) ∧
      C⁻¹ * a ^ ((d : ℝ) + q - p) ≤
        ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q * (a + ‖x‖) ^ (-p) := by
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := integrable_rpow_mul_add_Ioi_const
    (p := p) (q := ((d - 1 : ℕ) : ℝ) + q) (by positivity) (by linarith)
  let K : ℝ := (sphereSurfaceMeasure d).real univ
  have hK_pos : 0 < K := toSphere_real_univ_pos hd
  let C : ℝ := max (C₁ * K) (C₁ / K)
  refine ⟨C, lt_of_lt_of_le (mul_pos hC₁_pos hK_pos) (le_max_left _ _), fun a ha ↦ ?_⟩
  obtain ⟨hint_rad, hrad_le, hrad_ge⟩ := hC₁ a ha
  have hint_rad' : IntegrableOn (fun r : ℝ ↦ r ^ ((d - 1 : ℕ) : ℝ) * (r ^ q * (a + r) ^ (-p)))
      (Ioi (0 : ℝ)) volume := by
    refine hint_rad.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_add (mem_Ioi.1 hr), mul_assoc]
  obtain ⟨hint_euc, hint_eq⟩ := integral_radial_euclidean hd hint_rad'
  have heq2 : ∫ r in Ioi (0 : ℝ), r ^ ((d - 1 : ℕ) : ℝ) * (r ^ q * (a + r) ^ (-p)) =
      ∫ r in Ioi (0 : ℝ), r ^ (((d - 1 : ℕ) : ℝ) + q) * (a + r) ^ (-p) :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      rw [← mul_assoc, ← Real.rpow_add (mem_Ioi.1 hr)]
  have hexp_eq : ((d - 1 : ℕ) : ℝ) + q + 1 - p = (d : ℝ) + q - p := by rw [hd1]; ring
  rw [hexp_eq] at hrad_le hrad_ge
  refine ⟨hint_euc, ?_, ?_⟩
  · rw [hint_eq, heq2]
    calc K * ∫ r in Ioi (0 : ℝ), _ ≤ K * (C₁ * a ^ ((d : ℝ) + q - p)) :=
          mul_le_mul_of_nonneg_left hrad_le hK_pos.le
      _ = (C₁ * K) * a ^ ((d : ℝ) + q - p) := by ring
      _ ≤ C * a ^ ((d : ℝ) + q - p) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [hint_eq, heq2]
    have hCK : C⁻¹ ≤ K / C₁ := by
      have h1 := inv_anti₀ (div_pos hC₁_pos hK_pos) (le_max_right (C₁ * K) (C₁ / K))
      rwa [inv_div] at h1
    calc C⁻¹ * a ^ ((d : ℝ) + q - p) ≤ (K / C₁) * a ^ ((d : ℝ) + q - p) :=
          mul_le_mul_of_nonneg_right hCK (by positivity)
      _ = K * (C₁⁻¹ * a ^ ((d : ℝ) + q - p)) := by ring
      _ ≤ K * ∫ r in Ioi (0 : ℝ), _ := mul_le_mul_of_nonneg_left hrad_ge hK_pos.le

private lemma lintegral_norm_rpow_mul_add_euclidean_eq_top {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hq0 : 0 ≤ q) (hqp : 0 ≤ (d : ℝ) + q - p) (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖x‖ ^ q * (a + ‖x‖) ^ (-p)) = ⊤ := by
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  have hnot_rad : ¬ IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) • (r ^ q * (a + r) ^ (-p)))
      (Ioi (0 : ℝ)) volume := by
    intro hrad
    have hrad' : IntegrableOn (fun r : ℝ ↦ r ^ (((d - 1 : ℕ) : ℝ) + q) * (a + r) ^ (-p))
        (Ioi (0 : ℝ)) volume := by
      refine hrad.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      simp only [smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (mem_Ioi.1 hr)]
    have hlt := hrad'.setLIntegral_lt_top
    rw [lintegral_rpow_mul_add_Ioi_eq_top (by linarith) a ha] at hlt; exact lt_irrefl ⊤ hlt
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : (volume : Measure (EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := inferInstance
  have hnot_euc : ¬ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q * (a + ‖x‖) ^ (-p))
      volume := by
    intro heuc
    have hrad := (integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun r : ℝ ↦ r ^ q * (a + r) ^ (-p))).1 heuc
    exact hnot_rad (by simpa [hdim] using hrad)
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q * (a + ‖x‖) ^ (-p)) :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hq0).measurable.mul
      ((measurable_const.add continuous_norm.measurable).pow_const (-p))
  exact lintegral_ofReal_eq_top_of_not_integrable hmeas
    (fun x ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (add_nonneg ha (norm_nonneg x)) _))
    hnot_euc

/-! ### Moment divergence for `q ≥ 2 * β - d` -/

private lemma kineticKernelN_ge_rpow_of_norm_ge {d : ℕ} {β : ℝ} (hβ : 1 < β)
    {x v : EuclideanSpace ℝ (Fin d)} (hxv : ‖v‖ ≤ ‖x‖) :
    (2 : ℝ) ^ (-(1 + β)) * (1 + ‖x‖) ^ (-2 * β) ≤ kineticKernelN β (phaseVec x v) := by
  have hz_le : 1 + ‖phaseVec x v‖ ≤ 2 * (1 + ‖x‖) := by
    have h1 := norm_le_norm_phasePos_add_norm_phaseVel (phaseVec x v)
    simp only [phasePos_phaseVec, phaseVel_phaseVec] at h1; linarith
  have h1 : (2 : ℝ) ^ (-(1 + β)) * (1 + ‖x‖) ^ (-(1 + β)) ≤
      (1 + ‖phaseVec x v‖) ^ (-(1 + β)) := by
    have h0 : (2 * (1 + ‖x‖)) ^ (-(1 + β)) ≤ (1 + ‖phaseVec x v‖) ^ (-(1 + β)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg (phaseVec x v)]) hz_le (by linarith)
    rw [Real.mul_rpow (by norm_num) (by linarith [norm_nonneg x])] at h0; exact h0
  have h2 : (1 + ‖x‖) ^ (1 - β) ≤ shearFactor β (phaseVec x v) := by
    have hm : minShearNorm (phaseVec x v) + 1 ≤ 1 + ‖x‖ := by
      have := minShearNorm_le_norm_phasePos (phaseVec x v)
      simp only [phasePos_phaseVec] at this; linarith
    rw [shearFactor_def]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [minShearNorm_nonneg (phaseVec x v)]) hm
      (by linarith)
  rw [kineticKernelN_def]
  have hexp : (1 + ‖x‖) ^ (-(1 + β)) * (1 + ‖x‖) ^ (1 - β) = (1 + ‖x‖) ^ (-2 * β) := by
    rw [← Real.rpow_add (by linarith [norm_nonneg x]), show -(1 + β) + (1 - β) = -2 * β by ring]
  calc (2 : ℝ) ^ (-(1 + β)) * (1 + ‖x‖) ^ (-2 * β)
      = ((2 : ℝ) ^ (-(1 + β)) * (1 + ‖x‖) ^ (-(1 + β))) * (1 + ‖x‖) ^ (1 - β) := by
        rw [← hexp]; ring
    _ ≤ (1 + ‖phaseVec x v‖) ^ (-(1 + β)) * shearFactor β (phaseVec x v) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **Lemma 1.5 (divergence regime)**: For $d \ge 1$,
$\beta > d$, and $q \ge 2\beta - d$ with $q \ge 0$, the lower Lebesgue integral of
$\|x\|^q \mathcal{N}_\beta(x, v)$ over $\mathbb{R}^d$ is $+\infty$ for every $v \in \mathbb{R}^d$.
-/
theorem lintegral_norm_rpow_mul_kineticKernelN_eq_top {d : ℕ} (hd : 1 ≤ d) {β q : ℝ}
    (hβ : (d : ℝ) < β) (hq0 : 0 ≤ q) (hq : 2 * β - d ≤ q) (v : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖x‖ ^ q * kineticKernelN β (phaseVec x v)) = ⊤ := by
  have hβ1 : 1 < β := lt_of_le_of_lt (Nat.one_le_cast.2 hd) hβ
  by_contra hlt
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ q * kineticKernelN β (phaseVec x v)) volume :=
    (integrable_iff_lintegral_ofReal_lt_top
      (measurable_norm_rpow_mul_kineticKernelN β q hq0 v).aestronglyMeasurable
      fun x ↦ mul_nonneg (by positivity) (kineticKernelN_pos β _).le).2 (lt_top_iff_ne_top.2 hlt)
  let s : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖v‖ ≤ ‖x‖}
  have hs_meas : MeasurableSet s := measurableSet_le measurable_const continuous_norm.measurable
  have hcont_g : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ q * (1 + ‖x‖) ^ (-2 * β)) :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hq0).mul
      (Continuous.rpow_const (continuous_const.add continuous_norm) fun x ↦
        Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)).ne')
  have hlow_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      (2 : ℝ) ^ (-(1 + β)) * (‖x‖ ^ q * (1 + ‖x‖) ^ (-2 * β))) s volume := by
    refine hint.integrableOn.mono' (continuous_const.mul hcont_g).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs_meas] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    calc (2 : ℝ) ^ (-(1 + β)) * (‖x‖ ^ q * (1 + ‖x‖) ^ (-2 * β))
        = ‖x‖ ^ q * ((2 : ℝ) ^ (-(1 + β)) * (1 + ‖x‖) ^ (-2 * β)) := by ring
      _ ≤ ‖x‖ ^ q * kineticKernelN β (phaseVec x v) :=
          mul_le_mul_of_nonneg_left (kineticKernelN_ge_rpow_of_norm_ge hβ1 hx) (by positivity)
  have hnot_all : ¬ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ q * (1 + ‖x‖) ^ (-2 * β)) volume := by
    intro hall
    have hlt_all := hall.lintegral_lt_top
    have htop := lintegral_norm_rpow_mul_add_euclidean_eq_top hd (p := 2 * β) hq0 (by linarith) 1
      zero_le_one
    rw [show -(2 * β) = -2 * β by ring] at htop; rw [htop] at hlt_all; exact lt_irrefl ⊤ hlt_all
  have hcomp_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ q * (1 + ‖x‖) ^ (-2 * β)) sᶜ volume := by
    have hball : sᶜ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖v‖ := by
      intro x hx; simp only [s, mem_compl_iff, mem_ofPred_eq, not_le] at hx
      exact mem_closedBall_zero_iff.2 hx.le
    exact hcont_g.continuousOn.integrableOn_compact (isCompact_closedBall 0 ‖v‖) |>.mono_set hball
  have hs_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ q * (1 + ‖x‖) ^ (-2 * β)) s volume := by
    refine IntegrableOn.congr_fun (hlow_int.const_mul ((2 : ℝ) ^ (1 + β))) (fun x _ ↦ ?_) hs_meas
    rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
  have hunion : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q * (1 + ‖x‖) ^ (-2 * β))
      volume := by
    rw [← integrableOn_univ, ← union_compl_self s]; exact hs_int.union hcomp_int
  exact hnot_all hunion

/-- **Lemma 1.5 (non-integrability)**: For $d \ge 1$, $\beta > d$,
and $q \ge 2\beta - d$ with $q \ge 0$, $x \mapsto \|x\|^q \mathcal{N}_\beta(x, v)$ is not
Lebesgue integrable on $\mathbb{R}^d$ for any $v \in \mathbb{R}^d$. -/
theorem not_integrable_norm_rpow_mul_kineticKernelN {d : ℕ} (hd : 1 ≤ d) {β q : ℝ}
    (hβ : (d : ℝ) < β) (hq0 : 0 ≤ q) (hq : 2 * β - d ≤ q) (v : EuclideanSpace ℝ (Fin d)) :
    ¬ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ q * kineticKernelN β (phaseVec x v)) volume := by
  intro h; have hlt := h.lintegral_lt_top
  rw [lintegral_norm_rpow_mul_kineticKernelN_eq_top hd hβ hq0 hq v] at hlt; exact lt_irrefl ⊤ hlt

/-! ### Lower bound for `q < 2 * β - d` -/

theorem integral_norm_rpow_mul_kineticKernelN_lower_small {d : ℕ} (hd : 1 ≤ d) {β q : ℝ}
    (hβ : (d : ℝ) < β) (hq0 : 0 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 2 →
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ q * kineticKernelN β (phaseVec x v)) volume →
      c * (1 + ‖v‖) ^ (q - β) ≤ ∫ x : EuclideanSpace ℝ (Fin d),
        ‖x‖ ^ q * kineticKernelN β (phaseVec x v) := by
  have hβ1 : 1 < β := lt_of_le_of_lt (Nat.one_le_cast.2 hd) hβ
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun _ hx ↦ mem_ball_zero_iff.2 hx.2)
  have hA_pos : 0 < volume.real A := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hvol_lt : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) <
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin]
      have hpi : 0 < Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) :=
        div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow zero_le_one,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)) hpi)
    have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
        closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆ A := by
      intro x hx; rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hx
      exact ⟨hx.2, hx.1⟩
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨lt_of_lt_of_le (tsub_pos_of_lt hvol_lt) (le_trans le_measure_sdiff (measure_mono hsub)),
      lt_top_iff_ne_top.2 hA_fin⟩
  let m₀ : ℝ := (1 / 2 : ℝ) ^ q * (4 : ℝ) ^ (-(1 + β)) * (2 : ℝ) ^ (1 - β)
  let Mv : ℝ := max 1 ((3 : ℝ) ^ (q - β))
  have hm₀_pos : 0 < m₀ := by dsimp [m₀]; positivity
  have hMv_pos : 0 < Mv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(m₀ * volume.real A) / Mv, by positivity, fun v hv hint ↦ ?_⟩
  have hv_pow : (1 + ‖v‖) ^ (q - β) ≤ Mv := by
    rcases le_or_gt 0 (q - β) with hqb | hqb
    · exact (Real.rpow_le_rpow (by linarith [norm_nonneg v]) (by linarith) hqb).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg v]) hqb.le).trans
        (le_max_left _ _)
  have hpt : ∀ x ∈ A, m₀ ≤ ‖x‖ ^ q * kineticKernelN β (phaseVec x v) := by
    intro x hx
    have hx_pow : (1 / 2 : ℝ) ^ q ≤ ‖x‖ ^ q := Real.rpow_le_rpow (by norm_num) hx.1.le hq0
    have hz_le : 1 + ‖phaseVec x v‖ ≤ 4 := by
      have h1 := norm_le_norm_phasePos_add_norm_phaseVel (phaseVec x v)
      simp only [phasePos_phaseVec, phaseVel_phaseVec] at h1; linarith [hx.2]
    have h1 : (4 : ℝ) ^ (-(1 + β)) ≤ (1 + ‖phaseVec x v‖) ^ (-(1 + β)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg (phaseVec x v)]) hz_le (by linarith)
    have h2 : (2 : ℝ) ^ (1 - β) ≤ shearFactor β (phaseVec x v) := by
      have hm : minShearNorm (phaseVec x v) + 1 ≤ 2 := by
        have := minShearNorm_le_norm_phasePos (phaseVec x v)
        simp only [phasePos_phaseVec] at this; linarith [hx.2]
      rw [shearFactor_def]
      exact Real.rpow_le_rpow_of_nonpos (by linarith [minShearNorm_nonneg (phaseVec x v)]) hm
        (by linarith)
    rw [kineticKernelN_def]
    calc m₀ = (1 / 2 : ℝ) ^ q * ((4 : ℝ) ^ (-(1 + β)) * (2 : ℝ) ^ (1 - β)) := by dsimp [m₀]; ring
      _ ≤ ‖x‖ ^ q * ((1 + ‖phaseVec x v‖) ^ (-(1 + β)) * shearFactor β (phaseVec x v)) :=
          mul_le_mul hx_pow (mul_le_mul h1 h2 (by positivity) (by positivity))
            (by positivity) (by positivity)
  have hset : m₀ * volume.real A ≤ ∫ x in A, ‖x‖ ^ q * kineticKernelN β (phaseVec x v) := by
    have h1 := setIntegral_mono_on (integrableOn_const hA_fin) hint.integrableOn hA_meas hpt
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h1
  calc ((m₀ * volume.real A) / Mv) * (1 + ‖v‖) ^ (q - β)
      ≤ ((m₀ * volume.real A) / Mv) * Mv := mul_le_mul_of_nonneg_left hv_pow (by positivity)
    _ = m₀ * volume.real A := div_mul_cancel₀ _ hMv_pos.ne'
    _ ≤ ∫ x in A, ‖x‖ ^ q * kineticKernelN β (phaseVec x v) := hset
    _ ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q * kineticKernelN β (phaseVec x v) :=
        setIntegral_le_integral hint (ae_of_all _ fun x ↦
          mul_nonneg (by positivity) (kineticKernelN_pos β _).le)

theorem integral_norm_rpow_mul_kineticKernelN_lower_large {d : ℕ} (hd : 1 ≤ d) {β q : ℝ}
    (hβ : (d : ℝ) < β) (hq0 : 0 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin d), 2 < ‖v‖ →
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ q * kineticKernelN β (phaseVec x v)) volume →
      c * (1 + ‖v‖) ^ (q - β) ≤ ∫ x : EuclideanSpace ℝ (Fin d),
        ‖x‖ ^ q * kineticKernelN β (phaseVec x v) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m, rfl⟩
  have hβ1 : 1 < β := lt_of_le_of_lt (Nat.one_le_cast.2 hd) hβ
  let bVol : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin m))).real
    (ball (0 : EuclideanSpace ℝ (Fin m)) 1)
  have hbVol_pos : 0 < bVol := volume_ball_euclidean_pos m
  let c₀ : ℝ := (1 / 8 : ℝ) ^ q * (3 : ℝ) ^ (-(1 + β)) * (2 : ℝ) ^ (1 - β) * bVol / 4
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨c₀, hc₀_pos, fun v hv hint ↦ ?_⟩
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e0_eq_unitDir hd hv_ne
  have hQ0 : Q (EuclideanSpace.single (0 : Fin (m + 1)) 1) = unitDir v := hQ
  have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      ‖Q ((eucSplitEquiv m).symm p)‖ ^ q *
        kineticKernelN β (phaseVec (Q ((eucSplitEquiv m).symm p)) v)) (volume.prod volume) := by
    rw [integrable_comp_eucSplitEquiv_symm_iff m
      (fun x ↦ ‖Q x‖ ^ q * kineticKernelN β (phaseVec (Q x) v)),
      integrable_comp_linearIsometryEquiv_iff Q
      (fun x ↦ ‖x‖ ^ q * kineticKernelN β (phaseVec x v))]
    exact hint
  let I : Set ℝ := Icc (‖v‖ / 4) (3 * ‖v‖ / 4)
  let B : Set (EuclideanSpace ℝ (Fin m)) := ball 0 1
  let S : Set (ℝ × EuclideanSpace ℝ (Fin m)) := I ×ˢ B
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_ball
  have hS_fin : (volume.prod volume) S ≠ ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (by simp [I]) measure_ball_lt_top.ne
  have hS_real : (volume.prod volume).real S = (‖v‖ / 2) * bVol := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    have hI_real : volume.real I = ‖v‖ / 2 := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    simpa [Measure.real, bVol, B] using congrArg (· * bVol) hI_real
  have hpt : ∀ p ∈ S,
      ((1 / 8 : ℝ) ^ q * (3 : ℝ) ^ (-(1 + β)) * (2 : ℝ) ^ (1 - β)) *
        (1 + ‖v‖) ^ (q - β - 1) ≤
      ‖Q ((eucSplitEquiv m).symm p)‖ ^ q *
        kineticKernelN β (phaseVec (Q ((eucSplitEquiv m).symm p)) v) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    obtain ⟨ht1, ht2⟩ := mem_Icc.1 ht
    rw [mem_ball_zero_iff] at hy
    let w : EuclideanSpace ℝ (Fin (m + 1)) := (eucSplitEquiv m).symm (t, y)
    have hQw_norm : ‖Q w‖ = ‖w‖ := Q.norm_map w
    have hw_ge_t : t ≤ ‖w‖ := le_trans (le_abs_self t) (abs_le_norm_eucSplitEquiv_symm t y)
    have hx_pow : (1 / 8 : ℝ) ^ q * (1 + ‖v‖) ^ q ≤ ‖Q w‖ ^ q := by
      rw [← Real.mul_rpow (by norm_num) (by positivity), hQw_norm]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hq0
    have hw_le : ‖w‖ ≤ ‖v‖ + 1 :=
      (norm_eucSplitEquiv_symm_le t y).trans (by rw [abs_of_pos (by linarith)]; linarith)
    have hz_le : 1 + ‖phaseVec (Q w) v‖ ≤ 3 * (1 + ‖v‖) := by
      have h1 := norm_le_norm_phasePos_add_norm_phaseVel (phaseVec (Q w) v)
      simp only [phasePos_phaseVec, phaseVel_phaseVec, hQw_norm] at h1; linarith
    have h1 : (3 : ℝ) ^ (-(1 + β)) * (1 + ‖v‖) ^ (-(1 + β)) ≤
        (1 + ‖phaseVec (Q w) v‖) ^ (-(1 + β)) := by
      have h0 : (3 * (1 + ‖v‖)) ^ (-(1 + β)) ≤ (1 + ‖phaseVec (Q w) v‖) ^ (-(1 + β)) :=
        Real.rpow_le_rpow_of_nonpos
          (by linarith [norm_nonneg (phaseVec (Q w) v)]) hz_le (by linarith)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h0; exact h0
    have h2 : (2 : ℝ) ^ (1 - β) ≤ shearFactor β (phaseVec (Q w) v) := by
      let s : ℝ := t / ‖v‖
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by positivity),
        (div_le_one (by positivity)).2 (by linarith)⟩
      have hsv : s • v = Q (t • EuclideanSpace.single (0 : Fin (m + 1)) 1) := by
        have hv_eq : v = ‖v‖ • unitDir v := by
          rw [unitDir_def, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
        rw [hv_eq, ← hQ0, ← map_smul, ← map_smul, smul_smul]
        congr 2; dsimp [s]; field_simp [show ‖v‖ ≠ 0 by positivity]
      have hshear_le : minShearNorm (phaseVec (Q w) v) ≤ 1 := by
        calc minShearNorm (phaseVec (Q w) v)
            ≤ ‖transportShear s (phaseVec (Q w) v)‖ := minShearNorm_le_of_mem_Icc _ hs_mem
          _ = ‖Q w - s • v‖ := rfl
          _ = ‖Q (w - t • EuclideanSpace.single (0 : Fin (m + 1)) 1)‖ := by rw [hsv, ← map_sub]
          _ = ‖w - t • EuclideanSpace.single (0 : Fin (m + 1)) 1‖ := Q.norm_map _
          _ ≤ 1 := by
              refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_one ?_
              have hsub_sq := norm_eucSplitEquiv_symm_sub_e0_sq t t y
              change ‖w - t • EuclideanSpace.single (0 : Fin (m + 1)) 1‖ ^ 2 =
                (t - t) ^ 2 + ‖y‖ ^ 2 at hsub_sq
              nlinarith [norm_nonneg y]
      rw [shearFactor_def]
      exact Real.rpow_le_rpow_of_nonpos (by linarith [minShearNorm_nonneg (phaseVec (Q w) v)])
        (by linarith) (by linarith)
    rw [kineticKernelN_def]
    have hexp : (1 + ‖v‖) ^ q * (1 + ‖v‖) ^ (-(1 + β)) = (1 + ‖v‖) ^ (q - β - 1) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    calc ((1 / 8 : ℝ) ^ q * (3 : ℝ) ^ (-(1 + β)) * (2 : ℝ) ^ (1 - β)) *
          (1 + ‖v‖) ^ (q - β - 1)
        = ((1 / 8 : ℝ) ^ q * (1 + ‖v‖) ^ q) *
            (((3 : ℝ) ^ (-(1 + β)) * (1 + ‖v‖) ^ (-(1 + β))) * (2 : ℝ) ^ (1 - β)) := by
          rw [← hexp]; ring
      _ ≤ ‖Q w‖ ^ q *
            ((1 + ‖phaseVec (Q w) v‖) ^ (-(1 + β)) * shearFactor β (phaseVec (Q w) v)) :=
          mul_le_mul hx_pow (mul_le_mul h1 h2 (by positivity) (by positivity))
            (by positivity) (by positivity)
  have hset : (((1 / 8 : ℝ) ^ q * (3 : ℝ) ^ (-(1 + β)) * (2 : ℝ) ^ (1 - β)) *
        (1 + ‖v‖) ^ (q - β - 1)) * (volume.prod volume).real S ≤
      ∫ p in S, ‖Q ((eucSplitEquiv m).symm p)‖ ^ q *
        kineticKernelN β (phaseVec (Q ((eucSplitEquiv m).symm p)) v) := by
    have h1 := setIntegral_mono_on (integrableOn_const hS_fin) hint_prod.integrableOn hS_meas hpt
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1; exact h1
  have hlen : (1 + ‖v‖) / 4 * bVol ≤ (‖v‖ / 2) * bVol :=
    mul_le_mul_of_nonneg_right (by linarith) hbVol_pos.le
  rw [← integral_comp_linearIsometryEquiv Q, ← integral_comp_eucSplitEquiv_symm m]
  calc c₀ * (1 + ‖v‖) ^ (q - β)
      = ((1 / 8 : ℝ) ^ q * (3 : ℝ) ^ (-(1 + β)) * (2 : ℝ) ^ (1 - β)) *
          ((1 + ‖v‖) ^ (q - β - 1) * ((1 + ‖v‖) / 4 * bVol)) := by
        have h1 : (1 + ‖v‖) * (1 + ‖v‖) ^ (q - β - 1) = (1 + ‖v‖) ^ (q - β) := by
          rw [mul_rpow_self (by positivity)]; ring_nf
        dsimp [c₀]; rw [← h1]; ring
    _ ≤ ((1 / 8 : ℝ) ^ q * (3 : ℝ) ^ (-(1 + β)) * (2 : ℝ) ^ (1 - β)) *
          ((1 + ‖v‖) ^ (q - β - 1) * ((‖v‖ / 2) * bVol)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen (by positivity)) (by positivity)
    _ = (((1 / 8 : ℝ) ^ q * (3 : ℝ) ^ (-(1 + β)) * (2 : ℝ) ^ (1 - β)) *
          (1 + ‖v‖) ^ (q - β - 1)) * (volume.prod volume).real S := by rw [hS_real]; ring
    _ ≤ ∫ p in S, ‖Q ((eucSplitEquiv m).symm p)‖ ^ q *
          kineticKernelN β (phaseVec (Q ((eucSplitEquiv m).symm p)) v) := hset
    _ ≤ ∫ p : ℝ × EuclideanSpace ℝ (Fin m), ‖Q ((eucSplitEquiv m).symm p)‖ ^ q *
          kineticKernelN β (phaseVec (Q ((eucSplitEquiv m).symm p)) v) :=
        setIntegral_le_integral hint_prod (ae_of_all _ fun p ↦
          mul_nonneg (by positivity) (kineticKernelN_pos β _).le)

end Papers.arxiv_2410_18614
