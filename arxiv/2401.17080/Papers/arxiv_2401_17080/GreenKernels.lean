module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Damien Fournier,
   Hélène Barucq, Laurent Gizon, "Assembling algorithm for Green's tensors and absorbing
   boundary conditions for Galbrun's equation in radial symmetry", arXiv:2401.17080 (v1),
   https://arxiv.org/abs/2401.17080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17080.DistributionalKernels

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Directional Modal Green's Kernels, Operator Relations, and Revisited VSH Expansion

Formalizes the auxiliary-kernel factorizations, reciprocity symmetries, distributional and
off-diagonal radial Euler operator relations, modal integral and distributional solution
representations, and 3D tangential-projection singular cancellation of $G_\ell^{\mathrm{PP}}$,
$G_\ell^{\mathrm{PB}}$, $G_\ell^{\mathrm{BP}}$, and $G_\ell^{\mathrm{BB}}$ from Ha Pham, Florian
Faucher, Damien Fournier, Hélène Barucq, and Laurent Gizon, *Assembling algorithm for Green's
tensors and absorbing boundary conditions for Galbrun's equation in radial symmetry*
(`arXiv:2401.17080v1`), under standard Lean axioms.

## Source correspondence

- `sections/3.forward.tex`: Proposition 1 (`coeff_orig::prop`, Equations `aGPPB`, `bGPPB`, `GPP`,
  `GPB_GPP`, `GBP_GPP`, `GBB_GPP`, `preGBB`), Proposition 2 (`compoG_reg:prop`, Equations
  `GPPfinal`, `GPBfinal`, `GBBf`, `GBBregf`, and reciprocity symmetries), and Revisited Formal
  Expansion of the 3D Green's tensor.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17080

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

private theorem ofFun_Ioi0_congr (r : ℝ) {f g : ℝ → ℂ} (h : ∀ s > 0, r ≠ s → f s = g s) :
    Distribution.ofFun Ioi0 f volume ⊤ = Distribution.ofFun Ioi0 g volume ⊤ := by
  have hp : ∀ᵐ s : ℝ ∂volume.restrict Ioi0, 0 < s := by
    rw [coe_Ioi0]; exact ae_restrict_of_forall_mem isOpen_Ioi.measurableSet fun _ hs ↦ hs
  have hn : ∀ᵐ s : ℝ ∂volume.restrict Ioi0, r ≠ s := by
    rw [ae_iff, coe_Ioi0, Measure.restrict_apply' isOpen_Ioi.measurableSet]
    exact measure_mono_null (fun _ hs ↦ mem_singleton_iff.mpr (not_not.mp hs.1).symm)
      (measure_singleton r)
  exact Distribution.ofFun_congr_ae (by filter_upwards [hp, hn] with s hs hns using h s hs hns)

private theorem ofFun_Ioi0_add {u v : ℝ → ℂ} (hu : LocallyIntegrableOn u Ioi0 volume)
    (hv : LocallyIntegrableOn v Ioi0 volume) :
    Distribution.ofFun Ioi0 (fun s ↦ u s + v s) volume ⊤ =
      Distribution.ofFun Ioi0 u volume ⊤ + Distribution.ofFun Ioi0 v volume ⊤ :=
  Distribution.ofFun_add hu hv

private theorem ofFun_Ioi0_const_mul (c : ℂ) (f : ℝ → ℂ) :
    Distribution.ofFun Ioi0 (fun t ↦ c * f t) volume ⊤ =
      c • Distribution.ofFun Ioi0 f volume ⊤ := by
  by_cases hc : c = 0; · subst hc; simp only [zero_mul, zero_smul]; exact Distribution.ofFun_zero
  by_cases hf : LocallyIntegrableOn f Ioi0 volume
  · ext φ; change Distribution.ofFun Ioi0 (c • f) volume ⊤ φ =
      c * Distribution.ofFun Ioi0 f volume ⊤ φ
    rw [Distribution.ofFun_apply (hf.smul c), Distribution.ofFun_apply hf, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [real_smul, mul_left_comm])
  · have hcf : ¬ LocallyIntegrableOn (c • f) Ioi0 volume := by
      rw [locallyIntegrableOn_smul_iff]; push Not; exact ⟨hc, hf⟩
    change Distribution.ofFun Ioi0 (c • f) volume ⊤ = _
    rw [Distribution.ofFun_eq_zero hcf, Distribution.ofFun_eq_zero hf, smul_zero]

private theorem exists_Ioo_zero_of_testFunctions (f g : 𝓓(Ioi0, ℂ)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ α β : ℝ, 0 < α ∧ α < r₀ ∧ r₀ < β ∧ (∀ s ∉ Ioo α β, f s = 0) ∧
      (∀ s ∉ Ioo α β, g s = 0) ∧ (∀ s ∉ Ioo α β, ∀ᶠ t in nhds s, g t = 0) := by
  let K : Set ℝ := tsupport (f : ℝ → ℂ) ∪ tsupport (g : ℝ → ℂ) ∪ {r₀}
  have hKc : IsCompact K :=
    (f.hasCompactSupport.union g.hasCompactSupport).union isCompact_singleton
  have hm : 0 < sInf K := union_subset (union_subset (by simpa [coe_Ioi0] using f.tsupport_subset)
    (by simpa [coe_Ioi0] using g.tsupport_subset)) (singleton_subset_iff.mpr hr₀)
    (hKc.sInf_mem ⟨r₀, Or.inr rfl⟩)
  have hsub (φ : 𝓓(Ioi0, ℂ)) (hφ : tsupport (φ : ℝ → ℂ) ⊆ K) :
      ∀ s ∉ Ioo (sInf K / 2) (sSup K + 1), ∀ᶠ t in nhds s, φ t = 0 := fun s hs ↦ by
    filter_upwards [(isClosed_tsupport (φ : ℝ → ℂ)).isOpen_compl.mem_nhds fun ht ↦ hs
      ⟨by linarith [csInf_le hKc.bddBelow (hφ ht)],
        by linarith [le_csSup hKc.bddAbove (hφ ht)]⟩] with _ ht using
      image_eq_zero_of_notMem_tsupport ht
  have hf := hsub f fun _ ht ↦ Or.inl (Or.inl ht); have hg := hsub g fun _ ht ↦ Or.inl (Or.inr ht)
  exact ⟨sInf K / 2, sSup K + 1, by linarith, by linarith [csInf_le hKc.bddBelow (Or.inr rfl)],
    by linarith [le_csSup hKc.bddAbove (Or.inr rfl)], fun s hs ↦ (hf s hs).self_of_nhds,
    fun s hs ↦ (hg s hs).self_of_nhds, hg⟩

private theorem intervalIntegrable_Ioo {f g : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hg : ContinuousOn g (Ioi 0)) (hfg : ∀ t ∈ Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b := by
  have hgi : IntervalIntegrable g volume a b := (hg.mono (by
    rw [uIcc_of_le hab.le]; exact fun _ hs ↦ lt_of_lt_of_le ha hs.1)).intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,
    ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc] at hgi ⊢
  exact hgi.congr_fun (fun t ht ↦ (hfg t ht).symm) measurableSet_Ioo

private theorem intervalIntegral_congr_Ioo {f g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hfg : ∀ t ∈ Ioo a b, f t = g t) : (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo hfg

private theorem integral_eq_add_intervalIntegral {f : ℝ → ℂ} {a s₀ b : ℝ} (has : a < s₀)
    (hsb : s₀ < b) (hsupp : ∀ t ∉ Ioo a b, f t = 0) (hint₁ : IntervalIntegrable f volume a s₀)
    (hint₂ : IntervalIntegrable f volume s₀ b) :
    (∫ t, f t) = (∫ t in a..s₀, f t) + (∫ t in s₀..b, f t) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun t ht ↦
      hsupp t fun (h : t ∈ Ioo a b) ↦ ht ⟨h.1, h.2.le⟩,
    ← intervalIntegral.integral_of_le (lt_trans has hsb).le,
    ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]

private theorem liOn_mul_cont {m f : ℝ → ℂ} (hm : ContinuousOn m (Ioi 0))
    (hf : LocallyIntegrableOn f Ioi0 volume) :
    LocallyIntegrableOn (fun t ↦ m t * f t) Ioi0 volume := by
  rw [coe_Ioi0, locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed] at hf ⊢
  exact fun K hK hKc ↦ (hf K hK hKc).continuousOn_mul (hm.mono hK) hKc

private theorem liOn_heaviside_add {u₁ u₂ : ℝ → ℂ} (r : ℝ) (hu₁ : ContinuousOn u₁ (Ioi 0))
    (hu₂ : ContinuousOn u₂ (Ioi 0)) :
    LocallyIntegrableOn (fun s ↦ heaviside (s - r) * u₁ s + heaviside (r - s) * u₂ s)
      Ioi0 volume := by
  rw [show (fun s ↦ heaviside (s - r) * u₁ s + heaviside (r - s) * u₂ s) = gluedFun u₂ u₁ r by
    ext s; rw [gluedFun_def]; ring]
  exact locallyIntegrableOn_gluedFun r hu₂ hu₁

private theorem contOn_euler {ϕ : ℝ → ℂ} (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0)) :
    ContinuousOn (fun s : ℝ ↦ (s : ℂ) * deriv ϕ s) (Ioi 0) :=
  Complex.ofRealCLM.continuous.continuousOn.fun_mul
    (hϕ.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)

private theorem liOn_auxG_right {ϕ ϕPlus : ℝ → ℂ} (r : ℝ) (hϕ : ContinuousOn ϕ (Ioi 0))
    (hϕP : ContinuousOn ϕPlus (Ioi 0)) : LocallyIntegrableOn (auxG ϕ ϕPlus r) Ioi0 volume := by
  rw [show auxG ϕ ϕPlus r = fun s ↦ heaviside (s - r) * (ϕ r * ϕPlus s) +
    heaviside (r - s) * (ϕ s * ϕPlus r) by ext s; rw [auxG_def]; ring]
  exact liOn_heaviside_add r ((continuousOn_const (c := ϕ r)).fun_mul hϕP)
    (hϕ.fun_mul (continuousOn_const (c := ϕPlus r)))

private theorem liOn_auxT_right {ϕ ϕPlus : ℝ → ℂ} (r : ℝ) (hϕ : ContinuousOn ϕ (Ioi 0))
    (hϕP : ContinuousOn ϕPlus (Ioi 0)) : LocallyIntegrableOn (auxT ϕ ϕPlus r) Ioi0 volume := by
  rw [show auxT ϕ ϕPlus r = fun s ↦ heaviside (s - r) * ((r : ℂ) * deriv ϕ r * ϕPlus s) +
    heaviside (r - s) * (ϕ s * ((r : ℂ) * deriv ϕPlus r)) by ext s; rw [auxT_def]; ring]
  exact liOn_heaviside_add r ((continuousOn_const (c := (r : ℂ) * deriv ϕ r)).fun_mul hϕP)
    (hϕ.fun_mul (continuousOn_const (c := (r : ℂ) * deriv ϕPlus r)))

private theorem liOn_auxT_left {ϕ ϕPlus : ℝ → ℂ} (r : ℝ) (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0))
    (hϕP : ContDiffOn ℝ 1 ϕPlus (Ioi 0)) :
    LocallyIntegrableOn (fun s ↦ auxT ϕ ϕPlus s r) Ioi0 volume := by
  simpa only [auxT_swap, mul_assoc] using liOn_heaviside_add r
    ((continuousOn_const (c := ϕ r)).fun_mul (contOn_euler hϕP))
    ((contOn_euler hϕ).fun_mul (continuousOn_const (c := ϕPlus r)))

private theorem liOn_auxQ_right {ϕ ϕPlus : ℝ → ℂ} (r : ℝ) (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0))
    (hϕP : ContDiffOn ℝ 1 ϕPlus (Ioi 0)) : LocallyIntegrableOn (auxQ ϕ ϕPlus r) Ioi0 volume := by
  rw [show auxQ ϕ ϕPlus r = fun s ↦ heaviside (s - r) * ((r : ℂ) * deriv ϕ r *
      ((s : ℂ) * deriv ϕPlus s)) +
    heaviside (r - s) * ((s : ℂ) * deriv ϕ s * ((r : ℂ) * deriv ϕPlus r)) by
    ext s; rw [auxQ_def]; ring]
  exact liOn_heaviside_add r ((continuousOn_const (c := (r : ℂ) * deriv ϕ r)).fun_mul
    (contOn_euler hϕP)) ((contOn_euler hϕ).fun_mul
    (continuousOn_const (c := (r : ℂ) * deriv ϕPlus r)))

private theorem eulerDeriv_glued_of_ne {f ϕ ϕPlus : ℝ → ℂ} {c₁ c₂ : ℂ} {r s : ℝ} (hr : 0 < r)
    (hne : r ≠ s) (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0)) (hϕP : ContDiffOn ℝ 1 ϕPlus (Ioi 0))
    (hf : ∀ t > 0, t ≠ s →
      f t = heaviside (s - t) * (c₁ * ϕ t) + heaviside (t - s) * (c₂ * ϕPlus t)) :
    (r : ℂ) * deriv f r = heaviside (s - r) * (c₁ * ((r : ℂ) * deriv ϕ r)) +
      heaviside (r - s) * (c₂ * ((r : ℂ) * deriv ϕPlus r)) := by
  have hd (c : ℂ) {g : ℝ → ℂ} (hg : ContDiffOn ℝ 1 g (Ioi 0))
      (hev : f =ᶠ[nhds r] fun t ↦ c * g t) : deriv f r = c * deriv g r :=
    ((((hg.contDiffAt (Ioi_mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt.const_mul c
      ).congr_of_eventuallyEq hev).deriv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hd c₁ hϕ (by filter_upwards [Iio_mem_nhds hlt, Ioi_mem_nhds hr] with t ht ht0; rw [hf t ht0
      ht.ne, heaviside_of_pos (sub_pos.mpr ht), heaviside_of_neg (sub_neg.mpr ht)]; ring),
      heaviside_of_pos (sub_pos.mpr hlt), heaviside_of_neg (sub_neg.mpr hlt)]; ring
  · rw [hd c₂ hϕP (by filter_upwards [Ioi_mem_nhds hgt, Ioi_mem_nhds hr] with t ht ht0; rw [hf t
      ht0 ht.ne', heaviside_of_neg (sub_neg.mpr ht), heaviside_of_pos (sub_pos.mpr ht)]; ring),
      heaviside_of_neg (sub_neg.mpr hgt), heaviside_of_pos (sub_pos.mpr hgt)]; ring

private theorem hasDerivAt_intervalIntegral_Ioi {v : ℝ → ℂ} (hv : ContinuousOn v (Ioi 0))
    {α β r : ℝ} (hα : 0 < α) (hr : r ∈ Ioo α β) :
    HasDerivAt (fun t ↦ ∫ s in α..t, v s) (v r) r ∧
      HasDerivAt (fun t ↦ ∫ s in t..β, v s) (-(v r)) r := by
  have hr0 := lt_trans hα hr.1
  have hsm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi
    (fun _ hs ↦ hv.continuousAt (Ioi_mem_nhds hs)) r hr0
  exact ⟨intervalIntegral.integral_hasDerivAt_right (hv.mono (by
      rw [uIcc_of_le hr.1.le]; exact fun _ hs ↦ lt_of_lt_of_le hα hs.1)).intervalIntegrable hsm
      (hv.continuousAt (Ioi_mem_nhds hr0)),
    intervalIntegral.integral_hasDerivAt_left (hv.mono (by
      rw [uIcc_of_le hr.2.le]; exact fun _ hs ↦ lt_of_lt_of_le hr0 hs.1)).intervalIntegrable hsm
      (hv.continuousAt (Ioi_mem_nhds hr0))⟩

private theorem split_integral_eq {f : ℝ → ℂ} {c₁ c₂ : ℂ} {v₁ v₂ : ℝ → ℂ} {α r β : ℝ} (hα : 0 < α)
    (hr : r ∈ Ioo α β) (hv₁ : ContinuousOn v₁ (Ioi 0)) (hv₂ : ContinuousOn v₂ (Ioi 0))
    (hsupp : ∀ s ∉ Ioo α β, f s = 0) (hlt : ∀ s ∈ Ioo α r, f s = c₁ * v₁ s)
    (hgt : ∀ s ∈ Ioo r β, f s = c₂ * v₂ s) :
    (∫ s, f s) = c₁ * (∫ s in α..r, v₁ s) + c₂ * (∫ s in r..β, v₂ s) := by
  rw [integral_eq_add_intervalIntegral hr.1 hr.2 hsupp
      (intervalIntegrable_Ioo hα hr.1 (continuousOn_const.fun_mul hv₁) hlt)
      (intervalIntegrable_Ioo (lt_trans hα hr.1) hr.2 (continuousOn_const.fun_mul hv₂) hgt),
    intervalIntegral_congr_Ioo hr.1 hlt, intervalIntegral_congr_Ioo hr.2 hgt,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem split_integral_eq_and_hasDerivAt {K : ℝ → ℝ → ℂ} {u₁ u₂ v₁ v₂ : ℝ → ℂ} (α β : ℝ)
    (hα : 0 < α) (hu₁ : DifferentiableOn ℝ u₁ (Ioi 0)) (hu₂ : DifferentiableOn ℝ u₂ (Ioi 0))
    (hv₁ : ContinuousOn v₁ (Ioi 0)) (hv₂ : ContinuousOn v₂ (Ioi 0))
    (hsupp : ∀ r ∈ Ioo α β, ∀ s ∉ Ioo α β, K r s = 0)
    (hlt : ∀ r ∈ Ioo α β, ∀ s ∈ Ioo α r, K r s = u₁ r * v₁ s)
    (hgt : ∀ r ∈ Ioo α β, ∀ s ∈ Ioo r β, K r s = u₂ r * v₂ s) :
    (∀ r ∈ Ioo α β, (∫ s, K r s) = u₁ r * (∫ s in α..r, v₁ s) + u₂ r * (∫ s in r..β, v₂ s)) ∧
      ∀ r ∈ Ioo α β, HasDerivAt (fun t ↦ ∫ s, K t s) (deriv u₁ r * (∫ s in α..r, v₁ s) +
        deriv u₂ r * (∫ s in r..β, v₂ s) + (u₁ r * v₁ r - u₂ r * v₂ r)) r := by
  have h_eq := fun r hr ↦ split_integral_eq hα hr hv₁ hv₂ (hsupp r hr) (hlt r hr) (hgt r hr)
  refine ⟨h_eq, fun r hr ↦ ?_⟩; have hr0 := lt_trans hα hr.1
  have hev : (fun t ↦ ∫ s, K t s) =ᶠ[nhds r]
      fun t ↦ u₁ t * (∫ s in α..t, v₁ s) + u₂ t * (∫ s in t..β, v₂ s) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using h_eq t ht
  exact (((((hu₁ r hr0).differentiableAt (Ioi_mem_nhds hr0)).hasDerivAt.fun_mul
    (hasDerivAt_intervalIntegral_Ioi hv₁ hα hr).1).add (((hu₂ r hr0).differentiableAt
    (Ioi_mem_nhds hr0)).hasDerivAt.fun_mul (hasDerivAt_intervalIntegral_Ioi hv₂ hα hr).2)
    ).congr_of_eventuallyEq hev).congr_deriv (by ring)

@[simp] theorem vshB_zero (m : ℤ) (θ φ : ℝ) : vshB 0 m θ φ = 0 := by simp [vshB_def]
@[simp] theorem vshC_zero (m : ℤ) (θ φ : ℝ) : vshC 0 m θ φ = 0 := by simp [vshC_def]

namespace SolarBackground

variable (B : SolarBackground)

private theorem continuousOn_invScaleHeight {p : ℝ → ℝ} (hp : ContDiffOn ℝ 2 p (Ioi 0))
    (hp0 : ∀ t ∈ Ioi (0 : ℝ), p t ≠ 0) : ContinuousOn (invScaleHeight p) (Ioi 0) := by
  rw [show invScaleHeight p = fun t ↦ -(deriv p t) / p t from funext (invScaleHeight_def p)]
  exact (hp.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).neg.div hp.continuousOn hp0

private theorem continuousOn_two_sub_scale :
    ContinuousOn (fun t : ℝ ↦ ((2 - t * invScaleHeight B.p0 t / B.gamma t : ℝ) : ℂ)) (Ioi 0) :=
  Complex.ofRealCLM.continuous.comp_continuousOn (continuousOn_const.sub ((continuousOn_id.mul
    (continuousOn_invScaleHeight ((B.contDiff_p0.of_le (by norm_num)).mono Ioi_subset_Ici_self)
      fun t ht ↦ (B.p0_pos t ht.le).ne')).div
    (B.contDiff_gamma.continuousOn.mono Ioi_subset_Ici_self) fun _ ht ↦ (B.gamma_pos ht.le).ne'))

private theorem continuousOn_wronskian {ϕ ϕPlus : ℝ → ℂ} (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0))
    (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Ioi 0)) : ContinuousOn (wronskian ϕ ϕPlus) (Ioi 0) := by
  rw [show wronskian ϕ ϕPlus = fun s ↦ ϕ s * deriv ϕPlus s - deriv ϕ s * ϕPlus s from
    funext (wronskian_def ϕ ϕPlus)]
  exact (hϕ.continuousOn.mul (hϕPlus.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)).sub
    ((hϕ.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mul hϕPlus.continuousOn)

private theorem continuousOn_inv_wronskian_frakF_sq (ω : ℝ) {ϕ ϕPlus : ℝ → ℂ}
    (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Ioi 0))
    (hF0 : ∀ s > 0, B.F0 ω s ≠ 0) (hW : ∀ s > 0, wronskian ϕ ϕPlus s ≠ 0) :
    ContinuousOn (fun s ↦ (wronskian ϕ ϕPlus s * B.frakF ω s * (s : ℂ) ^ 2)⁻¹) (Ioi 0) := by
  intro s hs; refine ContinuousAt.continuousWithinAt ?_
  have hW_a := (continuousOn_wronskian hϕ hϕPlus).continuousAt (Ioi_mem_nhds hs)
  have hc0_a := (B.contDiffOn_c0_sq.continuousOn.mono Ioi_subset_Ici_self).continuousAt
    (Ioi_mem_nhds hs)
  have hρ_a := (B.contDiff_rho0.continuousOn.mono Ioi_subset_Ici_self).continuousAt
    (Ioi_mem_nhds hs)
  have hF0_a := (B.contDiffAt_F0 ω hs).continuousAt
  have hne : wronskian ϕ ϕPlus s * (((B.c0 s ^ 2 * B.rho0 s : ℝ) : ℂ) * B.F0 ω s) * (s : ℂ) ^ 2 ≠
      0 := mul_ne_zero (mul_ne_zero (hW s hs) (mul_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero
    (pow_ne_zero 2 (B.c0_pos s hs.le).ne') (B.rho0_pos s hs.le).ne')) (hF0 s hs)))
    (pow_ne_zero 2 (ofReal_ne_zero.mpr hs.ne'))
  simp only [B.frakF_def]; fun_prop (disch := assumption)

/-- Factorization of $G_\ell^{\mathrm{PB}}(r, s)$ via $\mathfrak{p}(s) / s^2$. -/
theorem greenPB_eq_from_frakP (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r : ℝ) {s : ℝ}
    (hFell : B.Fell ω ℓ s ≠ 0) :
    B.greenPB ω ℓ ϕ ϕPlus r s = (((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) / B.Fell ω ℓ s) *
      (auxT ϕ ϕPlus s r + auxG ϕ ϕPlus r s * ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ)
        ) * (B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) := by
  rw [B.greenPB_def, B.frakP_def]
  rcases eq_or_ne (wronskian ϕ ϕPlus s * B.frakF ω s) 0 with hWF | hWF; · simp [hWF]
  rcases eq_or_ne ((s : ℂ) ^ 2) 0 with hs | hs; · simp [hs]
  field_simp [hFell, hWF, hs]

/-- Factorization of $G_\ell^{\mathrm{BP}}(r, s)$ via $\mathfrak{p}(r) / r^2$. -/
theorem greenBP_eq_from_frakP_left (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) {r : ℝ} (s : ℝ)
    (hFell : B.Fell ω ℓ r ≠ 0) :
    B.greenBP ω ℓ ϕ ϕPlus r s = (((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) / B.Fell ω ℓ r) *
      (auxT ϕ ϕPlus r s + auxG ϕ ϕPlus r s * ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ)
        ) * (B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2) := by
  rw [← B.greenPB_eq_greenBP_swap, B.greenPB_eq_from_frakP ω ℓ ϕ ϕPlus s hFell, auxG_symm]

/-- Symmetric factorization of $G_\ell^{\mathrm{BBreg}}(r, s)$ via $\mathfrak{p}(s) / s^2$. -/
theorem greenBBreg_eq_from_frakP (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r : ℝ) {s : ℝ}
    (hFell : B.Fell ω ℓ s ≠ 0) :
    B.greenBBreg ω ℓ ϕ ϕPlus r s = -(((ℓ * (ℓ + 1) : ℕ) : ℂ) / (B.Fell ω ℓ r * B.Fell ω ℓ s)) *
      (auxQ ϕ ϕPlus r s + ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ) * auxT ϕ ϕPlus r s +
        ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) * auxT ϕ ϕPlus s r +
        ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
          ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ) * auxG ϕ ϕPlus r s) *
      (B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) := by
  rw [B.greenBBreg_def, B.frakP_def]
  rcases eq_or_ne (wronskian ϕ ϕPlus s * B.frakF ω s) 0 with hWF | hWF; · simp [hWF]
  rcases eq_or_ne ((s : ℂ) ^ 2) 0 with hs | hs; · simp [hs]
  rcases eq_or_ne (B.Fell ω ℓ r) 0 with hFr | hFr; · simp [hFr]
  field_simp [hFell, hFr, hWF, hs]

/-- Local integrability on $(0, \infty)$ of $s \mapsto G_\ell^{\mathrm{BBreg}}(r, s)$. -/
theorem locallyIntegrableOn_greenBBreg_right (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} (r : ℝ)
    (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Ioi 0))
    (hF0 : ∀ s > 0, B.F0 ω s ≠ 0) (hW : ∀ s > 0, wronskian ϕ ϕPlus s ≠ 0) :
    LocallyIntegrableOn (fun s ↦ B.greenBBreg ω ℓ ϕ ϕPlus r s) Ioi0 volume := by
  let w : ℝ → ℂ := fun t ↦ ((2 - t * invScaleHeight B.p0 t / B.gamma t : ℝ) : ℂ)
  rw [show (fun s ↦ B.greenBBreg ω ℓ ϕ ϕPlus r s) = fun s ↦
    (-(((ℓ * (ℓ + 1) : ℕ) : ℂ) / B.Fell ω ℓ r) *
      (wronskian ϕ ϕPlus s * B.frakF ω s * (s : ℂ) ^ 2)⁻¹) *
      (auxQ ϕ ϕPlus r s + w s * auxT ϕ ϕPlus r s +
        w r * auxT ϕ ϕPlus s r + w r * w s * auxG ϕ ϕPlus r s) by
    ext s; rw [B.greenBBreg_def, div_eq_mul_inv]; ring]
  exact liOn_mul_cont
    (continuousOn_const.mul (B.continuousOn_inv_wronskian_frakF_sq ω hϕ hϕPlus hF0 hW))
    ((((liOn_auxQ_right r hϕ hϕPlus).add (liOn_mul_cont B.continuousOn_two_sub_scale
      (liOn_auxT_right r hϕ.continuousOn hϕPlus.continuousOn))).add (liOn_mul_cont
      (continuousOn_const (c := w r)) (liOn_auxT_left r hϕ hϕPlus))).add (liOn_mul_cont
      ((continuousOn_const (c := w r)).fun_mul B.continuousOn_two_sub_scale)
      (liOn_auxG_right r hϕ.continuousOn hϕPlus.continuousOn)))

/-- Multiplying $G_\ell^{\mathrm{BB}}(r, \cdot)$ on $(0, \infty)$ by $s \mapsto s^2$ yields
$s^2 G_\ell^{\mathrm{BBreg}}(r, s) - \frac{r^2}{\mathfrak{F}(r)} \delta_r$. -/
theorem smulLeftCLM_sq_greenBBDist (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} (r : ℝ)
    (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Ioi 0))
    (hF0 : ∀ s > 0, B.F0 ω s ≠ 0) (hW : ∀ s > 0, wronskian ϕ ϕPlus s ≠ 0) :
    Distribution.smulLeftCLM (Ω := Ioi0) (F := ℂ) (contDiff_id.pow 2)
        (B.greenBBDist ω ℓ ϕ ϕPlus r) =
      Distribution.ofFun Ioi0 (fun s : ℝ ↦ (s : ℂ) ^ 2 * B.greenBBreg ω ℓ ϕ ϕPlus r s) volume ⊤ -
        ((r : ℂ) ^ 2 / B.frakF ω r) • diracIoi r := by
  have hli := B.locallyIntegrableOn_greenBBreg_right ω ℓ r hϕ hϕPlus hF0 hW
  have hli2 : LocallyIntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ 2 * B.greenBBreg ω ℓ ϕ ϕPlus r s)
      Ioi0 volume := liOn_mul_cont (Complex.ofRealCLM.continuous.continuousOn.pow 2) hli
  ext φ; rw [B.greenBBDist_def, map_sub, sub_apply, sub_apply, Distribution.smulLeftCLM_apply,
    Distribution.ofFun_apply hli, Distribution.ofFun_apply hli2]
  simp only [Distribution.smulLeftCLM_apply, smul_apply, diracIoi_apply,
    TestFunction.smulLeftCLM_apply, id_eq, real_smul, smul_eq_mul, ofReal_mul, ofReal_pow]
  exact congrArg₂ _ (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)) (by ring)

/-- Pairing $G_\ell^{\mathrm{BB}}(r, \cdot)$ with $s \mapsto s^2 g(s)$ produces
$\int (g(s) s^2) G_\ell^{\mathrm{BBreg}}(r, s)\,\mathrm{d}s - \frac{r^2}{\mathfrak{F}(r)} g(r)$. -/
theorem complexPairing_greenBBDist_mul_sq (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} (r : ℝ)
    (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Ioi 0))
    (hF0 : ∀ s > 0, B.F0 ω s ≠ 0) (hW : ∀ s > 0, wronskian ϕ ϕPlus s ≠ 0) (g : 𝓓(Ioi0, ℂ)) :
    (B.greenBBDist ω ℓ ϕ ϕPlus r).complexPairing (TestFunction.smulLeftCLM (contDiff_id.pow 2) g) =
      (∫ s, (g s * (s : ℂ) ^ 2) * B.greenBBreg ω ℓ ϕ ϕPlus r s) -
        ((r : ℂ) ^ 2 / B.frakF ω r) * g r := by
  have hli := B.locallyIntegrableOn_greenBBreg_right ω ℓ r hϕ hϕPlus hF0 hW
  rw [B.greenBBDist_def, sub_eq_add_neg, Distribution.complexPairing_add, ← neg_smul,
    Distribution.complexPairing_smul, Distribution.complexPairing_ofFun hli,
    complexPairing_diracIoi, show (∫ s, TestFunction.smulLeftCLM (contDiff_id.pow 2) g s *
      B.greenBBreg ω ℓ ϕ ϕPlus r s) = ∫ s, (g s * (s : ℂ) ^ 2) * B.greenBBreg ω ℓ ϕ ϕPlus r s from
      integral_congr_ae (ae_of_all _ fun _ ↦ by
        simp only [TestFunction.smulLeftCLM_apply, id_eq, real_smul, ofReal_pow]; ring),
    TestFunction.smulLeftCLM_apply]
  simp only [id_eq, real_smul, ofReal_pow]; ring

private theorem eulerDeriv_greenPP_left_of_ne (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {r s : ℝ}
    (hr : 0 < r) (hne : r ≠ s) (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0))
    (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Ioi 0)) (hF0 : B.F0 ω s ≠ 0) (hFell : B.Fell ω ℓ s ≠ 0) :
    (r : ℂ) * deriv (fun t ↦ B.greenPP ω ℓ ϕ ϕPlus t s) r =
      -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) * auxT ϕ ϕPlus r s := by
  rw [eulerDeriv_glued_of_ne (c₁ := -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) * ϕPlus s)
    (c₂ := -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) * ϕ s) hr hne hϕ hϕPlus fun t _ _ ↦ by
      rw [B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus t hF0 hFell, auxG_def]; ring, auxT_def]; ring

/-- Exact Dirac jump cancellation reducing the mixed-derivative and background jumps in
$G_\ell^{\mathrm{BB}}$ to $-1 / \mathfrak{F}(r)$. -/
theorem greenBB_dirac_coeff_eq (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hF0 : B.F0 ω r ≠ 0) (hFell : B.Fell ω ℓ r ≠ 0) (hW : wronskian ϕ ϕPlus r ≠ 0) :
    (((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.frakP ω ℓ ϕ ϕPlus r * wronskian ϕ ϕPlus r) /
        (B.Fell ω ℓ r * B.Fell ω ℓ r) -
      1 / (B.Fell ω ℓ r * ((B.gamma r * B.p0 r : ℝ) : ℂ)) = -(1 / B.frakF ω r) := by
  have hgp : ((B.gamma r * B.p0 r : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_ne_zero (B.gamma_pos hr).ne' (B.p0_pos r hr).ne')
  rw [B.frakP_def, B.frakF_eq_gamma_p0_mul_F0 ω hr]
  have hsub : ((ℓ * (ℓ + 1) : ℕ) : ℂ) - B.F0 ω r = -B.Fell ω ℓ r := by rw [B.Fell_eq_F0_sub]; ring
  field_simp [hF0, hFell, hW, hgp]; linear_combination hsub

/-- Pointwise off-diagonal radial Euler operator formula expressing
$G_\ell^{\mathrm{BBreg}}(r, s)$ in terms of $G_\ell^{\mathrm{PB}}(\cdot, s)$ for $r \ne s$. -/
theorem greenBBreg_eq_from_greenPB_of_ne (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ}
    (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Ioi 0))
    {r s : ℝ} (hr : 0 < r) (hne : r ≠ s) (hFell : B.Fell ω ℓ s ≠ 0) :
    B.greenBBreg ω ℓ ϕ ϕPlus r s =
      -(((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) / B.Fell ω ℓ r) *
        ((r : ℂ) * deriv (fun u ↦ B.greenPB ω ℓ ϕ ϕPlus u s) r +
          B.greenPB ω ℓ ϕ ϕPlus r s * ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ)) := by
  let sqL : ℂ := ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ)
  have hsqL : ((ℓ * (ℓ + 1) : ℕ) : ℂ) = sqL * sqL := by
    dsimp only [sqL]; rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]
  let w : ℝ → ℂ := fun t ↦ ((2 - t * invScaleHeight B.p0 t / B.gamma t : ℝ) : ℂ)
  rw [eulerDeriv_glued_of_ne
      (c₁ := (sqL / B.Fell ω ℓ s) * ((s : ℂ) * deriv ϕPlus s + ϕPlus s * w s) *
        (B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2))
      (c₂ := (sqL / B.Fell ω ℓ s) * ((s : ℂ) * deriv ϕ s + ϕ s * w s) *
        (B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2)) hr hne hϕ hϕPlus fun u _ _ ↦ by
      rw [B.greenPB_eq_from_frakP ω ℓ ϕ ϕPlus u hFell, auxT_swap, auxG_def]; dsimp only [sqL, w]
      ring, B.greenPB_eq_from_frakP ω ℓ ϕ ϕPlus r hFell,
    B.greenBBreg_eq_from_frakP ω ℓ ϕ ϕPlus r hFell, auxQ_def, auxT_def, auxT_swap, auxG_def, hsqL]
  dsimp only [sqL, w]; simp only [div_eq_mul_inv, mul_inv]; ring

private theorem contDiffOn_modalRhs_quot (ω : ℝ) (ℓ : ℕ) (g : 𝓓(Ioi0, ℂ))
    (hFell : ∀ s > 0, B.Fell ω ℓ s ≠ 0) : ContDiffOn ℝ 2
      (fun t : ℝ ↦ (t : ℂ) ^ 2 * g t / (B.Fell ω ℓ t * ((B.gamma t * B.p0 t : ℝ) : ℂ)))
      (Ioi 0) := by
  have hgp : ContDiffOn ℝ 2 (fun t : ℝ ↦ ((B.gamma t * B.p0 t : ℝ) : ℂ)) (Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((B.contDiff_gamma.mono Ioi_subset_Ici_self).mul
      ((B.contDiff_p0.of_le (by norm_num)).mono Ioi_subset_Ici_self))
  have hnum : ContDiffOn ℝ 2 (fun t : ℝ ↦ (t : ℂ) ^ 2 * g t) (Ioi 0) :=
    (Complex.ofRealCLM.contDiff.contDiffOn.pow 2).mul ((g.contDiff.of_le (by simp)).contDiffOn)
  intro t ht
  have hden_ne : B.Fell ω ℓ t * ((B.gamma t * B.p0 t : ℝ) : ℂ) ≠ 0 := mul_ne_zero (hFell t ht)
    (ofReal_ne_zero.mpr (mul_ne_zero (B.gamma_pos ht.le).ne' (B.p0_pos t ht.le).ne'))
  have hinv : ContDiffAt ℝ 2 (fun x ↦ (B.Fell ω ℓ x * ((B.gamma x * B.p0 x : ℝ) : ℂ))⁻¹) t :=
    ((contDiffAt_inv (𝕜 := ℂ) hden_ne).restrict_scalars ℝ).comp t
      ((B.contDiffAt_Fell ω ℓ ht).mul (hgp.contDiffAt (Ioi_mem_nhds ht)))
  simpa only [div_eq_mul_inv] using ((hnum.contDiffAt (Ioi_mem_nhds ht)).mul hinv).contDiffWithinAt

private theorem continuousOn_modalRhs (ω : ℝ) (ℓ : ℕ) (f g : 𝓓(Ioi0, ℂ))
    (hFell : ∀ s > 0, B.Fell ω ℓ s ≠ 0) : ContinuousOn (B.modalRhs ω ℓ f g) (Ioi 0) := by
  intro t ht; refine ContinuousAt.continuousWithinAt ?_
  have hp := (B.contDiff_p0.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).mono Ioi_subset_Ici_self
  have hγ := (B.contDiff_gamma.continuousOn.mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds ht)
  have hsh1 := (continuousOn_invScaleHeight hp fun s hs ↦ (B.p0_pos s hs.le).ne').continuousAt
    (Ioi_mem_nhds ht)
  have hsh2 := (continuousOn_invScaleHeight ((B.contDiff_gamma.mono Ioi_subset_Ici_self).mul hp)
    fun s hs ↦ mul_ne_zero (B.gamma_pos hs.le).ne' (B.p0_pos s hs.le).ne').continuousAt
    (Ioi_mem_nhds ht)
  have hFc := (B.contDiffAt_Fell ω ℓ ht).continuousAt
  have hd := ((B.contDiffOn_modalRhs_quot ω ℓ g hFell).continuousOn_deriv_of_isOpen isOpen_Ioi
    (by norm_num)).continuousAt (Ioi_mem_nhds ht)
  have hp_c := hp.continuousOn.continuousAt (Ioi_mem_nhds ht)
  have hf_c := f.continuous.continuousAt (x := t); have hg_c := g.continuous.continuousAt (x := t)
  have hne1 : (B.gamma t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (B.gamma_pos ht.le).ne'
  have hne4 : ((B.gamma t * B.p0 t : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_ne_zero (B.gamma_pos ht.le).ne' (B.p0_pos t ht.le).ne')
  have hne2 := mul_ne_zero (hFell t ht) hne4; have hne3 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  rw [funext (B.modalRhs_def ω ℓ f g)]; fun_prop (disch := assumption)

private theorem modalRhs_eq_zero_of_notMem (ω : ℝ) (ℓ : ℕ) {f g : 𝓓(Ioi0, ℂ)} {s : ℝ}
    (hf : f s = 0) (hg : g s = 0) (hg_ev : ∀ᶠ t in nhds s, g t = 0) :
    B.modalRhs ω ℓ f g s = 0 := by
  have hev : (fun t : ℝ ↦ (t : ℂ) ^ 2 * g t /
      (B.Fell ω ℓ t * ((B.gamma t * B.p0 t : ℝ) : ℂ))) =ᶠ[nhds s] 0 :=
    hg_ev.mono fun t ht ↦ by simp [ht]
  rw [B.modalRhs_def, hf, hg, hev.deriv_eq]; simp

section HomogeneousGreen

variable (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ}
  (hϕ : ContDiffOn ℝ 2 ϕ (Ioi 0)) (hϕPlus : ContDiffOn ℝ 2 ϕPlus (Ioi 0))
  (hodeϕ : ∀ t > 0, B.Lorigin ω ℓ ϕ t = 0) (hodeϕPlus : ∀ t > 0, B.Lorigin ω ℓ ϕPlus t = 0)
  (hF0 : ∀ t > 0, B.F0 ω t ≠ 0) (hFell : ∀ t > 0, B.Fell ω ℓ t ≠ 0)
  (hW : ∀ t > 0, wronskian ϕ ϕPlus t ≠ 0)
include hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW

private theorem frakP_const {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2 = B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2 :=
  B.frakP_div_sq_eq ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs

/-- Factorization of $G_\ell^{\mathrm{BP}}(r, s)$ via $\mathfrak{p}(s) / s^2$. -/
theorem greenBP_eq_from_frakP {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    B.greenBP ω ℓ ϕ ϕPlus r s = (((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) / B.Fell ω ℓ r) *
      (auxT ϕ ϕPlus r s + auxG ϕ ϕPlus r s * ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ)
        ) * (B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) := by
  rw [B.greenBP_eq_from_frakP_left ω ℓ ϕ ϕPlus s (hFell r hr),
    B.frakP_const ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs]

/-- Reciprocity symmetry $G_\ell^{\mathrm{PP}}(r, s) = G_\ell^{\mathrm{PP}}(s, r)$ on
$(0, \infty)^2$. -/
theorem greenPP_symm {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    B.greenPP ω ℓ ϕ ϕPlus r s = B.greenPP ω ℓ ϕ ϕPlus s r := by
  rw [B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus r (hF0 s hs) (hFell s hs),
    B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus s (hF0 r hr) (hFell r hr), auxG_symm ϕ ϕPlus r s,
    B.frakP_const ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs]

/-- Reciprocity symmetry $G_\ell^{\mathrm{BBreg}}(r, s) = G_\ell^{\mathrm{BBreg}}(s, r)$ on
$(0, \infty)^2$. -/
theorem greenBBreg_symm {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    B.greenBBreg ω ℓ ϕ ϕPlus r s = B.greenBBreg ω ℓ ϕ ϕPlus s r := by
  rw [B.greenBBreg_eq_from_frakP ω ℓ ϕ ϕPlus r (hFell s hs),
    B.greenBBreg_eq_from_frakP ω ℓ ϕ ϕPlus s (hFell r hr), auxQ_symm ϕ ϕPlus r s,
    auxG_symm ϕ ϕPlus r s, B.frakP_const ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs]; ring

private theorem eulerDeriv_greenPP_right_of_ne {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    (s : ℂ) * deriv (fun t ↦ B.greenPP ω ℓ ϕ ϕPlus r t) s =
      -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) * auxT ϕ ϕPlus s r := by
  have hev : (fun t ↦ B.greenPP ω ℓ ϕ ϕPlus r t) =ᶠ[nhds s] fun t ↦ B.greenPP ω ℓ ϕ ϕPlus t r := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact B.greenPP_symm ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr ht
  rw [hev.deriv_eq, B.eulerDeriv_greenPP_left_of_ne ω ℓ hs hne.symm
      (hϕ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
      (hϕPlus.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) (hF0 r hr) (hFell r hr),
    B.frakP_const ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs]

/-- Pointwise off-diagonal radial Euler operator formula for $G_\ell^{\mathrm{PB}}(r, s)$. -/
theorem greenPB_eq_from_greenPP_of_ne {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    B.greenPB ω ℓ ϕ ϕPlus r s =
      -(((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) / B.Fell ω ℓ s) *
        ((s : ℂ) * deriv (fun t ↦ B.greenPP ω ℓ ϕ ϕPlus r t) s +
          B.greenPP ω ℓ ϕ ϕPlus r s * ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ)) := by
  rw [B.greenPB_eq_from_frakP ω ℓ ϕ ϕPlus r (hFell s hs),
    B.eulerDeriv_greenPP_right_of_ne ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs hne,
    B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus r (hF0 s hs) (hFell s hs)]; ring

/-- Pointwise off-diagonal radial Euler operator formula for $G_\ell^{\mathrm{BP}}(r, s)$. -/
theorem greenBP_eq_from_greenPP_of_ne {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    B.greenBP ω ℓ ϕ ϕPlus r s =
      -(((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) / B.Fell ω ℓ r) *
        ((r : ℂ) * deriv (fun t ↦ B.greenPP ω ℓ ϕ ϕPlus t s) r +
          B.greenPP ω ℓ ϕ ϕPlus r s * ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ)) := by
  rw [B.greenBP_eq_from_frakP ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs,
    B.eulerDeriv_greenPP_left_of_ne ω ℓ hr hne (hϕ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
      (hϕPlus.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) (hF0 s hs) (hFell s hs),
    B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus r (hF0 s hs) (hFell s hs)]; ring

/-- Distributional radial Euler operator identity in $\mathcal{D}'((0, \infty), \mathbb{C})$
(variable $s$ for fixed $r > 0$) relating $\mathsf{F}_\ell(s) G_\ell^{\mathrm{PB}}(r, s)$ to
$G_\ell^{\mathrm{PP}}(r, \cdot)$. -/
theorem greenPB_dist_eq_from_greenPP {r : ℝ} (hr : 0 < r) :
    Distribution.ofFun Ioi0 (fun s ↦ B.Fell ω ℓ s * B.greenPB ω ℓ ϕ ϕPlus r s) volume ⊤ =
      -((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) •
        (eulerDerivDist (Distribution.ofFun Ioi0 (fun s ↦ B.greenPP ω ℓ ϕ ϕPlus r s) volume ⊤) +
          Distribution.ofFun Ioi0 (fun s ↦ ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ) *
            B.greenPP ω ℓ ϕ ϕPlus r s) volume ⊤) := by
  have hϕ1 : ContDiffOn ℝ 1 ϕ (Ioi 0) := hϕ.of_le (by norm_num)
  have hϕP1 : ContDiffOn ℝ 1 ϕPlus (Ioi 0) := hϕPlus.of_le (by norm_num)
  let w : ℝ → ℂ := fun t ↦ ((2 - t * invScaleHeight B.p0 t / B.gamma t : ℝ) : ℂ)
  let cP : ℂ := B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2
  change _ = _ • (_ + Distribution.ofFun Ioi0 (fun s ↦ w s * B.greenPP ω ℓ ϕ ϕPlus r s) volume ⊤)
  rw [ofFun_Ioi0_congr r (g := fun s ↦ (((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) * cP) *
        (auxT ϕ ϕPlus s r + w s * auxG ϕ ϕPlus r s)) (fun s hs _ ↦ by
      dsimp only [w, cP]; rw [B.greenPB_eq_from_frakP ω ℓ ϕ ϕPlus r (hFell s hs),
        B.frakP_const ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs]; field_simp [hFell s hs]),
    ofFun_Ioi0_const_mul, ofFun_Ioi0_add (liOn_auxT_left r hϕ1 hϕP1) (liOn_mul_cont
      B.continuousOn_two_sub_scale (liOn_auxG_right r hϕ1.continuousOn hϕP1.continuousOn)),
    B.eulerDerivDist_greenPP_right ω ℓ hr hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW,
    ofFun_Ioi0_congr r (f := fun s ↦ w s * B.greenPP ω ℓ ϕ ϕPlus r s)
      (g := fun s ↦ -cP * (w s * auxG ϕ ϕPlus r s)) (fun s hs _ ↦ by
        dsimp only [w, cP]; rw [B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus r (hF0 s hs) (hFell s hs),
          B.frakP_const ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs]; ring),
    ofFun_Ioi0_const_mul, ← smul_add, smul_smul]; congr 1; dsimp only [cP]; ring

/-- Distributional radial Euler operator identity in $\mathcal{D}'((0, \infty), \mathbb{C})$
(variable $r$ for fixed $s > 0$) relating $\mathsf{F}_\ell(r) G_\ell^{\mathrm{BP}}(r, s)$ to
$G_\ell^{\mathrm{PP}}(\cdot, s)$. -/
theorem greenBP_dist_eq_from_greenPP {s : ℝ} (hs : 0 < s) :
    Distribution.ofFun Ioi0 (fun r ↦ B.Fell ω ℓ r * B.greenBP ω ℓ ϕ ϕPlus r s) volume ⊤ =
      -((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) •
        (eulerDerivDist (Distribution.ofFun Ioi0 (fun r ↦ B.greenPP ω ℓ ϕ ϕPlus r s) volume ⊤) +
          Distribution.ofFun Ioi0 (fun r ↦ ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
            B.greenPP ω ℓ ϕ ϕPlus r s) volume ⊤) := by
  have hsymm := fun (r : ℝ) (hr : 0 < r) ↦
    B.greenPP_symm ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs
  rw [show (fun r ↦ B.Fell ω ℓ r * B.greenBP ω ℓ ϕ ϕPlus r s) =
      fun r ↦ B.Fell ω ℓ r * B.greenPB ω ℓ ϕ ϕPlus s r from
      funext fun r ↦ by rw [B.greenPB_eq_greenBP_swap],
    ofFun_Ioi0_congr s (f := fun r ↦ B.greenPP ω ℓ ϕ ϕPlus r s)
      (g := fun r ↦ B.greenPP ω ℓ ϕ ϕPlus s r) (fun r hr _ ↦ hsymm r hr),
    ofFun_Ioi0_congr s (f := fun r ↦ ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
        B.greenPP ω ℓ ϕ ϕPlus r s)
      (g := fun r ↦ ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
        B.greenPP ω ℓ ϕ ϕPlus s r) (fun r hr _ ↦ by rw [hsymm r hr])]
  exact B.greenPB_dist_eq_from_greenPP ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hs

/-- Distributional mixed-Euler-derivative representation of $G_\ell^{\mathrm{BB}}$ in
$\mathcal{D}'((0, \infty), \mathbb{C})$ (variable $s$ for fixed $r > 0$). -/
theorem greenBBDist_eq_from_greenPP {r : ℝ} (hr : 0 < r) :
    Distribution.ofFun Ioi0 (fun s ↦ B.Fell ω ℓ s * B.greenBBreg ω ℓ ϕ ϕPlus r s) volume ⊤ -
        (B.Fell ω ℓ r / B.frakF ω r) • diracIoi r =
      (((ℓ * (ℓ + 1) : ℕ) : ℂ) / B.Fell ω ℓ r) •
        (eulerDerivDist (Distribution.ofFun Ioi0
            (fun s ↦ (r : ℂ) * deriv (fun t ↦ B.greenPP ω ℓ ϕ ϕPlus t s) r) volume ⊤) +
          Distribution.ofFun Ioi0 (fun s ↦ ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ) *
            ((r : ℂ) * deriv (fun t ↦ B.greenPP ω ℓ ϕ ϕPlus t s) r)) volume ⊤ +
          ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) •
            eulerDerivDist (Distribution.ofFun Ioi0 (fun s ↦ B.greenPP ω ℓ ϕ ϕPlus r s) volume ⊤) +
          Distribution.ofFun Ioi0 (fun s ↦ ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
            ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ) *
            B.greenPP ω ℓ ϕ ϕPlus r s) volume ⊤) -
        (1 / ((B.gamma r * B.p0 r : ℝ) : ℂ)) • diracIoi r := by
  have hϕ1 : ContDiffOn ℝ 1 ϕ (Ioi 0) := hϕ.of_le (by norm_num)
  have hϕP1 : ContDiffOn ℝ 1 ϕPlus (Ioi 0) := hϕPlus.of_le (by norm_num)
  have hP {r s : ℝ} :=
    B.frakP_div_sq_eq ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW (r := r) (s := s)
  let w : ℝ → ℂ := fun t ↦ ((2 - t * invScaleHeight B.p0 t / B.gamma t : ℝ) : ℂ)
  let cP : ℂ := B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2
  have hliQ := liOn_auxQ_right r hϕ1 hϕP1
  have hliTr : LocallyIntegrableOn (fun s ↦ w s * auxT ϕ ϕPlus r s) Ioi0 volume :=
    liOn_mul_cont B.continuousOn_two_sub_scale
      (liOn_auxT_right r hϕ1.continuousOn hϕP1.continuousOn)
  have hliTs : LocallyIntegrableOn (fun s ↦ w r * auxT ϕ ϕPlus s r) Ioi0 volume :=
    liOn_mul_cont (continuousOn_const (c := w r)) (liOn_auxT_left r hϕ1 hϕP1)
  have hliG : LocallyIntegrableOn (fun s ↦ w r * w s * auxG ϕ ϕPlus r s) Ioi0 volume :=
    liOn_mul_cont ((continuousOn_const (c := w r)).fun_mul B.continuousOn_two_sub_scale)
      (liOn_auxG_right r hϕ1.continuousOn hϕP1.continuousOn)
  have hliQT : LocallyIntegrableOn (fun s ↦ auxQ ϕ ϕPlus r s + w s * auxT ϕ ϕPlus r s) Ioi0
      volume := hliQ.add hliTr
  have hliQTT : LocallyIntegrableOn
      (fun s ↦ auxQ ϕ ϕPlus r s + w s * auxT ϕ ϕPlus r s + w r * auxT ϕ ϕPlus s r) Ioi0
      volume := hliQT.add hliTs
  change _ = _ • (_ + Distribution.ofFun Ioi0
      (fun s ↦ w s * ((r : ℂ) * deriv (fun t ↦ B.greenPP ω ℓ ϕ ϕPlus t s) r)) volume ⊤ +
    w r • _ + Distribution.ofFun Ioi0 (fun s ↦ w r * w s * B.greenPP ω ℓ ϕ ϕPlus r s) volume ⊤) - _
  rw [ofFun_Ioi0_congr r (g := fun s ↦ (-(((ℓ * (ℓ + 1) : ℕ) : ℂ) / B.Fell ω ℓ r) * cP) *
        (auxQ ϕ ϕPlus r s + w s * auxT ϕ ϕPlus r s + w r * auxT ϕ ϕPlus s r +
          w r * w s * auxG ϕ ϕPlus r s)) (fun s hs _ ↦ by
      dsimp only [w, cP]; rw [B.greenBBreg_eq_from_frakP ω ℓ ϕ ϕPlus r (hFell s hs), hP hr hs]
      field_simp [hFell s hs, hFell r hr]),
    ofFun_Ioi0_const_mul, ofFun_Ioi0_add hliQTT hliG, ofFun_Ioi0_add hliQT hliTs,
    ofFun_Ioi0_add hliQ hliTr,
    ofFun_Ioi0_congr r (f := fun s ↦ (r : ℂ) * deriv (fun t ↦ B.greenPP ω ℓ ϕ ϕPlus t s) r)
      (g := fun s ↦ -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) * auxT ϕ ϕPlus r s)
      (fun s hs hne ↦ B.eulerDeriv_greenPP_left_of_ne ω ℓ hr hne hϕ1 hϕP1 (hF0 s hs) (hFell s hs)),
    B.mixed_eulerDerivDist_greenPP_of_s ω ℓ hr hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW,
    ofFun_Ioi0_congr r
      (f := fun s ↦ w s * ((r : ℂ) * deriv (fun t ↦ B.greenPP ω ℓ ϕ ϕPlus t s) r))
      (g := fun s ↦ -cP * (w s * auxT ϕ ϕPlus r s)) (fun s hs hne ↦ by
        dsimp only [w, cP]
        rw [B.eulerDeriv_greenPP_left_of_ne ω ℓ hr hne hϕ1 hϕP1 (hF0 s hs) (hFell s hs), hP hr hs]
        ring),
    ofFun_Ioi0_const_mul,
    B.eulerDerivDist_greenPP_right ω ℓ hr hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW,
    ofFun_Ioi0_congr r (f := fun s ↦ w r * w s * B.greenPP ω ℓ ϕ ϕPlus r s)
      (g := fun s ↦ -cP * (w r * w s * auxG ϕ ϕPlus r s)) (fun s hs _ ↦ by
        dsimp only [w, cP]; rw [B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus r (hF0 s hs) (hFell s hs),
          hP hr hs]; ring), ofFun_Ioi0_const_mul, ofFun_Ioi0_const_mul]
  have hdirac_c : (((ℓ * (ℓ + 1) : ℕ) : ℂ) / B.Fell ω ℓ r) *
      (cP * ((r : ℂ) ^ 2 * wronskian ϕ ϕPlus r)) - 1 / ((B.gamma r * B.p0 r : ℝ) : ℂ) =
      -(B.Fell ω ℓ r / B.frakF ω r) := by
    rw [show cP * ((r : ℂ) ^ 2 * wronskian ϕ ϕPlus r) = B.frakP ω ℓ ϕ ϕPlus r *
      wronskian ϕ ϕPlus r by dsimp only [cP]; field_simp [ofReal_ne_zero.mpr hr.ne']]
    calc _ = B.Fell ω ℓ r * ((((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.frakP ω ℓ ϕ ϕPlus r *
          wronskian ϕ ϕPlus r) / (B.Fell ω ℓ r * B.Fell ω ℓ r) -
          1 / (B.Fell ω ℓ r * ((B.gamma r * B.p0 r : ℝ) : ℂ))) := by field_simp [hFell r hr]
      _ = -(B.Fell ω ℓ r / B.frakF ω r) := by
          rw [B.greenBB_dirac_coeff_eq ω ℓ hr.le (hF0 r hr) (hFell r hr) (hW r hr)]; ring
  ext φ; simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
  dsimp only [cP] at hdirac_c ⊢; linear_combination -(hdirac_c * diracIoi r φ)

/-- Pointwise off-diagonal mixed-Euler-derivative formula for $G_\ell^{\mathrm{BBreg}}(r, s)$. -/
theorem greenBBreg_eq_from_greenPP_of_ne {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    B.greenBBreg ω ℓ ϕ ϕPlus r s = (((ℓ * (ℓ + 1) : ℕ) : ℂ) / (B.Fell ω ℓ r * B.Fell ω ℓ s)) *
      ((s : ℂ) * deriv (fun v ↦ (r : ℂ) * deriv (fun u ↦ B.greenPP ω ℓ ϕ ϕPlus u v) r) s +
        ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ) *
          ((r : ℂ) * deriv (fun u ↦ B.greenPP ω ℓ ϕ ϕPlus u s) r) +
        ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
          ((s : ℂ) * deriv (fun v ↦ B.greenPP ω ℓ ϕ ϕPlus r v) s) +
        B.greenPP ω ℓ ϕ ϕPlus r s * ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
          ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ)) := by
  have hϕ1 : ContDiffOn ℝ 1 ϕ (Ioi 0) := hϕ.of_le (by norm_num)
  have hϕP1 : ContDiffOn ℝ 1 ϕPlus (Ioi 0) := hϕPlus.of_le (by norm_num)
  have hm_eq : (s : ℂ) * deriv (fun v ↦ (r : ℂ) * deriv (fun u ↦ B.greenPP ω ℓ ϕ ϕPlus u v) r) s =
      -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) * auxQ ϕ ϕPlus r s := by
    rw [eulerDeriv_glued_of_ne
      (c₁ := -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) * ((r : ℂ) * deriv ϕPlus r))
      (c₂ := -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) * ((r : ℂ) * deriv ϕ r))
      hs hne.symm hϕ1 hϕP1 fun v hv0 hvn ↦ by
        rw [B.eulerDeriv_greenPP_left_of_ne ω ℓ hr hvn.symm hϕ1 hϕP1 (hF0 v hv0) (hFell v hv0),
          B.frakP_const ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hs hv0, auxT_def]; ring,
      auxQ_def]; ring
  rw [B.greenBBreg_eq_from_frakP ω ℓ ϕ ϕPlus r (hFell s hs), hm_eq,
    B.eulerDeriv_greenPP_left_of_ne ω ℓ hr hne hϕ1 hϕP1 (hF0 s hs) (hFell s hs),
    B.eulerDeriv_greenPP_right_of_ne ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs hne,
    B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus r (hF0 s hs) (hFell s hs)]; ring

/-- Modal radial integral representation expressing $\int G_\ell^+(r, s) \mathfrak{f}_\ell^m(s)\,
\mathrm{d}s$ in terms of $G_\ell^{\mathrm{PP}}$ and $G_\ell^{\mathrm{PB}}$. -/
theorem integral_modalGreenPlus_modalRhs_eq (f g : 𝓓(Ioi0, ℂ)) {r : ℝ} (hr : 0 < r) :
    (∫ s, B.modalGreenPlus ω ℓ ϕ ϕPlus r s * B.modalRhs ω ℓ f g s) =
      ((B.Rsun ^ 2 : ℝ) : ℂ) * (∫ s, B.greenPP ω ℓ ϕ ϕPlus r s * f s * (s : ℂ) ^ 2) +
        ((B.Rsun ^ 2 : ℝ) : ℂ) * (∫ s, B.greenPB ω ℓ ϕ ϕPlus r s * g s * (s : ℂ) ^ 2) := by
  obtain ⟨α, β, hα_pos, hαr, hrβ, hf_zero, hg_zero, hg_nhds⟩ :=
    exists_Ioo_zero_of_testFunctions f g hr
  have hP {r s : ℝ} :=
    B.frakP_div_sq_eq ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW (r := r) (s := s)
  let gp : ℝ → ℝ := fun s ↦ B.gamma s * B.p0 s
  let H : ℝ → ℂ := fun s ↦ (s : ℂ) ^ 2 * g s / (B.Fell ω ℓ s * (gp s : ℂ))
  let F₀ : ℝ → ℂ := fun s ↦ B.modalGreenPlus ω ℓ ϕ ϕPlus r s * B.modalRhs ω ℓ f g s
  let F₁ : ℝ → ℂ := fun s ↦ B.greenPP ω ℓ ϕ ϕPlus r s * f s * (s : ℂ) ^ 2
  let F₂ : ℝ → ℂ := fun s ↦ B.greenPB ω ℓ ϕ ϕPlus r s * g s * (s : ℂ) ^ 2
  let R₂ : ℂ := ((B.Rsun ^ 2 : ℝ) : ℂ)
  have hH_c2 : ContDiffOn ℝ 2 H (Ioi 0) := B.contDiffOn_modalRhs_quot ω ℓ g hFell
  have hH_zero : ∀ s ∉ Ioo α β, H s = 0 := fun s hs ↦ by simp [H, hg_zero s hs]
  set cP : ℂ := B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2
  set sqL : ℂ := ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ)
  have hgp_c1 : ContDiffOn ℝ 1 (fun s ↦ (gp s : ℂ)) (Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (((B.contDiff_gamma.of_le (by norm_num)).mono
      Ioi_subset_Ici_self).mul ((B.contDiff_p0.of_le (by norm_num)).mono Ioi_subset_Ici_self))
  have hgp_deriv : ∀ s > 0, HasDerivAt (fun t ↦ (gp t : ℂ))
      (-((invScaleHeight gp s : ℝ) : ℂ) * (gp s : ℂ)) s := fun s hs ↦ by
    have hsh : deriv gp s = -invScaleHeight gp s * gp s := by rw [invScaleHeight_def, neg_div,
      neg_neg, div_mul_cancel₀ _ (mul_pos (B.gamma_pos hs.le) (B.p0_pos s hs.le)).ne']
    exact (((B.differentiableAt_gamma hs).fun_mul (B.differentiableAt_p0 hs)).hasDerivAt
      ).ofReal_comp.congr_deriv (by rw [hsh]; push_cast; ring)
  let U (v : ℝ → ℂ) (s : ℝ) : ℂ := (-cP * v s) * (gp s : ℂ) * (s : ℂ)
  have hMG_eq : ∀ s > 0, B.modalGreenPlus ω ℓ ϕ ϕPlus r s =
      B.greenPP ω ℓ ϕ ϕPlus r s * ((gp s : ℂ) * (s : ℂ) ^ 2) := fun s hs ↦ by
    have hne : ((B.c0 s ^ 2 * B.rho0 s * s ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (B.c0_pos s hs.le).ne') (B.rho0_pos s hs.le).ne')
      (pow_ne_zero 2 hs.ne'))
    rw [B.greenPP_def, show ((gp s : ℂ) * (s : ℂ) ^ 2) = ((B.c0 s ^ 2 * B.rho0 s * s ^ 2 : ℝ) : ℂ)
      by dsimp only [gp]; rw [← B.adiabatic s hs.le]; push_cast; ring, div_mul_cancel₀ _ hne]
  have hcid : ContinuousOn (fun s : ℝ ↦ (s : ℂ)) (Ioi 0) :=
    Complex.ofRealCLM.continuous.continuousOn
  have hsub_ibp : ∀ {a b : ℝ} {v : ℝ → ℂ}, 0 < a → a < b → ContDiffOn ℝ 1 v (Ioi 0) →
      (∀ s ∈ Ioo a b, auxG ϕ ϕPlus r s = v s ∧ auxT ϕ ϕPlus s r = (s : ℂ) * deriv v s) →
      IntervalIntegrable F₀ volume a b ∧ IntervalIntegrable F₁ volume a b ∧
      IntervalIntegrable F₂ volume a b ∧
      (∫ s in a..b, F₀ s) - R₂ * sqL * (U v b * H b - U v a * H a) =
        R₂ * (∫ s in a..b, F₁ s) + R₂ * (∫ s in a..b, F₂ s) := by
    intro a b v ha hab hv hGT
    have hsub : uIcc a b ⊆ Ioi 0 := by
      rw [uIcc_of_le hab.le]; exact fun _ hs ↦ lt_of_lt_of_le ha hs.1
    have hPP : ∀ s ∈ Ioo a b, B.greenPP ω ℓ ϕ ϕPlus r s = -cP * v s := fun s hs ↦ by
      have hs0 := lt_trans ha hs.1
      rw [B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus r (hF0 s hs0) (hFell s hs0), hP hr hs0,
        (hGT s hs).1]; ring
    have hU_c1 : ContDiffOn ℝ 1 (U v) (Ioi 0) :=
      ((contDiffOn_const.mul hv).mul hgp_c1).mul Complex.ofRealCLM.contDiff.contDiffOn
    have hi₀ : IntervalIntegrable F₀ volume a b := intervalIntegrable_Ioo ha hab
      ((hU_c1.continuousOn.mul hcid).mul (B.continuousOn_modalRhs ω ℓ f g hFell)) fun s hs ↦ by
      dsimp only [F₀, U, Pi.mul_apply]; rw [hMG_eq s (lt_trans ha hs.1), hPP s hs]; ring
    have hi₁ : IntervalIntegrable F₁ volume a b := intervalIntegrable_Ioo ha hab
      (((continuousOn_const (c := -cP).mul hv.continuousOn).mul f.continuous.continuousOn).mul
        (hcid.pow 2)) fun s hs ↦ by dsimp only [F₁]; rw [hPP s hs]; rfl
    have hi₂ : IntervalIntegrable F₂ volume a b := intervalIntegrable_Ioo ha hab
      ((((continuousOn_const (c := sqL).mul (B.continuousOn_inv_wronskian_frakF_sq ω
        (hϕ.of_le (by norm_num)) (hϕPlus.of_le (by norm_num)) hF0 hW)).mul
        ((contOn_euler hv).add (hv.continuousOn.mul B.continuousOn_two_sub_scale))).mul
        g.continuous.continuousOn).mul (hcid.pow 2)) fun s hs ↦ by
      dsimp only [F₂, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
      rw [B.greenPB_def, (hGT s hs).1, (hGT s hs).2]; ring
    refine ⟨hi₀, hi₁, hi₂, ?_⟩
    have hdUH : ∀ s ∈ uIcc a b,
        HasDerivAt (fun t ↦ U v t * H t) (deriv (U v) s * H s + U v s * deriv H s) s := fun s hs ↦
      (((hU_c1.contDiffAt (Ioi_mem_nhds (hsub hs))).differentiableAt one_ne_zero).hasDerivAt
        ).fun_mul (((hH_c2.contDiffAt (Ioi_mem_nhds (hsub hs))).differentiableAt (by norm_num)
          ).hasDerivAt)
    have hi_dUH : IntervalIntegrable (fun s ↦ deriv (U v) s * H s + U v s * deriv H s)
        volume a b := intervalIntegrable_Ioo ha hab
      (((hU_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mul hH_c2.continuousOn).add
        (hU_c1.continuousOn.mul (hH_c2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))))
      fun _ _ ↦ rfl
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hdUH hi_dUH,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi₀
        (hi_dUH.const_mul _), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hi₁.const_mul _)
        (hi₂.const_mul _)]
    refine intervalIntegral_congr_Ioo hab fun s hs ↦ ?_; have hs0 := lt_trans ha hs.1
    have hdU_s : deriv (U v) s = -cP * deriv v s * (gp s : ℂ) * (s : ℂ) +
        (-cP * v s) * (-((invScaleHeight gp s : ℝ) : ℂ) * (gp s : ℂ)) * (s : ℂ) +
        (-cP * v s) * (gp s : ℂ) := by
      have hdv : HasDerivAt (fun t ↦ -cP * v t) (-cP * deriv v s) s :=
        ((hv.contDiffAt (Ioi_mem_nhds hs0)).differentiableAt one_ne_zero).hasDerivAt.const_mul
          (-cP)
      have hds : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
      exact (((hdv.fun_mul (hgp_deriv s hs0)).fun_mul hds).congr_deriv (by ring)).deriv
    have hFs := hFell s hs0; dsimp only [F₀, F₁, F₂]
    rw [hMG_eq s hs0, hPP s hs, B.greenPB_eq_from_frakP ω ℓ ϕ ϕPlus r hFs, hP hr hs0, (hGT s hs).1,
      (hGT s hs).2, B.modalRhs_def, show deriv (fun t : ℝ ↦ (t : ℂ) ^ 2 * g t /
        (B.Fell ω ℓ t * ((B.gamma t * B.p0 t : ℝ) : ℂ))) s = deriv H s from rfl, hdU_s]
    set dHs : ℂ := deriv H s; dsimp only [U, H, gp, sqL, cP, R₂]; push_cast
    field_simp [ofReal_ne_zero.mpr (B.gamma_pos hs0.le).ne',
      ofReal_ne_zero.mpr (B.p0_pos s hs0.le).ne', ofReal_ne_zero.mpr hs0.ne', hFs]; ring
  let v₁ : ℝ → ℂ := fun s ↦ ϕPlus r * ϕ s; let v₂ : ℝ → ℂ := fun s ↦ ϕ r * ϕPlus s
  obtain ⟨hi_l₁, hi_f₁, hi_g₁, heq₁⟩ := hsub_ibp (v := v₁) hα_pos hαr
    (contDiffOn_const.mul (hϕ.of_le (by norm_num))) fun s hs ↦ ⟨by
      rw [auxG_of_gt _ _ hs.2]; dsimp [v₁]; ring, by
      rw [auxT_swap, heaviside_of_neg (sub_neg.mpr hs.2), heaviside_of_pos (sub_pos.mpr hs.2),
        show deriv v₁ s = ϕPlus r * deriv ϕ s from deriv_const_mul_field (ϕPlus r)]; ring⟩
  obtain ⟨hi_l₂, hi_f₂, hi_g₂, heq₂⟩ := hsub_ibp (v := v₂) hr hrβ
    (contDiffOn_const.mul (hϕPlus.of_le (by norm_num))) fun s hs ↦ ⟨auxG_of_lt _ _ hs.1, by
      rw [auxT_swap, heaviside_of_pos (sub_pos.mpr hs.1), heaviside_of_neg (sub_neg.mpr hs.1),
        show deriv v₂ s = ϕ r * deriv ϕPlus s from deriv_const_mul_field (ϕ r)]; ring⟩
  rw [hH_zero α (fun h ↦ lt_irrefl α h.1), mul_zero, sub_zero] at heq₁
  rw [hH_zero β (fun h ↦ lt_irrefl β h.2), mul_zero, zero_sub,
    show U v₂ r = U v₁ r by dsimp [U, v₁, v₂]; ring] at heq₂
  change (∫ s, F₀ s) = R₂ * (∫ s, F₁ s) + R₂ * (∫ s, F₂ s)
  rw [integral_eq_add_intervalIntegral hαr hrβ (fun s hs ↦ by
      simp [F₀, B.modalRhs_eq_zero_of_notMem ω ℓ (hf_zero s hs) (hg_zero s hs) (hg_nhds s hs)])
      hi_l₁ hi_l₂,
    integral_eq_add_intervalIntegral hαr hrβ (fun s hs ↦ by simp [F₁, hf_zero s hs]) hi_f₁ hi_f₂,
    integral_eq_add_intervalIntegral hαr hrβ (fun s hs ↦ by simp [F₂, hg_zero s hs]) hi_g₁ hi_g₂]
  linear_combination heq₁ + heq₂

/-- The modal radial displacement $a_\ell^m(r)$ given by the directional Green's integral
formula is $C^2$ on $(0, \infty)$ and solves
$\mathfrak{L}_\ell a_\ell^m(r) = \mathfrak{f}_\ell^m(r)$ for all $r > 0$. -/
theorem Lorigin_modalGreen_integral_eq_modalRhs (f g : 𝓓(Ioi0, ℂ)) :
    let a : ℝ → ℂ := fun r ↦
      ((B.Rsun ^ 2 : ℝ) : ℂ) * (∫ s, B.greenPP ω ℓ ϕ ϕPlus r s * f s * (s : ℂ) ^ 2) +
        ((B.Rsun ^ 2 : ℝ) : ℂ) * (∫ s, B.greenPB ω ℓ ϕ ϕPlus r s * g s * (s : ℂ) ^ 2)
    ContDiffOn ℝ 2 a (Ioi 0) ∧ ∀ r > 0, B.Lorigin ω ℓ a r = B.modalRhs ω ℓ f g r := by
  intro a; let h : ℝ → ℂ := B.modalRhs ω ℓ f g
  let w : ℝ → ℂ := fun s ↦ h s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s)
  have hq1 : ∀ s > 0, B.qTilde1 ω ℓ s ≠ 0 := fun s hs ↦ by
    rw [B.qTilde1_eq ω ℓ (hF0 s hs)]; exact neg_ne_zero.mpr (div_ne_zero (hF0 s hs) (hFell s hs))
  have hF0_c : ContinuousOn (B.F0 ω) (Ioi 0) :=
    fun _ hs ↦ (B.contDiffAt_F0 ω hs).continuousAt.continuousWithinAt
  have hFell_c : ContinuousOn (B.Fell ω ℓ) (Ioi 0) :=
    fun _ hs ↦ (B.contDiffAt_Fell ω ℓ hs).continuousAt.continuousWithinAt
  have hq1_c : ContinuousOn (B.qTilde1 ω ℓ) (Ioi 0) :=
    ContinuousOn.congr (hF0_c.div hFell_c hFell).neg fun s hs ↦ B.qTilde1_eq ω ℓ (hF0 s hs)
  have hw_c : ContinuousOn w (Ioi 0) := (B.continuousOn_modalRhs ω ℓ f g hFell).div
    (hq1_c.mul (continuousOn_wronskian (hϕ.of_le (by norm_num)) (hϕPlus.of_le (by norm_num))))
    fun s hs ↦ mul_ne_zero (hq1 s hs) (hW s hs)
  suffices hmain : ∀ r₀ > 0, ContDiffAt ℝ 2 a r₀ ∧ B.Lorigin ω ℓ a r₀ = h r₀ from
    ⟨fun r hr ↦ (hmain r hr).1.contDiffWithinAt, fun r hr ↦ (hmain r hr).2⟩
  intro r₀ hr₀; obtain ⟨α, β, hα_pos, hαr₀, hr₀β, hf_zero, hg_zero, hg_nhds⟩ :=
    exists_Ioo_zero_of_testFunctions f g hr₀
  have hv₁_c := hϕ.continuousOn.fun_mul hw_c; have hv₂_c := hϕPlus.continuousOn.fun_mul hw_c
  obtain ⟨hsplit_eq, hsplit_d⟩ := split_integral_eq_and_hasDerivAt
    (K := fun r s ↦ B.modalGreenPlus ω ℓ ϕ ϕPlus r s * h s)
    (u₁ := ϕPlus) (u₂ := ϕ) (v₁ := fun s ↦ ϕ s * w s) (v₂ := fun s ↦ ϕPlus s * w s) α β
    hα_pos (hϕPlus.differentiableOn (by norm_num)) (hϕ.differentiableOn (by norm_num)) hv₁_c hv₂_c
    (fun _ _ s hs ↦ by dsimp only [h]; rw [B.modalRhs_eq_zero_of_notMem ω ℓ (hf_zero s hs)
      (hg_zero s hs) (hg_nhds s hs), mul_zero])
    (fun _ _ s hs ↦ by rw [B.modalGreenPlus_of_gt ω ℓ ϕ ϕPlus hs.2]; dsimp only [w]; ring)
    (fun _ _ s hs ↦ by rw [B.modalGreenPlus_of_lt ω ℓ ϕ ϕPlus hs.1]; dsimp only [w]; ring)
  let I₁ : ℝ → ℂ := fun r ↦ ∫ s in α..r, ϕ s * w s
  let I₂ : ℝ → ℂ := fun r ↦ ∫ s in r..β, ϕPlus s * w s
  let A : ℝ → ℂ := fun r ↦ ϕPlus r * I₁ r + ϕ r * I₂ r
  have ha_ev : a =ᶠ[nhds r₀] A := by
    filter_upwards [Ioo_mem_nhds hαr₀ hr₀β] with r hr
    have hr0 : 0 < r := lt_trans hα_pos hr.1
    rw [show a r = ∫ s, B.modalGreenPlus ω ℓ ϕ ϕPlus r s * h s from
      (B.integral_modalGreenPlus_modalRhs_eq ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW f g
        hr0).symm]
    exact hsplit_eq r hr
  have hdA : ∀ r ∈ Ioo α β, HasDerivAt A (deriv ϕPlus r * I₁ r + deriv ϕ r * I₂ r) r := fun r hr ↦
    ((hsplit_d r hr).congr_of_eventuallyEq (by filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      using (hsplit_eq t ht).symm)).congr_deriv (by dsimp only [I₁, I₂]; ring)
  have hsub : Ioo α β ⊆ Ioi 0 := fun _ hr ↦ lt_trans hα_pos hr.1
  have hϕ' : ContDiffOn ℝ 1 (deriv ϕ) (Ioi 0) :=
    hϕ.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
  have hϕP' : ContDiffOn ℝ 1 (deriv ϕPlus) (Ioi 0) :=
    hϕPlus.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
  have hd2A : ∀ r ∈ Ioo α β, HasDerivAt (deriv A) (deriv (deriv ϕPlus) r * I₁ r +
      deriv (deriv ϕ) r * I₂ r + h r / B.qTilde1 ω ℓ r) r := fun r hr ↦ by
    have hr0 := hsub hr
    refine (((((hϕP'.contDiffAt (Ioi_mem_nhds hr0)).differentiableAt one_ne_zero
      ).hasDerivAt.fun_mul (hasDerivAt_intervalIntegral_Ioi hv₁_c hα_pos hr).1).add
      (((hϕ'.contDiffAt (Ioi_mem_nhds hr0)).differentiableAt one_ne_zero).hasDerivAt.fun_mul
        (hasDerivAt_intervalIntegral_Ioi hv₂_c hα_pos hr).2)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using (hdA t ht).deriv)).congr_deriv ?_
    have hjump : deriv ϕPlus r * (ϕ r * w r) + deriv ϕ r * -(ϕPlus r * w r) =
        h r / B.qTilde1 ω ℓ r := by
      dsimp only [w]
      calc _ = wronskian ϕ ϕPlus r * h r / (B.qTilde1 ω ℓ r * wronskian ϕ ϕPlus r) := by
            rw [wronskian_def]; ring
        _ = h r / B.qTilde1 ω ℓ r := by field_simp [hq1 r hr0, hW r hr0]
    linear_combination hjump
  have hdA_c1 : ContDiffOn ℝ 1 (deriv A) (Ioo α β) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun r hr ↦ (hd2A r hr).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr ?_).congr fun r hr ↦ (hd2A r hr).deriv⟩
    exact ((((hϕP'.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub).mul fun r hr ↦
      (hasDerivAt_intervalIntegral_Ioi hv₁_c hα_pos hr).1.continuousAt.continuousWithinAt).add
      (((hϕ'.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub).mul fun r hr ↦
      (hasDerivAt_intervalIntegral_Ioi hv₂_c hα_pos hr).2.continuousAt.continuousWithinAt)).add
      (((B.continuousOn_modalRhs ω ℓ f g hFell).div hq1_c hq1).mono hsub)
  have hA_c2 : ContDiffOn ℝ 2 A (Ioo α β) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr ↦ (hdA r hr).differentiableAt.differentiableWithinAt, by simp, hdA_c1⟩
  have hr₀_mem : r₀ ∈ Ioo α β := ⟨hαr₀, hr₀β⟩
  refine ⟨(hA_c2.contDiffAt (Ioo_mem_nhds hαr₀ hr₀β)).congr_of_eventuallyEq ha_ev, ?_⟩
  have hstd₁ := (B.Lorigin_eq_LoriginStd ω ℓ hr₀
    ((hϕ'.contDiffAt (Ioi_mem_nhds hr₀)).differentiableAt one_ne_zero)).symm.trans (hodeϕ r₀ hr₀)
  have hstd₂ := (B.Lorigin_eq_LoriginStd ω ℓ hr₀
    ((hϕP'.contDiffAt (Ioi_mem_nhds hr₀)).differentiableAt one_ne_zero)).symm.trans
    (hodeϕPlus r₀ hr₀)
  rw [B.LoriginStd_def] at hstd₁ hstd₂
  rw [B.Lorigin_congr_nhds ω ℓ ha_ev,
    B.Lorigin_eq_LoriginStd ω ℓ hr₀ (hd2A r₀ hr₀_mem).differentiableAt,
    B.LoriginStd_def, (hd2A r₀ hr₀_mem).deriv, (hdA r₀ hr₀_mem).deriv]; dsimp only [A]
  linear_combination I₁ r₀ * hstd₂ + I₂ r₀ * hstd₁ + mul_div_cancel₀ (h r₀) (hq1 r₀ hr₀)

/-- Modal poloidal distributional representation expressing $b_\ell^m(r)$ via
$G_\ell^{\mathrm{BP}}$ and the distributional pairing of $G_\ell^{\mathrm{BB}}(r, \cdot)$ with
$s \mapsto s^2 g(s)$. -/
theorem modalB_integral_eq_greenBP_greenBB (f g : 𝓓(Ioi0, ℂ)) {r : ℝ} (hr : 0 < r) :
    let a : ℝ → ℂ := fun t ↦
      ((B.Rsun ^ 2 : ℝ) : ℂ) * (∫ s, B.greenPP ω ℓ ϕ ϕPlus t s * f s * (s : ℂ) ^ 2) +
        ((B.Rsun ^ 2 : ℝ) : ℂ) * (∫ s, B.greenPB ω ℓ ϕ ϕPlus t s * g s * (s : ℂ) ^ 2)
    B.modalB ω ℓ a g r =
      ((B.Rsun ^ 2 : ℝ) : ℂ) * (∫ s, B.greenBP ω ℓ ϕ ϕPlus r s * f s * (s : ℂ) ^ 2) +
        ((B.Rsun ^ 2 : ℝ) : ℂ) * (B.greenBBDist ω ℓ ϕ ϕPlus r).complexPairing
          (TestFunction.smulLeftCLM (contDiff_id.pow 2) g) := by
  intro a; obtain ⟨α, β, hα_pos, hαr, hrβ, hf_zero, hg_zero, _⟩ :=
    exists_Ioo_zero_of_testFunctions f g hr
  have hϕ1 : ContDiffOn ℝ 1 ϕ (Ioi 0) := hϕ.of_le (by norm_num)
  have hϕP1 : ContDiffOn ℝ 1 ϕPlus (Ioi 0) := hϕPlus.of_le (by norm_num)
  have hP {r s : ℝ} :=
    B.frakP_div_sq_eq ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW (r := r) (s := s)
  set cP : ℂ := B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2
  set sqL : ℂ := ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ)
  let R₂ : ℂ := ((B.Rsun ^ 2 : ℝ) : ℂ)
  let w : ℝ → ℂ := fun t ↦ ((2 - t * invScaleHeight B.p0 t / B.gamma t : ℝ) : ℂ)
  let invD : ℝ → ℂ := fun s ↦ (wronskian ϕ ϕPlus s * B.frakF ω s * (s : ℂ) ^ 2)⁻¹
  have hcid : ContinuousOn (fun s : ℝ ↦ (s : ℂ)) (Ioi 0) :=
    Complex.ofRealCLM.continuous.continuousOn
  let vf (u : ℝ → ℂ) (s : ℝ) : ℂ := -cP * u s * f s * (s : ℂ) ^ 2
  let vg (u : ℝ → ℂ) (s : ℝ) : ℂ :=
    sqL * ((s : ℂ) * deriv u s + u s * w s) * invD s * g s * (s : ℂ) ^ 2
  have hvf_c {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Ioi 0)) : ContinuousOn (vf u) (Ioi 0) :=
    ((continuousOn_const.mul hu.continuousOn).mul f.continuous.continuousOn).mul (hcid.pow 2)
  have hvg_c {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Ioi 0)) : ContinuousOn (vg u) (Ioi 0) :=
    (((continuousOn_const.mul ((contOn_euler hu).add
      (hu.continuousOn.mul B.continuousOn_two_sub_scale))).mul
      (B.continuousOn_inv_wronskian_frakF_sq ω hϕ1 hϕP1 hF0 hW)).mul
      g.continuous.continuousOn).mul (hcid.pow 2)
  have hK_f : ∀ t s, 0 < s → B.greenPP ω ℓ ϕ ϕPlus t s * f s * (s : ℂ) ^ 2 =
      auxG ϕ ϕPlus t s * (-cP * f s * (s : ℂ) ^ 2) := fun t s hs0 ↦ by
    rw [B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus t (hF0 s hs0) (hFell s hs0), hP hr hs0]; ring
  obtain ⟨hf_eq, hf_d⟩ := split_integral_eq_and_hasDerivAt
    (K := fun t s ↦ B.greenPP ω ℓ ϕ ϕPlus t s * f s * (s : ℂ) ^ 2)
    (u₁ := ϕPlus) (u₂ := ϕ) (v₁ := vf ϕ) (v₂ := vf ϕPlus) α β hα_pos
    (hϕP1.differentiableOn one_ne_zero) (hϕ1.differentiableOn one_ne_zero) (hvf_c hϕ1)
    (hvf_c hϕP1) (fun _ _ s hs ↦ by simp [hf_zero s hs])
    (fun t _ s hs ↦ by rw [hK_f t s (lt_trans hα_pos hs.1), auxG_of_gt _ _ hs.2]; dsimp [vf]; ring)
    (fun t ht s hs ↦ by
      rw [hK_f t s (lt_trans (lt_trans hα_pos ht.1) hs.1), auxG_of_lt _ _ hs.1]; dsimp [vf]; ring)
  obtain ⟨hg_eq, hg_d⟩ := split_integral_eq_and_hasDerivAt
    (K := fun t s ↦ B.greenPB ω ℓ ϕ ϕPlus t s * g s * (s : ℂ) ^ 2)
    (u₁ := ϕPlus) (u₂ := ϕ) (v₁ := vg ϕ) (v₂ := vg ϕPlus) α β hα_pos
    (hϕP1.differentiableOn one_ne_zero) (hϕ1.differentiableOn one_ne_zero) (hvg_c hϕ1)
    (hvg_c hϕP1) (fun _ _ s hs ↦ by simp [hg_zero s hs])
    (fun _ _ _ hs ↦ by rw [B.greenPB_def, auxT_swap, heaviside_of_neg (sub_neg.mpr hs.2),
      heaviside_of_pos (sub_pos.mpr hs.2), auxG_of_gt _ _ hs.2]; dsimp only [vg, invD, w]; ring)
    (fun _ _ _ hs ↦ by rw [B.greenPB_def, auxT_swap, heaviside_of_pos (sub_pos.mpr hs.1),
      heaviside_of_neg (sub_neg.mpr hs.1), auxG_of_lt _ _ hs.1]; dsimp only [vg, invD, w]; ring)
  have hr_mem : r ∈ Ioo α β := ⟨hαr, hrβ⟩
  have hda : deriv a r = R₂ * (deriv ϕPlus r * (∫ s in α..r, vf ϕ s) +
      deriv ϕ r * (∫ s in r..β, vf ϕPlus s)) + R₂ * (deriv ϕPlus r * (∫ s in α..r, vg ϕ s) +
      deriv ϕ r * (∫ s in r..β, vg ϕPlus s) + (ϕPlus r * vg ϕ r - ϕ r * vg ϕPlus r)) :=
    (((hf_d r hr_mem).const_mul R₂).add ((hg_d r hr_mem).const_mul R₂)).deriv.trans
      (by dsimp only [vf]; ring)
  have hsqL_sq : sqL * sqL = ((ℓ * (ℓ + 1) : ℕ) : ℂ) := by
    dsimp only [sqL]; rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]
  let c₁ : ℂ :=
    -sqL * ((r : ℂ) / B.Fell ω ℓ r) * deriv ϕPlus r - sqL * (w r / B.Fell ω ℓ r) * ϕPlus r
  let c₂ : ℂ := -sqL * ((r : ℂ) / B.Fell ω ℓ r) * deriv ϕ r - sqL * (w r / B.Fell ω ℓ r) * ϕ r
  change B.modalB ω ℓ a g r = R₂ * _ + R₂ * _
  rw [B.complexPairing_greenBBDist_mul_sq ω ℓ r hϕ1 hϕP1 hF0 hW g,
    split_integral_eq (c₁ := c₁) (c₂ := c₂) hα_pos hr_mem (hvf_c hϕ1) (hvf_c hϕP1)
      (fun s hs ↦ by simp [hf_zero s hs])
      (fun s hs ↦ by rw [B.greenBP_eq_from_frakP_left ω ℓ ϕ ϕPlus s (hFell r hr),
        auxT_of_gt _ _ hs.2, auxG_of_gt _ _ hs.2]; dsimp only [c₁, vf, w, cP]; ring)
      (fun s hs ↦ by rw [B.greenBP_eq_from_frakP_left ω ℓ ϕ ϕPlus s (hFell r hr),
        auxT_of_lt _ _ hs.1, auxG_of_lt _ _ hs.1]; dsimp only [c₂, vf, w, cP]; ring),
    split_integral_eq (c₁ := c₁) (c₂ := c₂) hα_pos hr_mem (hvg_c hϕ1) (hvg_c hϕP1)
      (fun s hs ↦ by simp [hg_zero s hs])
      (fun s hs ↦ by rw [B.greenBBreg_def, ← hsqL_sq, auxQ_of_gt _ _ hs.2, auxT_of_gt _ _ hs.2,
        auxT_swap, heaviside_of_neg (sub_neg.mpr hs.2), heaviside_of_pos (sub_pos.mpr hs.2),
        auxG_of_gt _ _ hs.2]; dsimp only [c₁, vg, invD, w]; ring)
      (fun s hs ↦ by rw [B.greenBBreg_def, ← hsqL_sq, auxQ_of_lt _ _ hs.1, auxT_of_lt _ _ hs.1,
        auxT_swap, heaviside_of_pos (sub_pos.mpr hs.1), heaviside_of_neg (sub_neg.mpr hs.1),
        auxG_of_lt _ _ hs.1]; dsimp only [c₂, vg, invD, w]; ring),
    B.modalB_def, hda, show a r = R₂ * (ϕPlus r * (∫ s in α..r, vf ϕ s) +
      ϕ r * (∫ s in r..β, vf ϕPlus s)) + R₂ * (ϕPlus r * (∫ s in α..r, vg ϕ s) +
      ϕ r * (∫ s in r..β, vg ϕPlus s)) by dsimp only [a, R₂]; rw [hf_eq r hr_mem, hg_eq r hr_mem]]
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hjump_b : sqL * (-((r : ℂ) / B.Fell ω ℓ r)) * (R₂ * (ϕPlus r * vg ϕ r - ϕ r * vg ϕPlus r)) -
      ((r : ℂ) ^ 2 / B.Fell ω ℓ r) * (((B.Rsun ^ 2 / (B.gamma r * B.p0 r) : ℝ) : ℂ) * g r) =
      -R₂ * (((r : ℂ) ^ 2 / B.frakF ω r) * g r) := by
    dsimp only [vg, invD, R₂]
    rw [show ϕPlus r * (sqL * ((r : ℂ) * deriv ϕ r + ϕ r * w r) *
          (wronskian ϕ ϕPlus r * B.frakF ω r * (r : ℂ) ^ 2)⁻¹ * g r * (r : ℂ) ^ 2) -
        ϕ r * (sqL * ((r : ℂ) * deriv ϕPlus r + ϕPlus r * w r) *
          (wronskian ϕ ϕPlus r * B.frakF ω r * (r : ℂ) ^ 2)⁻¹ * g r * (r : ℂ) ^ 2) =
        sqL * (-(r : ℂ) * wronskian ϕ ϕPlus r) *
          (wronskian ϕ ϕPlus r * B.frakF ω r * (r : ℂ) ^ 2)⁻¹ * g r * (r : ℂ) ^ 2 by
      rw [wronskian_def]; ring, B.frakF_eq_gamma_p0_mul_F0 ω hr.le]
    have hFsub : ((ℓ * (ℓ + 1) : ℕ) : ℂ) - B.F0 ω r = -B.Fell ω ℓ r := by
      rw [B.Fell_eq_F0_sub]; ring
    push_cast; field_simp [hr_ne, ofReal_ne_zero.mpr (B.gamma_pos hr.le).ne',
      ofReal_ne_zero.mpr (B.p0_pos r hr.le).ne', hFell r hr, hF0 r hr, hW r hr]
    rw [show sqL ^ 2 = ((ℓ * (ℓ + 1) : ℕ) : ℂ) by rw [sq, hsqL_sq]]
    linear_combination ((B.Rsun : ℂ) ^ 2 * g r) * hFsub
  rw [show ((2 / r - invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) * ((r : ℂ) / B.Fell ω ℓ r) =
      w r / B.Fell ω ℓ r by
    rw [← mul_div_assoc]; congr 1; dsimp only [w]; push_cast; field_simp [hr_ne]]
  dsimp only [c₁, c₂]; change sqL * _ - _ = _; linear_combination hjump_b

end HomogeneousGreen

/-- Exact 3D tangential-projection Dirac cancellation in the revisited formal VSH expansion. -/
theorem revisited_vsh_singular_part_eq_tangentialProj (ω : ℝ) (S : Finset (ℕ × ℤ))
    (fSrc gSrc hSrc : ℕ × ℤ → ℝ → ℂ) (r θ φ : ℝ) :
    (∑ p ∈ S, (-(((B.Rsun ^ 2 : ℝ) : ℂ) * ((r : ℂ) ^ 2 / B.frakF ω r)) * gSrc p r) •
        vshB p.1 p.2 θ φ) + (∑ p ∈ S, B.modalC ω (hSrc p) r • vshC p.1 p.2 θ φ) =
      -(((B.Rsun ^ 2 : ℝ) : ℂ) * ((r : ℂ) ^ 2 / B.frakF ω r)) •
        tangentialProj (eR θ φ) (∑ p ∈ S, (fSrc p r • vshP p.1 p.2 θ φ +
          gSrc p r • vshB p.1 p.2 θ φ + hSrc p r • vshC p.1 p.2 θ φ)) := by
  have hproj : ∀ T : Finset (ℕ × ℤ), ∀ F : ℕ × ℤ → EuclideanSpace ℂ (Fin 3),
      tangentialProj (eR θ φ) (∑ p ∈ T, F p) = ∑ p ∈ T, tangentialProj (eR θ φ) (F p) := by
    intro T F; induction T using Finset.cons_induction with
    | empty => simp [tangentialProj_def]
    | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, tangentialProj_add, ih]
  rw [hproj, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [B.modalC_eq_frakF, tangentialProj_add, tangentialProj_add, tangentialProj_smul,
    tangentialProj_smul, tangentialProj_smul, tangentialProj_eR_vshP, tangentialProj_eR_vshB,
    tangentialProj_eR_vshC]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring

/-- Primed-sum ($\ell \ge 1$) version of `revisited_vsh_singular_part_eq_tangentialProj`. -/
theorem revisited_vsh_primed_singular_part_eq_tangentialProj (ω : ℝ) (S : Finset (ℕ × ℤ))
    (fSrc gSrc hSrc : ℕ × ℤ → ℝ → ℂ) (r θ φ : ℝ) :
    (∑ p ∈ S with 0 < p.1,
        (-(((B.Rsun ^ 2 : ℝ) : ℂ) * ((r : ℂ) ^ 2 / B.frakF ω r)) * gSrc p r) •
          vshB p.1 p.2 θ φ) + (∑ p ∈ S with 0 < p.1, B.modalC ω (hSrc p) r • vshC p.1 p.2 θ φ) =
      -(((B.Rsun ^ 2 : ℝ) : ℂ) * ((r : ℂ) ^ 2 / B.frakF ω r)) •
        tangentialProj (eR θ φ) ((∑ p ∈ S, fSrc p r • vshP p.1 p.2 θ φ) +
          (∑ p ∈ S with 0 < p.1, gSrc p r • vshB p.1 p.2 θ φ) +
          (∑ p ∈ S with 0 < p.1, hSrc p r • vshC p.1 p.2 θ φ)) := by
  have hB : ∀ F : ℕ × ℤ → ℂ, (∑ p ∈ S with 0 < p.1, F p • vshB p.1 p.2 θ φ) =
      ∑ p ∈ S, F p • vshB p.1 p.2 θ φ := fun F ↦ Finset.sum_filter_of_ne fun p _ hne ↦
    Nat.pos_of_ne_zero fun hp0 ↦ hne (by rw [hp0, vshB_zero, smul_zero])
  have hC : ∀ F : ℕ × ℤ → ℂ, (∑ p ∈ S with 0 < p.1, F p • vshC p.1 p.2 θ φ) =
      ∑ p ∈ S, F p • vshC p.1 p.2 θ φ := fun F ↦ Finset.sum_filter_of_ne fun p _ hne ↦
    Nat.pos_of_ne_zero fun hp0 ↦ hne (by rw [hp0, vshC_zero, smul_zero])
  rw [hB, hC, hB, hC, show (∑ p ∈ S, fSrc p r • vshP p.1 p.2 θ φ) +
      (∑ p ∈ S, gSrc p r • vshB p.1 p.2 θ φ) + (∑ p ∈ S, hSrc p r • vshC p.1 p.2 θ φ) =
    ∑ p ∈ S, (fSrc p r • vshP p.1 p.2 θ φ + gSrc p r • vshB p.1 p.2 θ φ +
      hSrc p r • vshC p.1 p.2 θ φ) by simp only [Finset.sum_add_distrib]]
  exact B.revisited_vsh_singular_part_eq_tangentialProj ω S fSrc gSrc hSrc r θ φ

end SolarBackground

end Papers.arxiv_2401_17080
