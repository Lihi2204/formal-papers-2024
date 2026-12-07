module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, Denis Efimov,
   "Non-overshooting continuous in convergence sliding mode control of second-order systems",
   arXiv:2406.14000 (v3), https://arxiv.org/abs/2406.14000. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14000.Lyapunov

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Closed-Loop Well-Posedness, Proposition 1, and Time-Scaling \eqref{eq:newtime}

Ratio dynamics ($\zeta = x_2 / x_1$, $z = x_2^2 / |x_1|$, $\mathcal{V}(z) = \frac{1}{2} z^2$),
global $z$-boundedness, $\mathbb{X}$-invariance, zero absorption and non-overshooting, global
existence and uniqueness (Proposition 1), and the bi-directional time-scaling \eqref{eq:newtime}
for `arXiv:2406.14000v3`.

## Main declarations

- `hasDerivAt_ratioZeta_of_cl`, `hasDerivAt_ratioZ_of_cl`, `hasDerivAt_auxLyapZ_ratioZ_le`:
  exact off-axis derivatives of $\zeta, z, \mathcal{V}(z)$ along \eqref{eq:CL_syst}.
- `closedLoopSol_mem_stateDomain`, `closedLoopSol_eq_zero_of_eq_zero`,
  `closedLoopSol_sign_preserved`, `closedLoopSol_ratioZ_le`: invariance, zero absorption,
  sign preservation, and global $z$-bound.
- `closedLoopSol_unique`, `exists_closedLoopSol`, `closedLoop_prop1`: Proposition 1 global
  existence, uniqueness, and $\mathbb{X}$-invariance.
- `hasDerivAt_scaledTime`, `hasDerivWithinAt_scaledTime`, `scaledTime_strictMonoOn`,
  `auxSol_to_closedLoopSol_on`, `closedLoopSol_to_auxSol_on`: bi-directional time scaling
  \eqref{eq:newtime}.

## Source correspondence

- `LAST_version_for_Arxiv.tex` (`arXiv:2406.14000v3`):
  Section 3.1 time scaling \eqref{eq:newtime} and Proposition 1 (L371–413), Section 3.3
  $\zeta$/$z$/$\mathcal{V}(z)$ dynamics and $z$-bound (L535–607).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2406_14000

section Helpers

private lemma integral_nonpos_of_le_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ s ∈ Icc a b, f s ≤ 0) :
    ∫ s in a..b, f s ≤ 0 := by
  simpa [intervalIntegral.integral_zero] using
    intervalIntegral.integral_mono_on hab hf intervalIntegrable_const h

private lemma continuousWithinAt_Iio_of_Ici {α : Type*} [TopologicalSpace α] {f : ℝ → α} {t : ℝ}
    (hf : ContinuousOn f (Ici 0)) (ht : 0 < t) : ContinuousWithinAt f (Iio t) t :=
  (hf.continuousWithinAt ht.le).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ico_mem_nhdsLT ht) fun _ hr ↦ hr.1)

private lemma continuousOn_Ici_of_eqOn_Icc {α : Type*} [TopologicalSpace α] {x : ℝ → α}
    (h : ∀ t ≥ 0, ∃ T > t, ∃ y : ℝ → α, ContinuousOn y (Icc 0 T) ∧ EqOn x y (Icc 0 T)) :
    ContinuousOn x (Ici 0) := fun t ht ↦ by
  obtain ⟨T, htT, y, hy, heq⟩ := h t ht; have hmem : Icc 0 T ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds htT)] with s h1 h2
    exact ⟨h1, h2.le⟩
  exact ((hy t ⟨ht, htT.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
    (Filter.mem_of_superset hmem heq) (heq ⟨ht, htT.le⟩)

private lemma exists_first_le {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ}
    (hs : IsClosed s) (h0 : ∀ t ∈ s, 0 ≤ t) (hIcc : ∀ t ∈ s, Icc 0 t ⊆ s)
    (hf : ContinuousOn f s) (hf0 : c < f 0) (hex : ∃ t ∈ s, f t ≤ c) :
    ∃ t₀ ∈ s, 0 < t₀ ∧ f t₀ = c ∧ (∀ t ∈ Ico 0 t₀, c < f t) ∧ ∀ t ∈ Icc 0 t₀, c ≤ f t := by
  set S : Set ℝ := s ∩ f ⁻¹' Iic c; set t₀ : ℝ := sInf S
  have hbdd : BddBelow S := ⟨0, fun _ ht ↦ h0 _ ht.1⟩
  have ht₀ : t₀ ∈ S := (hf.preimage_isClosed_of_isClosed hs isClosed_Iic).csInf_mem hex hbdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne (h0 _ ht₀.1) fun h ↦ not_le_of_gt hf0 (h ▸ ht₀.2)
  have hIco : ∀ r ∈ Ico 0 t₀, c < f r := fun r hr ↦ by
    by_contra hle; push Not at hle
    linarith [csInf_le hbdd ⟨hIcc _ ht₀.1 ⟨hr.1, hr.2.le⟩, hle⟩, hr.2]
  have hge : c ≤ f t₀ := ge_of_tendsto (f := f)
    ((hf.continuousWithinAt ht₀.1).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsLT ht₀_pos) fun _ hr ↦ hIcc _ ht₀.1 ⟨hr.1, hr.2.le⟩))
    (Filter.eventually_of_mem (Ico_mem_nhdsLT ht₀_pos) fun r hr ↦ (hIco r hr).le)
  exact ⟨t₀, ht₀.1, ht₀_pos, le_antisymm ht₀.2 hge, hIco,
    fun t ht ↦ ht.2.eq_or_lt.elim (fun h ↦ h ▸ hge) fun h ↦ (hIco t ⟨ht.1, h⟩).le⟩

private lemma exists_last_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hfa : f a ≤ c) (hfb : c < f b) :
    ∃ t₀ ∈ Icc a b, t₀ < b ∧ f t₀ = c ∧ ∀ t ∈ Ioc t₀ b, c < f t := by
  have hmap : MapsTo (fun s ↦ b - s) (Icc 0 (b - a)) (Icc a b) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨u₀, hu₀, hu₀_pos, hu₀_eq, hgt, _⟩ := exists_first_le isClosed_Icc (fun _ h ↦ h.1)
    (fun _ h ↦ Icc_subset_Icc_right h.2) (hf.comp (continuousOn_const.sub continuousOn_id) hmap)
    (by simpa using hfb) ⟨b - a, ⟨sub_nonneg.mpr hab, le_rfl⟩, by simpa using hfa⟩
  exact ⟨b - u₀, hmap hu₀, by linarith, hu₀_eq, fun t ht ↦ by
    simpa [sub_sub_cancel] using hgt (b - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩⟩

private lemma ae_mem_Ioo_restrict (a b : ℝ) : ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ Ioo a b := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff, measure_singleton],
    show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton]] with t h1 h2 ht
  exact ⟨ht.1.lt_of_ne' h1, ht.2.lt_of_ne h2⟩

private lemma coord_aci {x : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hx : ODE.IsAbsolutelyContinuousOn x a b) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun s ↦ x s i) a b :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval
    (hx.absolutelyContinuousOnInterval hab)

private lemma coord_sub_eq_integral {v x : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hv : IntervalIntegrable v volume a b)
    (hrep : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, v s) (i : Fin 2) :
    x b i - x a i = ∫ s in a..b, v s i := by
  have hproj : (∫ s in a..b, v s i) = (∫ s in a..b, v s) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hv
  have hpt := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) (hrep b (right_mem_Icc.mpr hab))
  simp only [PiLp.add_apply] at hpt; linarith

private lemma cl_coords_of_ne_zero {γ t : ℝ} {d : ℝ → ℝ}
    {x v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ closedLoopField γ d t x) (h0 : x 0 ≠ 0) :
    v 0 = x 1 ∧ v 1 = -|x 0|⁻¹ * (γ * x 0 + |x 1| * x 1) + d t := by
  rw [mem_closedLoopField_iff, controlSet_of_ne_zero h0] at hv
  rcases hv with ⟨h1, u, hu, h2⟩; rw [mem_singleton_iff] at hu
  exact ⟨h1, by rw [h2, hu, controlLaw_of_ne_zero h0]⟩

end Helpers

/-! ## 1. Dynamics of $\zeta$ and $z$ on $\{x_1 \neq 0\}$ -/

section RatioDynamics

/-- Exact time derivative of $\zeta(x) = x_2 / x_1$ along the closed-loop system \eqref{eq:CL_syst}
off $\mathcal{X}$ (Section 3.3 L540–545). -/
theorem hasDerivAt_ratioZeta_of_cl {γ t : ℝ} {d : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    (hx : HasDerivAt x v t) (hv : v ∈ closedLoopField γ d t (x t)) (h0 : x t 0 ≠ 0) :
    HasDerivAt (fun s ↦ ratioZeta (x s))
      ((d t * ODE.scalarSgn (x t 0) - γ) / |x t 0| -
        if 0 < ratioZeta (x t) then 2 * (ratioZeta (x t)) ^ 2 else 0) t := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_euclidean2_iff.mp hx
  obtain ⟨hv0, hv1⟩ := cl_coords_of_ne_zero hv h0
  refine ((hd1.div hd0 h0).congr_deriv ?_).congr_of_eventuallyEq
    ((hd0.continuousAt.eventually_ne h0).mono fun _ hs ↦ ratioZeta_of_ne_zero hs)
  rw [ratioZeta_of_ne_zero h0, hv0, hv1]
  rcases lt_or_gt_of_ne h0 with hx0 | hx0 <;> rcases lt_trichotomy (x t 1) 0 with hx1 | hx1 | hx1
  · rw [ite_eq_left (div_pos_of_neg_of_neg hx1 hx0), ODE.scalarSgn_of_neg hx0, abs_of_neg hx0,
      abs_of_neg hx1]; field_simp [hx0.ne']; ring
  · rw [hx1, zero_div, ite_eq_right (lt_irrefl _), ODE.scalarSgn_of_neg hx0, abs_of_neg hx0]
    field_simp [hx0.ne']; ring
  · rw [ite_eq_right (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hx1.le hx0.le)),
      ODE.scalarSgn_of_neg hx0, abs_of_neg hx0, abs_of_pos hx1]; field_simp [hx0.ne']; ring
  · rw [ite_eq_right (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hx1.le hx0.le)),
      ODE.scalarSgn_of_pos hx0, abs_of_pos hx0, abs_of_neg hx1]; field_simp [hx0.ne']; ring
  · rw [hx1, zero_div, ite_eq_right (lt_irrefl _), ODE.scalarSgn_of_pos hx0, abs_of_pos hx0]
    field_simp [hx0.ne']; ring
  · rw [ite_eq_left (div_pos hx1 hx0), ODE.scalarSgn_of_pos hx0, abs_of_pos hx0, abs_of_pos hx1]
    field_simp [hx0.ne']; ring

/-- Exact time derivative of $z(x) = x_2^2 / |x_1|$ along the closed-loop system \eqref{eq:CL_syst}
off $\mathcal{X}$ (Section 3.3 L556–557). -/
theorem hasDerivAt_ratioZ_of_cl {γ t : ℝ} {d : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    (hx : HasDerivAt x v t) (hv : v ∈ closedLoopField γ d t (x t)) (h0 : x t 0 ≠ 0) :
    HasDerivAt (fun s ↦ ratioZ (x s))
      ((|x t 1| / |x t 0|) *
        (2 * ODE.scalarSgn (x t 1) * (d t - γ * ODE.scalarSgn (x t 0)) -
          (2 + ODE.scalarSgn (x t 0) * ODE.scalarSgn (x t 1)) * ratioZ (x t))) t := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_euclidean2_iff.mp hx
  obtain ⟨hv0, hv1⟩ := cl_coords_of_ne_zero hv h0
  have hnum : HasDerivAt (fun s ↦ (x s 1) ^ 2) (2 * x t 1 * v 1) t := by
    simpa [pow_one] using hd1.fun_pow 2
  have hden : HasDerivAt (fun s ↦ |x s 0|) (ODE.scalarSgn (x t 0) * v 0) t := by
    simpa only [Function.comp_def] using (hasDerivAt_abs_of_ne_zero h0).comp t hd0
  refine ((hnum.div hden (abs_pos.mpr h0).ne').congr_deriv ?_).congr_of_eventuallyEq
    ((hd0.continuousAt.eventually_ne h0).mono fun _ hs ↦ ratioZ_of_ne_zero hs)
  rw [ratioZ_of_ne_zero h0, hv0, hv1]
  rcases lt_trichotomy (x t 1) 0 with hx1 | hx1 | hx1
  · rcases lt_or_gt_of_ne h0 with hx0 | hx0 <;>
      simp only [ODE.scalarSgn_of_neg, ODE.scalarSgn_of_pos, abs_of_neg, abs_of_pos, hx0, hx1] <;>
      (field_simp [hx0.ne']; ring)
  · simp [hx1]
  · rcases lt_or_gt_of_ne h0 with hx0 | hx0 <;>
      simp only [ODE.scalarSgn_of_neg, ODE.scalarSgn_of_pos, abs_of_neg, abs_of_pos, hx0, hx1] <;>
      (field_simp [hx0.ne']; ring)

private lemma ratioZ_deriv_bound {γ D dVal : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 0 ≤ γ) (hd : |dVal| ≤ D) :
    2 * ODE.scalarSgn (x 1) * (dVal - γ * ODE.scalarSgn (x 0)) -
        (2 + ODE.scalarSgn (x 0) * ODE.scalarSgn (x 1)) * ratioZ x ≤
      2 * (D + γ) - ratioZ x := by
  have hs0 := ODE.abs_scalarSgn_le_one (x 0); have hs1 := ODE.abs_scalarSgn_le_one (x 1)
  have h1 : ODE.scalarSgn (x 1) * (dVal - γ * ODE.scalarSgn (x 0)) ≤ D + γ :=
    ((le_abs_self _).trans (abs_mul _ _).le).trans <|
      (mul_le_mul hs1 ((abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hγ]))
        (abs_nonneg _) zero_le_one).trans (by nlinarith)
  have hmul : |ODE.scalarSgn (x 0) * ODE.scalarSgn (x 1)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (ODE.scalarSgn (x 0)), abs_nonneg (ODE.scalarSgn (x 1))]
  nlinarith [(abs_le.mp hmul).1, ratioZ_nonneg x]

/-- Dissipation inequality $\dot{\mathcal{V}}(z) \le \frac{|x_2|}{|x_1|}(2(D+\gamma)^2 -
\mathcal{V}(z))$ for $\mathcal{V}(z) = \frac{1}{2} z^2$ along \eqref{eq:CL_syst} off
$\mathcal{X}$ (Section 3.3 L596–599). -/
theorem hasDerivAt_auxLyapZ_ratioZ_le {γ D t : ℝ} {d : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    (hγ : 0 ≤ γ) (hd : |d t| ≤ D)
    (hx : HasDerivAt x v t) (hv : v ∈ closedLoopField γ d t (x t)) (h0 : x t 0 ≠ 0) :
    ∃ w : ℝ, HasDerivAt (fun s ↦ auxLyapZ (ratioZ (x s))) w t ∧
      w ≤ (|x t 1| / |x t 0|) * (2 * (D + γ) ^ 2 - auxLyapZ (ratioZ (x t))) := by
  set inner := 2 * ODE.scalarSgn (x t 1) * (d t - γ * ODE.scalarSgn (x t 0)) -
      (2 + ODE.scalarSgn (x t 0) * ODE.scalarSgn (x t 1)) * ratioZ (x t)
  refine ⟨(|x t 1| / |x t 0|) * (ratioZ (x t) * inner), ?_, ?_⟩
  · rw [show (fun s ↦ auxLyapZ (ratioZ (x s))) = fun s ↦ (1 / 2) * (ratioZ (x s)) ^ 2 from
      funext fun s ↦ auxLyapZ_def (ratioZ (x s))]
    exact (((hasDerivAt_ratioZ_of_cl hx hv h0).fun_pow 2).const_mul (1 / 2)).congr_deriv (by ring)
  · rw [auxLyapZ_def]
    have hlin := ratioZ_deriv_bound (γ := γ) (x := x t) hγ hd
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [ratioZ_nonneg (x t), sq_nonneg (ratioZ (x t) - 2 * (D + γ))]) (by positivity)

private lemma ratioZ_le_of_solOn {γ D a b : ℝ} {d : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : 0 ≤ γ) (hab : a ≤ b)
    (hd : ∀ᵐ t ∂(volume.restrict (Icc a b)), |d t| ≤ D)
    (hx : ODE.IsNonautDiffInclusionSolOn (closedLoopField γ d) a b x)
    (h0 : ∀ t ∈ Icc a b, x t 0 ≠ 0) :
    ∀ t ∈ Icc a b, ratioZ (x t) ≤ max (ratioZ (x a)) (2 * (D + γ)) := by
  have hx_ac := hx.isAbsolutelyContinuousOn
  have hlip : LipschitzWith 1 (fun r : ℝ ↦ |r|) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by simpa [Real.dist_eq] using abs_abs_sub_abs_le u v
  have hz_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ ratioZ (x s)) a b :=
    ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab <|
      (((coord_aci hab hx_ac 1).mul (coord_aci hab hx_ac 1)).div
        (hlip.comp_absolutelyContinuousOnInterval (coord_aci hab hx_ac 0))
        fun s hs ↦ (abs_pos.mpr (h0 s (uIcc_of_le hab ▸ hs))).ne').congr fun s hs ↦ by
          simpa [sq] using (ratioZ_of_ne_zero (h0 s (uIcc_of_le hab ▸ hs))).symm
  set M : ℝ := max (ratioZ (x a)) (2 * (D + γ))
  intro t₁ ht₁; by_contra hgt; push Not at hgt
  obtain ⟨t₀, ht₀, ht₀_lt, ht₀_eq, hgt_Ioc⟩ := exists_last_le ht₁.1
    ((hz_ac.continuousOn hab).mono (Icc_subset_Icc_right ht₁.2)) (le_max_left _ _) hgt
  have hz_nonpos : ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), deriv (fun u ↦ ratioZ (x u)) s ≤ 0 := by
    have hsub : Icc t₀ t₁ ⊆ Icc a b := Icc_subset_Icc ht₀.1 ht₁.2
    filter_upwards [(hx.mono ht₀.1 ht₀_lt.le ht₁.2).ae_hasDerivAt_mem ht₀_lt.le,
      ae_restrict_of_ae_restrict_of_subset hsub hd, ae_mem_Ioo_restrict t₀ t₁]
      with s ⟨hds, hmem⟩ hds_le hs
    rw [(hasDerivAt_ratioZ_of_cl hds hmem (h0 s (hsub (Ioo_subset_Icc_self hs)))).deriv]
    have hz_gt : M < ratioZ (x s) := hgt_Ioc s ⟨hs.1, hs.2.le⟩
    have hM_ge : 2 * (D + γ) ≤ M := le_max_right _ _
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (abs_nonneg _) (abs_nonneg _))
      ((ratioZ_deriv_bound (γ := γ) (x := x s) hγ hds_le).trans (by linarith))
  have hle := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht₀_lt.le
    (hz_ac.mono ht₀.1 ht₀_lt.le ht₁.2) hz_nonpos
  linarith

/-- Uniform bound $z(x(t)) \le \max\{z(x(a)), 2(D + \gamma)\}$ on any compact interval $[a, b]
\subseteq [0, \infty)$ along which $x_1 \neq 0$ (Section 3.3 L605–607). -/
theorem ratioZ_le_on_nonzero_interval {γ D a b : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : 0 ≤ γ) (hd : IsBoundedDisturbance D d)
    (hx : IsClosedLoopSol γ d x₀ x) (ha : 0 ≤ a) (hab : a ≤ b)
    (h0 : ∀ t ∈ Icc a b, x t 0 ≠ 0) :
    ∀ t ∈ Icc a b, ratioZ (x t) ≤ max (ratioZ (x a)) (2 * (D + γ)) :=
  ratioZ_le_of_solOn hγ hab (hd.ae_abs_le_Icc hD ha)
    ((hx.2.2 (b + 1) (by linarith)).mono ha hab (by linarith)) h0

/-- Uniform bound $z(x(t)) \le \max\{z(x(a)), 2(D + \gamma)\}$ on any half-open interval $[a, b)
\subseteq [0, \infty)$ along which $x_1 \neq 0$. -/
theorem ratioZ_le_of_nonzero_Ico {γ D a b : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : 0 ≤ γ) (hd : IsBoundedDisturbance D d)
    (hx : IsClosedLoopSol γ d x₀ x) (ha : 0 ≤ a) (h0 : ∀ t ∈ Ico a b, x t 0 ≠ 0) :
    ∀ t ∈ Ico a b, ratioZ (x t) ≤ max (ratioZ (x a)) (2 * (D + γ)) := fun t ht ↦
  ratioZ_le_on_nonzero_interval hD hγ hd hx ha ht.1
    (fun s hs ↦ h0 s ⟨hs.1, hs.2.trans_lt ht.2⟩) t ⟨ht.1, le_rfl⟩

end RatioDynamics

/-! ## 2. Automatic $\mathbb{X}$-Invariance, Zero Absorption, and Non-Overshooting -/

section DomainInvariance

private lemma coord0_sub_eq_integral_coord1 {γ a b c d_t : ℝ} {d : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : ODE.IsNonautDiffInclusionSolOn (closedLoopField γ d) a b x)
    (hac : a ≤ c) (hcd : c ≤ d_t) (hdb : d_t ≤ b) :
    x d_t 0 - x c 0 = ∫ s in c..d_t, x s 1 := by
  obtain ⟨v, hv, hrep, hae⟩ := hx.mono hac hcd hdb
  rw [coord_sub_eq_integral hcd hv hrep 0]
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  exact hae.mono fun s hs hmem ↦ (hs (Ioc_subset_Icc_self (uIoc_of_le hcd ▸ hmem))).1

private lemma coord1_nonpos_of_pos_coord0_solOn {γ D a b : ℝ} {d : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : D ≤ γ) (hab : a ≤ b)
    (hd : ∀ᵐ t ∂(volume.restrict (Icc a b)), |d t| ≤ D)
    (hx : ODE.IsNonautDiffInclusionSolOn (closedLoopField γ d) a b x)
    (hpos : ∀ s ∈ Ioc a b, 0 < x s 0) (ha1 : x a 1 ≤ 0) :
    ∀ s ∈ Icc a b, x s 1 ≤ 0 := by
  intro s₁ hs₁; by_contra hgt; push Not at hgt
  obtain ⟨s₀, hs₀, hs₀_lt, hs₀_eq, hpos1⟩ := exists_last_le hs₁.1
    ((continuousOn_euclidean2_iff.mp (hx.isAbsolutelyContinuousOn.continuousOn hab)).2.mono
      (Icc_subset_Icc_right hs₁.2)) ha1 hgt
  obtain ⟨v, hv, hrep, hae⟩ := hx.mono hs₀.1 hs₀_lt.le hs₁.2
  have hsub := coord_sub_eq_integral hs₀_lt.le hv hrep 1
  have hv₁_nonpos : ∀ᵐ s ∂(volume.restrict (Icc s₀ s₁)), v s 1 ≤ 0 := by
    filter_upwards [hae, ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs₀.1 hs₁.2) hd,
      ae_mem_Ioo_restrict s₀ s₁] with s ⟨_, u, hu, huv⟩ hds hs
    have hx0 : 0 < x s 0 := hpos s ⟨hs₀.1.trans_lt hs.1, hs.2.le.trans hs₁.2⟩
    have hx1 : 0 < x s 1 := hpos1 s ⟨hs.1, hs.2.le⟩
    rw [controlSet_of_ne_zero hx0.ne', mem_singleton_iff] at hu
    rw [huv, hu, controlLaw_of_ne_zero hx0.ne', abs_of_pos hx0, abs_of_pos hx1,
      show -(x s 0)⁻¹ * (γ * x s 0 + x s 1 * x s 1) + d s =
        -γ - (x s 1) ^ 2 / x s 0 + d s by field_simp [hx0.ne']; ring]
    have hsq : 0 ≤ (x s 1) ^ 2 / x s 0 := by positivity
    linarith [(abs_le.mp hds).2]
  have hint_nonpos : ∫ s in s₀..s₁, v s 1 ≤ 0 := by
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    rw [← intervalIntegral.integral_zero (a := s₀) (b := s₁)]
    exact intervalIntegral.integral_mono_ae_restrict hs₀_lt.le
      ⟨p1.integrable_comp hv.1, p1.integrable_comp hv.2⟩ intervalIntegrable_const hv₁_nonpos
  linarith [hs₀_eq]

private lemma closedLoopSol_mem_stateDomain_of_pos {γ D T : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : 0 ≤ γ) (hd : IsBoundedDisturbance D d)
    (hx : IsClosedLoopSol γ d x₀ x) (hT : 0 < T) : x T ∈ stateDomain := by
  by_contra hnot; rw [mem_stateDomain_iff, not_or, not_ne_iff] at hnot
  have hT0 : x T 0 = 0 := hnot.1
  have hT1 : x T 1 ≠ 0 := fun h1 ↦ hnot.2 (euclidean2_eq_zero_iff.mpr ⟨hT0, h1⟩); clear hnot
  wlog h1' : 0 < x T 1 generalizing d x₀ x
  · exact this hd.neg hx.neg (by simp [hT0]) (by simp [hT1])
      (by simp [lt_of_le_of_ne (not_lt.mp h1') hT1])
  have hcont_at := continuousWithinAt_Iio_of_Ici hx.continuousOn hT
  have hcont1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt
    |>.comp_continuousWithinAt hcont_at
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont1.eventually (Ioi_mem_nhds h1'))
  set a : ℝ := T - min (δ / 2) (T / 2)
  have ha0 : 0 < a := by linarith [min_le_right (δ / 2) (T / 2)]
  have haT : a < T := by linarith [lt_min (half_pos hδ) (half_pos hT)]
  have hpos1 : ∀ r ∈ Icc a T, 0 < x r 1 := fun r hr ↦ hr.2.eq_or_lt.elim (fun h ↦ h ▸ h1')
    fun hlt ↦ hball ⟨by
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
      linarith [hr.1, min_le_left (δ / 2) (T / 2)], hlt⟩
  have hnz_Ico : ∀ s ∈ Ico a T, x s 0 ≠ 0 := fun s hs ↦ by
    have hsub := coord0_sub_eq_integral_coord1 (hx.2.2 T hT) (ha0.le.trans hs.1) hs.2.le le_rfl
    have hint_pos := intervalIntegral.integral_pos hs.2
      (continuousOn_euclidean2_iff.mp (hx.continuousOn.mono fun _ (hr : _ ∈ Icc s T) ↦
        ha0.le.trans (hs.1.trans hr.1))).2
      (fun r hr ↦ (hpos1 r ⟨hs.1.trans hr.1.le, hr.2⟩).le) ⟨T, right_mem_Icc.mpr hs.2.le, h1'⟩
    linarith
  have hzbnd := ratioZ_le_of_nonzero_Ico hD hγ hd hx ha0.le hnz_Ico
  have hle := le_of_tendsto_of_tendsto (hcont1.pow 2)
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp_continuousWithinAt
      hcont_at).abs.const_mul (max (ratioZ (x a)) (2 * (D + γ))))
    (Filter.eventually_of_mem (Ico_mem_nhdsLT haT) fun s hs ↦ by
      have hz := hzbnd s hs
      rwa [ratioZ_of_ne_zero (hnz_Ico s hs), div_le_iff₀ (abs_pos.mpr (hnz_Ico s hs))] at hz)
  change (x T 1) ^ 2 ≤ _ * |x T 0| at hle; rw [hT0, abs_zero, mul_zero] at hle; nlinarith

/-- Forward invariance of $\mathbb{X}$ along every closed-loop solution starting in $\mathbb{X}$
(Proposition 1, Section 3.1 L409–413). -/
theorem closedLoopSol_mem_stateDomain {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : 0 ≤ γ) (hd : IsBoundedDisturbance D d)
    (hx : IsClosedLoopSol γ d x₀ x) (hx₀ : x₀ ∈ stateDomain) :
    ∀ t ≥ 0, x t ∈ stateDomain := fun t ht ↦
  ht.eq_or_lt.elim (fun h ↦ by simpa [← h, hx.init] using hx₀)
    (closedLoopSol_mem_stateDomain_of_pos hD hγ hd hx)

/-- Zero absorption: any closed-loop solution reaching `0` at time `t₀ ≥ 0` remains identically `0`
for all `t ≥ t₀` whenever `0 ≤ D ≤ γ`. -/
theorem closedLoopSol_eq_zero_of_eq_zero {γ D t₀ : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D ≤ γ) (hd : IsBoundedDisturbance D d)
    (hx : IsClosedLoopSol γ d x₀ x) (ht₀ : 0 ≤ t₀) (hzero : x t₀ = 0) :
    ∀ t ≥ t₀, x t = 0 := by
  intro t₁ ht₁; by_contra hne
  have hlt : t₀ < t₁ := lt_of_le_of_ne ht₁ (fun h ↦ hne (h ▸ hzero))
  have ht₁_pos : 0 < t₁ := ht₀.trans_lt hlt
  have ht₁0_ne : x t₁ 0 ≠ 0 := fun h0 ↦ hne (eq_zero_of_mem_stateDomain_of_coord0_eq_zero
    (closedLoopSol_mem_stateDomain_of_pos hD (hD.trans hγ) hd hx ht₁_pos) h0)
  clear ht₁ hne
  wlog hpos' : 0 < x t₁ 0 generalizing d x₀ x
  · exact this hd.neg hx.neg (by simp [hzero]) (by simp [ht₁0_ne])
      (by simp [lt_of_le_of_ne (not_lt.mp hpos') ht₁0_ne])
  obtain ⟨tStar, htStar, htStar_lt, htStar_eq, hpos_Ioc⟩ := exists_last_le hlt.le
    (continuousOn_euclidean2_iff.mp
      (hx.continuousOn.mono fun _ (hs : _ ∈ Icc t₀ t₁) ↦ ht₀.trans hs.1)).1 (by simp [hzero]) hpos'
  have htStar_zero : x tStar = 0 := (ht₀.trans htStar.1).eq_or_lt.elim
    (fun h0 ↦ by simpa [le_antisymm (by linarith) htStar.1] using hzero)
    (fun hpos_s ↦ eq_zero_of_mem_stateDomain_of_coord0_eq_zero
      (closedLoopSol_mem_stateDomain_of_pos hD (hD.trans hγ) hd hx hpos_s) htStar_eq)
  have hsol_sub := (hx.2.2 t₁ ht₁_pos).mono (ht₀.trans htStar.1) htStar_lt.le le_rfl
  linarith [coord0_sub_eq_integral_coord1 hsol_sub le_rfl htStar_lt.le le_rfl,
    integral_nonpos_of_le_zero htStar_lt.le
      ((continuousOn_euclidean2_iff.mp (hx.continuousOn.mono fun _ (hs : _ ∈ Icc tStar t₁) ↦
        (ht₀.trans htStar.1).trans hs.1)).2.intervalIntegrable_of_Icc htStar_lt.le)
      (coord1_nonpos_of_pos_coord0_solOn hγ htStar_lt.le
        (hd.ae_abs_le_Icc hD (ht₀.trans htStar.1)) hsol_sub hpos_Ioc (by simp [htStar_zero])),
    htStar_eq]

/-- Non-overshooting sign preservation and zero absorption on $\mathbb{X}$ for all `0 ≤ D ≤ γ`. -/
theorem closedLoopSol_sign_preserved {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D ≤ γ) (hd : IsBoundedDisturbance D d) (hx : IsClosedLoopSol γ d x₀ x) :
    (0 < x₀ 0 → ∀ t ≥ 0, 0 ≤ x t 0) ∧ (x₀ 0 < 0 → ∀ t ≥ 0, x t 0 ≤ 0) ∧
      (x₀ ∈ stateDomain → ∀ t₀ ≥ 0, x t₀ 0 = 0 → ∀ t ≥ t₀, x t = 0) := by
  have hzero_abs : ∀ {d' x₀' x'}, IsBoundedDisturbance D d' → IsClosedLoopSol γ d' x₀' x' →
      x₀' ∈ stateDomain → ∀ t₀ ≥ 0, x' t₀ 0 = 0 → ∀ t ≥ t₀, x' t = 0 :=
    fun hd' hx' hx₀' t₀ ht₀ h0 t ht ↦ closedLoopSol_eq_zero_of_eq_zero hD hγ hd' hx' ht₀
      (eq_zero_of_mem_stateDomain_of_coord0_eq_zero
        (closedLoopSol_mem_stateDomain hD (hD.trans hγ) hd' hx' hx₀' t₀ ht₀) h0) t ht
  have hpos_branch : ∀ {d' x₀' x'}, IsBoundedDisturbance D d' → IsClosedLoopSol γ d' x₀' x' →
      0 < x₀' 0 → ∀ t ≥ 0, 0 ≤ x' t 0 := fun hd' hx' h0' t ht ↦ by
    by_contra hneg; push Not at hneg
    obtain ⟨t₀, ht₀, ht₀0⟩ := intermediate_value_Icc' ht
      (continuousOn_euclidean2_iff.mp (hx'.continuousOn.mono Icc_subset_Ici_self)).1
      ⟨hneg.le, by simpa [hx'.init] using h0'.le⟩
    simp [hzero_abs hd' hx' (Or.inl h0'.ne') t₀ ht₀.1 ht₀0 t ht₀.2] at hneg
  exact ⟨hpos_branch hd hx,
    fun hneg t ht ↦ by simpa using hpos_branch hd.neg hx.neg (by simpa) t ht, hzero_abs hd hx⟩

/-- Global $z$-bound $z(x(t)) \le \max\{z(x_0), 2(D + \gamma)\}$ for all `t ≥ 0` along any
closed-loop solution starting in $\mathbb{X}$ (Section 3.3 L605–607). -/
theorem closedLoopSol_ratioZ_le {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D ≤ γ) (hd : IsBoundedDisturbance D d)
    (hx : IsClosedLoopSol γ d x₀ x) (hx₀ : x₀ ∈ stateDomain) :
    ∀ t ≥ 0, ratioZ (x t) ≤ max (ratioZ x₀) (2 * (D + γ)) := fun t ht ↦ by
  by_cases hhit : ∃ s ∈ Icc 0 t, x s 0 = 0
  · obtain ⟨s, hs, hs0⟩ := hhit
    rw [(closedLoopSol_sign_preserved hD hγ hd hx).2.2 hx₀ s hs.1 hs0 t hs.2, ratioZ_zero]
    exact (by linarith : (0 : ℝ) ≤ 2 * (D + γ)).trans (le_max_right _ _)
  · push Not at hhit
    simpa [hx.init] using ratioZ_le_on_nonzero_interval hD (hD.trans hγ) hd hx le_rfl ht hhit t
      (right_mem_Icc.mpr ht)

end DomainInvariance

/-! ## 3. Global Uniqueness and Existence (Proposition 1) -/

section WellPosedness

private def clampBox (δ R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (max δ (min R (x 0))) (max (-R) (min R (x 1)))

private lemma clampBox_mem {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (x : EuclideanSpace ℝ (Fin 2)) :
    clampBox δ R x 0 ∈ Icc δ R ∧ |clampBox δ R x 1| ≤ R :=
  ⟨⟨le_max_left _ _, max_le hδR (min_le_left _ _)⟩,
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩

private lemma clampBox_eq_self {δ R : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 ∈ Icc δ R) (h1 : |x 1| ≤ R) : clampBox δ R x = x := by
  rw [abs_le] at h1; ext i; fin_cases i
  · change max δ (min R (x 0)) = x 0; rw [min_eq_right h0.2, max_eq_right h0.1]
  · change max (-R) (min R (x 1)) = x 1; rw [min_eq_right h1.2, max_eq_right h1.1]

private noncomputable def clampedField (γ D δ R : ℝ) (d : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let p := clampBox δ R x; vec2 (p 1) (-γ - |p 1| * p 1 / p 0 + clampDist D d t)

private lemma clampedField_mem_closedLoop {γ D δ R t : ℝ} {d : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hδ : 0 < δ) (h0 : x 0 ∈ Icc δ R) (h1 : |x 1| ≤ R) :
    clampedField γ D δ R d t x ∈ closedLoopField γ (clampDist D d) t x := by
  have hx0 : 0 < x 0 := hδ.trans_le h0.1; have hcl := clampBox_eq_self h0 h1
  rw [mem_closedLoopField_iff, controlSet_of_ne_zero hx0.ne']
  refine ⟨by simp [clampedField, hcl], controlLaw γ x, rfl, ?_⟩
  simp only [clampedField, hcl, vec2_coord1, controlLaw_of_ne_zero hx0.ne', abs_of_pos hx0]
  field_simp [hx0.ne']; ring

private lemma isCaratheodoryLipschitzOn_clampedField {γ D δ R a b : ℝ} {d : ℝ → ℝ}
    (hD : 0 ≤ D) (hδ : 0 < δ) (hδR : δ ≤ R) (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : IsBoundedDisturbance D d) :
    ODE.IsCaratheodoryLipschitzOn (clampedField γ D δ R d) a b
      (fun _ ↦ 1 + 2 * R / δ + R ^ 2 / δ ^ 2) := by
  have hR : 0 ≤ R := hδ.le.trans hδR
  have hvec : Continuous (fun r : ℝ ↦ vec2 0 r) :=
    continuousOn_univ.mp (continuousOn_euclidean2_iff.mpr ⟨continuousOn_const, continuousOn_id⟩)
  have hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ clampedField γ D δ R d t x)
      (volume.restrict (Icc a b)) := fun x ↦ by
    rw [show (fun t ↦ clampedField γ D δ R d t x) =
        fun t ↦ vec2 (clampBox δ R x 1) (-γ - |clampBox δ R x 1| * clampBox δ R x 1 /
          clampBox δ R x 0) + vec2 0 (clampDist D d t) by
      ext t i; fin_cases i <;> simp [clampedField]]
    exact aestronglyMeasurable_const.add (hvec.comp_aestronglyMeasurable
      ((hd.clampDist hD).1.mono_set fun _ (hs : _ ∈ Icc a b) ↦ ha.trans hs.1))
  have hint0 : IntegrableOn (fun t ↦ clampedField γ D δ R d t 0) (Icc a b) :=
    (integrableOn_const (C := |γ| + D) (hs := measure_Icc_lt_top.ne)).mono' (hmeas 0)
      (Eventually.of_forall fun t ↦ (norm_le_abs_add_abs _).trans (by
        have hcl0 : clampBox δ R 0 = vec2 δ 0 := by
          ext i; fin_cases i <;>
            simp [clampBox, min_eq_right hR, max_eq_left hδ.le, max_eq_right (neg_nonpos.mpr hR)]
        simp only [clampedField, hcl0, vec2_coord0, vec2_coord1, abs_zero, zero_mul, zero_div,
          sub_zero, zero_add]
        exact (abs_add_le (-γ) _).trans (by rw [abs_neg]; linarith [abs_clampDist_le hD d t])))
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ by positivity, hmeas, hint0, Eventually.of_forall fun t x y ↦ ?_⟩
  set p := clampBox δ R x; set q := clampBox δ R y
  obtain ⟨hp0, hp1⟩ := clampBox_mem hδ hδR x; obtain ⟨hq0, hq1⟩ := clampBox_mem hδ hδR y
  have hp0_pos : 0 < p 0 := hδ.trans_le hp0.1; have hq0_pos : 0 < q 0 := hδ.trans_le hq0.1
  have hcl_lip : ∀ a b r s : ℝ, |max a (min b r) - max a (min b s)| ≤ |r - s| := fun a b r s ↦ by
    have h1 := abs_max_sub_max_le_max a (min b r) a (min b s)
    have h2 := abs_min_sub_min_le_max b r b s; simp only [sub_self, abs_zero] at h1 h2
    exact h1.trans (max_le (abs_nonneg _) (h2.trans (max_le (abs_nonneg _) le_rfl)))
  have hd0 : |p 0 - q 0| ≤ ‖x - y‖ :=
    (hcl_lip δ R (x 0) (y 0)).trans (by simpa using abs_coord0_le_norm (x - y))
  have hd1 : |p 1 - q 1| ≤ ‖x - y‖ :=
    (hcl_lip (-R) R (x 1) (y 1)).trans (by simpa using abs_coord1_le_norm (x - y))
  have hmul_sub : |(|q 1| * q 1) - (|p 1| * p 1)| ≤ (|q 1| + |p 1|) * |q 1 - p 1| := by
    rcases le_total 0 (q 1) with ha | ha <;> rcases le_total 0 (p 1) with hb | hb <;>
      simp only [abs_of_nonneg, abs_of_nonpos, *] <;>
      rw [abs_le] <;> constructor <;> nlinarith [le_abs_self (q 1 - p 1), neg_abs_le (q 1 - p 1)]
  have hdiff1 : |clampedField γ D δ R d t x 1 - clampedField γ D δ R d t y 1| ≤
      (2 * R / δ + R ^ 2 / δ ^ 2) * ‖x - y‖ := by
    rw [show clampedField γ D δ R d t x 1 - clampedField γ D δ R d t y 1 =
        (|q 1| * q 1 - |p 1| * p 1) / p 0 + (|q 1| * q 1) * (p 0 - q 0) / (p 0 * q 0) by
      change (-γ - |p 1| * p 1 / p 0 + clampDist D d t) -
          (-γ - |q 1| * q 1 / q 0 + clampDist D d t) = _
      field_simp [hp0_pos.ne', hq0_pos.ne']; ring]
    have ha1 : |(|q 1| * q 1 - |p 1| * p 1) / p 0| ≤ (2 * R / δ) * ‖x - y‖ := by
      rw [abs_div, abs_of_pos hp0_pos]
      exact (div_le_div₀ (c := 2 * R * ‖x - y‖) (by positivity)
        (hmul_sub.trans (by
          rw [abs_sub_comm]; exact mul_le_mul (by linarith) hd1 (abs_nonneg _) (by positivity)))
        hδ hp0.1).trans_eq (by ring)
    have ha2 : |(|q 1| * q 1) * (p 0 - q 0) / (p 0 * q 0)| ≤ (R ^ 2 / δ ^ 2) * ‖x - y‖ := by
      rw [abs_div, abs_mul, abs_mul, abs_abs, ← sq, abs_of_pos (mul_pos hp0_pos hq0_pos)]
      exact (div_le_div₀ (c := R ^ 2 * ‖x - y‖) (by positivity)
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hq1 2) hd0 (abs_nonneg _) (by positivity))
        (sq_pos_of_pos hδ) (by nlinarith [hp0.1, hq0.1])).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith)
  exact (norm_le_abs_add_abs _).trans (by
    simp only [PiLp.sub_apply, clampedField, vec2_coord0] at hdiff1 ⊢; linarith)

private lemma exists_global_clampedSol {γ D δ R : ℝ} {d : ℝ → ℝ}
    (hD : 0 ≤ D) (hδ : 0 < δ) (hδR : δ ≤ R) (hd : IsBoundedDisturbance D d)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 2), y 0 = x₀ ∧ ContinuousOn y (Ici 0) ∧
      ∀ T ≥ 0, ∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, clampedField γ D δ R d s (y s) := by
  have hLip : ∀ n : ℕ, ODE.IsCaratheodoryLipschitzOn (clampedField γ D δ R d) 0 (n + 1 : ℝ)
      (fun _ ↦ 1 + 2 * R / δ + R ^ 2 / δ ^ 2) := fun n ↦
    isCaratheodoryLipschitzOn_clampedField hD hδ hδR le_rfl (by positivity) hd
  let sol : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (hLip n).forwardSol x₀
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc 0 (m + 1 : ℝ), sol m t = sol n t := fun m n hmn t ht ↦
    ((hLip m).eqOn_forwardSol_of_eq_add_intervalIntegral (((hLip n).continuousOn_forwardSol x₀).mono
      (Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)))
      (fun s hs ↦ (hLip n).forwardSol_eq_add_intervalIntegral x₀ s
        ⟨hs.1, hs.2.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩) ht).symm
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ sol ⌊max t 0⌋₊ t
  have hy_eq : ∀ n : ℕ, ∀ t ∈ Icc 0 (n + 1 : ℝ), y t = sol n t := fun n t ht ↦
    (le_total ⌊max t 0⌋₊ n).elim
      (fun hkn ↦ hagree _ n hkn t
        ⟨ht.1, by linarith [Nat.lt_floor_add_one (max t 0), le_max_left t 0]⟩)
      (fun hnk ↦ (hagree n _ hnk t ht).symm)
  refine ⟨y, (hy_eq 0 0 ⟨le_rfl, by norm_num⟩).trans ((hLip 0).forwardSol_initial x₀),
    continuousOn_Ici_of_eqOn_Icc fun t _ ↦ ⟨((⌊t⌋₊ + 1 : ℕ) + 1 : ℝ), by
      have := Nat.lt_floor_add_one t; push_cast; linarith,
      sol (⌊t⌋₊ + 1), (hLip (⌊t⌋₊ + 1)).continuousOn_forwardSol x₀, hy_eq (⌊t⌋₊ + 1)⟩,
    fun T _ t ht ↦ ?_⟩
  set n : ℕ := ⌊T⌋₊
  have htn : t ∈ Icc 0 (n + 1 : ℝ) := ⟨ht.1, ht.2.trans (Nat.lt_floor_add_one T).le⟩
  rw [hy_eq n t htn]; dsimp only [sol]
  rw [(hLip n).forwardSol_eq_add_intervalIntegral x₀ t htn]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; simp only [hy_eq n s ⟨hs.1, hs.2.trans htn.2⟩]; rfl

private lemma eq_add_integral_clampedField_of_closedLoopSol {γ D δ R a b : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : IsBoundedDisturbance D d) (hx : IsClosedLoopSol γ d x₀ x)
    (h0 : ∀ t ∈ Icc a b, x t 0 ∈ Icc δ R) (h1 : ∀ t ∈ Icc a b, |x t 1| ≤ R) :
    ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, clampedField γ D δ R d s (x s) := by
  obtain ⟨v, _, hrep, hae⟩ := ((hx.congr_disturbance_ae (hd.ae_eq_clampDist hD)).2.2 (b + 1)
    (by linarith)).mono ha hab (by linarith)
  intro t ht; rw [hrep t ht]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hae; filter_upwards [hae] with s hs hsmem
  have hsIcc : s ∈ Icc a b :=
    Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hsmem))
  have hne : x s 0 ≠ 0 := (hδ.trans_le (h0 s hsIcc).1).ne'
  exact ((mem_closedLoopField_of_ne_zero (t := s) hne).mp (hs hsIcc)).trans
    ((mem_closedLoopField_of_ne_zero (t := s) hne).mp
      (clampedField_mem_closedLoop (γ := γ) (D := D) (d := d) (t := s) hδ (h0 s hsIcc)
        (h1 s hsIcc))).symm

/-- Global uniqueness on `[0, ∞)` of closed-loop solutions starting in $\mathbb{X}$ for all
`0 ≤ D ≤ γ` (Proposition 1, Section 3.1 L409–413). -/
theorem closedLoopSol_unique {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D ≤ γ) (hd : IsBoundedDisturbance D d) (hx₀ : x₀ ∈ stateDomain)
    (hx : IsClosedLoopSol γ d x₀ x) (hy : IsClosedLoopSol γ d x₀ y) :
    ∀ t ≥ 0, x t = y t := by
  by_contra hnot; push Not at hnot
  set S : Set ℝ := {t ≥ 0 | x t ≠ y t}; set tStar : ℝ := sInf S
  have hS_ne : S.Nonempty := by obtain ⟨t, ht, hne⟩ := hnot; exact ⟨t, ht, hne⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  have htStar_nn : 0 ≤ tStar := le_csInf hS_ne fun _ hs ↦ hs.1
  have hbefore : ∀ t ∈ Ico 0 tStar, x t = y t := fun t ht ↦ by
    by_contra hne; linarith [csInf_le hS_bdd ⟨ht.1, hne⟩, ht.2]
  have heq_at : x tStar = y tStar := htStar_nn.eq_or_lt.elim
    (fun h0 ↦ by rw [← h0, hx.init, hy.init]) fun hpos ↦
      tendsto_nhds_unique (continuousWithinAt_Iio_of_Ici hx.continuousOn hpos)
        ((continuousWithinAt_Iio_of_Ici hy.continuousOn hpos).congr'
          (Filter.eventually_of_mem (Ico_mem_nhdsLT hpos) fun s hs ↦ (hbefore s hs).symm))
  have hmem := closedLoopSol_mem_stateDomain hD (hD.trans hγ) hd hx hx₀ tStar htStar_nn
  by_cases h0 : x tStar 0 = 0
  · have hx0 := eq_zero_of_mem_stateDomain_of_coord0_eq_zero hmem h0
    obtain ⟨t, ht, hne⟩ := hnot
    refine (lt_or_ge t tStar).elim (fun hlt ↦ hne (hbefore t ⟨ht, hlt⟩)) fun hge ↦ hne ?_
    rw [closedLoopSol_eq_zero_of_eq_zero hD hγ hd hx htStar_nn hx0 t hge,
      closedLoopSol_eq_zero_of_eq_zero hD hγ hd hy htStar_nn (heq_at.symm.trans hx0) t hge]
  · clear hS_ne hS_bdd hx₀ hmem
    wlog hpos' : 0 < x tStar 0 generalizing d x₀ x y
    · have hSeq : {t ≥ 0 | (-x t) ≠ (-y t)} = {t ≥ 0 | x t ≠ y t} := by ext t; simp
      exact this hd.neg hx.neg hy.neg (by obtain ⟨t, ht, hne⟩ := hnot; exact ⟨t, ht, by simpa⟩)
        (by simpa [hSeq] using htStar_nn)
        (fun t ht ↦ congr_arg Neg.neg (hbefore t (by simpa [hSeq] using ht)))
        (by simpa [hSeq] using congr_arg Neg.neg heq_at) (by simpa [hSeq] using h0)
        (by simpa [hSeq] using lt_of_le_of_ne (not_lt.mp hpos') h0)
    set δ : ℝ := x tStar 0 / 2 with hδ_def; set R : ℝ := max (x tStar 0) |x tStar 1| + 1 with hR_def
    have hδ : 0 < δ := half_pos hpos'
    have hopen : ∀ z : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn z (Ici 0) → z tStar = x tStar →
        ∃ η > 0, ∀ t ∈ Icc tStar (tStar + η), z t 0 ∈ Icc δ R ∧ |z t 1| ≤ R := fun z hz hzeq ↦ by
      obtain ⟨η, hη, hball⟩ := Metric.continuousWithinAt_iff.mp (hz.continuousWithinAt htStar_nn)
        (min δ 1) (lt_min hδ zero_lt_one)
      refine ⟨η / 2, half_pos hη, fun t ht ↦ ?_⟩
      have hdist : ‖z t - x tStar‖ < min δ 1 := by
        rw [← hzeq, ← dist_eq_norm]; exact hball (htStar_nn.trans ht.1)
          (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])
      have h0d := abs_lt.mp ((abs_coord0_le_norm (z t - x tStar)).trans_lt hdist)
      have h1d := abs_lt.mp ((abs_coord1_le_norm (z t - x tStar)).trans_lt hdist)
      simp only [PiLp.sub_apply] at h0d h1d
      have hml := min_le_left δ 1; have hmr := min_le_right δ 1
      have hmx0 := le_max_left (x tStar 0) |x tStar 1|
      have hmx1 := le_max_right (x tStar 0) |x tStar 1|
      exact ⟨⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith [neg_abs_le (x tStar 1)], by linarith [le_abs_self (x tStar 1)]⟩⟩
    obtain ⟨η₁, hη₁, hbx⟩ := hopen x hx.continuousOn rfl
    obtain ⟨η₂, hη₂, hby⟩ := hopen y hy.continuousOn heq_at.symm
    let η : ℝ := min η₁ η₂; have hη : 0 < η := lt_min hη₁ hη₂
    have hLip := isCaratheodoryLipschitzOn_clampedField (γ := γ) (R := R) (b := tStar + η)
      hD hδ (by linarith [le_max_left (x tStar 0) |x tStar 1|]) htStar_nn (by linarith) hd
    have hfwd : ∀ z : ℝ → EuclideanSpace ℝ (Fin 2), IsClosedLoopSol γ d x₀ z → z tStar = x tStar →
        (∀ t ∈ Icc tStar (tStar + η), z t 0 ∈ Icc δ R ∧ |z t 1| ≤ R) →
        EqOn z (hLip.forwardSol (x tStar)) (Icc tStar (tStar + η)) := fun z hz hzeq hbz ↦
      hLip.eqOn_forwardSol_of_eq_add_intervalIntegral
        (hz.continuousOn.mono fun _ (ht : _ ∈ Icc tStar _) ↦ htStar_nn.trans ht.1)
        (fun t ht ↦ hzeq ▸ eq_add_integral_clampedField_of_closedLoopSol hD hδ htStar_nn
          (by linarith) hd hz (fun s hs ↦ (hbz s hs).1) (fun s hs ↦ (hbz s hs).2) t ht)
    have hx_fwd := hfwd x hx rfl fun t ht ↦
      hbx t ⟨ht.1, ht.2.trans (by linarith [min_le_left η₁ η₂])⟩
    have hy_fwd := hfwd y hy heq_at.symm fun t ht ↦
      hby t ⟨ht.1, ht.2.trans (by linarith [min_le_right η₁ η₂])⟩
    have hle : tStar + η ≤ sInf S :=
      le_csInf (by obtain ⟨t, ht, hne⟩ := hnot; exact ⟨t, ht, hne⟩) fun t ⟨ht0, hne⟩ ↦ by
        by_contra hlt; push Not at hlt
        exact (lt_or_ge t tStar).elim (fun h1 ↦ hne (hbefore t ⟨ht0, h1⟩))
          (fun h2 ↦ hne ((hx_fwd ⟨h2, hlt.le⟩).trans (hy_fwd ⟨h2, hlt.le⟩).symm))
    linarith

private lemma aPriori_bounds_pos_solOn {γ D T : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D < γ) (hT : 0 ≤ T)
    (hd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), |d t| ≤ D)
    (hy0 : y 0 = x₀) (hy : ODE.IsNonautDiffInclusionSolOn (closedLoopField γ d) 0 T y)
    (hpos : ∀ t ∈ Icc 0 T, 0 < y t 0) :
    ∀ t ∈ Icc 0 T,
      y t 0 ≤ x₀ 0 + (x₀ 1) ^ 2 / (2 * (γ - D)) ∧
        |y t 1| ≤ max (ratioZ x₀) (2 * (D + γ)) * (x₀ 0 + (x₀ 1) ^ 2 / (2 * (γ - D))) + 1 := by
  have hγD : 0 < γ - D := sub_pos.mpr hγ
  set Xmax : ℝ := x₀ 0 + (x₀ 1) ^ 2 / (2 * (γ - D)); set M : ℝ := max (ratioZ x₀) (2 * (D + γ))
  have hy_ac := hy.isAbsolutelyContinuousOn; have hy_cont := hy_ac.continuousOn hT
  have hW_bound : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, 0 ≤ y s 1) → y t 0 ≤ Xmax := fun t ht hnn ↦ by
    have h0_ac := ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval ht.1
      (coord_aci ht.1 (hy_ac.mono le_rfl ht.1 ht.2) 0)
    have h1_ac := ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval ht.1
      (coord_aci ht.1 (hy_ac.mono le_rfl ht.1 ht.2) 1)
    have hW_ac : ODE.IsAbsolutelyContinuousOn
        (fun s ↦ (γ - D) * y s 0 + (1 / 2) * (y s 1) ^ 2) 0 t :=
      ODE.isAbsolutelyContinuousOn_add
        (by simpa [smul_eq_mul] using ODE.isAbsolutelyContinuousOn_smul (γ - D) h0_ac)
        (by simpa [Real.norm_eq_abs, sq_abs] using
          ODE.isAbsolutelyContinuousOn_half_norm_sq ht.1 h1_ac)
    have hW_nonpos : ∀ᵐ s ∂(volume.restrict (Icc 0 t)),
        deriv (fun r ↦ (γ - D) * y r 0 + (1 / 2) * (y r 1) ^ 2) s ≤ 0 := by
      filter_upwards [(hy.mono le_rfl ht.1 ht.2).ae_hasDerivAt_mem ht.1,
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hd,
        ae_restrict_mem measurableSet_Icc] with s ⟨hds, hmem⟩ hds_le hs
      obtain ⟨hd0, hd1⟩ := hasDerivAt_euclidean2_iff.mp hds
      have hx0 : 0 < y s 0 := hpos s (Icc_subset_Icc_right ht.2 hs)
      obtain ⟨hv0, hv1⟩ := cl_coords_of_ne_zero hmem hx0.ne'
      rw [(((hd0.const_mul (γ - D)).fun_add ((hd1.fun_pow 2).const_mul (1 / 2))).congr_deriv
        (by ring : (γ - D) * deriv y s 0 + (1 / 2) * (2 * y s 1 ^ (2 - 1) * deriv y s 1) =
          (γ - D) * deriv y s 0 + y s 1 * deriv y s 1)).deriv,
        hv0, hv1, abs_of_pos hx0, abs_of_nonneg (hnn s hs),
        show (γ - D) * y s 1 + y s 1 * (-(y s 0)⁻¹ * (γ * y s 0 + y s 1 * y s 1) + d s) =
          y s 1 * (d s - D) - (y s 1) ^ 3 / y s 0 by field_simp [hx0.ne']; ring]
      have hcube : 0 ≤ (y s 1) ^ 3 / y s 0 := by have := hnn s hs; positivity
      nlinarith [hnn s hs, (abs_le.mp hds_le).2]
    have hle := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht.1 hW_ac hW_nonpos
    have h0eq : (γ - D) * y 0 0 + (1 / 2) * (y 0 1) ^ 2 = (γ - D) * Xmax := by
      rw [hy0]; dsimp only [Xmax]; field_simp [hγD.ne']
    nlinarith [sq_nonneg (y t 1)]
  have hz_bnd := ratioZ_le_of_solOn (by linarith) hT hd hy (fun s hs ↦ (hpos s hs).ne')
  intro t ht
  have hx0_le : y t 0 ≤ Xmax := by
    have hfrom : ∀ t₁ ∈ Icc 0 t, y t₁ 0 ≤ Xmax → y t₁ 1 ≤ 0 → y t 0 ≤ Xmax :=
      fun t₁ ht₁ hle0 hle1 ↦ by
        have hsol_sub := hy.mono ht₁.1 ht₁.2 ht.2
        linarith [coord0_sub_eq_integral_coord1 hsol_sub le_rfl ht₁.2 le_rfl,
          integral_nonpos_of_le_zero ht₁.2
            ((continuousOn_euclidean2_iff.mp (hy_cont.mono (Icc_subset_Icc ht₁.1 ht.2))).2
              |>.intervalIntegrable_of_Icc ht₁.2)
            (coord1_nonpos_of_pos_coord0_solOn hγ.le ht₁.2
              (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht₁.1 ht.2) hd)
              hsol_sub (fun s hs ↦ hpos s ⟨ht₁.1.trans hs.1.le, hs.2.trans ht.2⟩) hle1)]
    by_cases h01 : y 0 1 ≤ 0
    · exact hfrom 0 (left_mem_Icc.mpr ht.1)
        (by rw [hy0]; exact le_add_of_nonneg_right (by positivity)) h01
    · by_cases hall : ∀ s ∈ Icc 0 t, 0 ≤ y s 1
      · exact hW_bound t ht hall
      · push Not at h01 hall; obtain ⟨s, hs, hlt⟩ := hall
        obtain ⟨t₁, ht₁, _, ht₁1, _, hnn⟩ := exists_first_le isClosed_Icc (fun _ h ↦ h.1)
          (fun _ h ↦ Icc_subset_Icc_right h.2)
          (continuousOn_euclidean2_iff.mp (hy_cont.mono (Icc_subset_Icc_right ht.2))).2
          h01 ⟨s, hs, hlt.le⟩
        exact hfrom t₁ ht₁ (hW_bound t₁ ⟨ht₁.1, ht₁.2.trans ht.2⟩ hnn) ht₁1.le
  have hz := hz_bnd t ht
  rw [hy0, ratioZ_of_ne_zero (hpos t ht).ne', abs_of_pos (hpos t ht), div_le_iff₀ (hpos t ht)] at hz
  have hsq : (y t 1) ^ 2 ≤ M * Xmax := hz.trans (mul_le_mul_of_nonneg_left hx0_le
    ((by linarith : (0 : ℝ) ≤ 2 * (D + γ)).trans (le_max_right _ _)))
  exact ⟨hx0_le, by nlinarith [sq_abs (y t 1), sq_nonneg (|y t 1| - 1)]⟩

private lemma clampedSol_stays_below_R {γ D δ R T : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D < γ) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ0 : δ < x₀ 0)
    (hR_eq : R = (x₀ 0 + (x₀ 1) ^ 2 / (2 * (γ - D))) +
      max (ratioZ x₀) (2 * (D + γ)) * (x₀ 0 + (x₀ 1) ^ 2 / (2 * (γ - D))) + 2)
    (hy0 : y 0 = x₀) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_int : ∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, clampedField γ D δ R d s (y s))
    (hd : IsBoundedDisturbance D d) (hge : ∀ t ∈ Icc 0 T, δ ≤ y t 0) :
    (∀ t ∈ Icc 0 T, y t 0 < R ∧ |y t 1| < R) ∧
      ODE.IsNonautDiffInclusionSolOn (closedLoopField γ d) 0 T y := by
  have hγD : 0 < γ - D := sub_pos.mpr hγ
  set Xmax : ℝ := x₀ 0 + (x₀ 1) ^ 2 / (2 * (γ - D)); set M : ℝ := max (ratioZ x₀) (2 * (D + γ))
  have hXmax_ge : x₀ 0 ≤ Xmax := le_add_of_nonneg_right (by positivity)
  have hM0 : 0 ≤ M := (by linarith : (0 : ℝ) ≤ 2 * (D + γ)).trans (le_max_right _ _)
  have hLip := isCaratheodoryLipschitzOn_clampedField (γ := γ) (R := R) hD hδ
    (by rw [hR_eq]; nlinarith [hδ.trans hδ0]) le_rfl hT hd
  have htoSolOn : ∀ t₁ ∈ Icc 0 T, (∀ s ∈ Icc 0 t₁, y s 0 ≤ R ∧ |y s 1| ≤ R) →
      ODE.IsNonautDiffInclusionSolOn (closedLoopField γ (clampDist D d)) 0 t₁ y := fun t₁ ht₁ hb ↦
    ⟨fun s ↦ clampedField γ D δ R d s (y s),
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (hLip.integrableOn_comp hy_cont)).mono_set
        (by rw [uIcc_of_le ht₁.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht₁.2),
      fun t ht ↦ by rw [hy0]; exact hy_int t ⟨ht.1, ht.2.trans ht₁.2⟩,
      by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
         exact clampedField_mem_closedLoop hδ ⟨hge s ⟨hs.1, hs.2.trans ht₁.2⟩, (hb s hs).1⟩
           (hb s hs).2⟩
  have hno_exit : ∀ t ∈ Icc 0 T, y t 0 < R ∧ |y t 1| < R := by
    by_contra hex; push Not at hex
    have hx0_lt : max (x₀ 0) |x₀ 1| < R := by
      have h1 : ratioZ x₀ ≤ M := le_max_left _ _
      rw [ratioZ_of_ne_zero (hδ.trans hδ0).ne', abs_of_pos (hδ.trans hδ0),
        div_le_iff₀ (hδ.trans hδ0)] at h1
      have hz := h1.trans (mul_le_mul_of_nonneg_left hXmax_ge hM0)
      exact max_lt (by rw [hR_eq]; nlinarith [hδ.trans hδ0])
        (by rw [hR_eq]; nlinarith [sq_abs (x₀ 1), sq_nonneg (|x₀ 1| - 1)])
    obtain ⟨tEx, htEx, _, htEx_eq, _, hle_R⟩ := exists_first_le (f := fun s ↦ -max (y s 0) |y s 1|)
      (c := -R) isClosed_Icc (fun _ h ↦ h.1) (fun _ h ↦ Icc_subset_Icc_right h.2)
      ((continuousOn_euclidean2_iff.mp hy_cont).1.sup
        (continuousOn_euclidean2_iff.mp hy_cont).2.abs).neg (by rw [hy0]; linarith)
      (by obtain ⟨t, ht, h⟩ := hex; exact ⟨t, ht, neg_le_neg ((le_or_gt R (y t 0)).elim
        (fun h1 ↦ h1.trans (le_max_left _ _)) (fun h1 ↦ (h h1).trans (le_max_right _ _)))⟩)
    have hbnd := aPriori_bounds_pos_solOn hD hγ htEx.1
      (Eventually.of_forall fun s ↦ abs_clampDist_le hD d s) hy0
      (htoSolOn tEx htEx fun s hs ↦
        ⟨(le_max_left _ _).trans (neg_le_neg_iff.mp (hle_R s hs)),
          (le_max_right _ _).trans (neg_le_neg_iff.mp (hle_R s hs))⟩)
      (fun s hs ↦ hδ.trans_le (hge s ⟨hs.1, hs.2.trans htEx.2⟩)) tEx (right_mem_Icc.mpr htEx.1)
    have hlt_max : max (y tEx 0) |y tEx 1| < R :=
      max_lt (by rw [hR_eq]; nlinarith [hδ.trans hδ0, hbnd.1]) (by rw [hR_eq]; linarith [hbnd.2])
    linarith
  obtain ⟨v, hv, hrep, hae⟩ := htoSolOn T (right_mem_Icc.mpr hT)
    (fun s hs ↦ ⟨(hno_exit s hs).1.le, (hno_exit s hs).2.le⟩)
  refine ⟨hno_exit, v, hv, hrep, ?_⟩
  filter_upwards [hae, ae_restrict_of_ae_restrict_of_subset
    (fun _ (hs : _ ∈ Icc 0 T) ↦ hs.1) (hd.ae_eq_clampDist hD)] with s ⟨h0, u, hu, h1⟩ hds
  exact ⟨h0, u, hu, hds.symm ▸ h1⟩

private lemma exists_closedLoopSol_of_pos {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hD : 0 ≤ D) (hγ : D < γ)
    (hd : IsBoundedDisturbance D d) (hpos : 0 < x₀ 0) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2), IsClosedLoopSol γ d x₀ x := by
  classical
  have hγD : 0 < γ - D := sub_pos.mpr hγ
  set Xmax : ℝ := x₀ 0 + (x₀ 1) ^ 2 / (2 * (γ - D))
  set M : ℝ := max (ratioZ x₀) (2 * (D + γ)); set R : ℝ := Xmax + M * Xmax + 2
  have hM0 : 0 ≤ M := (by linarith : (0 : ℝ) ≤ 2 * (D + γ)).trans (le_max_right _ _)
  have hXmax_ge : x₀ 0 ≤ Xmax := le_add_of_nonneg_right (by positivity)
  let δ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n * (x₀ 0 / 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_lt : ∀ n, δ n < x₀ 0 := fun n ↦ by
    dsimp only [δ]; nlinarith [pow_le_one₀ (a := (1 / 2 : ℝ)) (n := n) (by norm_num) (by norm_num)]
  have hδ_le_R : ∀ n, δ n ≤ R := fun n ↦ by nlinarith [hδ_lt n]
  have hδ_anti : StrictAnti δ := fun m n hmn ↦
    mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn)
      (half_pos hpos)
  choose y hy0 hy_cont hy_int using
    fun n : ℕ ↦ exists_global_clampedSol (γ := γ) hD (hδ_pos n) (hδ_le_R n) hd x₀
  by_cases hstay : ∃ n, ∀ t ≥ 0, δ n ≤ y n t 0
  · obtain ⟨n, hn⟩ := hstay
    exact ⟨y n, hy0 n, hy_cont n, fun T hT ↦
      (clampedSol_stays_below_R hD hγ hT.le (hδ_pos n) (hδ_lt n) rfl (hy0 n)
        ((hy_cont n).mono Icc_subset_Ici_self) (hy_int n T hT.le) hd fun t ht ↦ hn t ht.1).2⟩
  · push Not at hstay
    choose T _ hT_pos hT_eq _ hT_ge using fun n ↦
      exists_first_le (s := Ici 0) isClosed_Ici (fun _ h ↦ h) (fun _ _ _ hr ↦ hr.1)
        (continuousOn_euclidean2_iff.mp (hy_cont n)).1 (by rw [hy0 n]; exact hδ_lt n)
        (by obtain ⟨t, ht, hlt⟩ := hstay n; exact ⟨t, ht, hlt.le⟩)
    have hstay_n : ∀ n, (∀ t ∈ Icc 0 (T n), y n t 0 < R ∧ |y n t 1| < R) ∧
        ODE.IsNonautDiffInclusionSolOn (closedLoopField γ d) 0 (T n) (y n) := fun n ↦
      clampedSol_stays_below_R hD hγ (hT_pos n).le (hδ_pos n) (hδ_lt n) rfl (hy0 n)
        ((hy_cont n).mono Icc_subset_Ici_self) (hy_int n (T n) (hT_pos n).le) hd (hT_ge n)
    have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc 0 (min (T m) (T n)), y m t = y n t := by
      intro m n hmn t ht
      have hLip := isCaratheodoryLipschitzOn_clampedField (γ := γ) hD (hδ_pos n) (hδ_le_R n)
        le_rfl (le_min (hT_pos m).le (hT_pos n).le) hd
      refine (hLip.eqOn_forwardSol_of_eq_add_intervalIntegral
        ((hy_cont m).mono Icc_subset_Ici_self) (fun r hr ↦ ?_) ht).trans
        (hLip.eqOn_forwardSol_of_eq_add_intervalIntegral ((hy_cont n).mono Icc_subset_Ici_self)
          (fun r hr ↦ hy_int n (T n) (hT_pos n).le r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩)
          ht).symm
      rw [hy_int m (T m) (hT_pos m).le r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      have hsm : s ∈ Icc 0 (T m) := ⟨hs.1, hs.2.trans (hr.2.trans (min_le_left _ _))⟩
      simp only [clampedField, clampBox_eq_self ⟨hT_ge m s hsm, ((hstay_n m).1 s hsm).1.le⟩
        ((hstay_n m).1 s hsm).2.le, clampBox_eq_self
        ⟨(hδ_anti.antitone hmn).trans (hT_ge m s hsm), ((hstay_n m).1 s hsm).1.le⟩
        ((hstay_n m).1 s hsm).2.le]
    have hT_strict : StrictMono T := fun m n hmn ↦ by
      by_contra hle; push Not at hle
      have heq := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
        (hagree m n hmn.le (T n) ⟨(hT_pos n).le, by rw [min_eq_right hle]⟩)
      linarith [hT_ge m (T n) ⟨(hT_pos n).le, hle⟩, hT_eq n, hδ_anti hmn]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if h : ∃ n, t ≤ T n then y (Classical.choose h) t else 0
    have hx_eq_y : ∀ n : ℕ, ∀ t ∈ Icc 0 (T n), x t = y n t := fun n t ht ↦ by
      have hex : ∃ k, t ≤ T k := ⟨n, ht.2⟩; simp only [x, dite_eq_left hex]
      exact (le_total (Classical.choose hex) n).elim
        (fun hkn ↦ hagree _ n hkn t
          ⟨ht.1, (Classical.choose_spec hex).trans (le_min le_rfl (hT_strict.monotone hkn))⟩)
        (fun hnk ↦ (hagree n _ hnk t
          ⟨ht.1, ht.2.trans (le_min le_rfl (hT_strict.monotone hnk))⟩).symm)
    have hx0 : x 0 = x₀ := by rw [hx_eq_y 0 0 ⟨le_rfl, (hT_pos 0).le⟩, hy0 0]
    by_cases hbdd : BddAbove (Set.range T)
    · set Tinf : ℝ := ⨆ n, T n; set L : ℝ≥0 := ⟨R + γ + M + D, by linarith [hδ_le_R 0, hδ_pos 0]⟩
      have hT_lt_inf : ∀ n, T n < Tinf := fun n ↦
        (hT_strict (Nat.lt_succ_self n)).trans_le (le_ciSup hbdd (n + 1))
      have hTinf_pos : 0 < Tinf := (hT_pos 0).trans (hT_lt_inf 0)
      have hx_zero_ge : ∀ t ≥ Tinf, x t = 0 := fun t ht ↦ by
        simp [x, dite_eq_right (show ¬ ∃ n, t ≤ T n by rintro ⟨n, hn⟩; linarith [hT_lt_inf n])]
      have hyn_z : ∀ n, ∀ s ∈ Icc 0 (T n), ratioZ (y n s) ≤ M := fun n s hs ↦ by
        have h := ratioZ_le_of_solOn (by linarith) (hT_pos n).le (hd.ae_abs_le_Icc hD le_rfl)
          (hstay_n n).2 (fun r hr ↦ ((hδ_pos n).trans_le (hT_ge n r hr)).ne') s hs
        rwa [hy0 n] at h
      have hyn_lip : ∀ n, LipschitzOnWith L (y n) (Icc 0 (T n)) := fun n ↦ by
        obtain ⟨v, hv, hrep, hae⟩ := (hstay_n n).2
        refine ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep ?_
        filter_upwards [hae, hd.ae_abs_le_Icc hD le_rfl, ae_restrict_mem measurableSet_Icc]
          with s ⟨hv0, u, hu, hv1⟩ hds hs
        have h1 : |v s 1| ≤ γ + M + D := hv1 ▸ (abs_add_le _ _).trans (add_le_add
          ((abs_le_of_mem_controlSet (by linarith) hu).trans (by linarith [hyn_z n s hs])) hds)
        exact (norm_le_abs_add_abs _).trans (by
          change |v s 0| + |v s 1| ≤ R + γ + M + D; rw [hv0]; linarith [((hstay_n n).1 s hs).2])
      have hTn_zero : Tendsto (fun n ↦ x (T n)) atTop (𝓝 0) := by
        have hδ_tend : Tendsto δ atTop (𝓝 0) := by
          simpa [δ] using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (x₀ 0 / 2)
        refine squeeze_zero_norm (fun n ↦ ?_) (by
          simpa [Real.sqrt_zero] using hδ_tend.add
            ((Real.continuous_sqrt.tendsto 0).comp (by simpa using hδ_tend.const_mul M)))
        have hTn : T n ∈ Icc 0 (T n) := right_mem_Icc.mpr (hT_pos n).le
        rw [hx_eq_y n (T n) hTn]; have hz := hyn_z n (T n) hTn
        rw [ratioZ_of_ne_zero (by rw [hT_eq n]; exact (hδ_pos n).ne'), hT_eq n,
          abs_of_pos (hδ_pos n), div_le_iff₀ (hδ_pos n)] at hz
        have hy1 : |y n (T n) 1| ≤ Real.sqrt (M * δ n) :=
          (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rwa [sq_abs])
        exact (norm_le_abs_add_abs _).trans (by rw [hT_eq n, abs_of_pos (hδ_pos n)]; linarith)
      have hx_lip_Icc : LipschitzOnWith L x (Icc 0 Tinf) := by
        rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
        wlog hst : s ≤ t generalizing s t
        · rw [dist_comm, dist_comm s]; exact this t ht s hs (le_of_not_ge hst)
        have h_of_lt : ∀ {u v : ℝ} {n : ℕ}, u ∈ Icc 0 (T n) → v ∈ Icc 0 (T n) →
            dist (x u) (x v) ≤ (L : ℝ) * dist u v := fun {u v n} hu hv ↦ by
          rw [hx_eq_y n u hu, hx_eq_y n v hv]
          exact (lipschitzOnWith_iff_dist_le_mul.mp (hyn_lip n)) u hu v hv
        rcases ht.2.eq_or_lt with rfl | ht_lt
        · rcases hs.2.eq_or_lt with rfl | hs_lt
          · simp
          · rw [hx_zero_ge Tinf le_rfl]; obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup hs_lt
            exact le_of_tendsto_of_tendsto (((continuous_const.dist continuous_id).tendsto 0).comp
                hTn_zero) ((((continuous_const.dist continuous_id).tendsto Tinf).comp
                  (tendsto_atTop_ciSup hT_strict.monotone hbdd)).const_mul (L : ℝ))
              (eventually_atTop.mpr ⟨N, fun n hn ↦ h_of_lt
                ⟨hs.1, hN.le.trans (hT_strict.monotone hn)⟩ (right_mem_Icc.mpr (hT_pos n).le)⟩)
        · obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup ht_lt
          exact h_of_lt ⟨hs.1, hst.trans hn.le⟩ ⟨ht.1, hn.le⟩
      have hsol_inf : ODE.IsNonautDiffInclusionSolOn (closedLoopField γ d) 0 Tinf x := by
        obtain ⟨v, hv, hrep, hae⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hTinf_pos.le
          hx_lip_Icc
        refine ⟨v, hv, hrep, ?_⟩
        have hae_n : ∀ n, ∀ᵐ t ∂volume, t ∈ Ioo 0 (T n) → v t ∈ closedLoopField γ d t (x t) :=
          fun n ↦ (ae_restrict_iff' measurableSet_Ioo).mp <| by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset
                (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hT_lt_inf n).le)) hae,
              ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
                ((hstay_n n).2.ae_hasDerivAt_mem (hT_pos n).le),
              ae_restrict_mem measurableSet_Ioo] with t ⟨hdv, _⟩ ⟨hdy, hmem⟩ ht
            rwa [(hdv.congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
                fun s hs ↦ (hx_eq_y n s (Ioo_subset_Icc_self hs)).symm)).unique hdy,
              hx_eq_y n t (Ioo_subset_Icc_self ht)]
        filter_upwards [ae_mem_Ioo_restrict 0 Tinf,
          ae_restrict_of_ae (ae_all_iff.mpr hae_n)] with t ht hall
        obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup ht.2; exact hall n ⟨ht.1, hn⟩
      refine ⟨x, hx0, (show Ici (0 : ℝ) = Icc 0 Tinf ∪ Ici Tinf by
          ext t; exact ⟨fun ht ↦ (le_total t Tinf).imp (fun h ↦ ⟨ht, h⟩) id,
            fun h ↦ h.elim And.left hTinf_pos.le.trans⟩) ▸
        ContinuousOn.union_of_isClosed hx_lip_Icc.continuousOn
          (continuousOn_const.congr fun t ht ↦ hx_zero_ge t ht) isClosed_Icc isClosed_Ici,
        fun T_hor hT_hor ↦ (le_or_gt T_hor Tinf).elim
          (fun hle ↦ hsol_inf.mono le_rfl hT_hor.le hle) fun hgt ↦ ?_⟩
      obtain ⟨v, hv, hrep, hae⟩ := hsol_inf.concat hTinf_pos.le hgt.le
        (((isClosedLoopSol_zero_const hD hγ.le hd).2.2 T_hor (hTinf_pos.trans hgt)).mono
          hTinf_pos.le hgt.le le_rfl) (hx_zero_ge Tinf le_rfl).symm
      have heq_cat : ∀ t, (if t ≤ Tinf then x t else 0) = x t := fun t ↦
        (le_or_gt t Tinf).elim (fun h ↦ ite_eq_left h)
          (fun h ↦ by rw [ite_eq_right (not_le.mpr h), hx_zero_ge t h.le])
      refine ⟨v, hv, fun t ht ↦ by simpa [heq_cat] using hrep t ht, ?_⟩
      filter_upwards [hae] with t ht; simpa [heq_cat] using ht
    · have hunbdd : ∀ t : ℝ, ∃ n : ℕ, t ≤ T n := fun t ↦ by
        by_contra h; push Not at h; exact hbdd ⟨t, by rintro _ ⟨n, rfl⟩; exact (h n).le⟩
      refine ⟨x, hx0, continuousOn_Ici_of_eqOn_Icc fun t _ ↦ by
        obtain ⟨n, hn⟩ := hunbdd (t + 1)
        exact ⟨T n, by linarith, y n, (hy_cont n).mono Icc_subset_Ici_self, hx_eq_y n⟩,
        fun T_hor hT_hor ↦ ?_⟩
      obtain ⟨n, hn⟩ := hunbdd T_hor
      obtain ⟨v, hv, hrep, hae⟩ := (hstay_n n).2.mono le_rfl hT_hor.le hn
      refine ⟨v, hv, fun t ht ↦ by
        simpa [hx_eq_y n t ⟨ht.1, ht.2.trans hn⟩, hx_eq_y n 0 ⟨le_rfl, (hT_pos n).le⟩] using
          hrep t ht, ?_⟩
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rwa [hx_eq_y n t ⟨htmem.1, htmem.2.trans hn⟩]

/-- Global existence of closed-loop Filippov solutions on `[0, ∞)` for every `x₀ ∈ stateDomain`
and `0 ≤ D < γ` (Proposition 1, Section 3.1 L409–413). -/
theorem exists_closedLoopSol {γ D : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D < γ) (hd : IsBoundedDisturbance D d) (hx₀ : x₀ ∈ stateDomain) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2), IsClosedLoopSol γ d x₀ x := by
  by_cases h0 : x₀ 0 = 0
  · rw [eq_zero_of_mem_stateDomain_of_coord0_eq_zero hx₀ h0]
    exact ⟨fun _ ↦ 0, isClosedLoopSol_zero_const hD hγ.le hd⟩
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · obtain ⟨y, hy⟩ := exists_closedLoopSol_of_pos hD hγ hd.neg (by simpa : 0 < (-x₀) 0)
      exact ⟨fun t ↦ -y t, by simpa using hy.neg⟩
    · exact exists_closedLoopSol_of_pos hD hγ hd hpos

/-- **Proposition 1** (Section 3.1 L409–413): for `0 ≤ D < γ`, every `IsBoundedDisturbance D d`,
and every initial state `x₀ ∈ stateDomain`, the closed-loop system \eqref{eq:CL_syst} admits a
unique global solution on `[0, ∞)`, and it remains in `stateDomain` for all `t ≥ 0`. -/
theorem closedLoop_prop1 {γ D : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D < γ) (hd : IsBoundedDisturbance D d) (hx₀ : x₀ ∈ stateDomain) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsClosedLoopSol γ d x₀ x ∧
      (∀ t ≥ 0, x t ∈ stateDomain) ∧
      (∀ y, IsClosedLoopSol γ d x₀ y → ∀ t ≥ 0, y t = x t) := by
  obtain ⟨x, hx⟩ := exists_closedLoopSol hD hγ hd hx₀
  exact ⟨x, hx, closedLoopSol_mem_stateDomain hD (by linarith) hd hx hx₀,
    fun y hy ↦ closedLoopSol_unique hD hγ.le hd hx₀ hy hx⟩

end WellPosedness

/-! ## 4. Exact Time-Scaling Correspondence \eqref{eq:newtime} -/

section TimeScaling

private lemma solOn_of_ac_ae_deriv
    (F : ℝ → EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ODE.IsAbsolutelyContinuousOn f 0 a)
    (hg_ac : AbsolutelyContinuousOnInterval g 0 b) (hg_mono : StrictMonoOn g (Icc 0 b))
    (hg0 : g 0 = 0) (hgb : g b = a)
    (hae : ∀ᵐ t ∂(volume.restrict (Icc 0 b)), t ∈ Ioo 0 b → deriv (f ∘ g) t ∈ F t (f (g t))) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ f (g t)) 0 b ∧
      ODE.IsNonautDiffInclusionSolOn F 0 b (fun t ↦ f (g t)) := by
  have hcomp_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ f (g t)) 0 b :=
    ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hb
      ((hf.absolutelyContinuousOnInterval ha).comp_monotoneOn hg_ac
        (uIcc_of_le hb ▸ hg_mono.monotoneOn) fun t ht ↦ by
          rw [uIcc_of_le hb] at ht; rw [uIcc_of_le ha]
          exact ⟨hg0 ▸ hg_mono.monotoneOn (left_mem_Icc.mpr hb) ht ht.1,
            hgb ▸ hg_mono.monotoneOn ht (right_mem_Icc.mpr hb) ht.2⟩)
  refine ⟨hcomp_ac, deriv (fun t ↦ f (g t)), hcomp_ac.intervalIntegrable_deriv hb,
    fun t ht ↦ by rw [(hcomp_ac.mono le_rfl ht.1 ht.2).integral_deriv_eq_sub ht.1]; abel, ?_⟩
  filter_upwards [hae, ae_mem_Ioo_restrict 0 b] with t ht hIoo; exact ht hIoo

private lemma exists_integral_timeChange_inv {w : ℝ → ℝ} {a₁ : ℝ} (ha₁ : 0 ≤ a₁)
    (hw_cont : ContinuousOn w (Icc 0 a₁)) (hw_pos : ∀ u ∈ Icc 0 a₁, 0 < w u) :
    let φ : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, w s
    let b₁ : ℝ := φ a₁
    0 ≤ b₁ ∧ StrictMonoOn φ (Icc 0 a₁) ∧ (∀ u ∈ Ioo 0 a₁, HasDerivAt φ (w u) u) ∧
      ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ ψ b₁ = a₁ ∧ (∀ u ∈ Icc 0 a₁, ψ (φ u) = u) ∧
        (∀ t ∈ Icc 0 b₁, φ (ψ t) = t) ∧ StrictMonoOn ψ (Icc 0 b₁) ∧
        AbsolutelyContinuousOnInterval ψ 0 b₁ ∧ (∀ t ∈ Ioo 0 b₁, HasDerivAt ψ (w (ψ t))⁻¹ t) ∧
        (∀ P : ℝ → Prop, (∀ᵐ u ∂(volume.restrict (Icc 0 a₁)), P u) →
          ∀ᵐ t ∂(volume.restrict (Icc 0 b₁)), P (ψ t)) := by
  intro φ b₁
  have hw_int : ∀ u ∈ Icc 0 a₁, IntervalIntegrable w volume 0 u := fun u hu ↦
    (hw_cont.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
  obtain ⟨uMin, huMin, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha₁) hw_cont
  obtain ⟨uMax, huMax, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha₁) hw_cont
  set c : ℝ := w uMin; set C : ℝ := w uMax
  have hc : 0 < c := hw_pos uMin huMin; have hC : 0 < C := hw_pos uMax huMax
  have hφ_bounds : ∀ u ∈ Icc 0 a₁, ∀ v ∈ Icc 0 a₁, u ≤ v →
      c * (v - u) ≤ φ v - φ u ∧ φ v - φ u ≤ C * (v - u) := fun u hu v hv huv ↦ by
    have hint : IntervalIntegrable w volume u v :=
      (hw_cont.mono (Icc_subset_Icc hu.1 hv.2)).intervalIntegrable_of_Icc huv
    have hsub : φ v - φ u = ∫ s in u..v, w s := by
      linarith [intervalIntegral.integral_add_adjacent_intervals (hw_int u hu) hint]
    have h1 := intervalIntegral.integral_mono_on huv intervalIntegrable_const hint
      fun s hs ↦ hmin ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
    have h2 := intervalIntegral.integral_mono_on huv hint intervalIntegrable_const
      fun s hs ↦ hmax ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
    exact ⟨by simpa [hsub, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1,
      by simpa [hsub, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h2⟩
  have hlip_of : ∀ {f : ℝ → ℝ} {a : ℝ} {K : ℝ≥0},
      (∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a, u ≤ v → 0 ≤ f v - f u ∧ f v - f u ≤ K * (v - u)) →
      LipschitzOnWith K f (Icc 0 a) := fun {f _ _} h ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro u hu v hv; rw [Real.dist_eq, Real.dist_eq]
    wlog huv : u ≤ v generalizing u v
    · rw [abs_sub_comm (f u), abs_sub_comm u]; exact this v hv u hu (le_of_not_ge huv)
    rw [abs_sub_comm (f u), abs_sub_comm u, abs_of_nonneg (h u hu v hv huv).1,
      abs_of_nonneg (sub_nonneg.mpr huv)]; exact (h u hu v hv huv).2
  have hφ_strict : StrictMonoOn φ (Icc 0 a₁) := fun u hu v hv huv ↦ by
    linarith [(hφ_bounds u hu v hv huv.le).1, mul_pos hc (sub_pos.mpr huv)]
  have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
  have hb₁ : 0 ≤ b₁ := by
    have := (hφ_bounds 0 (left_mem_Icc.mpr ha₁) a₁ (right_mem_Icc.mpr ha₁) ha₁).1; nlinarith [hφ0]
  have hφ_lip : LipschitzOnWith ⟨C, hC.le⟩ φ (Icc 0 a₁) := hlip_of fun u hu v hv huv ↦
    ⟨by nlinarith [(hφ_bounds u hu v hv huv).1], (hφ_bounds u hu v hv huv).2⟩
  have hφ_deriv : ∀ u ∈ Ioo 0 a₁, HasDerivAt φ (w u) u := fun u hu ↦
    intervalIntegral.integral_hasDerivAt_right (hw_int u (Ioo_subset_Icc_self hu))
      (_root_.AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hw_cont.aestronglyMeasurable measurableSet_Icc) (Icc_mem_nhds hu.1 hu.2))
      (hw_cont.continuousAt (Icc_mem_nhds hu.1 hu.2))
  have himg : Icc 0 b₁ ⊆ φ '' Icc 0 a₁ := by
    simpa [hφ0] using intermediate_value_Icc ha₁ hφ_lip.continuousOn
  let ψ : ℝ → ℝ := Function.invFunOn φ (Icc 0 a₁)
  have hψ_right : ∀ t ∈ Icc 0 b₁, φ (ψ t) = t := fun t ht ↦ Function.invFunOn_eq (himg ht)
  have hψ_mem : ∀ t ∈ Icc 0 b₁, ψ t ∈ Icc 0 a₁ := fun t ht ↦ Function.invFunOn_mem (himg ht)
  have hψ_left : ∀ u ∈ Icc 0 a₁, ψ (φ u) = u := fun u hu ↦
    have hmem : φ u ∈ Icc 0 b₁ := ⟨hφ0 ▸ hφ_strict.monotoneOn (left_mem_Icc.mpr ha₁) hu hu.1,
      hφ_strict.monotoneOn hu (right_mem_Icc.mpr ha₁) hu.2⟩
    hφ_strict.injOn (hψ_mem (φ u) hmem) hu (hψ_right (φ u) hmem)
  have hψ0 : ψ 0 = 0 := by simpa [hφ0] using hψ_left 0 (left_mem_Icc.mpr ha₁)
  have hψb : ψ b₁ = a₁ := hψ_left a₁ (right_mem_Icc.mpr ha₁)
  have hψ_strict : StrictMonoOn ψ (Icc 0 b₁) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    by_contra hle; push Not at hle
    have := hφ_strict.monotoneOn (hψ_mem t₂ ht₂) (hψ_mem t₁ ht₁) hle
    rw [hψ_right t₁ ht₁, hψ_right t₂ ht₂] at this; linarith
  have hψ_lip : LipschitzOnWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ ψ (Icc 0 b₁) :=
    hlip_of fun t₁ ht₁ t₂ ht₂ h12 ↦ by
      have hle := hψ_strict.monotoneOn ht₁ ht₂ h12
      have hb := (hφ_bounds (ψ t₁) (hψ_mem t₁ ht₁) (ψ t₂) (hψ_mem t₂ ht₂) hle).1
      rw [hψ_right t₁ ht₁, hψ_right t₂ ht₂] at hb
      exact ⟨sub_nonneg.mpr hle, (le_inv_mul_iff₀ hc).mpr hb⟩
  refine ⟨hb₁, hφ_strict, hφ_deriv, ψ, hψ0, hψb, hψ_left, hψ_right, hψ_strict,
    (uIcc_of_le hb₁ ▸ hψ_lip).absolutelyContinuousOnInterval,
    fun t ht ↦ HasDerivAt.of_local_left_inverse
      (hψ_lip.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2))
      (hφ_deriv (ψ t) ⟨hψ0 ▸ hψ_strict (left_mem_Icc.mpr hb₁) (Ioo_subset_Icc_self ht) ht.1,
        hψb ▸ hψ_strict (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hb₁) ht.2⟩)
      (hw_pos (ψ t) (hψ_mem t (Ioo_subset_Icc_self ht))).ne'
      (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hψ_right),
    fun P hP ↦ ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hP ⊢
  refine measure_mono_null (fun t ht ↦ by
    push Not at ht; exact ⟨ψ t, ⟨hψ_mem t ht.1, ht.2⟩, hψ_right t ht.1⟩)
    ((hφ_lip.mono (s := {u ∈ Icc 0 a₁ | ¬ P u}) fun _ hu ↦ hu.1).addHaar_image_eq_zero
      volume volume le_rfl (measure_mono_null (fun u ⟨h1, h2⟩ ↦ by push Not; exact ⟨h1, h2⟩) hP))

/-- Derivative of `scaledTime y` at every `τ > 0` for any auxiliary-system solution `y`. -/
theorem hasDerivAt_scaledTime {γ τ : ℝ} {d_aux : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsAuxSol γ d_aux x₀ y) (hτ : 0 < τ) : HasDerivAt (scaledTime y) |y τ 0| τ := by
  have hcont := (continuousOn_euclidean2_iff.mp hy.continuousOn).1.abs
  rw [show scaledTime y = fun u ↦ ∫ s in (0 : ℝ)..u, |y s 0| from funext (scaledTime_def y)]
  exact intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hτ.le)
    (_root_.AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hcont.aestronglyMeasurable measurableSet_Ici) (Ici_mem_nhds hτ))
    (hcont.continuousAt (Ici_mem_nhds hτ))

/-- Right/within derivative of `scaledTime y` on `[0, ∞)` for any auxiliary-system solution `y`. -/
theorem hasDerivWithinAt_scaledTime {γ τ : ℝ} {d_aux : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsAuxSol γ d_aux x₀ y) (hτ : 0 ≤ τ) :
    HasDerivWithinAt (scaledTime y) |y τ 0| (Ici 0) τ :=
  hτ.eq_or_lt.elim (fun h0 ↦ by
    subst h0; have hcont := (continuousOn_euclidean2_iff.mp hy.continuousOn).1.abs
    rw [show scaledTime y = fun u ↦ ∫ s in (0 : ℝ)..u, |y s 0| from funext (scaledTime_def y)]
    exact intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0) IntervalIntegrable.refl
      (_root_.AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hcont.aestronglyMeasurable measurableSet_Ici)
        (Filter.mem_of_superset self_mem_nhdsWithin Ioi_subset_Ici_self))
      ((hcont.continuousWithinAt le_rfl).mono Ioi_subset_Ici_self))
    fun hpos ↦ (hasDerivAt_scaledTime hy hpos).hasDerivWithinAt

/-- For any solution `y` of \eqref{eq:aux} staying off $\mathcal{X}$, the scaled time
$\phi(\tau) = \int_0^\tau |y_1(s)|\,ds$ is strictly increasing on `[0, ∞)` (Section 3.1 L379). -/
theorem scaledTime_strictMonoOn {γ : ℝ} {d_aux : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsAuxSol γ d_aux x₀ y) (h0 : ∀ τ ≥ 0, y τ 0 ≠ 0) :
    StrictMonoOn (scaledTime y) (Ici 0) := fun τ₁ hτ₁ τ₂ hτ₂ hlt ↦ by
  simpa only [scaledTime_def] using (exists_integral_timeChange_inv hτ₂
    (continuousOn_euclidean2_iff.mp (hy.continuousOn.mono Icc_subset_Ici_self)).1.abs
    fun s hs ↦ abs_pos.mpr (h0 s hs.1)).2.1 ⟨hτ₁, hlt.le⟩ (right_mem_Icc.mpr hτ₂) hlt

/-- Forward time-scaling correspondence \eqref{eq:newtime} (Section 3.1 L388–399): on any compact
horizon `[0, scaledTime y τ₁]`, reparameterizing an auxiliary solution `y` (staying off
$\mathcal{X}$) by the inverse $\psi$ of `scaledTime y` yields an absolutely continuous solution of
\eqref{eq:CL_syst} with disturbance `d_aux ∘ ψ` and $\psi'(t) = |y_1(\psi(t))|^{-1}$. -/
theorem auxSol_to_closedLoopSol_on {γ τ₁ : ℝ} {d_aux : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsAuxSol γ d_aux x₀ y) (h0 : ∀ τ ≥ 0, y τ 0 ≠ 0) (hτ₁ : 0 ≤ τ₁) :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ ψ (scaledTime y τ₁) = τ₁ ∧
      (∀ τ ∈ Icc 0 τ₁, ψ (scaledTime y τ) = τ) ∧
      (∀ t ∈ Icc 0 (scaledTime y τ₁), scaledTime y (ψ t) = t) ∧
      StrictMonoOn ψ (Icc 0 (scaledTime y τ₁)) ∧
      (∀ t ∈ Ioo 0 (scaledTime y τ₁), HasDerivAt ψ (|y (ψ t) 0|⁻¹) t) ∧
      ODE.IsAbsolutelyContinuousOn (fun t ↦ y (ψ t)) 0 (scaledTime y τ₁) ∧
      ODE.IsNonautDiffInclusionSolOn (closedLoopField γ (d_aux ∘ ψ)) 0 (scaledTime y τ₁)
        (fun t ↦ y (ψ t)) := by
  simp only [scaledTime_def]
  obtain ⟨hT₁, _, _, ψ, hψ0, hψT, hleft, hright, hψ_strict, hψ_ac, hψ_deriv, hnull⟩ :=
    exists_integral_timeChange_inv hτ₁
      (continuousOn_euclidean2_iff.mp (hy.continuousOn.mono Icc_subset_Ici_self)).1.abs
      (fun s hs ↦ abs_pos.mpr (h0 s hs.1))
  exact ⟨ψ, hψ0, hψT, hleft, hright, hψ_strict, hψ_deriv,
    solOn_of_ac_ae_deriv (closedLoopField γ (d_aux ∘ ψ)) hτ₁ hT₁ (hy.isAbsolutelyContinuousOn hτ₁)
      hψ_ac hψ_strict hψ0 hψT (by
        filter_upwards [hnull _ (hy.ae_hasDerivAt hτ₁), ae_restrict_mem measurableSet_Icc]
          with t hdy ht htIoo
        have hcomp := hdy.scomp t (hψ_deriv t htIoo)
        have hψt_nn : 0 ≤ ψ t := hψ0 ▸ hψ_strict.monotoneOn (left_mem_Icc.mpr hT₁) ht ht.1
        change deriv (y ∘ ψ) t ∈ closedLoopField γ (d_aux ∘ ψ) t (y (ψ t))
        rw [hcomp.deriv, mem_closedLoopField_of_ne_zero (h0 (ψ t) hψt_nn)]; rfl)⟩

/-- Inverse time-scaling correspondence \eqref{eq:newtime}: on any compact interval `[0, T]` where
a closed-loop solution `x` stays off $\mathcal{X}$, the inverse time change
$\rho(t) = \int_0^t |x_1(s)|^{-1}\,ds$ is strictly increasing with inverse $\sigma$, and
$y(\tau) = x(\sigma(\tau))$ solves the auxiliary system \eqref{eq:aux} with disturbance
`d ∘ σ` on `[0, ρ T]`. -/
theorem closedLoopSol_to_auxSol_on {γ T : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsClosedLoopSol γ d x₀ x) (hT : 0 ≤ T) (h0 : ∀ t ∈ Icc 0 T, x t 0 ≠ 0) :
    let ρ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, |x s 0|⁻¹
    0 ≤ ρ T ∧ StrictMonoOn ρ (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, HasDerivAt ρ |x t 0|⁻¹ t) ∧
      ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ σ (ρ T) = T ∧
        (∀ t ∈ Icc 0 T, σ (ρ t) = t) ∧ (∀ τ ∈ Icc 0 (ρ T), ρ (σ τ) = τ) ∧
        StrictMonoOn σ (Icc 0 (ρ T)) ∧
        (∀ τ ∈ Ioo 0 (ρ T), HasDerivAt σ |x (σ τ) 0| τ) ∧
        ODE.IsAbsolutelyContinuousOn (fun τ ↦ x (σ τ)) 0 (ρ T) ∧
        ODE.IsNonautDiffInclusionSolOn (fun τ z ↦ {auxField γ (d ∘ σ) τ z}) 0 (ρ T)
          (fun τ ↦ x (σ τ)) := by
  intro ρ
  obtain ⟨hρT, hρ_strict, hρ_deriv, σ, hσ0, hσT, hleft, hright, hσ_strict, hσ_ac, hσ_deriv,
    hnull⟩ := exists_integral_timeChange_inv hT
      (((continuousOn_euclidean2_iff.mp (hx.continuousOn.mono Icc_subset_Ici_self)).1.abs).inv₀
        fun s hs ↦ (abs_pos.mpr (h0 s hs)).ne')
      (fun s hs ↦ inv_pos.mpr (abs_pos.mpr (h0 s hs)))
  have hσ_deriv' : ∀ τ ∈ Ioo 0 (ρ T), HasDerivAt σ |x (σ τ) 0| τ := fun τ hτ ↦ by
    simpa only [Pi.inv_apply, inv_inv] using hσ_deriv τ hτ
  exact ⟨hρT, hρ_strict, hρ_deriv, σ, hσ0, hσT, hleft, hright, hσ_strict, hσ_deriv',
    solOn_of_ac_ae_deriv (fun τ z ↦ {auxField γ (d ∘ σ) τ z}) hT hρT
      (hx.isAbsolutelyContinuousOn hT) hσ_ac hσ_strict hσ0 hσT (by
        filter_upwards [hnull _ (hx.ae_hasDerivAt_mem hT), ae_restrict_mem measurableSet_Icc]
          with τ ⟨hdx, hmem⟩ hτ hτIoo
        have hne : x (σ τ) 0 ≠ 0 := h0 (σ τ)
          ⟨hσ0 ▸ hσ_strict.monotoneOn (left_mem_Icc.mpr hρT) hτ hτ.1,
            hσT ▸ hσ_strict.monotoneOn hτ (right_mem_Icc.mpr hρT) hτ.2⟩
        rw [(mem_closedLoopField_of_ne_zero hne).mp hmem] at hdx
        have hcomp := hdx.scomp τ (hσ_deriv' τ hτIoo)
        rw [smul_smul, mul_inv_cancel₀ (abs_pos.mpr hne).ne', one_smul] at hcomp
        change deriv (x ∘ σ) τ ∈ {auxField γ (d ∘ σ) τ (x (σ τ))}
        rw [mem_singleton_iff, hcomp.deriv]; rfl)⟩

end TimeScaling

end Papers.arxiv_2406_14000
