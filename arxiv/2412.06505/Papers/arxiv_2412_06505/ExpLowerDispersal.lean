module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalPropagation.Kernel
public import Papers.arxiv_2412_06505.ExpLowerSubsol
public import Papers.arxiv_2412_06505.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Exponential-Acceleration Lower-Bound Dispersal, Subsolution PDE, and Flattening Barrier

This module formalizes the three-zone nonlocal dispersal estimates for $\Phi(t, x)$
(Section 4.2.2, Lemma `\ref{eplbde}`), the large-time subsolution differential inequality
$\partial_t \Phi - \mathcal{D}[\Phi] - f(\Phi) \le 0$ on $\mathbb{R}$ (Section 4.2.3,
Proposition `\ref{eslbprop1}`), and the algebraic linear flattening barrier used to initialize
the exponential-acceleration lower bound (Section 4.2.4) in `arXiv:2412.06505v1`.

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505».ExpLower`:

- `dispersal_subsolPhi_ge_of_gt_one`, `dispersal_subsolPhi_zone1`,
  `dispersal_subsolPhi_zone2`, `dispersal_subsolPhi_zone3_le_half`,
  `dispersal_subsolPhi_zone3_gt_half`: Lemma `\ref{eplbde}` across all three spatial zones.
- `pExpLower`, `exists_epsLower_subsolPhi_pde_le`: Proposition `\ref{eslbprop1}` establishing
  that $\Phi$ is a subsolution to $\partial_t u = \mathcal{D}[u] + f(u)$ on
  $[\underline{t}(\varepsilon), \infty) \times \mathbb{R}$ for small $\varepsilon > 0$.
- `algFlatBarrier`, `algFlatKappa`, `upperSemicontinuousOn_algFlatBarrier_Icc`,
  `contDiffOn_algFlatBarrier_x`, `hasDerivAt_algFlatBarrier_t`, `convexOn_algFlatBarrier_x`,
  `algFlatBarrier_pde_le`, `tendsto_rpow_mul_algFlatBarrier_shift`: algebraic linear flattening
  barrier with horizon-independent rate $\kappa = \mathcal{J}_0^{-1} / (8 s)$ and shifted tail
  asymptotics.

## Source correspondence

- Section 4.2.2 (Lemma `\ref{eplbde}`): `dispersal_subsolPhi_zone1`,
  `dispersal_subsolPhi_zone2`, `dispersal_subsolPhi_zone3_le_half`,
  `dispersal_subsolPhi_zone3_gt_half`.
- Section 4.2.3 (Proposition `\ref{eslbprop1}`, `\eqref{eplbp1}`--`\eqref{eplbp3}`):
  `pExpLower`, `exists_epsLower_subsolPhi_pde_le`.
- Section 4.2.4 (algebraic flattening barrier): `algFlatBarrier`, `algFlatKappa`,
  `algFlatBarrier_pde_le`, `tendsto_rpow_mul_algFlatBarrier_shift`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set Topology
open Papers.arxiv_2412_06505

namespace Papers.arxiv_2412_06505.ExpLower

/-! ### Kernel, integral, and curvature helpers -/

private lemma isSymmetricLevyKernel_of_decay {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) : IsSymmetricLevyKernel J :=
  isSymmetricLevyKernel_iff.mpr
    ⟨hK.measurable_J, hK.nonneg_J, hK.symm_J, hK.integrableOn_sq_Icc, hK.integrableOn_outer⟩

private lemma setIntegral_Iio_neg_eq_Ioi (g : ℝ → ℝ) (r : ℝ) :
    ∫ y in Set.Iio (-r), g y = ∫ z in Set.Ioi r, g (-z) := by
  have hpre : Neg.neg ⁻¹' Set.Ioi r = Set.Iio (-r) := Set.ext fun y ↦ by
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← hpre]
  simpa using (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun z ↦ g (-z)) (Set.Ioi r)

private lemma setIntegral_Ioo_neg_eq_Ioo (g : ℝ → ℝ) (a b : ℝ) :
    ∫ y in Set.Ioo (-b) (-a), g y = ∫ z in Set.Ioo a b, g (-z) := by
  have hpre : Neg.neg ⁻¹' Set.Ioo a b = Set.Ioo (-b) (-a) := Set.ext fun y ↦ by
    simp only [Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre]
  simpa using (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun z ↦ g (-z)) (Set.Ioo a b)

private lemma setIntegral_Ioi_split {g : ℝ → ℝ} {R : ℝ} (hR : 1 < R)
    (hg : IntegrableOn g (Set.Ioi (1 : ℝ)) volume) :
    ∫ z in Set.Ioi (1 : ℝ), g z =
      (∫ z in Set.Ioc (1 : ℝ) R, g z) + ∫ z in Set.Ioi R, g z := by
  have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc 1 R ∪ Set.Ioi R := Set.ext fun z ↦ by
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hz ↦ (le_or_gt z R).imp (fun h ↦ ⟨hz, h⟩) id,
      fun h ↦ h.elim And.left fun hz ↦ hR.trans hz⟩
  rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hg.mono_set Set.Ioc_subset_Ioi_self) (hg.mono_set (Set.Ioi_subset_Ioi hR.le))]

private lemma outer_left_reflect {J u : ℝ → ℝ} {x R : ℝ} (hR : 0 < R) (hsym : ∀ y, J (-y) = J y)
    (hout : IntegrableOn (fun y ↦ (u (x - y) - u x) * J y) {y : ℝ | R ≤ |y|} volume) :
    IntegrableOn (fun z ↦ (u (x + z) - u x) * J z) (Set.Ioi R) volume ∧
      (∫ y in Set.Iio (-R), (u (x - y) - u x) * J y) =
        ∫ z in Set.Ioi R, (u (x + z) - u x) * J z := by
  have h1 : IntegrableOn (fun y ↦ (u (x - y) - u x) * J y) (Set.Iio (-R)) volume :=
    hout.mono_set fun y (hy : y < -R) ↦ by
      change R ≤ |y|; rw [abs_of_neg (by linarith)]; linarith
  have hpre : Neg.neg ⁻¹' Set.Iio (-R) = Set.Ioi R := Set.ext fun z ↦ by
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
  rw [hpre] at hcomp
  refine ⟨hcomp.congr_fun (fun z _ ↦ by dsimp; rw [sub_neg_eq_add, hsym z]) measurableSet_Ioi, ?_⟩
  rw [setIntegral_Iio_neg_eq_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [sub_neg_eq_add, hsym z]

private lemma integrableOn_rpow_Ioc {a b q : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ y ^ q) (Set.Ioc a b) volume :=
  ((ContinuousOn.rpow_const (continuousOn_id (s := Set.Icc a b)) fun _ hy ↦
    Or.inl (ha.trans_le hy.1).ne').integrableOn_compact isCompact_Icc).mono_set
    Set.Ioc_subset_Icc_self

private lemma integral_J_Ioi_le_alg {J : ℝ → ℝ} {s J₀ J₁ R₀ R : ℝ} (hs : 0 < s)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀) (hR : 1 ≤ R) :
    ∫ y in Set.Ioi R, J y ≤ (J₀ / (2 * s)) / R ^ (2 * s) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  calc ∫ y in Set.Ioi R, J y
      ≤ ∫ y in Set.Ioi R, J₀ * y ^ (-(1 + 2 * s)) :=
        setIntegral_mono_on ((isSymmetricLevyKernel_of_decay hK).integrableOn_Ioi_of_pos hR_pos)
          ((integrableOn_Ioi_rpow_of_lt (by linarith) hR_pos).const_mul J₀) measurableSet_Ioi
          fun z hz ↦ by
            have hle := hK.le_mul_Z (hR.trans hz.le)
            rwa [show -(2 * s + 1) = -(1 + 2 * s) by ring] at hle
    _ = J₀ * (1 / (2 * s) * R ^ (-2 * s)) := by
        rw [integral_const_mul, integral_Ioi_rpow_neg_one_sub_two_mul hs hR_pos]
    _ = (J₀ / (2 * s)) / R ^ (2 * s) := by
        rw [show (-2 : ℝ) * s = -(2 * s) by ring, Real.rpow_neg hR_pos.le]; ring

private lemma integral_sq_Ioo_le_alg {J : ℝ → ℝ} {s J₀ J₁ R₀ R : ℝ}
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀) (hR : 1 < R) :
    ∫ y in Set.Ioo (-R) R, y ^ 2 * J y ≤
      2 * (J₁ + J₀ * ∫ y in Set.Ioc 1 R, y ^ (1 - 2 * s)) := by
  have hint_R := (isSymmetricLevyKernel_of_decay hK).integrableOn_sq_Ioo (zero_lt_one.trans hR)
  have hsplit : Set.Ioo (-R) R = Set.Ioo (-R) (-1) ∪ Set.Icc (-1) 1 ∪ Set.Ioo 1 R :=
    Set.ext fun y ↦ by
      simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by rcases h with ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;>
        exact ⟨by linarith, by linarith⟩⟩
      rcases lt_or_ge y (-1) with hlt | hge
      · exact Or.inl (Or.inl ⟨h1, hlt⟩)
      · exact (le_or_gt y 1).imp (fun hle ↦ Or.inr ⟨hge, hle⟩) fun hgt ↦ ⟨hgt, h2⟩
  have hsub1 : Set.Ioo (-R) (-1) ⊆ Set.Ioo (-R) R := fun _ hy ↦ ⟨hy.1, by linarith [hy.2]⟩
  have hsub2 : Set.Icc (-1) 1 ⊆ Set.Ioo (-R) R := fun _ hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub3 : Set.Ioo 1 R ⊆ Set.Ioo (-R) R := fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩
  have heq_neg : ∫ y in Set.Ioo (-R) (-1), y ^ 2 * J y = ∫ z in Set.Ioo 1 R, z ^ 2 * J z := by
    rw [setIntegral_Ioo_neg_eq_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ by simp [hK.symm_J z]
  have hdisj12 : Disjoint (Set.Ioo (-R) (-1) ∪ Set.Icc (-1) 1) (Set.Ioo 1 R) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦
      h1.elim (fun h ↦ by linarith [h.2, h2.1]) fun h ↦ h2.1.not_ge h.2
  have hdisj1 : Disjoint (Set.Ioo (-R) (-1)) (Set.Icc (-1) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
  have htotal : ∫ y in Set.Ioo (-R) R, y ^ 2 * J y =
      (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) + 2 * ∫ z in Set.Ioo 1 R, z ^ 2 * J z := by
    rw [hsplit, setIntegral_union hdisj12 measurableSet_Ioo
        ((hint_R.mono_set hsub1).union (hint_R.mono_set hsub2)) (hint_R.mono_set hsub3),
      setIntegral_union hdisj1 measurableSet_Icc (hint_R.mono_set hsub1) (hint_R.mono_set hsub2),
      heq_neg]
    ring
  have htail : ∫ z in Set.Ioo 1 R, z ^ 2 * J z ≤ J₀ * ∫ y in Set.Ioc 1 R, y ^ (1 - 2 * s) := by
    calc ∫ z in Set.Ioo 1 R, z ^ 2 * J z
        ≤ ∫ z in Set.Ioo 1 R, J₀ * z ^ (1 - 2 * s) :=
          setIntegral_mono_on (hint_R.mono_set hsub3)
            (((integrableOn_rpow_Ioc zero_lt_one).mono_set Set.Ioo_subset_Ioc_self).const_mul J₀)
            measurableSet_Ioo fun z hz ↦ by
              have hpow : z ^ 2 * z ^ (-(2 * s + 1)) = z ^ (1 - 2 * s) := by
                rw [← Real.rpow_natCast z 2, ← Real.rpow_add (zero_lt_one.trans hz.1)]
                congr 1; norm_num; ring
              calc z ^ 2 * J z ≤ z ^ 2 * (J₀ * z ^ (-(2 * s + 1))) :=
                    mul_le_mul_of_nonneg_left (hK.le_mul_Z hz.1.le) (sq_nonneg z)
                _ = J₀ * z ^ (1 - 2 * s) := by rw [← hpow]; ring
      _ = J₀ * ∫ z in Set.Ioc 1 R, z ^ (1 - 2 * s) := by
          rw [integral_const_mul, integral_Ioc_eq_integral_Ioo]
  linarith [hK.integral_sq_Icc_le]

private lemma eps_mem_Ioo_exp {Λ : ℝ} (h0 : 0 < Λ) (h1 : Λ < 1) : Λ ∈ Set.Ioo 0 (Real.exp 1) :=
  ⟨h0, h1.trans (Real.one_lt_exp_iff.mpr zero_lt_one)⟩

private lemma xLevel_order_eps {α r s p κ ε t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht0 : t0 α r ≤ t) :
    xLevel α r s p κ (Real.exp 1) t < xLevel α r s p κ (3 / 2 * ε) t ∧
      xLevel α r s p κ (3 / 2 * ε) t < xLevel α r s p κ (ε / 2) t ∧
      xLevel α r s p κ (ε / 2) t < xLevel α r s p κ (ε / 4) t := by
  have h32 := eps_mem_Ioo_exp (by linarith [hε.1] : 0 < 3 / 2 * ε) (by linarith [hε.2])
  have h12 := eps_mem_Ioo_exp (by linarith [hε.1] : 0 < ε / 2) (by linarith [hε.2])
  have h14 := eps_mem_Ioo_exp (by linarith [hε.1] : 0 < ε / 4) (by linarith [hε.2])
  exact ⟨xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ h32 ht0,
    strictAntiOn_xLevel hα hr hs hp hκ0 hκ ht0 ⟨h12.1, h12.2.le⟩ ⟨h32.1, h32.2.le⟩
      (by linarith [hε.1]),
    strictAntiOn_xLevel hα hr hs hp hκ0 hκ ht0 ⟨h14.1, h14.2.le⟩ ⟨h12.1, h12.2.le⟩
      (by linarith [hε.1])⟩

private lemma phi_lt_eps_div_four {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht0 : t0 α r ≤ t) (hx : xLevel α r s p κ (ε / 4) t < x) :
    phi α r s p κ t x < ε / 4 := by
  have h14 := eps_mem_Ioo_exp (by linarith [hε.1] : 0 < ε / 4) (by linarith [hε.2])
  have hxe := xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ h14 ht0
  rw [← phi_xLevel hα hr hs hp hκ0 hκ ⟨h14.1, h14.2.le⟩ ht0]
  exact strictAntiOn_phi hα hr hs hp hκ0 hκ ht0 hxe.le (hxe.trans hx).le hx

private lemma deriv2_subsolPhi_x_ge_global {α r s p κ ε t : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t) (z : ℝ) :
    -cEps α ε * (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)) ^ 2 ≤
      deriv (deriv (subsolPhi α r s p κ ε t)) z := by
  rcases lt_or_ge z (xLevel α r s p κ (3 / 2 * ε) t) with hlt | hge
  · rw [deriv2_subsolPhi_x_of_lt hlt]
    linarith [mul_nonneg (cEps_pos α ε).le
      (sq_nonneg (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)))]
  · have ht0 := (t0_le_tTilde s p hα hr).trans ht
    have hx32 := (xLevel_order_eps hα hr hs hp hκ0 hκ hε ht0).1
    have hxe : xLevel α r s p κ (Real.exp 1) t < z := hx32.trans_le hge
    have hc2 : ContDiffOn ℝ 2 (phi α r s p κ t) (Set.Ioi (xLevel α r s p κ (Real.exp 1) t)) :=
      fun y hy ↦ (contDiffAt_phi_x hα hr hs hp hκ0 hκ ht0 hy).contDiffWithinAt
    have hd_diff := (hc2.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
      (by norm_num)
    have hd_le := monotoneOn_of_deriv_nonneg (convex_Ioi _) hd_diff.continuousOn
      (hd_diff.mono interior_subset) (fun y hy ↦
        deriv2_phi_x_nonneg hα hr hs hp hκ0 hκ ht (interior_subset hy)) hx32 hxe hge
    have hd_neg := deriv_phi_x_neg hα hr hs hp hκ0 hκ ht0 hxe
    have hsq : (deriv (phi α r s p κ t) z) ^ 2 ≤
        (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)) ^ 2 := by nlinarith
    have hc := cEps_pos α ε
    exact (by nlinarith : -cEps α ε * (deriv (phi α r s p κ t)
        (xLevel α r s p κ (3 / 2 * ε) t)) ^ 2 ≤
      -cEps α ε * (deriv (phi α r s p κ t) z) ^ 2).trans
        (deriv2_subsolPhi_x_ge hα hr hs hp hκ0 hκ hε ht hge)

private lemma subsolPhi_regularity_data {α r s p κ ε t : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t) :
    ContDiff ℝ 2 (subsolPhi α r s p κ ε t) ∧
      AEStronglyMeasurable (subsolPhi α r s p κ ε t) volume ∧
      ∃ M, ∀ y, |subsolPhi α r s p κ ε t y| ≤ M := by
  have hc2 := contDiff_subsolPhi_x hα hr hs hp hκ0 hκ hε ht
  refine ⟨hc2, hc2.continuous.aestronglyMeasurable, ⟨ε, fun y ↦ ?_⟩⟩
  rw [abs_of_pos (subsolPhi_pos hε.1)]; exact subsolPhi_le_eps hα hε

private lemma integral_subsolPhi_Ioi_ge {J : ℝ → ℝ} {J₀ J₁ R₀ α r s p κ ε t x R : ℝ}
    (hα : 0 < α) (hs : 0 < s)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (hR : 1 ≤ R)
    (hint : IntegrableOn
      (fun z ↦ (subsolPhi α r s p κ ε t (x + z) - subsolPhi α r s p κ ε t x) * J z)
      (Set.Ioi R) volume) :
    -(J₀ / (2 * s)) * (ε / R ^ (2 * s)) ≤
      ∫ z in Set.Ioi R,
        (subsolPhi α r s p κ ε t (x + z) - subsolPhi α r s p κ ε t x) * J z := by
  have hmono : ∫ z in Set.Ioi R, (-ε) * J z ≤
      ∫ z in Set.Ioi R,
        (subsolPhi α r s p κ ε t (x + z) - subsolPhi α r s p κ ε t x) * J z :=
    setIntegral_mono_on
      (((isSymmetricLevyKernel_of_decay hK).integrableOn_Ioi_of_pos
        (zero_lt_one.trans_le hR)).const_mul (-ε))
      hint measurableSet_Ioi fun z _ ↦
        mul_le_mul_of_nonneg_right (by
          linarith [subsolPhi_pos (α := α) (r := r) (s := s) (p := p) (κ := κ) (t := t)
            (x := x + z) hε.1,
            subsolPhi_le_eps (r := r) (s := s) (p := p) (κ := κ) (t := t) (x := x) hα hε])
          (hK.nonneg_J z)
  rw [integral_const_mul] at hmono
  have htail := mul_le_mul_of_nonneg_left (integral_J_Ioi_le_alg hs hK hR) hε.1.le
  linarith [show ε * ((J₀ / (2 * s)) / R ^ (2 * s)) = (J₀ / (2 * s)) * (ε / R ^ (2 * s)) by ring]

/-! ### Three-zone dispersal estimates (Lemma `\ref{eplbde}`) -/

/-- Global scale-`R` dispersal lower bound for `subsolPhi` valid for every `x : ℝ` and `R > 1`. -/
theorem dispersal_subsolPhi_ge_of_gt_one {J : ℝ → ℝ} {J₀ J₁ R₀ α r s p κ ε t x R : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t) (hR : 1 < R) :
    -(J₀ / (2 * s)) * (ε / R ^ (2 * s)) -
        cEps α ε * (J₁ + J₀ * ∫ y in Set.Ioc 1 R, y ^ (1 - 2 * s)) *
          (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)) ^ 2 ≤
      nonlocalPVOp J (subsolPhi α r s p κ ε t) x := by
  have hJ := isSymmetricLevyKernel_of_decay hK
  have hR0 : 0 < R := zero_lt_one.trans hR
  obtain ⟨hc2, hmeas, hbdd⟩ := subsolPhi_regularity_data hα hr hs hp hκ0 hκ hε ht
  rw [hJ.nonlocalPVOp_eq_add_scale hR0 zero_lt_one hmeas hbdd hc2.contDiffOn]
  set m := -cEps α ε * (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)) ^ 2
  have hc1_d : ContDiff ℝ 1 (deriv (subsolPhi α r s p κ ε t)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (subsolPhi α r s p κ ε t) from hc2)).2.2
  have h_in1 := nonlocalInnerOp_ge_of_secondDiff_ge (x := x) (K := m) hJ hR0
    (hJ.integrableOn_inner hR0 zero_lt_one hmeas hbdd hc2.contDiffOn) fun y _ ↦
      secondDiff_ge_of_deriv_deriv_ge hc2.continuous.continuousOn
        (fun z _ ↦ hc2.differentiable (by norm_num) z)
        (fun z _ ↦ hc1_d.differentiable one_ne_zero z)
        (fun z _ ↦ deriv2_subsolPhi_x_ge_global hα hr hs hp hκ0 hκ hε ht z)
  have hm_nonpos : m ≤ 0 := by
    have hnn := mul_nonneg (cEps_pos α ε).le
      (sq_nonneg (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)))
    dsimp only [m]; linarith
  have h_in : -cEps α ε * (J₁ + J₀ * ∫ y in Set.Ioc 1 R, y ^ (1 - 2 * s)) *
      (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)) ^ 2 ≤
      nonlocalInnerOp J R (subsolPhi α r s p κ ε t) x := by
    have h1 := mul_le_mul_of_nonpos_left (integral_sq_Ioo_le_alg hK hR) (by linarith : m / 2 ≤ 0)
    have hrew : (m / 2) * (2 * (J₁ + J₀ * ∫ y in Set.Ioc 1 R, y ^ (1 - 2 * s))) =
        -cEps α ε * (J₁ + J₀ * ∫ y in Set.Ioc 1 R, y ^ (1 - 2 * s)) *
          (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)) ^ 2 := by
      dsimp only [m]; ring
    linarith
  have hout_int := hJ.integrableOn_outer_diff x hR0 hmeas hbdd
  have h_out : -(J₀ / (2 * s)) * (ε / R ^ (2 * s)) ≤
      nonlocalOuterOp J R (subsolPhi α r s p κ ε t) x := by
    rw [nonlocalOuterOp_eq_Iio_add_Ioi hR0 hout_int]
    have hpos_right : 0 ≤ ∫ y in Set.Ioi R,
        (subsolPhi α r s p κ ε t (x - y) - subsolPhi α r s p κ ε t x) * J y :=
      setIntegral_nonneg measurableSet_Ioi fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (antitone_subsolPhi_x hα hr hs hp hκ0 hκ hε ht
          (by linarith [hR0.trans hy]))) (hK.nonneg_J y)
    obtain ⟨hint_left, h_eq⟩ := outer_left_reflect hR0 hK.symm_J hout_int
    rw [h_eq]
    linarith [integral_subsolPhi_Ioi_ge hα hs hK hε hR.le hint_left]
  linarith

/-- Lemma `\ref{eplbde}`, Part I: dispersal lower bound on $x < x_{\frac{3}{2}\varepsilon}(t)$
for any cutoff $B_1 > 1$. -/
theorem dispersal_subsolPhi_zone1 {J : ℝ → ℝ} {J₀ J₁ R₀ α r s p κ ε t x B₁ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t)
    (_hx : x < xLevel α r s p κ (3 / 2 * ε) t) (hB₁ : 1 < B₁) :
    -(J₀ / (2 * s)) * (ε / B₁ ^ (2 * s)) -
        cEps α ε * (J₁ + J₀ * ∫ y in Set.Ioc 1 (2 * B₁), y ^ (1 - 2 * s)) *
          (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)) ^ 2 ≤
      nonlocalPVOp J (subsolPhi α r s p κ ε t) x := by
  have hbase := dispersal_subsolPhi_ge_of_gt_one (x := x) hα hr hs hp hκ0 hκ hK hε ht hB₁
  have hint_mono : ∫ y in Set.Ioc 1 B₁, y ^ (1 - 2 * s) ≤
      ∫ y in Set.Ioc 1 (2 * B₁), y ^ (1 - 2 * s) :=
    setIntegral_mono_set (integrableOn_rpow_Ioc zero_lt_one)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
        Real.rpow_nonneg (zero_le_one.trans hy.1.le) _)
      (Filter.Eventually.of_forall fun _ hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
  have hmul := mul_le_mul_of_nonneg_right
    (show J₁ + J₀ * ∫ y in Set.Ioc 1 B₁, y ^ (1 - 2 * s) ≤
      J₁ + J₀ * ∫ y in Set.Ioc 1 (2 * B₁), y ^ (1 - 2 * s) by nlinarith [hK.J₀_pos])
    (mul_nonneg (cEps_pos α ε).le
      (sq_nonneg (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t))))
  linarith

/-- Lemma `\ref{eplbde}`, Part II: dispersal lower bound on
$x \in [x_{\frac{3}{2}\varepsilon}(t), x_{\frac{\varepsilon}{4}}(t)]$ for any cutoff $B_2 > 1$. -/
theorem dispersal_subsolPhi_zone2 {J : ℝ → ℝ} {J₀ J₁ R₀ α r s p κ ε t x B₂ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t)
    (_hx : x ∈ Set.Icc (xLevel α r s p κ (3 / 2 * ε) t) (xLevel α r s p κ (ε / 4) t))
    (hB₂ : 1 < B₂) :
    -(J₀ / (2 * s)) * (ε / B₂ ^ (2 * s)) -
        cEps α ε * (J₁ + J₀ * ∫ y in Set.Ioc 1 B₂, y ^ (1 - 2 * s)) *
          (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)) ^ 2 ≤
      nonlocalPVOp J (subsolPhi α r s p κ ε t) x :=
  dispersal_subsolPhi_ge_of_gt_one hα hr hs hp hκ0 hκ hK hε ht hB₂

private lemma dispersal_subsolPhi_zone3_tail {J : ℝ → ℝ} {J₀ J₁ R₀ α r s p κ ε t x : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t)
    (hx : xLevel α r s p κ (ε / 4) t < x) :
    IntegrableOn (fun z ↦ (subsolPhi α r s p κ ε t (x + z) - subsolPhi α r s p κ ε t x) * J z)
        (Set.Ioi 1) volume ∧
      (∫ z in Set.Ioi (1 : ℝ),
        (subsolPhi α r s p κ ε t (x + z) - subsolPhi α r s p κ ε t x) * J z) ≤
        nonlocalPVOp J (subsolPhi α r s p κ ε t) x := by
  have hJ := isSymmetricLevyKernel_of_decay hK
  obtain ⟨_, hmeas, hbdd⟩ := subsolPhi_regularity_data hα hr hs hp hκ0 hκ hε ht
  have ht0 : t0 α r ≤ t := (t0_le_tTilde s p hα hr).trans ht
  have hconv := convexOn_subsolPhi_Ici hα hr hs hp hκ0 hκ hε ⟨by linarith [hε.1], le_rfl⟩ ht
  have hanti := antitone_subsolPhi_x hα hr hs hp hκ0 hκ hε ht
  have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hx2_e : ε / 2 ∈ Set.Ioc 0 (Real.exp 1) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hx4_e : ε / 4 ∈ Set.Ioc 0 (Real.exp 1) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hx_le : subsolPhi α r s p κ ε t x ≤ ε / 4 := by
    have h12 :=
      (strictAntiOn_xLevel hα hr hs hp hκ0 hκ ht0).antitoneOn hx4_e hx2_e (by linarith [hε.1])
    refine (hanti hx.le).trans_eq ?_
    rw [subsolPhi_eq_phi_of_ge hα hr hs hp hκ0 hκ hε ht h12,
      phi_xLevel hα hr hs hp hκ0 hκ hx4_e ht0]
  have hx2_eq : subsolPhi α r s p κ ε t (xLevel α r s p κ (ε / 2) t) = ε / 2 := by
    rw [subsolPhi_eq_phi_of_ge hα hr hs hp hκ0 hκ hε ht le_rfl,
      phi_xLevel hα hr hs hp hκ0 hκ hx2_e ht0]
  have h_in : 0 ≤ nonlocalInnerOp J 1 (subsolPhi α r s p κ ε t) x := by
    rw [nonlocalInnerOp_def]
    refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun y _ ↦
      mul_nonneg ?_ (hK.nonneg_J y))
    have hlow (z : ℝ) (hz : ¬ xLevel α r s p κ (ε / 2) t ≤ z) : ε / 2 ≤ subsolPhi α r s p κ ε t z :=
      hx2_eq ▸ hanti (lt_of_not_ge hz).le
    have hnn (z : ℝ) : 0 ≤ subsolPhi α r s p κ ε t z := (subsolPhi_pos hε.1).le
    by_cases hxp : xLevel α r s p κ (ε / 2) t ≤ x + y
    · by_cases hxm : xLevel α r s p κ (ε / 2) t ≤ x - y
      · have hmid := hconv.2 hxp hxm (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hmid
        rw [show 1 / 2 * (x + y) + 1 / 2 * (x - y) = x by ring] at hmid; linarith
      · linarith [hlow (x - y) hxm, hnn (x + y)]
    · linarith [hlow (x + y) hxp, hnn (x - y)]
  have hout_int := hJ.integrableOn_outer_diff x zero_lt_one hmeas hbdd
  have h_right : 0 ≤ ∫ y in Set.Ioi (1 : ℝ),
      (subsolPhi α r s p κ ε t (x - y) - subsolPhi α r s p κ ε t x) * J y :=
    setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      mul_nonneg (sub_nonneg.mpr (hanti (by linarith [zero_lt_one.trans hy]))) (hK.nonneg_J y)
  obtain ⟨hint_left, h_left_eq⟩ := outer_left_reflect zero_lt_one hK.symm_J hout_int
  refine ⟨hint_left, ?_⟩
  rw [nonlocalPVOp_def, nonlocalOuterOp_eq_Iio_add_Ioi zero_lt_one hout_int, h_left_eq]; linarith

private lemma subsolPhi_tail_inc_ge {J : ℝ → ℝ} {J₀ J₁ R₀ α r s p κ ε t x z : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun y ↦ y ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t)
    (hx : xLevel α r s p κ (ε / 4) t < x) (hz : 1 ≤ z) :
    J₀ * deriv (phi α r s p κ t) x * z ^ (-2 * s) ≤
      (subsolPhi α r s p κ ε t (x + z) - subsolPhi α r s p κ ε t x) * J z := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have hz_pos : 0 < z := zero_lt_one.trans_le hz
  obtain ⟨hxe32, hx32_12, hx12_14⟩ := xLevel_order_eps hα hr hs hp hκ0 hκ hε ht0
  have hx12 : xLevel α r s p κ (ε / 2) t ≤ x := (hx12_14.trans hx).le
  have hx32 : xLevel α r s p κ (3 / 2 * ε) t ≤ x := hx32_12.le.trans hx12
  have htan := convexOn_add_deriv_mul_le
    (convexOn_subsolPhi_Ici hα hr hs hp hκ0 hκ hε ⟨by linarith [hε.1], le_rfl⟩ ht)
    hx12 (by change _ ≤ x + z; linarith)
    ((contDiff_subsolPhi_x hα hr hs hp hκ0 hκ hε ht).differentiable (by norm_num) x)
  have hinc1 : deriv (phi α r s p κ t) x * z ≤
      subsolPhi α r s p κ ε t (x + z) - subsolPhi α r s p κ ε t x := by
    linarith [mul_le_mul_of_nonneg_right
      (deriv_subsolPhi_x_ge hα hr hs hp hκ0 hκ hε ht hx32) hz_pos.le]
  have hd_neg := deriv_phi_x_neg hα hr hs hp hκ0 hκ ht0 (hxe32.trans_le hx32)
  have hJ_le : z * J z ≤ J₀ * z ^ (-2 * s) := by
    have hpow : z * z ^ (-(2 * s + 1)) = z ^ (-2 * s) := by
      calc z * z ^ (-(2 * s + 1)) = z ^ (1 : ℝ) * z ^ (-(2 * s + 1)) := by rw [Real.rpow_one]
        _ = z ^ (-2 * s) := by rw [← Real.rpow_add hz_pos]; congr 1; ring
    calc z * J z ≤ z * (J₀ * z ^ (-(2 * s + 1))) :=
          mul_le_mul_of_nonneg_left (hK.le_mul_Z hz) hz_pos.le
      _ = J₀ * z ^ (-2 * s) := by rw [← hpow]; ring
  calc J₀ * deriv (phi α r s p κ t) x * z ^ (-2 * s)
      = deriv (phi α r s p κ t) x * (J₀ * z ^ (-2 * s)) := by ring
    _ ≤ deriv (phi α r s p κ t) x * (z * J z) := mul_le_mul_of_nonpos_left hJ_le hd_neg.le
    _ = (deriv (phi α r s p κ t) x * z) * J z := by ring
    _ ≤ (subsolPhi α r s p κ ε t (x + z) - subsolPhi α r s p κ ε t x) * J z :=
        mul_le_mul_of_nonneg_right hinc1 (hK.nonneg_J z)

/-- Lemma `\ref{eplbde}`, Part III (for $s \in (0, 1/2]$, and any $s > 0$): dispersal lower bound
on $x > x_{\varepsilon / 4}(t)$ for any cutoff $B_3 > 1$. -/
theorem dispersal_subsolPhi_zone3_le_half {J : ℝ → ℝ} {J₀ J₁ R₀ α r s p κ ε t x B₃ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t)
    (hx : xLevel α r s p κ (ε / 4) t < x) (hB₃ : 1 < B₃) :
    -(J₀ / (2 * s)) * (ε / B₃ ^ (2 * s)) +
        J₀ * deriv (phi α r s p κ t) x * ∫ y in Set.Ioc 1 B₃, y ^ (-2 * s) ≤
      nonlocalPVOp J (subsolPhi α r s p κ ε t) x := by
  obtain ⟨hint_tail, htail_le⟩ :=
    dispersal_subsolPhi_zone3_tail hα hr hs hp hκ0 hκ hK hε ht hx
  have h_eq := setIntegral_Ioi_split hB₃ hint_tail
  have h_part1 : J₀ * deriv (phi α r s p κ t) x * ∫ y in Set.Ioc 1 B₃, y ^ (-2 * s) ≤
      ∫ z in Set.Ioc (1 : ℝ) B₃,
        (subsolPhi α r s p κ ε t (x + z) - subsolPhi α r s p κ ε t x) * J z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((integrableOn_rpow_Ioc zero_lt_one).const_mul _)
      (hint_tail.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun z hz ↦
        subsolPhi_tail_inc_ge hα hr hs hp hκ0 hκ hK hε ht hx hz.1.le
  have h_part2 := integral_subsolPhi_Ioi_ge hα hs hK hε hB₃.le
    (hint_tail.mono_set (Set.Ioi_subset_Ioi hB₃.le))
  linarith

/-- Lemma `\ref{eplbde}`, Part III ($s > 1/2$): dispersal lower bound on
$x > x_{\varepsilon / 4}(t)$. -/
theorem dispersal_subsolPhi_zone3_gt_half {J : ℝ → ℝ} {J₀ J₁ R₀ α r s p κ ε t x : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 1 / 2 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t)
    (hx : xLevel α r s p κ (ε / 4) t < x) :
    (J₀ / (2 * s - 1)) * deriv (phi α r s p κ t) x ≤
      nonlocalPVOp J (subsolPhi α r s p κ ε t) x := by
  have hs0 : 0 < s := by linarith
  obtain ⟨hint_tail, htail_le⟩ :=
    dispersal_subsolPhi_zone3_tail hα hr hs0 hp hκ0 hκ hK hε ht hx
  have hmono : ∫ z in Set.Ioi (1 : ℝ), J₀ * deriv (phi α r s p κ t) x * z ^ (-2 * s) ≤
      ∫ z in Set.Ioi (1 : ℝ),
        (subsolPhi α r s p κ ε t (x + z) - subsolPhi α r s p κ ε t x) * J z :=
    setIntegral_mono_on
      ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _)
      hint_tail measurableSet_Ioi fun z hz ↦
        subsolPhi_tail_inc_ge hα hr hs0 hp hκ0 hκ hK hε ht hx hz.le
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
    show (-1 : ℝ) / (-2 * s + 1) = 1 / (2 * s - 1) by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring] at hmono
  exact le_trans (by linarith [show J₀ * deriv (phi α r s p κ t) x * (1 / (2 * s - 1)) =
    (J₀ / (2 * s - 1)) * deriv (phi α r s p κ t) x by ring]) htail_le

/-! ### Subsolution PDE inequality at large times (Proposition `\ref{eslbprop1}`) -/

/-- Exponent $p = \frac{1}{2} \min\!\left(\frac{1}{2s}, 2s\right)$ used in the
exponential-acceleration lower-bound subsolution. -/
def pExpLower (s : ℝ) : ℝ :=
  (1 / 2) * min (1 / (2 * s)) (2 * s)

theorem pExpLower_def (s : ℝ) : pExpLower s = (1 / 2) * min (1 / (2 * s)) (2 * s) := by rfl

theorem pExpLower_pos {s : ℝ} (hs : 0 < s) : 0 < pExpLower s := by
  rw [pExpLower_def]; exact mul_pos (by norm_num) (lt_min (by positivity) (by positivity))

theorem pExpLower_le_half {s : ℝ} (hs : 0 < s) : pExpLower s ≤ 1 / 2 := by
  rw [pExpLower_def]
  have hmin : min (1 / (2 * s)) (2 * s) ≤ 1 := by
    rcases le_or_gt (2 * s) 1 with hle | hgt
    · exact (min_le_right _ _).trans hle
    · exact (min_le_left _ _).trans ((div_le_one (by positivity)).mpr hgt.le)
  linarith

theorem pExpLower_of_gt_half {s : ℝ} (hs : 1 / 2 < s) : pExpLower s = 1 / (4 * s) := by
  rw [pExpLower_def, min_eq_left (by rw [div_le_iff₀ (by linarith)]; nlinarith)]; ring

theorem pExpLower_of_eq_half : pExpLower (1 / 2) = 1 / 2 := by
  rw [pExpLower_def]; norm_num

theorem pExpLower_of_lt_half {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) : pExpLower s = s := by
  rw [pExpLower_def, min_eq_right (by rw [le_div_iff₀ (by linarith)]; nlinarith)]; ring

private lemma exists_rpow_cutoff {s C A : ℝ} (hs : 0 < s) (hC : 0 < C) (hA : 0 < A) :
    ∃ B > (1 : ℝ), C / B ^ (2 * s) ≤ A := by
  set B := (C / A + 1) ^ (1 / (2 * s)) + 1
  have hbase : 0 < C / A + 1 := by positivity
  refine ⟨B, by dsimp only [B]; linarith [Real.rpow_pos_of_pos hbase (1 / (2 * s))], ?_⟩
  have hpow := Real.rpow_le_rpow (by positivity)
    (show (C / A + 1) ^ (1 / (2 * s)) ≤ B by dsimp only [B]; linarith) (by positivity : 0 ≤ 2 * s)
  rw [← Real.rpow_mul hbase.le, one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
  exact (div_le_iff₀ (by positivity : 0 < B ^ (2 * s))).mpr
    (by have := (div_le_iff₀ hA).mp (by linarith : C / A ≤ B ^ (2 * s)); linarith)

private lemma exists_t_dispersal_subsolPhi_ge {J : ℝ → ℝ} {J₀ J₁ R₀ α r s p κ ε A : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (hA : 0 < A) :
    ∃ t₀ ≥ tTilde α r s p, ∀ t ≥ t₀, ∀ x : ℝ,
      -2 * A ≤ nonlocalPVOp J (subsolPhi α r s p κ ε t) x := by
  obtain ⟨B, hB_gt1, hB_bd⟩ := exists_rpow_cutoff hs
    (show 0 < (J₀ / (2 * s)) * ε by have := hK.J₀_pos; have := hε.1; positivity) hA
  have htail : (J₀ / (2 * s)) * (ε / B ^ (2 * s)) ≤ A := by rwa [mul_div_assoc] at hB_bd
  set M := cEps α ε * (J₁ + J₀ * ∫ y in Set.Ioc 1 B, y ^ (1 - 2 * s))
  have hint_nn : 0 ≤ ∫ y in Set.Ioc 1 B, y ^ (1 - 2 * s) :=
    setIntegral_nonneg measurableSet_Ioc fun y hy ↦ Real.rpow_nonneg (zero_le_one.trans hy.1.le) _
  have hM : 0 < M := mul_pos (cEps_pos α ε) (by nlinarith [hK.J₀_pos, hK.J₁_pos])
  set η := Real.sqrt (A / M)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨t₀, ht₀_til, ht₀⟩ := tendsto_deriv_phi_xLevel_uniform hα hr hs hp hκ0 hκ η hη
  refine ⟨t₀, ht₀_til, fun t ht x ↦ ?_⟩
  have hD := dispersal_subsolPhi_ge_of_gt_one (x := x) hα hr hs hp hκ0 hκ hK hε (ht₀_til.trans ht)
    hB_gt1
  have h32 : 3 / 2 * ε ∈ Set.Ioo 0 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hd_sq : (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)) ^ 2 ≤ A / M := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ A / M)]
    exact sq_le_sq.mpr (by rw [abs_of_pos hη]; exact (ht₀ t ht (3 / 2 * ε) h32).le)
  have hM_le : M * (deriv (phi α r s p κ t) (xLevel α r s p κ (3 / 2 * ε) t)) ^ 2 ≤ A :=
    (mul_le_mul_of_nonneg_left hd_sq hM.le).trans_eq (mul_div_cancel₀ A hM.ne')
  linarith [hD, htail, hM_le]

private lemma one_sub_log_rpow_le {y β δ : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hβ : 0 < β) (hδ : 0 < δ) :
    (1 - Real.log y) ^ β ≤ ((δ + β) / δ) ^ β * y ^ (-δ) := by
  set η := δ / β
  have hη : 0 < η := div_pos hδ hβ
  have hy_inv : 1 ≤ y ^ (-η) := by
    rw [Real.rpow_neg hy0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hy0 η)).mpr (Real.rpow_le_one hy0.le hy1 hη.le)
  have hlog : -(η * Real.log y) ≤ y ^ (-η) - 1 := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 (-η))
    rwa [Real.log_rpow hy0, neg_mul] at h
  have hlin : 1 - Real.log y ≤ ((δ + β) / δ) * y ^ (-η) := by
    have h2 : 1 - Real.log y ≤ ((η + 1) / η) * y ^ (-η) := by
      rw [← mul_div_right_comm]; exact (le_div_iff₀' hη).mpr (by nlinarith)
    rwa [show (η + 1) / η = (δ + β) / δ by dsimp only [η]; field_simp [hβ.ne', hδ.ne']] at h2
  have hpow := Real.rpow_le_rpow (one_sub_log_pos hy0 hy1).le hlin hβ.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hy0.le _), ← Real.rpow_mul hy0.le] at hpow
  rwa [show -η * β = -δ by dsimp only [η]; field_simp [hβ.ne']] at hpow

private lemma mul_rpow_mul_one_sub_log_rpow_le {y ε A β γ c : ℝ}
    (hy0 : 0 < y) (hyε : y ≤ ε) (hε1 : ε ≤ 1) (hA : 0 < A) (hβ : 0 < β) (hγ : 0 < γ)
    (hc : 0 < c) (hε_bd : ε ≤ (c / (A * ((γ / 2 + β) / (γ / 2)) ^ β)) ^ (2 / γ)) :
    A * y ^ γ * (1 - Real.log y) ^ β ≤ c := by
  set C' := ((γ / 2 + β) / (γ / 2)) ^ β
  have hC' : 0 < C' := by dsimp only [C']; positivity
  have hε_pow : ε ^ (γ / 2) ≤ c / (A * C') := by
    have h1 := Real.rpow_le_rpow (hy0.trans_le hyε).le hε_bd (by positivity : 0 ≤ γ / 2)
    rwa [← Real.rpow_mul (by positivity), show (2 / γ) * (γ / 2) = 1 by field_simp [hγ.ne'],
      Real.rpow_one] at h1
  calc A * y ^ γ * (1 - Real.log y) ^ β
      ≤ A * y ^ γ * (C' * y ^ (-(γ / 2))) :=
        mul_le_mul_of_nonneg_left (one_sub_log_rpow_le hy0 (hyε.trans hε1) hβ (half_pos hγ))
          (by positivity)
    _ = (A * C') * y ^ (γ / 2) := by
        rw [show A * y ^ γ * (C' * y ^ (-(γ / 2))) = (A * C') * (y ^ γ * y ^ (-(γ / 2))) by ring,
          ← Real.rpow_add hy0, show γ + -(γ / 2) = γ / 2 by ring]
    _ ≤ (A * C') * ε ^ (γ / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0.le hyε (by positivity)) (by positivity)
    _ ≤ (A * C') * (c / (A * C')) := mul_le_mul_of_nonneg_left hε_pow (by positivity)
    _ = c := mul_div_cancel₀ c (mul_pos hA hC').ne'

private lemma subsolPhi_pde_zone1 {f J : ℝ → ℝ} {α r K ξ₀ s p κ J₀ J₁ R₀ ε : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hε0 : 0 < ε) (hε14 : ε < 1 / 4) (hεξ : ε ≤ ξ₀) (hKε : K * ε ≤ 1 / 2) :
    ∃ t₁ ≥ tTilde α r s p, ∀ t ≥ t₁, ∀ x < xLevel α r s p κ (3 / 2 * ε) t,
      deriv (fun τ ↦ subsolPhi α r s p κ ε τ x) t -
        nonlocalPVOp J (subsolPhi α r s p κ ε t) x - f (subsolPhi α r s p κ ε t x) ≤ 0 := by
  have hα := hf.α_pos; have hr := hf.r_pos
  have hε23 : ε ∈ Set.Ioo 0 (2 / 3) := ⟨hε0, by linarith⟩
  have h1log : 0 < 1 - Real.log ε := one_sub_log_pos hε0 (by linarith)
  set A₁ := r * ε * (1 - K * ε) / (1 - Real.log ε) ^ α
  have hA₁ : 0 < A₁ := by have : 0 < 1 - K * ε := (by linarith); dsimp only [A₁]; positivity
  obtain ⟨t₁, ht₁_til, hD_ge⟩ := exists_t_dispersal_subsolPhi_ge hα hr hs hp hκ0 hκ hK hε23
    (show 0 < A₁ / 4 by linarith)
  refine ⟨t₁, ht₁_til, fun t ht x hx ↦ ?_⟩
  have hdt := (hasDerivAt_subsolPhi_t_of_lt hα hr hs hp hκ0 hκ hε23 (ht₁_til.trans ht) hx).deriv
  have hf_ge : A₁ ≤ f (subsolPhi α r s p κ ε t x) := by
    rw [subsolPhi_of_lt hx]; exact hf.lower_bound_one_sub_log ⟨hε0, hεξ⟩
  linarith [hdt, hf_ge, hD_ge t ht x]

private lemma subsolPhi_pde_zone2 {f J : ℝ → ℝ} {α r K ξ₀ s p κ J₀ J₁ R₀ ε : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀) (hs : 0 < s) (hp : 0 < p) (hp1 : p < 1)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hε0 : 0 < ε) (hε14 : ε < 1 / 4) (hεξ : ε ≤ ξ₀)
    (hε_z2 : (K + 2 / r) * (3 / 2 * ε) ^ (1 - p) ≤ tildeGamma1 α r p * κ) :
    ∃ t₂ ≥ tTilde α r s p, ∀ t ≥ t₂,
      ∀ x ∈ Set.Icc (xLevel α r s p κ (3 / 2 * ε) t) (xLevel α r s p κ (ε / 4) t),
        deriv (fun τ ↦ subsolPhi α r s p κ ε τ x) t -
          nonlocalPVOp J (subsolPhi α r s p κ ε t) x - f (subsolPhi α r s p κ ε t x) ≤ 0 := by
  have hα := hf.α_pos; have hr := hf.r_pos
  have hε23 : ε ∈ Set.Ioo 0 (2 / 3) := ⟨hε0, by linarith [hε14]⟩
  have h1log4 : 0 < 1 - Real.log (ε / 4) := one_sub_log_pos (by linarith [hε0]) (by linarith [hε14])
  set A₂ := (ε / 4) ^ 2 / (1 - Real.log (ε / 4)) ^ α
  have hA₂ : 0 < A₂ := by dsimp only [A₂]; positivity
  obtain ⟨t₂, ht₂_til, hD_all⟩ := exists_t_dispersal_subsolPhi_ge hα hr hs hp hκ0 hκ hK hε23 hA₂
  refine ⟨t₂, ht₂_til, fun t ht x hx ↦ ?_⟩
  have ht_til := ht₂_til.trans ht
  have ht0 := (t0_le_tTilde s p hα hr).trans ht_til
  obtain ⟨hxe32, _, hx12_14⟩ := xLevel_order_eps hα hr hs hp hκ0 hκ hε23 ht0
  have hx_xe : xLevel α r s p κ (Real.exp 1) t < x := hxe32.trans_le hx.1
  set φ := phi α r s p κ t x
  set Φ := subsolPhi α r s p κ ε t x
  have hφ_pos : 0 < φ := phi_pos α r s p κ t x
  have h32e := eps_mem_Ioo_exp (by linarith [hε0] : 0 < 3 / 2 * ε) (by linarith [hε14])
  have h14e := eps_mem_Ioo_exp (by linarith [hε0] : 0 < ε / 4) (by linarith [hε14])
  have hφ_le : φ ≤ 3 / 2 * ε := by
    have h := (strictAntiOn_phi hα hr hs hp hκ0 hκ ht0).antitoneOn hxe32.le hx_xe.le hx.1
    rwa [phi_xLevel hα hr hs hp hκ0 hκ ⟨h32e.1, h32e.2.le⟩ ht0] at h
  have hφ_ge : ε / 4 ≤ φ := by
    have h := (strictAntiOn_phi hα hr hs hp hκ0 hκ ht0).antitoneOn
      hx_xe.le (hx_xe.le.trans hx.2) hx.2
    rwa [phi_xLevel hα hr hs hp hκ0 hκ ⟨h14e.1, h14e.2.le⟩ ht0] at h
  have hΦ_pos : 0 < Φ := subsolPhi_pos hε0
  have hΦ_le_φ : Φ ≤ φ := subsolPhi_le_phi hα hε23 hx.1
  have hΦ_le_ε : Φ ≤ ε := subsolPhi_le_eps hα hε23
  have hΦ_le1 : Φ ≤ 1 := by linarith [hΦ_le_ε, hε14]
  have hΦ_ge : ε / 4 ≤ Φ := by
    have hval : subsolPhi α r s p κ ε t (xLevel α r s p κ (ε / 4) t) = ε / 4 := by
      rw [subsolPhi_eq_phi_of_ge hα hr hs hp hκ0 hκ hε23 ht_til hx12_14.le,
        phi_xLevel hα hr hs hp hκ0 hκ ⟨h14e.1, h14e.2.le⟩ ht0]
    exact hval ▸ antitone_subsolPhi_x hα hr hs hp hκ0 hκ hε23 ht_til hx.2
  have hden_pos : 0 < (1 - Real.log Φ) ^ α :=
    Real.rpow_pos_of_pos (one_sub_log_pos hΦ_pos hΦ_le1) α
  have hA₂_le : A₂ ≤ (Φ / (1 - Real.log Φ) ^ α) * φ := by
    have hmono := (strictMonoOn_div_one_sub_log_rpow hα).monotoneOn
      (⟨by linarith [hε0], by linarith [hε14]⟩ : ε / 4 ∈ Set.Ioc 0 1)
      (⟨hΦ_pos, hΦ_le1⟩ : Φ ∈ Set.Ioc 0 1) hΦ_ge
    calc A₂ = ((ε / 4) / (1 - Real.log (ε / 4)) ^ α) * (ε / 4) := by dsimp only [A₂]; ring
      _ ≤ _ := mul_le_mul hmono hφ_ge (by linarith [hε0]) (div_nonneg hΦ_pos.le hden_pos.le)
  have hD_Q : -nonlocalPVOp J (subsolPhi α r s p κ ε t) x ≤
      (r * Φ / (1 - Real.log Φ) ^ α) * ((2 / r) * φ) := by
    have hrew : (r * Φ / (1 - Real.log Φ) ^ α) * ((2 / r) * φ) =
        2 * ((Φ / (1 - Real.log Φ) ^ α) * φ) := by field_simp [hr.ne']
    linarith [hD_all t ht x, hA₂_le, hrew]
  have hdt := deriv_subsolPhi_t_le_subsolPhi hα hr hs hp hκ0 hκ hε23 ht_til hx.1
  have hf_Q : (r * Φ / (1 - Real.log Φ) ^ α) * (1 - K * φ) ≤ f Φ := by
    have hf1 := hf.lower_bound_one_sub_log ⟨hΦ_pos, hΦ_le_ε.trans hεξ⟩
    have hK_le : 1 - K * φ ≤ 1 - K * Φ := by
      linarith [mul_le_mul_of_nonneg_left hΦ_le_φ hf.K_nonneg]
    have hle := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK_le (mul_nonneg hr.le hΦ_pos.le)) hden_pos.le
    have hrew : (r * Φ / (1 - Real.log Φ) ^ α) * (1 - K * φ) =
        r * Φ * (1 - K * φ) / (1 - Real.log Φ) ^ α := by ring
    linarith [hf1, hle, hrew]
  have hφ_split : φ = φ ^ p * φ ^ (1 - p) := by
    rw [← Real.rpow_add hφ_pos, add_sub_cancel, Real.rpow_one]
  have hbr : -tildeGamma1 α r p * κ * φ ^ p + (K + 2 / r) * φ ≤ 0 := by
    have h1 := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hφ_pos.le hφ_le (sub_nonneg.mpr hp1.le))
      (add_nonneg hf.K_nonneg (div_pos zero_lt_two hr).le)).trans hε_z2
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hφ_pos.le p)
    have h3 : (K + 2 / r) * φ = φ ^ p * ((K + 2 / r) * φ ^ (1 - p)) := by
      conv_lhs => rw [hφ_split]
      ring
    linarith [h2, h3, show tildeGamma1 α r p * κ * φ ^ p = φ ^ p * (tildeGamma1 α r p * κ) by ring]
  have hcomb : deriv (fun τ ↦ subsolPhi α r s p κ ε τ x) t -
      nonlocalPVOp J (subsolPhi α r s p κ ε t) x - f Φ ≤
      (r * Φ / (1 - Real.log Φ) ^ α) * (-tildeGamma1 α r p * κ * φ ^ p + (K + 2 / r) * φ) := by
    linarith [hdt, hD_Q, hf_Q]
  exact hcomb.trans (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (mul_nonneg hr.le hΦ_pos.le) hden_pos.le) hbr)

private lemma subsolPhi_pde_zone3_common {f J : ℝ → ℝ} {α r K ξ₀ s p κ ε t x : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀) (hs : 0 < s) (hp : 0 < p) (hp1 : p < 1)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hε0 : 0 < ε) (hε14 : ε < 1 / 4) (hεξ : ε ≤ ξ₀) (ht : tTilde α r s p ≤ t)
    (hx : xLevel α r s p κ (ε / 4) t < x)
    (hK_sm : r * K * ε ^ (1 - p) ≤ (1 / 2) * r * tildeGamma1 α r p * κ)
    (hD_bd : -((1 / 2) * r * tildeGamma1 α r p * κ) *
        ((phi α r s p κ t x) ^ (1 + p) / (1 - Real.log (phi α r s p κ t x)) ^ α) ≤
        nonlocalPVOp J (subsolPhi α r s p κ ε t) x) :
    deriv (fun τ ↦ subsolPhi α r s p κ ε τ x) t -
      nonlocalPVOp J (subsolPhi α r s p κ ε t) x - f (subsolPhi α r s p κ ε t x) ≤ 0 := by
  set φ := phi α r s p κ t x
  have hα := hf.α_pos; have hr := hf.r_pos
  have hε23 : ε ∈ Set.Ioo 0 (2 / 3) := ⟨hε0, by linarith [hε14]⟩
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  obtain ⟨_, hx32_12, hx12_14⟩ := xLevel_order_eps hα hr hs hp hκ0 hκ hε23 ht0
  have hx12 : xLevel α r s p κ (ε / 2) t ≤ x := (hx12_14.trans hx).le
  have hφ_pos : 0 < φ := phi_pos α r s p κ t x
  have hφ_lt : φ < ε / 4 := phi_lt_eps_div_four hα hr hs hp hκ0 hκ hε23 ht0 hx
  have hdt := deriv_subsolPhi_t_le_phi hα hr hs hp hκ0 hκ hε23 ht (hx32_12.le.trans hx12)
  have hf_ge : r * φ * (1 - K * φ) / (1 - Real.log φ) ^ α ≤ f (subsolPhi α r s p κ ε t x) := by
    rw [subsolPhi_eq_phi_of_ge hα hr hs hp hκ0 hκ hε23 ht hx12]
    exact hf.lower_bound_one_sub_log ⟨hφ_pos, by linarith [hφ_lt, hε0, hεξ]⟩
  have hden_pos : 0 < (1 - Real.log φ) ^ α :=
    Real.rpow_pos_of_pos (one_sub_log_pos hφ_pos (by linarith [hφ_lt, hε14])) α
  have hφ_1p : φ ^ (1 + p) = φ * φ ^ p := by rw [Real.rpow_add hφ_pos, Real.rpow_one]
  have hφ_sq : φ * φ = φ ^ (1 + p) * φ ^ (1 - p) := by
    rw [← Real.rpow_add hφ_pos, show (1 + p) + (1 - p) = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, sq]
  have hdiff :
      (r * φ / (1 - Real.log φ) ^ α) * (1 - tildeGamma1 α r p * κ * φ ^ p) -
        r * φ * (1 - K * φ) / (1 - Real.log φ) ^ α =
        (φ ^ (1 + p) / (1 - Real.log φ) ^ α) *
          (-r * tildeGamma1 α r p * κ + r * K * φ ^ (1 - p)) := by
    have hnum : r * φ * (1 - tildeGamma1 α r p * κ * φ ^ p) - r * φ * (1 - K * φ) =
        φ ^ (1 + p) * (-r * tildeGamma1 α r p * κ + r * K * φ ^ (1 - p)) := by
      calc _ = -r * tildeGamma1 α r p * κ * (φ * φ ^ p) + r * K * (φ * φ) := by ring
        _ = _ := by rw [← hφ_1p, hφ_sq]; ring
    rw [show (r * φ / (1 - Real.log φ) ^ α) * (1 - tildeGamma1 α r p * κ * φ ^ p) -
        r * φ * (1 - K * φ) / (1 - Real.log φ) ^ α =
        (r * φ * (1 - tildeGamma1 α r p * κ * φ ^ p) - r * φ * (1 - K * φ)) /
          (1 - Real.log φ) ^ α by ring, hnum]; ring
  have hK_le : r * K * φ ^ (1 - p) ≤ (1 / 2) * r * tildeGamma1 α r p * κ :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hφ_pos.le (by linarith [hφ_lt, hε0])
      (sub_nonneg.mpr hp1.le)) (mul_nonneg hr.le hf.K_nonneg)).trans hK_sm
  have hmul := mul_le_mul_of_nonneg_left
    (show -r * tildeGamma1 α r p * κ + r * K * φ ^ (1 - p) ≤
      -((1 / 2) * r * tildeGamma1 α r p * κ) by linarith [hK_le])
    (div_nonneg (Real.rpow_nonneg hφ_pos.le (1 + p)) hden_pos.le)
  linarith [hdt, hf_ge, hdiff, hmul, hD_bd]

private lemma exists_eps_zone3_lt_half {J : ℝ → ℝ} {α r s p κ J₀ J₁ R₀ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hs_lt : s < 1 / 2) (hp_eq : p = s)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀) :
    ∃ ε₃ > 0, ∀ ε ∈ Set.Ioo 0 (min (1 / 4) ε₃), ∀ t ≥ tTilde α r s p,
      ∀ x > xLevel α r s p κ (ε / 4) t,
        -((1 / 2) * r * tildeGamma1 α r p * κ) *
          ((phi α r s p κ t x) ^ (1 + p) / (1 - Real.log (phi α r s p κ t x)) ^ α) ≤
          nonlocalPVOp J (subsolPhi α r s p κ ε t) x := by
  have hp : 0 < p := hp_eq ▸ hs; have hJ₀ := hK.J₀_pos
  set c₀ := (1 / 2) * r * tildeGamma1 α r p * κ
  have hc₀ : 0 < c₀ := by have := tildeGamma1_pos hα hr hp; dsimp only [c₀]; positivity
  set C₃ := J₀ / (2 * s) + 2 * s * J₀ / (1 - 2 * s)
  have hC₃ : 0 < C₃ := by have : 0 < 1 - 2 * s := (by linarith); dsimp only [C₃]; positivity
  refine ⟨(c₀ / (C₃ * ((s / 2 + α) / (s / 2)) ^ α)) ^ (2 / s), by positivity,
    fun ε hε t ht x hx ↦ ?_⟩
  have hε0 : 0 < ε := hε.1; have hε14 : ε < 1 / 4 := hε.2.trans_le (min_le_left _ _)
  have hε23 : ε ∈ Set.Ioo 0 (2 / 3) := ⟨hε0, by linarith⟩
  set φ := phi α r s p κ t x
  have hφ_pos : 0 < φ := phi_pos α r s p κ t x
  have hφ_lt : φ < ε / 4 :=
    phi_lt_eps_div_four hα hr hs hp hκ0 hκ hε23 ((t0_le_tTilde s p hα hr).trans ht) hx
  set q := 1 + 1 / (2 * s); set B₃ := ε / φ ^ q
  have hB₃_gt1 : 1 < B₃ := by
    rw [one_lt_div (Real.rpow_pos_of_pos hφ_pos q)]
    have h1 := Real.rpow_lt_rpow_of_exponent_gt hφ_pos (by linarith)
      (show (1 : ℝ) < q by dsimp only [q]; linarith [div_pos one_pos (by linarith : 0 < 2 * s)])
    rw [Real.rpow_one] at h1; linarith
  have hD := dispersal_subsolPhi_zone3_le_half hα hr hs hp hκ0 hκ hK hε23 ht hx hB₃_gt1
  have hint_le : ∫ y in Set.Ioc 1 B₃, y ^ (-2 * s) ≤ B₃ ^ (1 - 2 * s) / (1 - 2 * s) := by
    rw [← intervalIntegral.integral_of_le hB₃_gt1.le, integral_rpow (Or.inl (by linarith)),
      Real.one_rpow, show -2 * s + 1 = 1 - 2 * s by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hint_nn : 0 ≤ ∫ y in Set.Ioc 1 B₃, y ^ (-2 * s) :=
    setIntegral_nonneg measurableSet_Ioc fun y hy ↦ Real.rpow_nonneg (zero_le_one.trans hy.1.le) _
  have hd_ge : -2 * s * φ ^ q ≤ deriv (phi α r s p κ t) x :=
    deriv_phi_x_ge hα hr hs hp hκ0 hκ (Λ := ε / 4) ⟨by linarith, by linarith⟩ ht hx.le
  have hq_mul : q * (2 * s) = 2 * s + 1 := by dsimp only [q]; field_simp [hs.ne']
  have hterm1 : ε / B₃ ^ (2 * s) = ε ^ (1 - 2 * s) * φ ^ (2 * s + 1) := by
    have hε_div : ε / ε ^ (2 * s) = ε ^ (1 - 2 * s) := by
      rw [Real.rpow_sub hε0, Real.rpow_one]
    dsimp only [B₃]
    rw [Real.div_rpow hε0.le (Real.rpow_nonneg hφ_pos.le q), ← Real.rpow_mul hφ_pos.le, hq_mul,
      div_div_eq_mul_div, mul_div_right_comm, hε_div]
  have hterm2 : φ ^ q * B₃ ^ (1 - 2 * s) = ε ^ (1 - 2 * s) * φ ^ (2 * s + 1) := by
    dsimp only [B₃]
    rw [Real.div_rpow hε0.le (Real.rpow_nonneg hφ_pos.le q), ← Real.rpow_mul hφ_pos.le,
      mul_div_left_comm, ← Real.rpow_sub hφ_pos,
      show q - q * (1 - 2 * s) = 2 * s + 1 by linarith [hq_mul], mul_comm]
  have hD_mid : -C₃ * ε ^ (1 - 2 * s) * φ ^ (2 * s + 1) ≤
      nonlocalPVOp J (subsolPhi α r s p κ ε t) x := by
    have hc := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonpos_left hint_le (show -2 * s * φ ^ q ≤ 0 by
        have := Real.rpow_nonneg hφ_pos.le q; nlinarith)).trans
        (mul_le_mul_of_nonneg_right hd_ge hint_nn)) hJ₀.le
    rw [hterm1] at hD
    have h1 : -(2 * s * J₀ / (1 - 2 * s)) * (ε ^ (1 - 2 * s) * φ ^ (2 * s + 1)) ≤
        J₀ * deriv (phi α r s p κ t) x * ∫ y in Set.Ioc 1 B₃, y ^ (-2 * s) := by
      rw [← hterm2]; linarith [hc, show J₀ * (-2 * s * φ ^ q * (B₃ ^ (1 - 2 * s) / (1 - 2 * s))) =
        -(2 * s * J₀ / (1 - 2 * s)) * (φ ^ q * B₃ ^ (1 - 2 * s)) by ring,
        show J₀ * (deriv (phi α r s p κ t) x * ∫ y in Set.Ioc 1 B₃, y ^ (-2 * s)) =
          J₀ * deriv (phi α r s p κ t) x * ∫ y in Set.Ioc 1 B₃, y ^ (-2 * s) by ring]
    linarith [hD, h1, show -C₃ * ε ^ (1 - 2 * s) * φ ^ (2 * s + 1) =
      -(J₀ / (2 * s)) * (ε ^ (1 - 2 * s) * φ ^ (2 * s + 1)) -
        (2 * s * J₀ / (1 - 2 * s)) * (ε ^ (1 - 2 * s) * φ ^ (2 * s + 1)) by dsimp only [C₃]; ring]
  have hmain := mul_rpow_mul_one_sub_log_rpow_le hφ_pos (by linarith) (by linarith)
    hC₃ hα hs hc₀ (hε.2.trans_le (min_le_right _ _)).le
  have hden_pos : 0 < (1 - Real.log φ) ^ α :=
    Real.rpow_pos_of_pos (one_sub_log_pos hφ_pos (by linarith)) α
  have hfin : C₃ * ε ^ (1 - 2 * s) * φ ^ (2 * s + 1) ≤
      c₀ * (φ ^ (1 + p) / (1 - Real.log φ) ^ α) := by
    rw [show φ ^ (2 * s + 1) = φ ^ (1 + p) * φ ^ s by
      rw [hp_eq, ← Real.rpow_add hφ_pos]; congr 1; ring, mul_div_assoc', le_div_iff₀ hden_pos]
    have h1 : C₃ * ε ^ (1 - 2 * s) * φ ^ s ≤ C₃ * φ ^ s := by
      have hε1 : ε ^ (1 - 2 * s) ≤ 1 := Real.rpow_le_one hε0.le (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε1 hC₃.le)
        (Real.rpow_nonneg hφ_pos.le s)]
    have hmul := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h1 hden_pos.le).trans hmain)
      (Real.rpow_nonneg hφ_pos.le (1 + p))
    linarith [hmul]
  linarith [hD_mid, hfin]

private lemma exists_eps_zone3_eq_half {J : ℝ → ℝ} {α r p κ J₀ J₁ R₀ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hp_eq : p = 1 / 2) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r (1 / 2) p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * (1 / 2 : ℝ) + 1))) J₀ J₁ R₀) :
    ∃ ε₃ > 0, ∀ ε ∈ Set.Ioo 0 (min (1 / 4) ε₃), ∀ t ≥ tTilde α r (1 / 2) p,
      ∀ x > xLevel α r (1 / 2) p κ (ε / 4) t,
        -((1 / 2) * r * tildeGamma1 α r p * κ) *
          ((phi α r (1 / 2) p κ t x) ^ (1 + p) / (1 - Real.log (phi α r (1 / 2) p κ t x)) ^ α) ≤
          nonlocalPVOp J (subsolPhi α r (1 / 2) p κ ε t) x := by
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hp : 0 < p := by linarith
  have hJ₀ := hK.J₀_pos
  set c₀ := (1 / 2) * r * tildeGamma1 α r p * κ
  have hc₀ : 0 < c₀ := by have := tildeGamma1_pos hα hr hp; dsimp only [c₀]; positivity
  refine ⟨(c₀ / (3 * J₀ * (((1 / 2 : ℝ) / 2 + (α + 1)) / ((1 / 2 : ℝ) / 2)) ^ (α + 1))) ^
    (2 / (1 / 2 : ℝ)), by positivity, fun ε hε t ht x hx ↦ ?_⟩
  have hε0 : 0 < ε := hε.1; have hε14 : ε < 1 / 4 := hε.2.trans_le (min_le_left _ _)
  have hε23 : ε ∈ Set.Ioo 0 (2 / 3) := ⟨hε0, by linarith⟩
  set φ := phi α r (1 / 2) p κ t x
  have hφ_pos : 0 < φ := phi_pos α r (1 / 2) p κ t x
  have hφ_lt : φ < ε / 4 :=
    phi_lt_eps_div_four hα hr hs hp hκ0 hκ hε23 ((t0_le_tTilde (1 / 2) p hα hr).trans ht) hx
  set B₃ := ε / φ ^ 2
  have hB₃_gt1 : 1 < B₃ := by rw [one_lt_div (sq_pos_of_pos hφ_pos)]; nlinarith
  have hD := dispersal_subsolPhi_zone3_le_half hα hr hs hp hκ0 hκ hK hε23 ht hx hB₃_gt1
  have hint_eq : ∫ y in Set.Ioc 1 B₃, y ^ (-2 * (1 / 2 : ℝ)) = Real.log B₃ := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun y _ ↦ by
        rw [show -2 * (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]),
      ← intervalIntegral.integral_of_le hB₃_gt1.le,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans hB₃_gt1), div_one]
  have hd_ge : -(φ ^ 2) ≤ deriv (phi α r (1 / 2) p κ t) x := by
    have h : -2 * (1 / 2 : ℝ) * φ ^ (1 + 1 / (2 * (1 / 2 : ℝ))) ≤
        deriv (phi α r (1 / 2) p κ t) x :=
      deriv_phi_x_ge hα hr hs hp hκ0 hκ (Λ := ε / 4) ⟨by linarith, by linarith⟩ ht hx.le
    rw [show (1 : ℝ) + 1 / (2 * (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    linarith
  have hlog_B₃_le : Real.log B₃ ≤ 2 * (1 - Real.log φ) := by
    dsimp only [B₃]; rw [Real.log_div hε0.ne' (sq_pos_of_pos hφ_pos).ne', Real.log_pow]
    have := Real.log_neg hε0 (by linarith); push_cast; linarith
  have hD_mid : -3 * J₀ * φ ^ 2 * (1 - Real.log φ) ≤
      nonlocalPVOp J (subsolPhi α r (1 / 2) p κ ε t) x := by
    have h1 : -(J₀ / (2 * (1 / 2 : ℝ))) * (ε / B₃ ^ (2 * (1 / 2 : ℝ))) = -J₀ * φ ^ 2 := by
      rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      dsimp only [B₃]; field_simp [hε0.ne', hφ_pos.ne']
    have hc := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonpos_left hlog_B₃_le (by nlinarith : -(φ ^ 2) ≤ 0)).trans
        (mul_le_mul_of_nonneg_right hd_ge (Real.log_nonneg hB₃_gt1.le))) hJ₀.le
    rw [hint_eq, h1] at hD
    have h1log := one_le_one_sub_log hφ_pos (by linarith)
    nlinarith [mul_nonneg hJ₀.le (sq_nonneg φ), hD, hc]
  have hmain := mul_rpow_mul_one_sub_log_rpow_le hφ_pos (by linarith) (by linarith)
    (show 0 < 3 * J₀ by positivity) (by linarith : 0 < α + 1) hs hc₀
    (hε.2.trans_le (min_le_right _ _)).le
  have hden_pos : 0 < (1 - Real.log φ) ^ α :=
    Real.rpow_pos_of_pos (one_sub_log_pos hφ_pos (by linarith)) α
  have hfin : 3 * J₀ * φ ^ 2 * (1 - Real.log φ) ≤ c₀ * (φ ^ (1 + p) / (1 - Real.log φ) ^ α) := by
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    have hpow_log : (1 - Real.log φ) * (1 - Real.log φ) ^ α = (1 - Real.log φ) ^ (α + 1) := by
      rw [Real.rpow_add (one_sub_log_pos hφ_pos (by linarith)), Real.rpow_one, mul_comm]
    have hφ_split : φ ^ 2 = φ ^ (1 + p) * φ ^ (1 / 2 : ℝ) := by
      rw [hp_eq, ← Real.rpow_add hφ_pos, show (1 : ℝ) + 1 / 2 + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    calc _ = (3 * J₀ * φ ^ (1 / 2 : ℝ) * (1 - Real.log φ) ^ (α + 1)) * φ ^ (1 + p) := by
            rw [hφ_split, ← hpow_log]; ring
      _ ≤ c₀ * φ ^ (1 + p) := mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hφ_pos.le _)
  linarith [hD_mid, hfin]

private lemma exists_eps_zone3_gt_half {J : ℝ → ℝ} {α r s p κ J₀ J₁ R₀ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs_gt : 1 / 2 < s) (hp_eq : p = 1 / (4 * s))
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀) :
    ∃ ε₃ > 0, ∀ ε ∈ Set.Ioo 0 (min (1 / 4) ε₃), ∀ t ≥ tTilde α r s p,
      ∀ x > xLevel α r s p κ (ε / 4) t,
        -((1 / 2) * r * tildeGamma1 α r p * κ) *
          ((phi α r s p κ t x) ^ (1 + p) / (1 - Real.log (phi α r s p κ t x)) ^ α) ≤
          nonlocalPVOp J (subsolPhi α r s p κ ε t) x := by
  have hs : 0 < s := by linarith
  have hp : 0 < p := hp_eq ▸ by positivity
  have hJ₀ := hK.J₀_pos
  set c₀ := (1 / 2) * r * tildeGamma1 α r p * κ
  have hc₀ : 0 < c₀ := by have := tildeGamma1_pos hα hr hp; dsimp only [c₀]; positivity
  set C₁ := 2 * s * J₀ / (2 * s - 1)
  have hC₁ : 0 < C₁ := by have : 0 < 2 * s - 1 := (by linarith); dsimp only [C₁]; positivity
  refine ⟨(c₀ / (C₁ * ((1 / (4 * s) / 2 + α) / (1 / (4 * s) / 2)) ^ α)) ^ (2 / (1 / (4 * s))),
    by positivity, fun ε hε t ht x hx ↦ ?_⟩
  have hε0 : 0 < ε := hε.1; have hε14 : ε < 1 / 4 := hε.2.trans_le (min_le_left _ _)
  have hε23 : ε ∈ Set.Ioo 0 (2 / 3) := ⟨hε0, by linarith⟩
  set φ := phi α r s p κ t x
  have hφ_pos : 0 < φ := phi_pos α r s p κ t x
  have hφ_lt : φ < ε / 4 :=
    phi_lt_eps_div_four hα hr hs hp hκ0 hκ hε23 ((t0_le_tTilde s p hα hr).trans ht) hx
  have hD := dispersal_subsolPhi_zone3_gt_half hα hr hs_gt hp hκ0 hκ hK hε23 ht hx
  have hd_ge : -2 * s * φ ^ (1 + 1 / (2 * s)) ≤ deriv (phi α r s p κ t) x :=
    deriv_phi_x_ge hα hr hs hp hκ0 hκ (Λ := ε / 4) ⟨by linarith, by linarith⟩ ht hx.le
  have hD_mid : -C₁ * φ ^ (1 + 1 / (2 * s)) ≤ nonlocalPVOp J (subsolPhi α r s p κ ε t) x := by
    have h1 := mul_le_mul_of_nonneg_left hd_ge (div_nonneg hJ₀.le (by linarith : 0 ≤ 2 * s - 1))
    linarith [hD, h1, show (J₀ / (2 * s - 1)) * (-2 * s * φ ^ (1 + 1 / (2 * s))) =
      -C₁ * φ ^ (1 + 1 / (2 * s)) by dsimp only [C₁]; ring]
  have hmain := mul_rpow_mul_one_sub_log_rpow_le hφ_pos (by linarith) (by linarith)
    hC₁ hα (by positivity : 0 < 1 / (4 * s)) hc₀ (hε.2.trans_le (min_le_right _ _)).le
  have hden_pos : 0 < (1 - Real.log φ) ^ α :=
    Real.rpow_pos_of_pos (one_sub_log_pos hφ_pos (by linarith)) α
  have hfin : C₁ * φ ^ (1 + 1 / (2 * s)) ≤ c₀ * (φ ^ (1 + p) / (1 - Real.log φ) ^ α) := by
    rw [show φ ^ (1 + 1 / (2 * s)) = φ ^ (1 + p) * φ ^ (1 / (4 * s)) by
      rw [hp_eq, ← Real.rpow_add hφ_pos]; congr 1; field_simp [hs.ne']; ring,
      mul_div_assoc', le_div_iff₀ hden_pos]
    linarith [mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hφ_pos.le (1 + p))]
  linarith [hD_mid, hfin]

/-- Proposition `\ref{eslbprop1}`: there exists $\bar\varepsilon \in (0, \min(1/4, \xi_0)]$ such
that for every $\varepsilon \in (0, \bar\varepsilon)$ there is $\underline{t}(\varepsilon) \ge
\tilde{t}$ beyond which $\Phi$ satisfies
$\partial_t \Phi - \mathcal{D}[\Phi] - f(\Phi) \le 0$ on $\mathbb{R}$. -/
theorem exists_epsLower_subsolPhi_pde_le {f J : ℝ → ℝ} {α r K ξ₀ s J₀ J₁ R₀ : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀) (hs : 0 < s)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀) :
    ∃ εBar > 0, εBar ≤ min (1 / 4) ξ₀ ∧
      ∀ ε ∈ Set.Ioo 0 εBar, ∃ tUnder ≥ tTilde α r s (pExpLower s),
        ∀ t ≥ tUnder, ∀ x : ℝ,
          deriv (fun τ ↦ subsolPhi α r s (pExpLower s) (kappa0 α r s (pExpLower s)) ε τ x) t -
            nonlocalPVOp J
              (subsolPhi α r s (pExpLower s) (kappa0 α r s (pExpLower s)) ε t) x -
            f (subsolPhi α r s (pExpLower s) (kappa0 α r s (pExpLower s)) ε t x) ≤ 0 := by
  have hα := hf.α_pos; have hr := hf.r_pos
  generalize hp_eq : pExpLower s = p
  generalize hκ_eq : kappa0 α r s p = κ
  have hp : 0 < p := hp_eq ▸ pExpLower_pos hs
  have hp1 : p < 1 := by linarith [hp_eq ▸ pExpLower_le_half hs]
  have hκ0 : 0 < κ := hκ_eq ▸ kappa0_pos hα hr hs hp
  have hκ : κ ≤ kappa0 α r s p := hκ_eq.symm.le
  have hg1 := tildeGamma1_pos hα hr hp
  obtain ⟨ε₃, hε₃_pos, hzone3⟩ : ∃ ε₃ > 0, ∀ ε ∈ Set.Ioo 0 (min (1 / 4) ε₃),
      ∀ t ≥ tTilde α r s p,
      ∀ x > xLevel α r s p κ (ε / 4) t,
        -((1 / 2) * r * tildeGamma1 α r p * κ) *
          ((phi α r s p κ t x) ^ (1 + p) / (1 - Real.log (phi α r s p κ t x)) ^ α) ≤
          nonlocalPVOp J (subsolPhi α r s p κ ε t) x := by
    rcases lt_trichotomy s (1 / 2) with hs_lt | rfl | hs_gt
    · exact exists_eps_zone3_lt_half hα hr hs hs_lt
        (hp_eq.symm.trans (pExpLower_of_lt_half hs hs_lt)) hκ0 hκ hK
    · exact exists_eps_zone3_eq_half hα hr (hp_eq.symm.trans pExpLower_of_eq_half) hκ0 hκ hK
    · exact exists_eps_zone3_gt_half hα hr hs_gt
        (hp_eq.symm.trans (pExpLower_of_gt_half hs_gt)) hκ0 hκ hK
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hK1 : 0 < K + 1 := by linarith [hf.K_nonneg]
  have hK2r : 0 < K + 2 / r := by linarith [hf.K_nonneg, div_pos zero_lt_two hr]
  set ε_K1 := 1 / (2 * (K + 1))
  set ε_z2 := (2 / 3) * (tildeGamma1 α r p * κ / (K + 2 / r)) ^ (1 / (1 - p))
  set ε_K3 := (tildeGamma1 α r p * κ / (2 * (K + 1))) ^ (1 / (1 - p))
  set εBar := min (min (1 / 4) ξ₀) (min ε_K1 (min ε_z2 (min ε_K3 ε₃)))
  have hεBar_pos : 0 < εBar := lt_min (lt_min (by norm_num) hf.ξ₀_pos)
    (lt_min (by dsimp only [ε_K1]; positivity) (lt_min (by dsimp only [ε_z2]; positivity)
      (lt_min (by dsimp only [ε_K3]; positivity) hε₃_pos)))
  refine ⟨εBar, hεBar_pos, min_le_left _ _, fun ε hε ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  rcases lt_min_iff.mp hε.2 with ⟨hε_01, hε_rest⟩
  rcases lt_min_iff.mp hε_01 with ⟨hε14, hεξ⟩
  rcases lt_min_iff.mp hε_rest with ⟨hε_K1, hε_r1⟩
  rcases lt_min_iff.mp hε_r1 with ⟨hε_z2_lt, hε_r2⟩
  rcases lt_min_iff.mp hε_r2 with ⟨hε_K3_lt, hε_3⟩
  have hKε : K * ε ≤ 1 / 2 := by
    have h1 : (K + 1) * ε ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hε_K1.le hK1.le).trans_eq (by
        dsimp only [ε_K1]; field_simp [hK1.ne'])
    nlinarith
  have hε_z2_bd : (K + 2 / r) * (3 / 2 * ε) ^ (1 - p) ≤ tildeGamma1 α r p * κ := by
    have hpow := Real.rpow_le_rpow (by positivity) (by dsimp only [ε_z2] at hε_z2_lt; linarith :
      3 / 2 * ε ≤ (tildeGamma1 α r p * κ / (K + 2 / r)) ^ (1 / (1 - p))) h1p.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1p.ne', Real.rpow_one] at hpow
    exact (mul_le_mul_of_nonneg_left hpow hK2r.le).trans_eq (mul_div_cancel₀ _ hK2r.ne')
  have hK_sm : r * K * ε ^ (1 - p) ≤ (1 / 2) * r * tildeGamma1 α r p * κ := by
    have hpow := Real.rpow_le_rpow hε0.le hε_K3_lt.le h1p.le
    dsimp only [ε_K3] at hpow
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1p.ne', Real.rpow_one] at hpow
    have h1 : (K + 1) * ε ^ (1 - p) ≤ (1 / 2) * tildeGamma1 α r p * κ :=
      (mul_le_mul_of_nonneg_left hpow hK1.le).trans_eq (by field_simp [hK1.ne'])
    have h2 : K * ε ^ (1 - p) ≤ (1 / 2) * tildeGamma1 α r p * κ := by
      nlinarith [Real.rpow_nonneg hε0.le (1 - p)]
    nlinarith
  obtain ⟨t₁, ht₁_til, hz1⟩ := subsolPhi_pde_zone1 hf hs hp hκ0 hκ hK hε0 hε14 hεξ.le hKε
  obtain ⟨t₂, ht₂_til, hz2⟩ := subsolPhi_pde_zone2 hf hs hp hp1 hκ0 hκ hK hε0 hε14 hεξ.le hε_z2_bd
  refine ⟨max t₁ t₂, ht₁_til.trans (le_max_left _ _), fun t ht x ↦ ?_⟩
  have ht_ge1 : t₁ ≤ t := (le_max_left _ _).trans ht
  have ht_ge2 : t₂ ≤ t := (le_max_right _ _).trans ht
  rcases lt_or_ge x (xLevel α r s p κ (3 / 2 * ε) t) with hx1 | hx12
  · exact hz1 t ht_ge1 x hx1
  · rcases le_or_gt x (xLevel α r s p κ (ε / 4) t) with hx2 | hx3
    · exact hz2 t ht_ge2 x ⟨hx12, hx2⟩
    · exact subsolPhi_pde_zone3_common hf hs hp hp1 hκ0 hκ hε0 hε14 hεξ.le
        (ht₁_til.trans ht_ge1) hx3 hK_sm
        (hzone3 ε ⟨hε0, lt_min hε14 hε_3⟩ t (ht₁_til.trans ht_ge1) x hx3)

/-! ### Algebraic linear flattening barrier (Section 4.2.4) -/

/-- Algebraic linear flattening barrier $w(t, x) = 1/2$ for $x \le 0$ and
$\kappa t / (x^{2s} + 2 \kappa t)$ for $x > 0$ (Section 4.2.4). -/
def algFlatBarrier (s κ t x : ℝ) : ℝ :=
  if x ≤ 0 then 1 / 2 else κ * t / (x ^ (2 * s) + 2 * κ * t)

theorem algFlatBarrier_def (s κ t x : ℝ) :
    algFlatBarrier s κ t x = if x ≤ 0 then 1 / 2 else κ * t / (x ^ (2 * s) + 2 * κ * t) := by rfl

/-- Horizon-independent flattening rate $\kappa = \mathcal{J}_0^{-1} / (8 s)$ for algebraic
decay kernels. -/
def algFlatKappa (s J₀ : ℝ) : ℝ :=
  J₀⁻¹ / (8 * s)

theorem algFlatKappa_def (s J₀ : ℝ) : algFlatKappa s J₀ = J₀⁻¹ / (8 * s) := by rfl

theorem algFlatKappa_pos {s J₀ : ℝ} (hs : 0 < s) (hJ₀ : 0 < J₀) : 0 < algFlatKappa s J₀ := by
  rw [algFlatKappa_def]; positivity

theorem algFlatBarrier_of_nonpos {s κ t x : ℝ} (hx : x ≤ 0) : algFlatBarrier s κ t x = 1 / 2 := by
  rw [algFlatBarrier_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem algFlatBarrier_of_pos {s κ t x : ℝ} (hx : 0 < x) :
    algFlatBarrier s κ t x = κ * t / (x ^ (2 * s) + 2 * κ * t) := by
  rw [algFlatBarrier_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

@[simp, grind =]
theorem algFlatBarrier_zero_t (s κ x : ℝ) :
    algFlatBarrier s κ 0 x = if x ≤ 0 then 1 / 2 else 0 := by
  rw [algFlatBarrier_def]; split_ifs <;> simp

theorem algFlatBarrier_zero_t_of_pos {s κ x : ℝ} (hx : 0 < x) : algFlatBarrier s κ 0 x = 0 := by
  rw [algFlatBarrier_zero_t, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

theorem algFlatBarrier_nonneg {s κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    0 ≤ algFlatBarrier s κ t x := by
  by_cases hx : x ≤ 0
  · rw [algFlatBarrier_of_nonpos hx]; norm_num
  · have := not_le.mp hx; rw [algFlatBarrier_of_pos this]; positivity

theorem algFlatBarrier_le_half {s κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    algFlatBarrier s κ t x ≤ 1 / 2 := by
  by_cases hx : x ≤ 0
  · rw [algFlatBarrier_of_nonpos hx]
  · have hpos := not_le.mp hx
    rw [algFlatBarrier_of_pos hpos, div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith [Real.rpow_pos_of_pos hpos (2 * s)]

theorem abs_algFlatBarrier_le_half {s κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    |algFlatBarrier s κ t x| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [algFlatBarrier_nonneg (s := s) (x := x) hκ ht],
    algFlatBarrier_le_half hκ ht⟩

/-- Spatial antitonicity of `algFlatBarrier s κ t` on `ℝ` for `s > 0`, `κ > 0`, `t ≥ 0`. -/
theorem antitone_algFlatBarrier_x {s κ t : ℝ} (hs : 0 < s) (hκ : 0 < κ) (ht : 0 ≤ t) :
    Antitone (algFlatBarrier s κ t) := fun x₁ x₂ h12 ↦ by
  by_cases hx₂ : x₂ ≤ 0
  · rw [algFlatBarrier_of_nonpos (h12.trans hx₂), algFlatBarrier_of_nonpos hx₂]
  · by_cases hx₁ : x₁ ≤ 0
    · rw [algFlatBarrier_of_nonpos hx₁]; exact algFlatBarrier_le_half hκ ht
    · have h1 := not_le.mp hx₁; have h2 := not_le.mp hx₂
      rw [algFlatBarrier_of_pos h1, algFlatBarrier_of_pos h2]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [Real.rpow_le_rpow h1.le h12 (by positivity : 0 ≤ 2 * s)])

/-- Borel measurability of `x ↦ algFlatBarrier s κ t x`. -/
theorem measurable_algFlatBarrier_x (s κ t : ℝ) : Measurable (algFlatBarrier s κ t) := by
  rw [show algFlatBarrier s κ t =
      fun x ↦ if x ≤ 0 then 1 / 2 else κ * t / (x ^ (2 * s) + 2 * κ * t) from
    funext fun x ↦ algFlatBarrier_def s κ t x]
  exact Measurable.ite measurableSet_Iic measurable_const
    (measurable_const.div ((measurable_id.pow_const (2 * s)).add measurable_const))

/-- Upper semicontinuity of `(t, x) ↦ algFlatBarrier s κ t x` on `[0, T] × ℝ` for
`s > 0`, `κ > 0`. -/
theorem upperSemicontinuousOn_algFlatBarrier_Icc {s κ T : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    UpperSemicontinuousOn (Function.uncurry (algFlatBarrier s κ)) (Set.Icc 0 T ×ˢ Set.univ) := by
  have hcont : ContinuousOn (Function.uncurry (algFlatBarrier s κ)) (Set.Ici 0 ×ˢ Set.Ioi 0) := by
    refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦ κ * p.1 / (p.2 ^ (2 * s) + 2 * κ * p.1)) ?_
      (fun p hp ↦ algFlatBarrier_of_pos hp.2)
    refine (continuousOn_const.mul continuousOn_fst).div
      (((Real.continuous_rpow_const (by positivity : 0 ≤ 2 * s)).comp
        continuous_snd).continuousOn.add (continuousOn_const.mul continuousOn_fst)) fun p hp ↦ ?_
    have hp1 : 0 ≤ p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
    exact (by positivity : 0 < p.2 ^ (2 * s) + 2 * κ * p.1).ne'
  have husc : UpperSemicontinuousOn (Function.uncurry (algFlatBarrier s κ))
      (Set.Ici 0 ×ˢ Set.univ) := fun p hp y hlt ↦ by
    rcases le_or_gt p.2 0 with hx | hx
    · change algFlatBarrier s κ p.1 p.2 < y at hlt
      rw [algFlatBarrier_of_nonpos hx] at hlt
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (algFlatBarrier_le_half hκ hq.1).trans_lt hlt
    · have hopen : Set.Ici (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ici 0 ×ˢ Set.univ] p :=
        Filter.mem_of_superset (Filter.inter_mem
          (nhdsWithin_le_nhds ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hx⟩))
          self_mem_nhdsWithin) fun q hq ↦ ⟨hq.2.1, hq.1.2⟩
      exact ((hcont p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin hopen).upperSemicontinuousWithinAt y hlt
  exact husc.mono (Set.prod_mono Set.Icc_subset_Ici_self subset_rfl)

/-- Spatial smoothness (`C^n`, in particular `C²`) of `algFlatBarrier s κ t` on `(0, ∞)`. -/
theorem contDiffOn_algFlatBarrier_x {s κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (algFlatBarrier s κ t) (Set.Ioi 0) :=
  ContDiffOn.congr (f := fun x ↦ κ * t / (x ^ (2 * s) + 2 * κ * t)) (fun x (hx : 0 < x) ↦
    (contDiffAt_const.div ((contDiffAt_id.rpow_const_of_ne hx.ne').add contDiffAt_const)
      (by positivity : 0 < x ^ (2 * s) + 2 * κ * t).ne').contDiffWithinAt)
    (fun _ hx ↦ algFlatBarrier_of_pos hx)

/-- Time derivative of `algFlatBarrier s κ · x` at `(t, x)` with `κ > 0`, `t ≥ 0`, `x > 0`. -/
theorem hasDerivAt_algFlatBarrier_t {s κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (hx : 0 < x) :
    HasDerivAt (fun τ ↦ algFlatBarrier s κ τ x)
      (κ * x ^ (2 * s) / (x ^ (2 * s) + 2 * κ * t) ^ 2) t := by
  rw [show (fun τ ↦ algFlatBarrier s κ τ x) =
      fun τ ↦ κ * τ / (x ^ (2 * s) + 2 * κ * τ) from funext fun _ ↦ algFlatBarrier_of_pos hx]
  have hd1 : HasDerivAt (fun τ ↦ κ * τ) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  have hd2 : HasDerivAt (fun τ ↦ x ^ (2 * s) + 2 * κ * τ) (2 * κ) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * κ)).const_add (x ^ (2 * s))
  exact (hd1.div hd2 (by positivity : 0 < x ^ (2 * s) + 2 * κ * t).ne').congr_deriv (by ring)

/-- First spatial derivative of `algFlatBarrier s κ t` at `x > 0` for `κ > 0`, `t ≥ 0`. -/
theorem hasDerivAt_algFlatBarrier_x {s κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (hx : 0 < x) :
    HasDerivAt (algFlatBarrier s κ t)
      (-(2 * s * κ * t * x ^ (2 * s - 1)) / (x ^ (2 * s) + 2 * κ * t) ^ 2) x := by
  have hd_div := (hasDerivAt_const x (κ * t)).div
    ((Real.hasDerivAt_rpow_const (p := 2 * s) (Or.inl hx.ne')).add_const (2 * κ * t))
    (by positivity : 0 < x ^ (2 * s) + 2 * κ * t).ne'
  refine (hd_div.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [lt_mem_nhds hx] with y hy; exact algFlatBarrier_of_pos hy

/-- Second spatial derivative of `algFlatBarrier s κ t` at `x > 0` for `κ > 0`, `t ≥ 0`. -/
theorem hasDerivAt_deriv_algFlatBarrier_x {s κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (hx : 0 < x) :
    HasDerivAt (deriv (algFlatBarrier s κ t))
      (2 * s * κ * t * x ^ (2 * s - 2) *
          ((2 * s + 1) * x ^ (2 * s) - (2 * s - 1) * (2 * κ * t)) /
        (x ^ (2 * s) + 2 * κ * t) ^ 3) x := by
  have hden : 0 < x ^ (2 * s) + 2 * κ * t := by positivity
  have h_ev : deriv (algFlatBarrier s κ t) =ᶠ[𝓝 x] fun y ↦
      -(2 * s * κ * t) * y ^ (2 * s - 1) / (y ^ (2 * s) + 2 * κ * t) ^ 2 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [(hasDerivAt_algFlatBarrier_x hκ ht hy).deriv]; ring
  have hd_num := (Real.hasDerivAt_rpow_const (p := 2 * s - 1) (Or.inl hx.ne')).const_mul
    (-(2 * s * κ * t))
  have hd_den := ((Real.hasDerivAt_rpow_const (p := 2 * s) (Or.inl hx.ne')).add_const
    (2 * κ * t)).fun_pow 2
  refine ((hd_num.div hd_den (pow_ne_zero 2 hden.ne')).congr_of_eventuallyEq h_ev).congr_deriv ?_
  have hsq : x ^ (2 * s - 1) * x ^ (2 * s - 1) = x ^ (2 * s - 2) * x ^ (2 * s) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  rw [show 2 * s - 1 - 1 = 2 * s - 2 by ring, pow_one,
    div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hden.ne')) (pow_ne_zero 3 hden.ne')]
  push_cast
  have hterm : -(2 * s * κ * t) * x ^ (2 * s - 1) *
      (2 * (x ^ (2 * s) + 2 * κ * t) * (2 * s * x ^ (2 * s - 1))) =
      -8 * s ^ 2 * κ * t * (x ^ (2 * s) + 2 * κ * t) * (x ^ (2 * s - 1) * x ^ (2 * s - 1)) := by
    ring
  rw [hterm, hsq]; ring

/-- Spatial convexity of `algFlatBarrier s κ t` on `[(2 κ t) ^ (1 / (2 s)), ∞)` for any
`s > 0`, `κ > 0`, and `t > 0`. -/
theorem convexOn_algFlatBarrier_x {s κ t : ℝ} (hs : 0 < s) (hκ : 0 < κ) (ht : 0 < t) :
    ConvexOn ℝ (Set.Ici ((2 * κ * t) ^ (1 / (2 * s)))) (algFlatBarrier s κ t) := by
  have hL_pos : 0 < (2 * κ * t) ^ (1 / (2 * s)) := by positivity
  have hsub : Set.Ici ((2 * κ * t) ^ (1 / (2 * s))) ⊆ Set.Ioi 0 := fun _ hx ↦ hL_pos.trans_le hx
  refine convexOn_of_deriv2_nonneg (convex_Ici _)
    ((contDiffOn_algFlatBarrier_x hκ ht.le 2).continuousOn.mono hsub)
    (fun x hx ↦ (hasDerivAt_algFlatBarrier_x hκ ht.le
      (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hasDerivAt_deriv_algFlatBarrier_x hκ ht.le
      (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]; intro x hx
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hx_pos : 0 < x := hL_pos.trans hx
  rw [(hasDerivAt_deriv_algFlatBarrier_x hκ ht.le hx_pos).deriv]
  have h2kt_le : 2 * κ * t ≤ x ^ (2 * s) := by
    have hpow := Real.rpow_le_rpow hL_pos.le hx.le (by positivity : 0 ≤ 2 * s)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
  have hbr : 0 ≤ (2 * s + 1) * x ^ (2 * s) - (2 * s - 1) * (2 * κ * t) := by
    rw [show (2 * s + 1) * x ^ (2 * s) - (2 * s - 1) * (2 * κ * t) =
      2 * s * (x ^ (2 * s) - 2 * κ * t) + (x ^ (2 * s) + 2 * κ * t) by ring]
    have := sub_nonneg.mpr h2kt_le; positivity
  exact div_nonneg (mul_nonneg (by positivity) hbr) (by positivity)

private lemma exists_tail_integral_J_lt {J Z : ℝ → ℝ} {J₀ J₁ R₀ δ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) (hδ : 0 < δ) :
    ∃ R > (1 : ℝ), ∫ z in Set.Ioi R, J z < δ := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n ↦ (Set.Ioi ((n : ℝ) + 2)).indicator J
  have htend := tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := 0) J
    (fun n ↦ (hK.measurable_J.indicator measurableSet_Ioi).aestronglyMeasurable)
    ((isSymmetricLevyKernel_of_decay hK).integrableOn_Ioi_of_pos zero_lt_one)
    (fun n ↦ Filter.Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ Set.Ioi ((n : ℝ) + 2)
      · rw [show F n z = J z from Set.indicator_of_mem hz J, Real.norm_of_nonneg (hK.nonneg_J z)]
      · rw [show F n z = 0 from Set.indicator_of_notMem hz J, norm_zero]; exact hK.nonneg_J z)
    (Filter.Eventually.of_forall fun z ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt z
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnot : z ∉ Set.Ioi ((n : ℝ) + 2) := by
        simp only [Set.mem_Ioi, not_lt]; linarith [(Nat.cast_le.mpr hn : (N : ℝ) ≤ n)]
      exact (Set.indicator_of_notMem hnot J).symm)
  rw [show ∫ z, (0 : ℝ → ℝ) z ∂μ = 0 from integral_zero ℝ ℝ] at htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
  refine ⟨(N : ℝ) + 2, by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)], ?_⟩
  have hsub : Set.Ioi ((N : ℝ) + 2) ⊆ Set.Ioi (1 : ℝ) :=
    Set.Ioi_subset_Ioi (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have heq : ∫ z, F N z ∂μ = ∫ z in Set.Ioi ((N : ℝ) + 2), J z := by
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr hsub]
  rw [← heq]; exact hN N le_rfl

private lemma deriv_algFlatBarrier_x_ge {s κ t T x : ℝ} (hs : 0 < s) (hκ : 0 < κ)
    (ht : 0 < t) (htT : t < T) (hx : 0 < x) :
    -(2 * s * κ * T / (x * (x ^ (2 * s) + 2 * κ * t))) ≤ deriv (algFlatBarrier s κ t) x := by
  have hT : 0 < T := ht.trans htT
  have hden : 0 < x ^ (2 * s) + 2 * κ * t := by positivity
  rw [(hasDerivAt_algFlatBarrier_x hκ ht.le hx).deriv]
  have hx_split : x ^ (2 * s - 1) = x ^ (2 * s) / x := by
    rw [eq_div_iff hx.ne', ← Real.rpow_add_one hx.ne', sub_add_cancel]
  have hnum_le : 2 * s * κ * t * x ^ (2 * s) ≤ 2 * s * κ * T * (x ^ (2 * s) + 2 * κ * t) :=
    mul_le_mul (mul_le_mul_of_nonneg_left htT.le (by positivity))
      (by linarith [mul_pos hκ ht]) (Real.rpow_nonneg hx.le _) (by positivity)
  have hdiv := div_le_div_of_nonneg_right hnum_le
    (show 0 ≤ x * (x ^ (2 * s) + 2 * κ * t) ^ 2 by positivity)
  have h1 : 2 * s * κ * t * x ^ (2 * s - 1) / (x ^ (2 * s) + 2 * κ * t) ^ 2 =
      2 * s * κ * t * x ^ (2 * s) / (x * (x ^ (2 * s) + 2 * κ * t) ^ 2) := by
    rw [hx_split]; field_simp [hx.ne', hden.ne']
  have h2 : 2 * s * κ * T * (x ^ (2 * s) + 2 * κ * t) / (x * (x ^ (2 * s) + 2 * κ * t) ^ 2) =
      2 * s * κ * T / (x * (x ^ (2 * s) + 2 * κ * t)) := by field_simp [hx.ne', hden.ne']
  linarith [show -(2 * s * κ * t * x ^ (2 * s - 1)) / (x ^ (2 * s) + 2 * κ * t) ^ 2 =
    -(2 * s * κ * t * x ^ (2 * s - 1) / (x ^ (2 * s) + 2 * κ * t) ^ 2) by ring]

/-- Algebraic linear flattening barrier differential inequality (Section 4.2.4): with the
horizon-independent rate `κ = algFlatKappa s J₀ = J₀⁻¹ / (8 * s)`, for any
`IsDecayKernelHyp J Z J₀ J₁ R₀` with lower tail bound `∀ z ≥ 1, z ^ (-(2 * s + 1)) ≤ Z z`
and any `T > 0`, there exists `Bc > 0` such that
`∂_t (algFlatBarrier s κ) - D[algFlatBarrier s κ] ≤ 0` on `(0, T) × [R₀ + Bc, ∞)`. -/
theorem algFlatBarrier_pde_le {J Z : ℝ → ℝ} {J₀ J₁ R₀ s T : ℝ}
    (hs : 0 < s) (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ_ge : ∀ z, 1 ≤ z → z ^ (-(2 * s + 1)) ≤ Z z) (hT : 0 < T) :
    ∃ Bc > 0, ∀ t ∈ Set.Ioo 0 T, ∀ x ≥ R₀ + Bc,
      deriv (fun τ ↦ algFlatBarrier s (algFlatKappa s J₀) τ x) t -
        nonlocalPVOp J (algFlatBarrier s (algFlatKappa s J₀) t) x ≤ 0 := by
  have hJ := isSymmetricLevyKernel_of_decay hK
  have hJ₀ := hK.J₀_pos
  set κ := algFlatKappa s J₀
  have hκ : 0 < κ := algFlatKappa_pos hs hJ₀
  have hκ_eq : κ = J₀⁻¹ / (8 * s) := algFlatKappa_def s J₀
  set M₁ : ℝ := ∫ z in Set.Ioi (1 : ℝ), J z
  have hM₁_nn : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ioi fun z _ ↦ hK.nonneg_J z
  obtain ⟨R, hR_gt1, htail_lt⟩ := exists_tail_integral_J_lt hK
    (show 0 < J₀⁻¹ / (16 * s * κ * T) by positivity)
  have htail_mul : κ * T * ∫ z in Set.Ioi R, J z ≤ J₀⁻¹ / (16 * s) :=
    (mul_le_mul_of_nonneg_left htail_lt.le (by positivity : 0 ≤ κ * T)).trans_eq (by
      field_simp [hs.ne', hκ.ne', hT.ne', hJ₀.ne'])
  set Lc : ℝ := (2 * κ * T) ^ (1 / (2 * s))
  set Bc : ℝ := max (Lc + 1) (2 * s * κ * T * R * M₁ / (J₀⁻¹ / (16 * s)) + 1)
  have hBc_pos : 0 < Bc :=
    lt_of_lt_of_le (by linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * κ * T) (1 / (2 * s))])
      (le_max_left _ _)
  refine ⟨Bc, hBc_pos, fun t ht x hx ↦ ?_⟩
  have ht_pos : 0 < t := ht.1; have ht_lt : t < T := ht.2
  have hx_ge_R0 : R₀ ≤ x := by linarith [hBc_pos]
  have hx_gt1 : 1 < x := hK.one_lt_R₀.trans_le hx_ge_R0
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
  have hden_pos : 0 < x ^ (2 * s) + 2 * κ * t := by positivity
  have hdt_le : deriv (fun τ ↦ algFlatBarrier s κ τ x) t ≤
      (J₀⁻¹ / (8 * s)) / (x ^ (2 * s) + 2 * κ * t) := by
    rw [(hasDerivAt_algFlatBarrier_t hκ ht_pos.le hx_pos).deriv, ← hκ_eq]
    calc κ * x ^ (2 * s) / (x ^ (2 * s) + 2 * κ * t) ^ 2
        ≤ κ * (x ^ (2 * s) + 2 * κ * t) / (x ^ (2 * s) + 2 * κ * t) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [mul_pos hκ ht_pos]) hκ.le) (sq_nonneg _)
      _ = κ / (x ^ (2 * s) + 2 * κ * t) := by field_simp [hden_pos.ne']
  have hLt_le_Lc : (2 * κ * t) ^ (1 / (2 * s)) ≤ Lc :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
  have hconv := convexOn_algFlatBarrier_x hs hκ ht_pos
  have hx_ge_Lc1 : Lc + 1 ≤ x := by
    have h1 : Lc + 1 ≤ Bc := le_max_left _ _; linarith [hK.one_lt_R₀]
  have h_in : 0 ≤ nonlocalInnerOp J 1 (algFlatBarrier s κ t) x :=
    nonlocalInnerOp_nonneg_of_convexOn hK.nonneg_J (hconv.subset
      (fun y hy ↦ by change (2 * κ * t) ^ (1 / (2 * s)) ≤ y; linarith [hy.1]) (convex_Ioo _ _))
  have hout_int := hJ.integrableOn_outer_diff x zero_lt_one
    (measurable_algFlatBarrier_x s κ t).aestronglyMeasurable
    ⟨1 / 2, fun _ ↦ abs_algFlatBarrier_le_half hκ ht_pos.le⟩
  have h_right : (J₀⁻¹ / (4 * s)) / (x ^ (2 * s) + 2 * κ * t) ≤
      ∫ y in Set.Ioi (1 : ℝ), (algFlatBarrier s κ t (x - y) - algFlatBarrier s κ t x) * J y := by
    have hint_right : IntegrableOn
        (fun y ↦ (algFlatBarrier s κ t (x - y) - algFlatBarrier s κ t x) * J y)
        (Set.Ioi 1) volume :=
      hout_int.mono_set fun y (hy : 1 < y) ↦ by
        change 1 ≤ |y|; rw [abs_of_pos (zero_lt_one.trans hy)]; exact hy.le
    have hmono1 := setIntegral_mono_set hint_right
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (antitone_algFlatBarrier_x hs hκ ht_pos.le
          (by linarith [zero_lt_one.trans hy]))) (hK.nonneg_J y))
      (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hx_gt1.le))
    have hmono2 :
        (1 / 2 - algFlatBarrier s κ t x) * J₀⁻¹ * ∫ y in Set.Ioi x, y ^ (-(1 + 2 * s)) ≤
          ∫ y in Set.Ioi x, (algFlatBarrier s κ t (x - y) - algFlatBarrier s κ t x) * J y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        ((integrableOn_Ioi_rpow_of_lt (by linarith) hx_pos).const_mul _)
        (hint_right.mono_set (Set.Ioi_subset_Ioi hx_gt1.le)) measurableSet_Ioi fun y hy ↦ ?_
      rw [algFlatBarrier_of_nonpos (by linarith [hy.out] : x - y ≤ 0), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (algFlatBarrier_le_half hκ ht_pos.le))
      rw [show -(1 + 2 * s) = -(2 * s + 1) by ring]
      exact (mul_le_mul_of_nonneg_left (hZ_ge y (hx_gt1.le.trans hy.out.le))
        (inv_pos.mpr hJ₀).le).trans (hK.inv_mul_Z_le (hx_ge_R0.trans hy.out.le))
    rw [integral_Ioi_rpow_neg_one_sub_two_mul hs hx_pos] at hmono2
    have hcancel : (1 / 2 - algFlatBarrier s κ t x) * J₀⁻¹ * (1 / (2 * s) * x ^ (-2 * s)) =
        (J₀⁻¹ / (4 * s)) / (x ^ (2 * s) + 2 * κ * t) := by
      rw [algFlatBarrier_of_pos hx_pos,
        show 1 / 2 - κ * t / (x ^ (2 * s) + 2 * κ * t) =
          x ^ (2 * s) / (2 * (x ^ (2 * s) + 2 * κ * t)) by field_simp [hden_pos.ne']; ring]
      have hpow_c : x ^ (2 * s) * x ^ (-2 * s) = 1 := by
        rw [← Real.rpow_add hx_pos, show 2 * s + -2 * s = 0 by ring, Real.rpow_zero]
      calc x ^ (2 * s) / (2 * (x ^ (2 * s) + 2 * κ * t)) * J₀⁻¹ * (1 / (2 * s) * x ^ (-2 * s))
            = (x ^ (2 * s) * x ^ (-2 * s)) *
                ((J₀⁻¹ / (4 * s)) / (x ^ (2 * s) + 2 * κ * t)) := by
              field_simp [hden_pos.ne', hs.ne']; ring
        _ = _ := by rw [hpow_c, one_mul]
    linarith [hmono1, hmono2, hcancel]
  have h_left : -(J₀⁻¹ / (8 * s)) / (x ^ (2 * s) + 2 * κ * t) ≤
      ∫ y in Set.Iio (-1 : ℝ), (algFlatBarrier s κ t (x - y) - algFlatBarrier s κ t x) * J y := by
    obtain ⟨hint_left, h_eq_Ioi⟩ := outer_left_reflect zero_lt_one hK.symm_J hout_int
    rw [h_eq_Ioi, setIntegral_Ioi_split hR_gt1 hint_left]
    have h_tail : -(J₀⁻¹ / (16 * s)) / (x ^ (2 * s) + 2 * κ * t) ≤
        ∫ z in Set.Ioi R, (algFlatBarrier s κ t (x + z) - algFlatBarrier s κ t x) * J z := by
      have hmono : ∫ z in Set.Ioi R, (-(κ * T / (x ^ (2 * s) + 2 * κ * t))) * J z ≤
          ∫ z in Set.Ioi R, (algFlatBarrier s κ t (x + z) - algFlatBarrier s κ t x) * J z :=
        setIntegral_mono_on
          ((hJ.integrableOn_Ioi_of_pos (zero_lt_one.trans hR_gt1)).const_mul _)
          (hint_left.mono_set (Set.Ioi_subset_Ioi hR_gt1.le)) measurableSet_Ioi fun z _ ↦
            mul_le_mul_of_nonneg_right (by
              have hnn := algFlatBarrier_nonneg (s := s) (x := x + z) hκ ht_pos.le
              rw [algFlatBarrier_of_pos hx_pos]
              linarith [div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left ht_lt.le hκ.le) hden_pos.le]) (hK.nonneg_J z)
      rw [integral_const_mul,
        show -(κ * T / (x ^ (2 * s) + 2 * κ * t)) * ∫ z in Set.Ioi R, J z =
          -(κ * T * ∫ z in Set.Ioi R, J z) / (x ^ (2 * s) + 2 * κ * t) by ring, neg_div] at hmono
      rw [neg_div]; linarith [div_le_div_of_nonneg_right htail_mul hden_pos.le, hmono]
    have h_mid : -(J₀⁻¹ / (16 * s)) / (x ^ (2 * s) + 2 * κ * t) ≤
        ∫ z in Set.Ioc (1 : ℝ) R,
          (algFlatBarrier s κ t (x + z) - algFlatBarrier s κ t x) * J z := by
      have hdw_ge := deriv_algFlatBarrier_x_ge hs hκ ht_pos ht_lt hx_pos
      have hmono :
          ∫ z in Set.Ioc (1 : ℝ) R,
              (-(2 * s * κ * T * R / (x * (x ^ (2 * s) + 2 * κ * t)))) * J z ≤
            ∫ z in Set.Ioc (1 : ℝ) R,
              (algFlatBarrier s κ t (x + z) - algFlatBarrier s κ t x) * J z := by
        refine setIntegral_mono_on
          (((hJ.integrableOn_Ioi_of_pos zero_lt_one).mono_set Set.Ioc_subset_Ioi_self).const_mul _)
          (hint_left.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun z hz ↦
            mul_le_mul_of_nonneg_right ?_ (hK.nonneg_J z)
        have htan := convexOn_add_deriv_mul_le hconv
          (show (2 * κ * t) ^ (1 / (2 * s)) ≤ x by linarith)
          (show (2 * κ * t) ^ (1 / (2 * s)) ≤ x + z by linarith [zero_lt_one.trans hz.1])
          (hasDerivAt_algFlatBarrier_x hκ ht_pos.le hx_pos).differentiableAt
        have h1 := mul_le_mul_of_nonneg_right hdw_ge (zero_lt_one.trans hz.1).le
        have h2 := mul_le_mul_of_nonpos_left hz.2 (show -(2 * s * κ * T /
          (x * (x ^ (2 * s) + 2 * κ * t))) ≤ 0 by
            linarith [show 0 ≤ 2 * s * κ * T / (x * (x ^ (2 * s) + 2 * κ * t)) by positivity])
        linarith [htan, h1, h2, show -(2 * s * κ * T * R / (x * (x ^ (2 * s) + 2 * κ * t))) =
          -(2 * s * κ * T / (x * (x ^ (2 * s) + 2 * κ * t))) * R by ring]
      rw [integral_const_mul] at hmono
      have hJ_mid_le : ∫ z in Set.Ioc (1 : ℝ) R, J z ≤ M₁ :=
        setIntegral_mono_set (hJ.integrableOn_Ioi_of_pos zero_lt_one)
          (Filter.Eventually.of_forall fun z ↦ hK.nonneg_J z)
          (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      have hx_large : 2 * s * κ * T * R * M₁ / (J₀⁻¹ / (16 * s)) ≤ x := by
        have h1 : 2 * s * κ * T * R * M₁ / (J₀⁻¹ / (16 * s)) + 1 ≤ Bc := le_max_right _ _
        linarith [hK.one_lt_R₀]
      have hcoef_le : 2 * s * κ * T * R * M₁ / x ≤ J₀⁻¹ / (16 * s) :=
        (div_le_iff₀ hx_pos).mpr (by
          have := (div_le_iff₀ (show 0 < J₀⁻¹ / (16 * s) by positivity)).mp hx_large; linarith)
      have hprod_le : (2 * s * κ * T * R / (x * (x ^ (2 * s) + 2 * κ * t))) *
          ∫ z in Set.Ioc (1 : ℝ) R, J z ≤ (J₀⁻¹ / (16 * s)) / (x ^ (2 * s) + 2 * κ * t) := by
        calc _ ≤ (2 * s * κ * T * R / (x * (x ^ (2 * s) + 2 * κ * t))) * M₁ :=
                mul_le_mul_of_nonneg_left hJ_mid_le (by positivity)
          _ = (2 * s * κ * T * R * M₁ / x) / (x ^ (2 * s) + 2 * κ * t) := by
                field_simp [hx_pos.ne', hden_pos.ne']
          _ ≤ _ := div_le_div_of_nonneg_right hcoef_le hden_pos.le
      rw [neg_div]; linarith [hmono, hprod_le]
    linarith [h_tail, h_mid, show -(J₀⁻¹ / (8 * s)) / (x ^ (2 * s) + 2 * κ * t) =
      -(J₀⁻¹ / (16 * s)) / (x ^ (2 * s) + 2 * κ * t) +
        -(J₀⁻¹ / (16 * s)) / (x ^ (2 * s) + 2 * κ * t) by ring]
  rw [nonlocalPVOp_def, nonlocalOuterOp_eq_Iio_add_Ioi zero_lt_one hout_int]
  rw [neg_div] at h_left
  linarith [hdt_le, h_in, h_right, h_left, show (J₀⁻¹ / (8 * s)) / (x ^ (2 * s) + 2 * κ * t) +
    (J₀⁻¹ / (8 * s)) / (x ^ (2 * s) + 2 * κ * t) -
    (J₀⁻¹ / (4 * s)) / (x ^ (2 * s) + 2 * κ * t) = 0 by ring]

/-- Spatial tail limit `lim_{x → +∞} x ^ (2 * s) * algFlatBarrier s κ t (x + h) = κ * t` for
any `s > 0`, `κ > 0`, `t > 0`, and shift `h : ℝ`. -/
theorem tendsto_rpow_mul_algFlatBarrier_shift {s κ t : ℝ} (hs : 0 < s) (hκ : 0 < κ) (ht : 0 < t)
    (h : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (2 * s) * algFlatBarrier s κ t (x + h)) atTop (𝓝 (κ * t)) := by
  have hratio : Tendsto (fun x : ℝ ↦ (x + h) / x) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + h / x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := h)).div_atTop (tendsto_id : Tendsto id atTop atTop))
    exact h1.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne'])
  have hpow : Tendsto (fun x : ℝ ↦ ((x + h) / x) ^ (2 * s)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const (1 : ℝ) (2 * s) (Or.inl one_ne_zero)).tendsto.comp hratio
  have hden : Tendsto (fun x : ℝ ↦ ((x + h) / x) ^ (2 * s) + 2 * κ * t * x ^ (-(2 * s)))
      atTop (𝓝 1) := by
    simpa [mul_zero] using
      hpow.add ((tendsto_rpow_neg_atTop (by positivity : 0 < 2 * s)).const_mul (2 * κ * t))
  have hquot : Tendsto
      (fun x : ℝ ↦ (κ * t) / (((x + h) / x) ^ (2 * s) + 2 * κ * t * x ^ (-(2 * s))))
      atTop (𝓝 (κ * t)) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := κ * t)).div hden one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-h))] with x hx
  have hx_pos : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxh_pos : 0 < x + h := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
  rw [algFlatBarrier_of_pos hxh_pos, Real.div_rpow hxh_pos.le hx_pos.le, Real.rpow_neg hx_pos.le]
  have hxp_ne : x ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
  have hden1 : (x + h) ^ (2 * s) + 2 * κ * t ≠ 0 := by positivity
  have hden2 : (x + h) ^ (2 * s) / x ^ (2 * s) + 2 * κ * t * (x ^ (2 * s))⁻¹ ≠ 0 := by positivity
  field_simp [hxp_ne, hden1, hden2]

end Papers.arxiv_2412_06505.ExpLower

end

