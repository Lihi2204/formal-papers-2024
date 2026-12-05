module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.HybridDGFV2DBasis

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rectangular Moment Projections of the 2D Reduced $P_N$ Model

Formalizes the exact rectangular integral projections (`cellAvg2D`, `cellHat2D`, `cellCheck2D`,
`cellTilde2D`) of the continuum 2D reduced $P_N$ system over $K_{i,j} = I_i \times J_j$ and the
vanishing of discrete cross-flux volume integrals (`evalCell2D_crossFlux_eq_zero`), from
Appendix B (`appendix.tex:381-447`) of `arXiv:2404.10159v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix Real

namespace Papers.arxiv_2404_10159

local notation "T2" => UnitAddTorus (Fin 2)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 3: Exact Rectangular Projections of the 2D Reduced $P_N$ PDE -/

section Reduced2DPNProjections

/-- Canonical projection from Cartesian $(x, z) \in \mathbb{R}^2$ onto $\mathbb{T}^2$. -/
def torus2Pt (x z : ℝ) : T2 := ![(x : UnitAddCircle), (z : UnitAddCircle)]

/-- Unfolding lemma for `torus2Pt`. -/
lemma torus2Pt_def (x z : ℝ) : torus2Pt x z = ![(x : UnitAddCircle), (z : UnitAddCircle)] := by
  rfl

/-- Continuity of `torus2Pt` as a map $\mathbb{R}^2 \to \mathbb{T}^2$. -/
@[fun_prop]
theorem continuous_torus2Pt : Continuous (fun p : ℝ × ℝ ↦ torus2Pt p.1 p.2) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_quot_mk.comp continuous_fst
  · exact continuous_quot_mk.comp continuous_snd

/-- Cell average $\frac{1}{h_x h_z} \int_{K_{i,j}} g(x, z)\,\mathrm{d}z\,\mathrm{d}x$ on
$[0, 1)^2 \cong \mathbb{T}^2$. -/
def cellAvg2D (M_x M_z : ℕ) (g : T2 → ℝ) (i : Fin M_x) (j : Fin M_z) : ℝ :=
  (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
    ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
      ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, g (torus2Pt x z)

/-- Unfolding lemma for `cellAvg2D`. -/
lemma cellAvg2D_def (M_x M_z : ℕ) (g : T2 → ℝ) (i : Fin M_x) (j : Fin M_z) :
    cellAvg2D M_x M_z g i j =
      (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
        ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, g (torus2Pt x z) := by rfl

/-- First $x$-moment $\frac{3}{h_x h_z} \int_{K_{i,j}} \xi_i(x) g(x, z)\,\mathrm{d}z\,\mathrm{d}x$
on $[0, 1)^2 \cong \mathbb{T}^2$. -/
def cellHat2D (M_x M_z : ℕ) (g : T2 → ℝ) (i : Fin M_x) (j : Fin M_z) : ℝ :=
  (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
    ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
      ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, xi2D M_x 0 1 i x * g (torus2Pt x z)

/-- Unfolding lemma for `cellHat2D`. -/
lemma cellHat2D_def (M_x M_z : ℕ) (g : T2 → ℝ) (i : Fin M_x) (j : Fin M_z) :
    cellHat2D M_x M_z g i j =
      (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
        ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
            xi2D M_x 0 1 i x * g (torus2Pt x z) := by rfl

/-- First $z$-moment $\frac{3}{h_x h_z} \int_{K_{i,j}} \eta_j(z) g(x, z)\,\mathrm{d}z\,\mathrm{d}x$
on $[0, 1)^2 \cong \mathbb{T}^2$. -/
def cellCheck2D (M_x M_z : ℕ) (g : T2 → ℝ) (i : Fin M_x) (j : Fin M_z) : ℝ :=
  (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
    ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
      ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, eta2D M_z 0 1 j z * g (torus2Pt x z)

/-- Unfolding lemma for `cellCheck2D`. -/
lemma cellCheck2D_def (M_x M_z : ℕ) (g : T2 → ℝ) (i : Fin M_x) (j : Fin M_z) :
    cellCheck2D M_x M_z g i j =
      (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
        ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
            eta2D M_z 0 1 j z * g (torus2Pt x z) := by rfl

/-- Cross moment $\frac{9}{h_x h_z} \int_{K_{i,j}} \xi_i(x)\eta_j(z) g(x, z)\,\mathrm{d}z\,
\mathrm{d}x$ on $[0, 1)^2 \cong \mathbb{T}^2$. -/
def cellTilde2D (M_x M_z : ℕ) (g : T2 → ℝ) (i : Fin M_x) (j : Fin M_z) : ℝ :=
  (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
    ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
      ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
        (xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) * g (torus2Pt x z)

/-- Unfolding lemma for `cellTilde2D`. -/
lemma cellTilde2D_def (M_x M_z : ℕ) (g : T2 → ℝ) (i : Fin M_x) (j : Fin M_z) :
    cellTilde2D M_x M_z g i j =
      (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
        ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
            (xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) * g (torus2Pt x z) := by rfl

private lemma torus2Pt_add_single0 (x z t : ℝ) :
    torus2Pt x z + toUnitAddTorus (EuclideanSpace.single (0 : Fin 2) t) = torus2Pt (x + t) z := by
  ext i
  fin_cases i
  · simp [torus2Pt_def, MeasureTheory.toUnitAddTorus_apply, QuotientAddGroup.mk_add]
  · simp [torus2Pt_def, MeasureTheory.toUnitAddTorus_apply]

private lemma torus2Pt_add_single1 (x z t : ℝ) :
    torus2Pt x z + toUnitAddTorus (EuclideanSpace.single (1 : Fin 2) t) = torus2Pt x (z + t) := by
  ext i
  fin_cases i
  · simp [torus2Pt_def, MeasureTheory.toUnitAddTorus_apply]
  · simp [torus2Pt_def, MeasureTheory.toUnitAddTorus_apply, QuotientAddGroup.mk_add]

private lemma hasDerivAt_pn2DX {w : T2 → ℝ}
    (hw : ∀ xz : T2, DifferentiableAt ℝ (fun h : E2 ↦ w (xz + toUnitAddTorus h)) 0)
    (x z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ w (torus2Pt s z)) (pn2DDerivX w (torus2Pt x z)) x := by
  let xz := torus2Pt x z
  have hf : HasFDerivAt (fun h : E2 ↦ w (xz + toUnitAddTorus h)) (torusFDeriv w xz) 0 := by
    rw [MeasureTheory.torusFDeriv_def]; exact (hw xz).hasFDerivAt
  have hg : HasDerivAt (fun s : ℝ ↦ (s - x) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
    simpa using ((hasDerivAt_id x).sub_const x).smul_const (EuclideanSpace.single (0 : Fin 2) 1)
  have hf0 : HasFDerivAt (fun h : E2 ↦ w (xz + toUnitAddTorus h)) (torusFDeriv w xz)
      ((x - x) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by simpa using hf
  have hcomp := hf0.comp_hasDerivAt x hg
  convert hcomp using 1
  · ext s
    simp only [Function.comp_def]
    have hs : (s - x) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 2) (s - x) := by
      ext i; fin_cases i <;> simp
    rw [hs, torus2Pt_add_single0, show x + (s - x) = s by ring]
  · rw [pn2DDerivX_def]

private lemma hasDerivAt_pn2DZ {w : T2 → ℝ}
    (hw : ∀ xz : T2, DifferentiableAt ℝ (fun h : E2 ↦ w (xz + toUnitAddTorus h)) 0)
    (x z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ w (torus2Pt x s)) (pn2DDerivZ w (torus2Pt x z)) z := by
  let xz := torus2Pt x z
  have hf : HasFDerivAt (fun h : E2 ↦ w (xz + toUnitAddTorus h)) (torusFDeriv w xz) 0 := by
    rw [MeasureTheory.torusFDeriv_def]; exact (hw xz).hasFDerivAt
  have hg : HasDerivAt (fun s : ℝ ↦ (s - z) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) z := by
    simpa using ((hasDerivAt_id z).sub_const z).smul_const (EuclideanSpace.single (1 : Fin 2) 1)
  have hf0 : HasFDerivAt (fun h : E2 ↦ w (xz + toUnitAddTorus h)) (torusFDeriv w xz)
      ((z - z) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) := by simpa using hf
  have hcomp := hf0.comp_hasDerivAt z hg
  convert hcomp using 1
  · ext s
    simp only [Function.comp_def]
    have hs : (s - z) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        EuclideanSpace.single (1 : Fin 2) (s - z) := by
      ext i; fin_cases i <;> simp
    rw [hs, torus2Pt_add_single1, show z + (s - z) = s by ring]
  · rw [pn2DDerivZ_def]

private lemma integrable_prod_Ioc_of_continuous {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2)) :
    Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
  rw [Measure.prod_restrict]
  have hsub : Set.Ioc a b ×ˢ Set.Ioc c d ⊆ Set.Icc a b ×ˢ Set.Icc c d :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  exact ((hF.continuousOn).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set hsub

private lemma intervalIntegral_swap_of_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2)) :
    (∫ x in a..b, ∫ z in c..d, F x z) = ∫ z in c..d, ∫ x in a..b, F x z := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact MeasureTheory.integral_integral_swap (integrable_prod_Ioc_of_continuous hF)

private lemma intervalIntegrable_integral_of_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2)) :
    IntervalIntegrable (fun x ↦ ∫ z in c..d, F x z) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hcd]
  exact (integrable_prod_Ioc_of_continuous hF).integral_prod_left

private lemma double_integral_add {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F G : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2))
    (hG : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2)) :
    (∫ x in a..b, ∫ z in c..d, F x z) + (∫ x in a..b, ∫ z in c..d, G x z) =
      ∫ x in a..b, ∫ z in c..d, F x z + G x z := by
  rw [← intervalIntegral.integral_add
    (intervalIntegrable_integral_of_continuous hab hcd hF)
    (intervalIntegrable_integral_of_continuous hab hcd hG)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hxF : IntervalIntegrable (fun z ↦ F x z) volume c d :=
    (hF.comp (Continuous.prodMk_right x)).intervalIntegrable c d
  have hxG : IntervalIntegrable (fun z ↦ G x z) volume c d :=
    (hG.comp (Continuous.prodMk_right x)).intervalIntegrable c d
  rw [← intervalIntegral.integral_add hxF hxG]

private lemma double_integral_const_mul (a b c d k : ℝ) (F : ℝ → ℝ → ℝ) :
    k * ∫ x in a..b, ∫ z in c..d, F x z = ∫ x in a..b, ∫ z in c..d, k * F x z := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]

private lemma sum_double_integral_eq {ι : Type*} (s : Finset ι) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (G : ι → ℝ → ℝ → ℝ)
    (hG : ∀ q, Continuous (fun p : ℝ × ℝ ↦ G q p.1 p.2)) :
    (∑ q ∈ s, ∫ x in a..b, ∫ z in c..d, G q x z) =
      ∫ x in a..b, ∫ z in c..d, ∑ q ∈ s, G q x z := by
  rw [← intervalIntegral.integral_finsetSum fun q _ ↦
    intervalIntegrable_integral_of_continuous hab hcd (hG q)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hxG (q : ι) (_ : q ∈ s) : IntervalIntegrable (fun z ↦ G q x z) volume c d :=
    ((hG q).comp (Continuous.prodMk_right x)).intervalIntegrable c d
  rw [← intervalIntegral.integral_finsetSum hxG]

private lemma proj_intervalIntegral_apply {N : ℕ} {a b : ℝ}
    {F : ℝ → ReducedModeIdx N → ℝ} (hF : ∀ p, Continuous (fun t ↦ F t p))
    (p : ReducedModeIdx N) :
    (∫ t in a..b, F t) p = ∫ t in a..b, F t p :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ReducedModeIdx N ↦ ℝ)
    p).intervalIntegral_comp_comm ((continuous_pi_iff.mpr hF).intervalIntegrable a b)).symm

private lemma ftc_pn2DX {w : T2 → ℝ}
    (hw : ∀ xz : T2, DifferentiableAt ℝ (fun h : E2 ↦ w (xz + toUnitAddTorus h)) 0)
    (hdc : Continuous (pn2DDerivX w)) (xL xR z : ℝ) :
    (∫ x in xL..xR, pn2DDerivX w (torus2Pt x z)) = w (torus2Pt xR z) - w (torus2Pt xL z) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_pn2DX hw x z)
    ((hdc.comp (continuous_torus2Pt.comp (Continuous.prodMk_left z))).intervalIntegrable xL xR)

private lemma ftc_pn2DZ {w : T2 → ℝ}
    (hw : ∀ xz : T2, DifferentiableAt ℝ (fun h : E2 ↦ w (xz + toUnitAddTorus h)) 0)
    (hdc : Continuous (pn2DDerivZ w)) (x zB zT : ℝ) :
    (∫ z in zB..zT, pn2DDerivZ w (torus2Pt x z)) = w (torus2Pt x zT) - w (torus2Pt x zB) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hasDerivAt_pn2DZ hw x z)
    ((hdc.comp (continuous_torus2Pt.comp (Continuous.prodMk_right x))).intervalIntegrable zB zT)

private lemma ibp_xi2D_pn2DX {M_x : ℕ} (hMx : 0 < M_x) (i : Fin M_x) {w : T2 → ℝ}
    (hw : ∀ xz : T2, DifferentiableAt ℝ (fun h : E2 ↦ w (xz + toUnitAddTorus h)) 0)
    (hdc : Continuous (pn2DDerivX w)) (z : ℝ) :
    (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
        xi2D M_x 0 1 i x * pn2DDerivX w (torus2Pt x z)) =
      (w (torus2Pt (xRight2D M_x 0 1 i) z) + w (torus2Pt (xLeft2D M_x 0 1 i) z)) -
        (2 / hxStep M_x 0 1) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i, w (torus2Pt x z) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_xi2D M_x 0 1 i x) (fun x _ ↦ hasDerivAt_pn2DX hw x z)
    (continuous_const.intervalIntegrable _ _)
    ((hdc.comp (continuous_torus2Pt.comp (Continuous.prodMk_left z))).intervalIntegrable _ _),
    xi2D_xRight2D hMx zero_lt_one, xi2D_xLeft2D hMx zero_lt_one,
    intervalIntegral.integral_const_mul]
  ring

private lemma ibp_eta2D_pn2DZ {M_z : ℕ} (hMz : 0 < M_z) (j : Fin M_z) {w : T2 → ℝ}
    (hw : ∀ xz : T2, DifferentiableAt ℝ (fun h : E2 ↦ w (xz + toUnitAddTorus h)) 0)
    (hdc : Continuous (pn2DDerivZ w)) (x : ℝ) :
    (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
        eta2D M_z 0 1 j z * pn2DDerivZ w (torus2Pt x z)) =
      (w (torus2Pt x (zRight2D M_z 0 1 j)) + w (torus2Pt x (zLeft2D M_z 0 1 j))) -
        (2 / hzStep M_z 0 1) *
          ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, w (torus2Pt x z) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun z _ ↦ hasDerivAt_eta2D M_z 0 1 j z) (fun z _ ↦ hasDerivAt_pn2DZ hw x z)
    (continuous_const.intervalIntegrable _ _)
    ((hdc.comp (continuous_torus2Pt.comp (Continuous.prodMk_right x))).intervalIntegrable _ _),
    eta2D_zRight2D hMz zero_lt_one, eta2D_zLeft2D hMz zero_lt_one,
    intervalIntegral.integral_const_mul]
  ring

private lemma continuous_torus2Pt_apply {g : T2 → ℝ} (hg : Continuous g) :
    Continuous (fun r : ℝ × ℝ ↦ g (torus2Pt r.1 r.2)) :=
  hg.comp continuous_torus2Pt

/-- Exact cell-average rectangular projection of the 2D reduced $P_N$ system over
$K_{i,j} = I_i \times J_j \subset [0, 1)^2$. -/
theorem integral_isReduced2DPNSolution_cellAvg {M_x M_z N : ℕ}
    (hMx : 0 < M_x) (hMz : 0 < M_z) (i : Fin M_x) (j : Fin M_z)
    {ε σ_t σ_a : ℝ} {f v : T2 → ReducedModeIdx N → ℝ}
    (hsol : IsReduced2DPNSolution N ε (fun _ ↦ σ_t) (fun _ ↦ σ_a) f v)
    (hv_diff : ∀ xz q, DifferentiableAt ℝ (fun h : E2 ↦ v (xz + toUnitAddTorus h) q) 0)
    (hv_cont : ∀ q, Continuous (fun xz : T2 ↦ v xz q))
    (hdx_cont : ∀ q, Continuous (fun xz : T2 ↦ pn2DDerivX (fun p ↦ v p q) xz))
    (hdz_cont : ∀ q, Continuous (fun xz : T2 ↦ pn2DDerivZ (fun p ↦ v p q) xz)) :
    (1 / (hxStep M_x 0 1 * hzStep M_z 0 1)) •
        (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
          (reducedMatB1 N).mulVec (v (torus2Pt (xRight2D M_x 0 1 i) z)) -
            (reducedMatB1 N).mulVec (v (torus2Pt (xLeft2D M_x 0 1 i) z))) +
      (1 / (hxStep M_x 0 1 * hzStep M_z 0 1)) •
        (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          (reducedMatB3 N).mulVec (v (torus2Pt x (zRight2D M_z 0 1 j))) -
            (reducedMatB3 N).mulVec (v (torus2Pt x (zLeft2D M_z 0 1 j)))) +
      (ε * σ_a) • (fun q ↦ cellAvg2D M_x M_z (fun xz ↦ v xz q) i j) +
      (σ_t / ε - ε * σ_a) •
        (reducedMatR N).mulVec (fun q ↦ cellAvg2D M_x M_z (fun xz ↦ v xz q) i j) =
    ε • (fun q ↦ cellAvg2D M_x M_z (fun xz ↦ f xz q) i j) := by
  let xL := xLeft2D M_x 0 1 i; let xR := xRight2D M_x 0 1 i
  let zL := zLeft2D M_z 0 1 j; let zR := zRight2D M_z 0 1 j
  have hx_le : xL ≤ xR := xLeft2D_le_xRight2D hMx zero_lt_one i
  have hz_le : zL ≤ zR := zLeft2D_le_zRight2D hMz zero_lt_one j
  let hdx_c (q : ReducedModeIdx N) := continuous_torus2Pt_apply (hdx_cont q)
  let hdz_c (q : ReducedModeIdx N) := continuous_torus2Pt_apply (hdz_cont q)
  let hv_c (q : ReducedModeIdx N) := continuous_torus2Pt_apply (hv_cont q)
  rw [isReduced2DPNSolution_iff] at hsol
  ext p
  have hB1 :
      (∫ z in zL..zR,
          (reducedMatB1 N).mulVec (v (torus2Pt xR z)) -
            (reducedMatB1 N).mulVec (v (torus2Pt xL z))) p =
        ∫ x in xL..xR, ∫ z in zL..zR,
          (reducedMatB1 N).mulVec (fun q ↦ pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) p := by
    rw [proj_intervalIntegral_apply fun r ↦ by
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
      exact (continuous_finsetSum _ fun q _ ↦ by fun_prop).sub
        (continuous_finsetSum _ fun q _ ↦ by fun_prop)]
    have hfun : (fun z : ℝ ↦ ((reducedMatB1 N).mulVec (v (torus2Pt xR z)) -
          (reducedMatB1 N).mulVec (v (torus2Pt xL z))) p) =
        fun z : ℝ ↦ ∑ q : ReducedModeIdx N,
          reducedMatB1 N p q * (v (torus2Pt xR z) q - v (torus2Pt xL z) q) := by
      ext z; simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hfun, intervalIntegral.integral_finsetSum fun q _ ↦
      (by fun_prop : Continuous fun z ↦
        reducedMatB1 N p q * (v (torus2Pt xR z) q - v (torus2Pt xL z) q)).intervalIntegrable zL zR]
    have hswap (q : ReducedModeIdx N) :
        (∫ z in zL..zR, reducedMatB1 N p q * (v (torus2Pt xR z) q - v (torus2Pt xL z) q)) =
          ∫ x in xL..xR, ∫ z in zL..zR,
            reducedMatB1 N p q * pn2DDerivX (fun r ↦ v r q) (torus2Pt x z) := by
      rw [intervalIntegral.integral_const_mul]
      simp_rw [← ftc_pn2DX (fun xz ↦ hv_diff xz q) (hdx_cont q) xL xR]
      rw [← intervalIntegral_swap_of_continuous hx_le hz_le (hdx_c q),
        double_integral_const_mul]
    simp_rw [hswap]
    rw [sum_double_integral_eq Finset.univ hx_le hz_le _ fun q ↦
      continuous_const.mul (hdx_c q)]
    refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    simp [Matrix.mulVec, dotProduct]
  have hB3 :
      (∫ x in xL..xR,
          (reducedMatB3 N).mulVec (v (torus2Pt x zR)) -
            (reducedMatB3 N).mulVec (v (torus2Pt x zL))) p =
        ∫ x in xL..xR, ∫ z in zL..zR,
          (reducedMatB3 N).mulVec (fun q ↦ pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) p := by
    rw [proj_intervalIntegral_apply fun r ↦ by
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
      exact (continuous_finsetSum _ fun q _ ↦ by fun_prop).sub
        (continuous_finsetSum _ fun q _ ↦ by fun_prop)]
    have hfun : (fun x : ℝ ↦ ((reducedMatB3 N).mulVec (v (torus2Pt x zR)) -
          (reducedMatB3 N).mulVec (v (torus2Pt x zL))) p) =
        fun x : ℝ ↦ ∑ q : ReducedModeIdx N,
          reducedMatB3 N p q * (v (torus2Pt x zR) q - v (torus2Pt x zL) q) := by
      ext x; simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hfun, intervalIntegral.integral_finsetSum fun q _ ↦
      (by fun_prop : Continuous fun x ↦
        reducedMatB3 N p q * (v (torus2Pt x zR) q - v (torus2Pt x zL) q)).intervalIntegrable xL xR]
    have hterm (q : ReducedModeIdx N) :
        (∫ x in xL..xR, reducedMatB3 N p q * (v (torus2Pt x zR) q - v (torus2Pt x zL) q)) =
          ∫ x in xL..xR, ∫ z in zL..zR,
            reducedMatB3 N p q * pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z) := by
      rw [intervalIntegral.integral_const_mul]
      simp_rw [← ftc_pn2DZ (fun xz ↦ hv_diff xz q) (hdz_cont q) _ zL zR,
        double_integral_const_mul]
    simp_rw [hterm]
    rw [sum_double_integral_eq Finset.univ hx_le hz_le _ fun q ↦
      continuous_const.mul (hdz_c q)]
    refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    simp [Matrix.mulVec, dotProduct]
  have hR_eq :
      (σ_t / ε - ε * σ_a) *
          ((reducedMatR N).mulVec (fun q ↦ cellAvg2D M_x M_z (fun xz ↦ v xz q) i j) p) =
        (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
          ∫ x in xL..xR, ∫ z in zL..zR,
            (σ_t / ε - ε * σ_a) * ((reducedMatR N).mulVec (v (torus2Pt x z)) p) := by
    simp only [Matrix.mulVec, dotProduct, cellAvg2D_def]
    have hpul :
        (σ_t / ε - ε * σ_a) * ∑ q : ReducedModeIdx N,
            reducedMatR N p q * ((hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
              ∫ x in xL..xR, ∫ z in zL..zR, v (torus2Pt x z) q) =
          (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
            ∑ q : ReducedModeIdx N, ∫ x in xL..xR, ∫ z in zL..zR,
              ((σ_t / ε - ε * σ_a) * reducedMatR N p q) * v (torus2Pt x z) q := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← double_integral_const_mul]; ring
    rw [hpul, sum_double_integral_eq Finset.univ hx_le hz_le _ fun q ↦
      continuous_const.mul (hv_c q)]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦
      intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
  let G1 : ℝ → ℝ → ℝ := fun x z ↦
    (reducedMatB1 N).mulVec (fun q ↦ pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) p
  let G3 : ℝ → ℝ → ℝ := fun x z ↦
    (reducedMatB3 N).mulVec (fun q ↦ pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) p
  let G2 : ℝ → ℝ → ℝ := fun x z ↦ (ε * σ_a) * v (torus2Pt x z) p
  let G4 : ℝ → ℝ → ℝ := fun x z ↦
    (σ_t / ε - ε * σ_a) * ((reducedMatR N).mulVec (v (torus2Pt x z)) p)
  have hG1 : Continuous (fun r : ℝ × ℝ ↦ G1 r.1 r.2) :=
    continuous_finsetSum _ fun q _ ↦ continuous_const.mul (hdx_c q)
  have hG3 : Continuous (fun r : ℝ × ℝ ↦ G3 r.1 r.2) :=
    continuous_finsetSum _ fun q _ ↦ continuous_const.mul (hdz_c q)
  have hG2 : Continuous (fun r : ℝ × ℝ ↦ G2 r.1 r.2) := continuous_const.mul (hv_c p)
  have hG4 : Continuous (fun r : ℝ × ℝ ↦ G4 r.1 r.2) :=
    continuous_const.mul (continuous_finsetSum _ fun q _ ↦ continuous_const.mul (hv_c q))
  have hcomb :
      (∫ x in xL..xR, ∫ z in zL..zR, G1 x z) + (∫ x in xL..xR, ∫ z in zL..zR, G3 x z) +
          (∫ x in xL..xR, ∫ z in zL..zR, G2 x z) + (∫ x in xL..xR, ∫ z in zL..zR, G4 x z) =
        ∫ x in xL..xR, ∫ z in zL..zR, ε * f (torus2Pt x z) p := by
    rw [double_integral_add hx_le hz_le hG1 hG3, double_integral_add hx_le hz_le (hG1.add hG3) hG2,
      double_integral_add hx_le hz_le ((hG1.add hG3).add hG2) hG4]
    refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    simpa [G1, G3, G2, G4, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (hsol (torus2Pt x z)) p
  have hG2_pull :
      (ε * σ_a) * cellAvg2D M_x M_z (fun xz ↦ v xz p) i j =
        (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ * ∫ x in xL..xR, ∫ z in zL..zR, G2 x z := by
    rw [cellAvg2D_def, show (ε * σ_a) * ((hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
        ∫ x in xL..xR, ∫ z in zL..zR, v (torus2Pt x z) p) =
      (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
        ((ε * σ_a) * ∫ x in xL..xR, ∫ z in zL..zR, v (torus2Pt x z) p) by ring,
      double_integral_const_mul]
  have hf_pull :
      ε * cellAvg2D M_x M_z (fun xz ↦ f xz p) i j =
        (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
          ∫ x in xL..xR, ∫ z in zL..zR, ε * f (torus2Pt x z) p := by
    rw [cellAvg2D_def, show ε * ((hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
        ∫ x in xL..xR, ∫ z in zL..zR, f (torus2Pt x z) p) =
      (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
        (ε * ∫ x in xL..xR, ∫ z in zL..zR, f (torus2Pt x z) p) by ring,
      double_integral_const_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_div]
  rw [hB1, hB3, hR_eq, hG2_pull, hf_pull]
  change (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ * (∫ x in xL..xR, ∫ z in zL..zR, G1 x z) +
      (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ * (∫ x in xL..xR, ∫ z in zL..zR, G3 x z) +
      (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ * (∫ x in xL..xR, ∫ z in zL..zR, G2 x z) +
      (hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ * (∫ x in xL..xR, ∫ z in zL..zR, G4 x z) = _
  rw [← mul_add, ← mul_add, ← mul_add, hcomb]

private lemma integral_isReduced2DPNSolution_weighted_zero {M_x M_z N : ℕ}
    (hMx : 0 < M_x) (hMz : 0 < M_z) (i : Fin M_x) (j : Fin M_z)
    {ε σ_t σ_a : ℝ} {f v : T2 → ReducedModeIdx N → ℝ}
    (hsol : IsReduced2DPNSolution N ε (fun _ ↦ σ_t) (fun _ ↦ σ_a) f v)
    (hv_cont : ∀ q, Continuous (fun xz : T2 ↦ v xz q))
    (hdx_cont : ∀ q, Continuous (fun xz : T2 ↦ pn2DDerivX (fun p ↦ v p q) xz))
    (hdz_cont : ∀ q, Continuous (fun xz : T2 ↦ pn2DDerivZ (fun p ↦ v p q) xz))
    (φ : ℝ → ℝ → ℝ) (hφ : Continuous (fun r : ℝ × ℝ ↦ φ r.1 r.2)) :
    (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
        ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
          φ x z * (reducedMatB1 N).mulVec
            (fun q ↦ pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) (reducedZeroIdx N)) +
      (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
        ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
          φ x z * (reducedMatB3 N).mulVec
            (fun q ↦ pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) (reducedZeroIdx N)) +
      (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
        ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
          (ε * σ_a) * (φ x z * v (torus2Pt x z) (reducedZeroIdx N))) =
      ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
        ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
          ε * (φ x z * f (torus2Pt x z) (reducedZeroIdx N)) := by
  let xL := xLeft2D M_x 0 1 i; let xR := xRight2D M_x 0 1 i
  let zL := zLeft2D M_z 0 1 j; let zR := zRight2D M_z 0 1 j
  have hx_le : xL ≤ xR := xLeft2D_le_xRight2D hMx zero_lt_one i
  have hz_le : zL ≤ zR := zLeft2D_le_zRight2D hMz zero_lt_one j
  have hdx_c (q : ReducedModeIdx N) := continuous_torus2Pt_apply (hdx_cont q)
  have hdz_c (q : ReducedModeIdx N) := continuous_torus2Pt_apply (hdz_cont q)
  have hv_c (q : ReducedModeIdx N) := continuous_torus2Pt_apply (hv_cont q)
  rw [isReduced2DPNSolution_iff] at hsol
  let G1 : ℝ → ℝ → ℝ := fun x z ↦ φ x z *
    (reducedMatB1 N).mulVec (fun q ↦ pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) (reducedZeroIdx N)
  let G3 : ℝ → ℝ → ℝ := fun x z ↦ φ x z *
    (reducedMatB3 N).mulVec (fun q ↦ pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) (reducedZeroIdx N)
  let G2 : ℝ → ℝ → ℝ := fun x z ↦ (ε * σ_a) * (φ x z * v (torus2Pt x z) (reducedZeroIdx N))
  have hG1 : Continuous (fun r : ℝ × ℝ ↦ G1 r.1 r.2) :=
    hφ.mul (continuous_finsetSum _ fun q _ ↦ continuous_const.mul (hdx_c q))
  have hG3 : Continuous (fun r : ℝ × ℝ ↦ G3 r.1 r.2) :=
    hφ.mul (continuous_finsetSum _ fun q _ ↦ continuous_const.mul (hdz_c q))
  have hG2 : Continuous (fun r : ℝ × ℝ ↦ G2 r.1 r.2) :=
    continuous_const.mul (hφ.mul (hv_c (reducedZeroIdx N)))
  rw [double_integral_add hx_le hz_le hG1 hG3, double_integral_add hx_le hz_le (hG1.add hG3) hG2]
  refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
  have hp := congrFun (hsol (torus2Pt x z)) (reducedZeroIdx N)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, reducedMatR_mulVec_zeroIdx, mul_zero,
    add_zero] at hp
  change φ x z * _ + φ x z * _ + (ε * σ_a) * _ = _
  linear_combination φ x z * hp

/-- Exact $\xi_i$-moment rectangular projection of the $(0, 0)$ component of the 2D reduced $P_N$
system over $K_{i,j} \subset [0, 1)^2$. -/
theorem integral_isReduced2DPNSolution_xi {M_x M_z N : ℕ}
    (hMx : 0 < M_x) (hMz : 0 < M_z) (i : Fin M_x) (j : Fin M_z)
    {ε σ_t σ_a : ℝ} {f v : T2 → ReducedModeIdx N → ℝ}
    (hsol : IsReduced2DPNSolution N ε (fun _ ↦ σ_t) (fun _ ↦ σ_a) f v)
    (hv_diff : ∀ xz q, DifferentiableAt ℝ (fun h : E2 ↦ v (xz + toUnitAddTorus h) q) 0)
    (hv_cont : ∀ q, Continuous (fun xz : T2 ↦ v xz q))
    (hdx_cont : ∀ q, Continuous (fun xz : T2 ↦ pn2DDerivX (fun p ↦ v p q) xz))
    (hdz_cont : ∀ q, Continuous (fun xz : T2 ↦ pn2DDerivZ (fun p ↦ v p q) xz)) :
    (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
        (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
          ((reducedMatB1 N).mulVec (v (torus2Pt (xRight2D M_x 0 1 i) z))) (reducedZeroIdx N) +
            ((reducedMatB1 N).mulVec (v (torus2Pt (xLeft2D M_x 0 1 i) z))) (reducedZeroIdx N)) -
      (6 / hxStep M_x 0 1) *
        ((reducedMatB1 N).mulVec (fun q ↦ cellAvg2D M_x M_z (fun xz ↦ v xz q) i j))
          (reducedZeroIdx N) +
      (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
        (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          xi2D M_x 0 1 i x *
            (((reducedMatB3 N).mulVec (v (torus2Pt x (zRight2D M_z 0 1 j)))) (reducedZeroIdx N) -
              ((reducedMatB3 N).mulVec (v (torus2Pt x (zLeft2D M_z 0 1 j)))) (reducedZeroIdx N))) +
      ε * σ_a * cellHat2D M_x M_z (fun xz ↦ v xz (reducedZeroIdx N)) i j =
    ε * cellHat2D M_x M_z (fun xz ↦ f xz (reducedZeroIdx N)) i j := by
  have hx_le := xLeft2D_le_xRight2D hMx zero_lt_one i
  have hz_le := zLeft2D_le_zRight2D hMz zero_lt_one j
  have hhx : hxStep M_x 0 1 ≠ 0 := (hxStep_pos hMx zero_lt_one).ne'
  have hhz : hzStep M_z 0 1 ≠ 0 := (hzStep_pos hMz zero_lt_one).ne'
  have hxi_c : Continuous (fun r : ℝ × ℝ ↦ xi2D M_x 0 1 i r.1) :=
    (continuous_xi2D M_x 0 1 i).comp continuous_fst
  have hB1 :
      (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
            ((reducedMatB1 N).mulVec (v (torus2Pt (xRight2D M_x 0 1 i) z))) (reducedZeroIdx N) +
              ((reducedMatB1 N).mulVec (v (torus2Pt (xLeft2D M_x 0 1 i) z)))
                (reducedZeroIdx N)) -
        (6 / hxStep M_x 0 1) *
          ((reducedMatB1 N).mulVec (fun q ↦ cellAvg2D M_x M_z (fun xz ↦ v xz q) i j))
            (reducedZeroIdx N) =
        (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              xi2D M_x 0 1 i x * ((reducedMatB1 N).mulVec
                (fun q ↦ pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) (reducedZeroIdx N)) := by
    have hfun : (fun z : ℝ ↦
          ((reducedMatB1 N).mulVec (v (torus2Pt (xRight2D M_x 0 1 i) z))) (reducedZeroIdx N) +
          ((reducedMatB1 N).mulVec (v (torus2Pt (xLeft2D M_x 0 1 i) z))) (reducedZeroIdx N)) =
        fun z : ℝ ↦ ∑ q : ReducedModeIdx N, reducedMatB1 N (reducedZeroIdx N) q *
          (v (torus2Pt (xRight2D M_x 0 1 i) z) q + v (torus2Pt (xLeft2D M_x 0 1 i) z) q) := by
      ext z; simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    rw [hfun, intervalIntegral.integral_finsetSum fun q _ ↦
      (by fun_prop : Continuous fun z ↦ reducedMatB1 N (reducedZeroIdx N) q *
        (v (torus2Pt (xRight2D M_x 0 1 i) z) q + v (torus2Pt (xLeft2D M_x 0 1 i) z) q)
        ).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul, Matrix.mulVec, dotProduct, cellAvg2D_def]
    have hterm (q : ReducedModeIdx N) :
        (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) * (reducedMatB1 N (reducedZeroIdx N) q *
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              v (torus2Pt (xRight2D M_x 0 1 i) z) q + v (torus2Pt (xLeft2D M_x 0 1 i) z) q) -
          (6 / hxStep M_x 0 1) * (reducedMatB1 N (reducedZeroIdx N) q *
            ((hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
              ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
                ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, v (torus2Pt x z) q)) =
          (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
            ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                reducedMatB1 N (reducedZeroIdx N) q * (xi2D M_x 0 1 i x *
                  pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) := by
      have hibp (z : ℝ) :
          v (torus2Pt (xRight2D M_x 0 1 i) z) q + v (torus2Pt (xLeft2D M_x 0 1 i) z) q =
            (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
                xi2D M_x 0 1 i x * pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) +
              (2 / hxStep M_x 0 1) *
                ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i, v (torus2Pt x z) q := by
        linarith [ibp_xi2D_pn2DX hMx i (fun xz ↦ hv_diff xz q) (hdx_cont q) z]
      have hsub1 :
          (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              v (torus2Pt (xRight2D M_x 0 1 i) z) q + v (torus2Pt (xLeft2D M_x 0 1 i) z) q) =
            (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                xi2D M_x 0 1 i x * pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) +
              (2 / hxStep M_x 0 1) * ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
                ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, v (torus2Pt x z) q := by
        have hswap_dx : Continuous (fun r : ℝ × ℝ ↦
            xi2D M_x 0 1 i r.2 * pn2DDerivX (fun s ↦ v s q) (torus2Pt r.2 r.1)) :=
          ((continuous_xi2D M_x 0 1 i).comp continuous_snd).mul
            ((continuous_torus2Pt_apply (hdx_cont q)).comp continuous_swap)
        have hswap_v : Continuous (fun r : ℝ × ℝ ↦ v (torus2Pt r.2 r.1) q) :=
          (continuous_torus2Pt_apply (hv_cont q)).comp continuous_swap
        simp_rw [hibp]
        rw [intervalIntegral.integral_add
          (intervalIntegrable_integral_of_continuous hz_le hx_le hswap_dx)
          ((intervalIntegrable_integral_of_continuous hz_le hx_le hswap_v).const_mul _),
          intervalIntegral.integral_const_mul,
          intervalIntegral_swap_of_continuous hz_le hx_le hswap_dx,
          intervalIntegral_swap_of_continuous hz_le hx_le hswap_v]
      rw [hsub1, ← double_integral_const_mul]
      field_simp [hhx, hhz]; ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_double_integral_eq Finset.univ hx_le hz_le _ fun q ↦
      continuous_const.mul (hxi_c.mul (continuous_torus2Pt_apply (hdx_cont q)))]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hB3 :
      (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i, xi2D M_x 0 1 i x *
            (((reducedMatB3 N).mulVec (v (torus2Pt x (zRight2D M_z 0 1 j)))) (reducedZeroIdx N) -
              ((reducedMatB3 N).mulVec (v (torus2Pt x (zLeft2D M_z 0 1 j))))
                (reducedZeroIdx N))) =
        (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              xi2D M_x 0 1 i x * ((reducedMatB3 N).mulVec
                (fun q ↦ pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) (reducedZeroIdx N)) := by
    congr 1
    have hfun : (fun x : ℝ ↦ xi2D M_x 0 1 i x *
          (((reducedMatB3 N).mulVec (v (torus2Pt x (zRight2D M_z 0 1 j)))) (reducedZeroIdx N) -
            ((reducedMatB3 N).mulVec (v (torus2Pt x (zLeft2D M_z 0 1 j)))) (reducedZeroIdx N))) =
        fun x : ℝ ↦ ∑ q : ReducedModeIdx N, reducedMatB3 N (reducedZeroIdx N) q *
          (xi2D M_x 0 1 i x * (v (torus2Pt x (zRight2D M_z 0 1 j)) q -
            v (torus2Pt x (zLeft2D M_z 0 1 j)) q)) := by
      ext x; simp only [Matrix.mulVec, dotProduct]
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun q _ ↦
      (by fun_prop : Continuous fun x ↦ reducedMatB3 N (reducedZeroIdx N) q *
        (xi2D M_x 0 1 i x * (v (torus2Pt x (zRight2D M_z 0 1 j)) q -
          v (torus2Pt x (zLeft2D M_z 0 1 j)) q))).intervalIntegrable _ _]
    have hterm (q : ReducedModeIdx N) :
        (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i, reducedMatB3 N (reducedZeroIdx N) q *
            (xi2D M_x 0 1 i x * (v (torus2Pt x (zRight2D M_z 0 1 j)) q -
              v (torus2Pt x (zLeft2D M_z 0 1 j)) q))) =
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              reducedMatB3 N (reducedZeroIdx N) q * (xi2D M_x 0 1 i x *
                pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) := by
      rw [intervalIntegral.integral_const_mul]
      simp_rw [← ftc_pn2DZ (fun xz ↦ hv_diff xz q) (hdz_cont q) _
        (zLeft2D M_z 0 1 j) (zRight2D M_z 0 1 j),
        ← intervalIntegral.integral_const_mul]
    simp_rw [hterm]
    rw [sum_double_integral_eq Finset.univ hx_le hz_le _ fun q ↦
      continuous_const.mul (hxi_c.mul (continuous_torus2Pt_apply (hdz_cont q)))]
    refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hG2_pull :
      ε * σ_a * cellHat2D M_x M_z (fun xz ↦ v xz (reducedZeroIdx N)) i j =
        (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              (ε * σ_a) * (xi2D M_x 0 1 i x * v (torus2Pt x z) (reducedZeroIdx N)) := by
    rw [cellHat2D_def, ← mul_assoc, mul_comm (ε * σ_a), mul_assoc, double_integral_const_mul]
  have hf_pull :
      ε * cellHat2D M_x M_z (fun xz ↦ f xz (reducedZeroIdx N)) i j =
        (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              ε * (xi2D M_x 0 1 i x * f (torus2Pt x z) (reducedZeroIdx N)) := by
    rw [cellHat2D_def, ← mul_assoc, mul_comm ε, mul_assoc, double_integral_const_mul]
  rw [hB1, hB3, hG2_pull, hf_pull, ← mul_add, ← mul_add,
    integral_isReduced2DPNSolution_weighted_zero hMx hMz i j hsol hv_cont hdx_cont hdz_cont
      (fun x _ ↦ xi2D M_x 0 1 i x) hxi_c]

/-- Exact $\eta_j$-moment rectangular projection of the $(0, 0)$ component of the 2D reduced $P_N$
system over $K_{i,j} \subset [0, 1)^2$. -/
theorem integral_isReduced2DPNSolution_eta {M_x M_z N : ℕ}
    (hMx : 0 < M_x) (hMz : 0 < M_z) (i : Fin M_x) (j : Fin M_z)
    {ε σ_t σ_a : ℝ} {f v : T2 → ReducedModeIdx N → ℝ}
    (hsol : IsReduced2DPNSolution N ε (fun _ ↦ σ_t) (fun _ ↦ σ_a) f v)
    (hv_diff : ∀ xz q, DifferentiableAt ℝ (fun h : E2 ↦ v (xz + toUnitAddTorus h) q) 0)
    (hv_cont : ∀ q, Continuous (fun xz : T2 ↦ v xz q))
    (hdx_cont : ∀ q, Continuous (fun xz : T2 ↦ pn2DDerivX (fun p ↦ v p q) xz))
    (hdz_cont : ∀ q, Continuous (fun xz : T2 ↦ pn2DDerivZ (fun p ↦ v p q) xz)) :
    (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
        (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
          eta2D M_z 0 1 j z *
            (((reducedMatB1 N).mulVec (v (torus2Pt (xRight2D M_x 0 1 i) z))) (reducedZeroIdx N) -
              ((reducedMatB1 N).mulVec (v (torus2Pt (xLeft2D M_x 0 1 i) z))) (reducedZeroIdx N))) -
      (6 / hzStep M_z 0 1) *
        ((reducedMatB3 N).mulVec (fun q ↦ cellAvg2D M_x M_z (fun xz ↦ v xz q) i j))
          (reducedZeroIdx N) +
      (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
        (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          ((reducedMatB3 N).mulVec (v (torus2Pt x (zRight2D M_z 0 1 j)))) (reducedZeroIdx N) +
            ((reducedMatB3 N).mulVec (v (torus2Pt x (zLeft2D M_z 0 1 j)))) (reducedZeroIdx N)) +
      ε * σ_a * cellCheck2D M_x M_z (fun xz ↦ v xz (reducedZeroIdx N)) i j =
    ε * cellCheck2D M_x M_z (fun xz ↦ f xz (reducedZeroIdx N)) i j := by
  have heta_c : Continuous (fun r : ℝ × ℝ ↦ eta2D M_z 0 1 j r.2) :=
    (continuous_eta2D M_z 0 1 j).comp continuous_snd
  have hx_le := xLeft2D_le_xRight2D hMx zero_lt_one i
  have hz_le := zLeft2D_le_zRight2D hMz zero_lt_one j
  have hB1 :
      (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, eta2D M_z 0 1 j z *
            (((reducedMatB1 N).mulVec (v (torus2Pt (xRight2D M_x 0 1 i) z))) (reducedZeroIdx N) -
              ((reducedMatB1 N).mulVec (v (torus2Pt (xLeft2D M_x 0 1 i) z)))
                (reducedZeroIdx N))) =
        (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              eta2D M_z 0 1 j z * ((reducedMatB1 N).mulVec
                (fun q ↦ pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) (reducedZeroIdx N)) := by
    congr 1
    have hfun : (fun z : ℝ ↦ eta2D M_z 0 1 j z *
          (((reducedMatB1 N).mulVec (v (torus2Pt (xRight2D M_x 0 1 i) z))) (reducedZeroIdx N) -
            ((reducedMatB1 N).mulVec (v (torus2Pt (xLeft2D M_x 0 1 i) z))) (reducedZeroIdx N))) =
        fun z : ℝ ↦ ∑ q : ReducedModeIdx N, reducedMatB1 N (reducedZeroIdx N) q *
          (eta2D M_z 0 1 j z * (v (torus2Pt (xRight2D M_x 0 1 i) z) q -
            v (torus2Pt (xLeft2D M_x 0 1 i) z) q)) := by
      ext z; simp only [Matrix.mulVec, dotProduct]
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun q _ ↦
      (by fun_prop : Continuous fun z ↦ reducedMatB1 N (reducedZeroIdx N) q *
        (eta2D M_z 0 1 j z * (v (torus2Pt (xRight2D M_x 0 1 i) z) q -
          v (torus2Pt (xLeft2D M_x 0 1 i) z) q))).intervalIntegrable _ _]
    have hswap (q : ReducedModeIdx N) :
        (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, reducedMatB1 N (reducedZeroIdx N) q *
            (eta2D M_z 0 1 j z *
              (v (torus2Pt (xRight2D M_x 0 1 i) z) q - v (torus2Pt (xLeft2D M_x 0 1 i) z) q))) =
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              reducedMatB1 N (reducedZeroIdx N) q * (eta2D M_z 0 1 j z *
                pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) := by
      rw [intervalIntegral.integral_const_mul]
      simp_rw [← ftc_pn2DX (fun xz ↦ hv_diff xz q) (hdx_cont q)
        (xLeft2D M_x 0 1 i) (xRight2D M_x 0 1 i)]
      have h1 : (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, eta2D M_z 0 1 j z *
            ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) =
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              eta2D M_z 0 1 j z * pn2DDerivX (fun r ↦ v r q) (torus2Pt x z) := by
        simp_rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral_swap_of_continuous hz_le hx_le
          (((continuous_eta2D M_z 0 1 j).comp continuous_fst).mul
            ((continuous_torus2Pt_apply (hdx_cont q)).comp continuous_swap))
      rw [h1, double_integral_const_mul]
    simp_rw [hswap]
    rw [sum_double_integral_eq Finset.univ hx_le hz_le _ fun q ↦
      continuous_const.mul (heta_c.mul (continuous_torus2Pt_apply (hdx_cont q)))]
    refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hB3 :
      -(6 / hzStep M_z 0 1) *
          ((reducedMatB3 N).mulVec (fun q ↦ cellAvg2D M_x M_z (fun xz ↦ v xz q) i j))
            (reducedZeroIdx N) +
        (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ((reducedMatB3 N).mulVec (v (torus2Pt x (zRight2D M_z 0 1 j)))) (reducedZeroIdx N) +
              ((reducedMatB3 N).mulVec (v (torus2Pt x (zLeft2D M_z 0 1 j))))
                (reducedZeroIdx N)) =
        (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              eta2D M_z 0 1 j z * ((reducedMatB3 N).mulVec
                (fun q ↦ pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) (reducedZeroIdx N)) := by
    have hhx : hxStep M_x 0 1 ≠ 0 := (hxStep_pos hMx zero_lt_one).ne'
    have hhz : hzStep M_z 0 1 ≠ 0 := (hzStep_pos hMz zero_lt_one).ne'
    have hfun : (fun x : ℝ ↦
          ((reducedMatB3 N).mulVec (v (torus2Pt x (zRight2D M_z 0 1 j)))) (reducedZeroIdx N) +
          ((reducedMatB3 N).mulVec (v (torus2Pt x (zLeft2D M_z 0 1 j)))) (reducedZeroIdx N)) =
        fun x : ℝ ↦ ∑ q : ReducedModeIdx N, reducedMatB3 N (reducedZeroIdx N) q *
          (v (torus2Pt x (zRight2D M_z 0 1 j)) q + v (torus2Pt x (zLeft2D M_z 0 1 j)) q) := by
      ext x; simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    rw [hfun, intervalIntegral.integral_finsetSum fun q _ ↦
      (by fun_prop : Continuous fun x ↦ reducedMatB3 N (reducedZeroIdx N) q *
        (v (torus2Pt x (zRight2D M_z 0 1 j)) q + v (torus2Pt x (zLeft2D M_z 0 1 j)) q)
        ).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul, Matrix.mulVec, dotProduct, cellAvg2D_def]
    have hterm (q : ReducedModeIdx N) :
        -(6 / hzStep M_z 0 1) * (reducedMatB3 N (reducedZeroIdx N) q *
            ((hxStep M_x 0 1 * hzStep M_z 0 1)⁻¹ *
              ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
                ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, v (torus2Pt x z) q)) +
          (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) * (reducedMatB3 N (reducedZeroIdx N) q *
            ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              v (torus2Pt x (zRight2D M_z 0 1 j)) q + v (torus2Pt x (zLeft2D M_z 0 1 j)) q) =
          (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
            ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                reducedMatB3 N (reducedZeroIdx N) q * (eta2D M_z 0 1 j z *
                  pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) := by
      have hibp (x : ℝ) :
          v (torus2Pt x (zRight2D M_z 0 1 j)) q + v (torus2Pt x (zLeft2D M_z 0 1 j)) q =
            (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                eta2D M_z 0 1 j z * pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) +
              (2 / hzStep M_z 0 1) *
                ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, v (torus2Pt x z) q := by
        linarith [ibp_eta2D_pn2DZ hMz j (fun xz ↦ hv_diff xz q) (hdz_cont q) x]
      have hsub1 :
          (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              v (torus2Pt x (zRight2D M_z 0 1 j)) q + v (torus2Pt x (zLeft2D M_z 0 1 j)) q) =
            (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                eta2D M_z 0 1 j z * pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) +
              (2 / hzStep M_z 0 1) * ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
                ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, v (torus2Pt x z) q := by
        simp_rw [hibp]
        rw [intervalIntegral.integral_add
          (intervalIntegrable_integral_of_continuous hx_le hz_le
            (heta_c.mul (continuous_torus2Pt_apply (hdz_cont q))))
          ((intervalIntegrable_integral_of_continuous hx_le hz_le
            (continuous_torus2Pt_apply (hv_cont q))).const_mul _),
          intervalIntegral.integral_const_mul]
      rw [hsub1, ← double_integral_const_mul]
      field_simp [hhx, hhz]; ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_double_integral_eq Finset.univ hx_le hz_le _ fun q ↦
      continuous_const.mul (heta_c.mul (continuous_torus2Pt_apply (hdz_cont q)))]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦
      intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hG2_pull :
      ε * σ_a * cellCheck2D M_x M_z (fun xz ↦ v xz (reducedZeroIdx N)) i j =
        (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              (ε * σ_a) * (eta2D M_z 0 1 j z * v (torus2Pt x z) (reducedZeroIdx N)) := by
    rw [cellCheck2D_def, ← mul_assoc, mul_comm (ε * σ_a), mul_assoc, double_integral_const_mul]
  have hf_pull :
      ε * cellCheck2D M_x M_z (fun xz ↦ f xz (reducedZeroIdx N)) i j =
        (3 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              ε * (eta2D M_z 0 1 j z * f (torus2Pt x z) (reducedZeroIdx N)) := by
    rw [cellCheck2D_def, ← mul_assoc, mul_comm ε, mul_assoc, double_integral_const_mul]
  have hreass : ∀ A B C D : ℝ, A - B + C + D = A + (-B + C) + D := fun _ _ _ _ ↦ by ring
  rw [hreass, ← neg_mul, hB1, hB3, hG2_pull, hf_pull, ← mul_add, ← mul_add,
    integral_isReduced2DPNSolution_weighted_zero hMx hMz i j hsol hv_cont hdx_cont hdz_cont
      (fun _ z ↦ eta2D M_z 0 1 j z) heta_c]

/-- Exact $(\xi_i \eta_j)$-moment rectangular projection of the $(0, 0)$ component of the 2D
reduced $P_N$ system over $K_{i,j} \subset [0, 1)^2$, retaining the two cross-flux volume
integrals. -/
theorem integral_isReduced2DPNSolution_xi_eta {M_x M_z N : ℕ}
    (hMx : 0 < M_x) (hMz : 0 < M_z) (i : Fin M_x) (j : Fin M_z)
    {ε σ_t σ_a : ℝ} {f v : T2 → ReducedModeIdx N → ℝ}
    (hsol : IsReduced2DPNSolution N ε (fun _ ↦ σ_t) (fun _ ↦ σ_a) f v)
    (hv_diff : ∀ xz q, DifferentiableAt ℝ (fun h : E2 ↦ v (xz + toUnitAddTorus h) q) 0)
    (hv_cont : ∀ q, Continuous (fun xz : T2 ↦ v xz q))
    (hdx_cont : ∀ q, Continuous (fun xz : T2 ↦ pn2DDerivX (fun p ↦ v p q) xz))
    (hdz_cont : ∀ q, Continuous (fun xz : T2 ↦ pn2DDerivZ (fun p ↦ v p q) xz)) :
    (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
        (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
          eta2D M_z 0 1 j z *
            (((reducedMatB1 N).mulVec (v (torus2Pt (xRight2D M_x 0 1 i) z))) (reducedZeroIdx N) +
              ((reducedMatB1 N).mulVec (v (torus2Pt (xLeft2D M_x 0 1 i) z))) (reducedZeroIdx N))) -
      (18 / (hxStep M_x 0 1 ^ 2 * hzStep M_z 0 1)) *
        (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
            eta2D M_z 0 1 j z * ((reducedMatB1 N).mulVec (v (torus2Pt x z))) (reducedZeroIdx N)) +
      (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
        (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          xi2D M_x 0 1 i x *
            (((reducedMatB3 N).mulVec (v (torus2Pt x (zRight2D M_z 0 1 j)))) (reducedZeroIdx N) +
              ((reducedMatB3 N).mulVec (v (torus2Pt x (zLeft2D M_z 0 1 j)))) (reducedZeroIdx N))) -
      (18 / (hxStep M_x 0 1 * hzStep M_z 0 1 ^ 2)) *
        (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
            xi2D M_x 0 1 i x * ((reducedMatB3 N).mulVec (v (torus2Pt x z))) (reducedZeroIdx N)) +
      ε * σ_a * cellTilde2D M_x M_z (fun xz ↦ v xz (reducedZeroIdx N)) i j =
    ε * cellTilde2D M_x M_z (fun xz ↦ f xz (reducedZeroIdx N)) i j := by
  have hx_le := xLeft2D_le_xRight2D hMx zero_lt_one i
  have hz_le := zLeft2D_le_zRight2D hMz zero_lt_one j
  have hhx : hxStep M_x 0 1 ≠ 0 := (hxStep_pos hMx zero_lt_one).ne'
  have hhz : hzStep M_z 0 1 ≠ 0 := (hzStep_pos hMz zero_lt_one).ne'
  have hxi_c : Continuous (fun r : ℝ × ℝ ↦ xi2D M_x 0 1 i r.1) :=
    (continuous_xi2D M_x 0 1 i).comp continuous_fst
  have heta_c : Continuous (fun r : ℝ × ℝ ↦ eta2D M_z 0 1 j r.2) :=
    (continuous_eta2D M_z 0 1 j).comp continuous_snd
  have hB1 :
      (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, eta2D M_z 0 1 j z *
            (((reducedMatB1 N).mulVec (v (torus2Pt (xRight2D M_x 0 1 i) z))) (reducedZeroIdx N) +
              ((reducedMatB1 N).mulVec (v (torus2Pt (xLeft2D M_x 0 1 i) z)))
                (reducedZeroIdx N))) -
        (18 / (hxStep M_x 0 1 ^ 2 * hzStep M_z 0 1)) *
          (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              eta2D M_z 0 1 j z * ((reducedMatB1 N).mulVec (v (torus2Pt x z)))
                (reducedZeroIdx N)) =
        (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              (xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) * ((reducedMatB1 N).mulVec
                (fun q ↦ pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) (reducedZeroIdx N)) := by
    have hfun1 : (fun z : ℝ ↦ eta2D M_z 0 1 j z *
          (((reducedMatB1 N).mulVec (v (torus2Pt (xRight2D M_x 0 1 i) z))) (reducedZeroIdx N) +
            ((reducedMatB1 N).mulVec (v (torus2Pt (xLeft2D M_x 0 1 i) z))) (reducedZeroIdx N))) =
        fun z : ℝ ↦ ∑ q : ReducedModeIdx N, reducedMatB1 N (reducedZeroIdx N) q *
          (eta2D M_z 0 1 j z * (v (torus2Pt (xRight2D M_x 0 1 i) z) q +
            v (torus2Pt (xLeft2D M_x 0 1 i) z) q)) := by
      ext z; simp only [Matrix.mulVec, dotProduct]
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    have hfun2 (x z : ℝ) : eta2D M_z 0 1 j z *
          ((reducedMatB1 N).mulVec (v (torus2Pt x z))) (reducedZeroIdx N) =
        ∑ q : ReducedModeIdx N, reducedMatB1 N (reducedZeroIdx N) q *
          (eta2D M_z 0 1 j z * v (torus2Pt x z) q) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hfun1, intervalIntegral.integral_finsetSum fun q _ ↦
      (by fun_prop : Continuous fun z ↦ reducedMatB1 N (reducedZeroIdx N) q *
        (eta2D M_z 0 1 j z * (v (torus2Pt (xRight2D M_x 0 1 i) z) q +
          v (torus2Pt (xLeft2D M_x 0 1 i) z) q))).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [show (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
            eta2D M_z 0 1 j z * ((reducedMatB1 N).mulVec (v (torus2Pt x z))) (reducedZeroIdx N)) =
        ∑ q : ReducedModeIdx N, reducedMatB1 N (reducedZeroIdx N) q *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              eta2D M_z 0 1 j z * v (torus2Pt x z) q by
      simp_rw [hfun2]
      rw [← sum_double_integral_eq Finset.univ hx_le hz_le _ fun q ↦
        continuous_const.mul (heta_c.mul (continuous_torus2Pt_apply (hv_cont q)))]
      simp_rw [double_integral_const_mul]]
    have hterm (q : ReducedModeIdx N) :
        (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) * (reducedMatB1 N (reducedZeroIdx N) q *
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, eta2D M_z 0 1 j z *
              (v (torus2Pt (xRight2D M_x 0 1 i) z) q + v (torus2Pt (xLeft2D M_x 0 1 i) z) q)) -
          (18 / (hxStep M_x 0 1 ^ 2 * hzStep M_z 0 1)) * (reducedMatB1 N (reducedZeroIdx N) q *
            ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                eta2D M_z 0 1 j z * v (torus2Pt x z) q) =
          (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
            ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                reducedMatB1 N (reducedZeroIdx N) q * ((xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) *
                  pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) := by
      have hibp (z : ℝ) :
          eta2D M_z 0 1 j z * (v (torus2Pt (xRight2D M_x 0 1 i) z) q +
              v (torus2Pt (xLeft2D M_x 0 1 i) z) q) =
            (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
                (xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) *
                  pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) +
              (2 / hxStep M_x 0 1) * ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
                eta2D M_z 0 1 j z * v (torus2Pt x z) q := by
        have hmul := congrArg (eta2D M_z 0 1 j z * ·)
          (ibp_xi2D_pn2DX hMx i (fun xz ↦ hv_diff xz q) (hdx_cont q) z)
        rw [mul_sub, ← intervalIntegral.integral_const_mul, mul_left_comm,
          ← intervalIntegral.integral_const_mul] at hmul
        have heq1 : (fun x : ℝ ↦ eta2D M_z 0 1 j z * (xi2D M_x 0 1 i x *
              pn2DDerivX (fun r ↦ v r q) (torus2Pt x z))) =
            fun x : ℝ ↦ (xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) *
              pn2DDerivX (fun r ↦ v r q) (torus2Pt x z) := by ext x; ring
        rw [heq1] at hmul; linarith
      have hsub1 :
          (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j, eta2D M_z 0 1 j z *
              (v (torus2Pt (xRight2D M_x 0 1 i) z) q + v (torus2Pt (xLeft2D M_x 0 1 i) z) q)) =
            (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                (xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) *
                  pn2DDerivX (fun r ↦ v r q) (torus2Pt x z)) +
              (2 / hxStep M_x 0 1) * ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
                ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                  eta2D M_z 0 1 j z * v (torus2Pt x z) q := by
        have hswap_dx : Continuous (fun r : ℝ × ℝ ↦
            (xi2D M_x 0 1 i r.2 * eta2D M_z 0 1 j r.1) *
              pn2DDerivX (fun s ↦ v s q) (torus2Pt r.2 r.1)) :=
          (((continuous_xi2D M_x 0 1 i).comp continuous_snd).mul
            ((continuous_eta2D M_z 0 1 j).comp continuous_fst)).mul
            ((continuous_torus2Pt_apply (hdx_cont q)).comp continuous_swap)
        have hswap_v : Continuous (fun r : ℝ × ℝ ↦
            eta2D M_z 0 1 j r.1 * v (torus2Pt r.2 r.1) q) :=
          ((continuous_eta2D M_z 0 1 j).comp continuous_fst).mul
            ((continuous_torus2Pt_apply (hv_cont q)).comp continuous_swap)
        simp_rw [hibp]
        rw [intervalIntegral.integral_add
          (intervalIntegrable_integral_of_continuous hz_le hx_le hswap_dx)
          ((intervalIntegrable_integral_of_continuous hz_le hx_le hswap_v).const_mul _),
          intervalIntegral.integral_const_mul,
          intervalIntegral_swap_of_continuous hz_le hx_le hswap_dx,
          intervalIntegral_swap_of_continuous hz_le hx_le hswap_v]
      rw [hsub1, ← double_integral_const_mul]
      field_simp [hhx, hhz]; ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_double_integral_eq Finset.univ hx_le hz_le _ fun q ↦
      continuous_const.mul ((hxi_c.mul heta_c).mul (continuous_torus2Pt_apply (hdx_cont q)))]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦
      intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hB3 :
      (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i, xi2D M_x 0 1 i x *
            (((reducedMatB3 N).mulVec (v (torus2Pt x (zRight2D M_z 0 1 j)))) (reducedZeroIdx N) +
              ((reducedMatB3 N).mulVec (v (torus2Pt x (zLeft2D M_z 0 1 j))))
                (reducedZeroIdx N))) -
        (18 / (hxStep M_x 0 1 * hzStep M_z 0 1 ^ 2)) *
          (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              xi2D M_x 0 1 i x * ((reducedMatB3 N).mulVec (v (torus2Pt x z)))
                (reducedZeroIdx N)) =
        (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              (xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) * ((reducedMatB3 N).mulVec
                (fun q ↦ pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) (reducedZeroIdx N)) := by
    have hfun1 : (fun x : ℝ ↦ xi2D M_x 0 1 i x *
          (((reducedMatB3 N).mulVec (v (torus2Pt x (zRight2D M_z 0 1 j)))) (reducedZeroIdx N) +
            ((reducedMatB3 N).mulVec (v (torus2Pt x (zLeft2D M_z 0 1 j)))) (reducedZeroIdx N))) =
        fun x : ℝ ↦ ∑ q : ReducedModeIdx N, reducedMatB3 N (reducedZeroIdx N) q *
          (xi2D M_x 0 1 i x * (v (torus2Pt x (zRight2D M_z 0 1 j)) q +
            v (torus2Pt x (zLeft2D M_z 0 1 j)) q)) := by
      ext x; simp only [Matrix.mulVec, dotProduct]
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    have hfun2 (x z : ℝ) : xi2D M_x 0 1 i x *
          ((reducedMatB3 N).mulVec (v (torus2Pt x z))) (reducedZeroIdx N) =
        ∑ q : ReducedModeIdx N, reducedMatB3 N (reducedZeroIdx N) q *
          (xi2D M_x 0 1 i x * v (torus2Pt x z) q) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    have h1_int : (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          xi2D M_x 0 1 i x *
            (((reducedMatB3 N).mulVec (v (torus2Pt x (zRight2D M_z 0 1 j)))) (reducedZeroIdx N) +
              ((reducedMatB3 N).mulVec (v (torus2Pt x (zLeft2D M_z 0 1 j))))
                (reducedZeroIdx N))) =
        ∑ q : ReducedModeIdx N, reducedMatB3 N (reducedZeroIdx N) q *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i, xi2D M_x 0 1 i x *
            (v (torus2Pt x (zRight2D M_z 0 1 j)) q +
              v (torus2Pt x (zLeft2D M_z 0 1 j)) q) := by
      rw [hfun1, intervalIntegral.integral_finsetSum fun q _ ↦
        (by fun_prop : Continuous fun x ↦ reducedMatB3 N (reducedZeroIdx N) q *
          (xi2D M_x 0 1 i x * (v (torus2Pt x (zRight2D M_z 0 1 j)) q +
            v (torus2Pt x (zLeft2D M_z 0 1 j)) q))).intervalIntegrable _ _]
      exact Finset.sum_congr rfl fun q _ ↦ intervalIntegral.integral_const_mul _ _
    have h2_int : (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
          ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
            xi2D M_x 0 1 i x * ((reducedMatB3 N).mulVec (v (torus2Pt x z))) (reducedZeroIdx N)) =
        ∑ q : ReducedModeIdx N, reducedMatB3 N (reducedZeroIdx N) q *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              xi2D M_x 0 1 i x * v (torus2Pt x z) q := by
      simp_rw [hfun2]
      rw [← sum_double_integral_eq Finset.univ hx_le hz_le _ fun q ↦
        continuous_const.mul (hxi_c.mul (continuous_torus2Pt_apply (hv_cont q)))]
      exact Finset.sum_congr rfl fun q _ ↦ (double_integral_const_mul _ _ _ _ _ _).symm
    rw [h1_int, h2_int]
    have hterm (q : ReducedModeIdx N) :
        (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) * (reducedMatB3 N (reducedZeroIdx N) q *
            ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i, xi2D M_x 0 1 i x *
              (v (torus2Pt x (zRight2D M_z 0 1 j)) q + v (torus2Pt x (zLeft2D M_z 0 1 j)) q)) -
          (18 / (hxStep M_x 0 1 * hzStep M_z 0 1 ^ 2)) * (reducedMatB3 N (reducedZeroIdx N) q *
            ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                xi2D M_x 0 1 i x * v (torus2Pt x z) q) =
          (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
            ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                reducedMatB3 N (reducedZeroIdx N) q * ((xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) *
                  pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) := by
      have hibp (x : ℝ) :
          xi2D M_x 0 1 i x * (v (torus2Pt x (zRight2D M_z 0 1 j)) q +
              v (torus2Pt x (zLeft2D M_z 0 1 j)) q) =
            (∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                (xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) *
                  pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) +
              (2 / hzStep M_z 0 1) * ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                xi2D M_x 0 1 i x * v (torus2Pt x z) q := by
        have hmul := congrArg (xi2D M_x 0 1 i x * ·)
          (ibp_eta2D_pn2DZ hMz j (fun xz ↦ hv_diff xz q) (hdz_cont q) x)
        rw [mul_sub, ← intervalIntegral.integral_const_mul, mul_left_comm,
          ← intervalIntegral.integral_const_mul] at hmul
        have heq1 : (fun z : ℝ ↦ xi2D M_x 0 1 i x * (eta2D M_z 0 1 j z *
              pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z))) =
            fun z : ℝ ↦ (xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) *
              pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z) := by ext z; ring
        rw [heq1] at hmul; linarith
      have hsub1 :
          (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i, xi2D M_x 0 1 i x *
              (v (torus2Pt x (zRight2D M_z 0 1 j)) q + v (torus2Pt x (zLeft2D M_z 0 1 j)) q)) =
            (∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
              ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                (xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) *
                  pn2DDerivZ (fun r ↦ v r q) (torus2Pt x z)) +
              (2 / hzStep M_z 0 1) * ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
                ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
                  xi2D M_x 0 1 i x * v (torus2Pt x z) q := by
        simp_rw [hibp]
        rw [intervalIntegral.integral_add
          (intervalIntegrable_integral_of_continuous hx_le hz_le
            ((hxi_c.mul heta_c).mul (continuous_torus2Pt_apply (hdz_cont q))))
          ((intervalIntegrable_integral_of_continuous hx_le hz_le
            (hxi_c.mul (continuous_torus2Pt_apply (hv_cont q)))).const_mul _),
          intervalIntegral.integral_const_mul]
      rw [hsub1, ← double_integral_const_mul]
      field_simp [hhx, hhz]; ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_double_integral_eq Finset.univ hx_le hz_le _ fun q ↦
      continuous_const.mul ((hxi_c.mul heta_c).mul (continuous_torus2Pt_apply (hdz_cont q)))]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦
      intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hG2_pull :
      ε * σ_a * cellTilde2D M_x M_z (fun xz ↦ v xz (reducedZeroIdx N)) i j =
        (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              (ε * σ_a) * ((xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) *
                v (torus2Pt x z) (reducedZeroIdx N)) := by
    rw [cellTilde2D_def, ← mul_assoc, mul_comm (ε * σ_a), mul_assoc, double_integral_const_mul]
  have hf_pull :
      ε * cellTilde2D M_x M_z (fun xz ↦ f xz (reducedZeroIdx N)) i j =
        (9 / (hxStep M_x 0 1 * hzStep M_z 0 1)) *
          ∫ x in xLeft2D M_x 0 1 i..xRight2D M_x 0 1 i,
            ∫ z in zLeft2D M_z 0 1 j..zRight2D M_z 0 1 j,
              ε * ((xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) *
                f (torus2Pt x z) (reducedZeroIdx N)) := by
    rw [cellTilde2D_def, ← mul_assoc, mul_comm ε, mul_assoc, double_integral_const_mul]
  have hreass :
      ∀ A B C D E : ℝ, A - B + C - D + E = (A - B) + (C - D) + E := fun _ _ _ _ _ ↦ by ring
  rw [hreass, hB1, hB3, hG2_pull, hf_pull, ← mul_add, ← mul_add,
    integral_isReduced2DPNSolution_weighted_zero hMx hMz i j hsol hv_cont hdx_cont hdz_cont
      (fun x z ↦ xi2D M_x 0 1 i x * eta2D M_z 0 1 j z) (hxi_c.mul heta_c)]


/-- Vanishing of the cross-flux volume integrals when the $(0, 0)$ fluxes are constant on
$K_{i,j} = I_i \times J_j$. -/
theorem crossFluxIntegral_eq_zero_of_const {M_x M_z : ℕ} {a b c d : ℝ}
    (hMz : 0 < M_z) (hcd : c < d) (hMx : 0 < M_x) (hab : a < b)
    (i : Fin M_x) (j : Fin M_z) (c1 c2 : ℝ) :
    (∫ _x in xLeft2D M_x a b i..xRight2D M_x a b i,
        ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j, eta2D M_z c d j z * c1) = 0 ∧
      (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
        ∫ _z in zLeft2D M_z c d j..zRight2D M_z c d j, xi2D M_x a b i x * c2) = 0 := by
  constructor
  · simp only [intervalIntegral.integral_mul_const, integral_eta2D_J hMz hcd, zero_mul,
      intervalIntegral.integral_zero]
  · simp_rw [intervalIntegral.integral_const, smul_eq_mul, zRight2D_sub_zLeft2D,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      integral_xi2D_I hMx hab, zero_mul, mul_zero]

/-- On any `Hybrid2DState`, the $(0, 0)$ entries of $\mathbf{B}^{(1)}\mathbf{u}^h$ and
$\mathbf{B}^{(3)}\mathbf{u}^h$ depend only on higher modes ($\ell = 1$, which are piecewise
constant), so both cross-flux volume integrals vanish identically. -/
theorem evalCell2D_crossFlux_eq_zero {M_x M_z N : ℕ} {a b c d : ℝ}
    (hMx : 0 < M_x) (hab : a < b) (hMz : 0 < M_z) (hcd : c < d)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) :
    (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
        ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          eta2D M_z c d j z *
            ((reducedMatB1 N).mulVec (evalCell2D a b c d u i j x z)) (reducedZeroIdx N)) = 0 ∧
      (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
        ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          xi2D M_x a b i x *
            ((reducedMatB3 N).mulVec (evalCell2D a b c d u i j x z)) (reducedZeroIdx N)) = 0 := by
  have hB1_const (x z : ℝ) :
      ((reducedMatB1 N).mulVec (evalCell2D a b c d u i j x z)) (reducedZeroIdx N) =
        ((reducedMatB1 N).mulVec (u.uBar i j)) (reducedZeroIdx N) := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q = reducedZeroIdx N
    · subst hq; simp [reducedMatB1_apply]
    · simp [evalCell2D_apply, hq]
  have hB3_const (x z : ℝ) :
      ((reducedMatB3 N).mulVec (evalCell2D a b c d u i j x z)) (reducedZeroIdx N) =
        ((reducedMatB3 N).mulVec (u.uBar i j)) (reducedZeroIdx N) := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q = reducedZeroIdx N
    · subst hq; simp [reducedMatB3_apply]
    · simp [evalCell2D_apply, hq]
  simp_rw [hB1_const, hB3_const]
  exact crossFluxIntegral_eq_zero_of_const hMz hcd hMx hab i j _ _

end Reduced2DPNProjections

end Papers.arxiv_2404_10159
