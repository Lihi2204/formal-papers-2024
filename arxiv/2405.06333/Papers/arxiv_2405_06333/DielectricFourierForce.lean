module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06333.DielectricReformulation
public import Papers.arxiv_2405_06333.RandomBatchEwald

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Section 3.4 (Part 1): Exact Dielectric Fourier and IBC Forces via Fréchet Differentiation

This module formalizes the exact electrostatic force formulas in Section 3.4 of
`arXiv:2405.06333v1` (`new.tex:697--715`):
1. Exact gradient $\nabla_{\bm{r}_i} \mathrm{Re}(\rho_{\bm{k}} \bar{\rho}_{\bm{k}}^M)$
   (Eq. 3.22 `\label{eq::rhorhoM}`, `new.tex:705--711`), proved genuinely via `HasGradientAt` in
   `hasGradientAt_rhorhoM`.
2. Dielectric IBC force $\bm{F}_{\mathrm{IBC}}^M(\bm{r}_i) = -\nabla_{\bm{r}_i} U_{\mathrm{IBC}}^M$
   (`hasGradientAt_dielectricIBCEnergy`) and exact dielectric Fourier force
   $\bm{F}_{\mathrm{Fourier}}^{\mathrm{c}}(\bm{r}_i)$ (Eq. 3.21 `\label{eq::52}`, `new.tex:702`),
   proved via termwise Fréchet differentiation (`hasGradientAt_dielectricMainEnergy`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory ProbabilityTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

/-! ### 1. Exact gradient Eq. (3.22) -/

/-- Explicit gradient expression $\nabla_{\bm{r}_i}[\rho_{\bm{k}} \bar{\rho}_{\bm{k}}^M]$ of
Eq. (3.22) (`\label{eq::rhorhoM}`, `new.tex:705--711`), where $\widehat{\bm{k}} =
(k_x, k_y, -k_z)$ is `reflectZ k`. -/
def rhorhoMGrad (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  (q i *
    (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
        (structureFactor k q r + dielectricStructureFactor k H γtop γbot M q r) +
      (∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) *
        structureFactor k q r).im) • k +
  (q i *
    ((∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
      ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
        (imageFactorMinus γtop γbot (m + 1) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) *
      structureFactor k q r).im) • reflectZ k

theorem rhorhoMGrad_def (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    rhorhoMGrad k H γtop γbot M q r i =
      (q i *
        (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
            (structureFactor k q r + dielectricStructureFactor k H γtop γbot M q r) +
          (∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
            ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
                Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
              (imageFactorMinus γtop γbot (m + 1) : ℂ) *
                Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) *
            structureFactor k q r).im) • k +
      (q i *
        ((∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
          ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) *
          structureFactor k q r).im) • reflectZ k := (rfl)

/-- Bilinear gradient product rule for $\bm{y} \mapsto \mathrm{Re}(f(\bm{y})
\overline{g(\bm{y})})$ on `EuclideanSpace ℝ (Fin 3)`. -/
private lemma hasGradientAt_re_mul_conj {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    {x gf gg : EuclideanSpace ℝ (Fin 3)}
    (hf_cont : DifferentiableAt ℝ (fun y ↦ (f y).re) x ∧ DifferentiableAt ℝ (fun y ↦ (f y).im) x)
    (hg_cont : DifferentiableAt ℝ (fun y ↦ (g y).re) x ∧ DifferentiableAt ℝ (fun y ↦ (g y).im) x)
    (hgf : HasGradientAt (fun y ↦ (f y * starRingEnd ℂ (g x)).re) gf x)
    (hgg : HasGradientAt (fun y ↦ (g y * starRingEnd ℂ (f x)).re) gg x) :
    HasGradientAt (fun y ↦ (f y * starRingEnd ℂ (g y)).re) (gf + gg) x := by
  let fre : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (f y).re
  let fim : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (f y).im
  let gre : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (g y).re
  let gim : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (g y).im
  have hdf_re := hf_cont.1.hasFDerivAt
  have hdf_im := hf_cont.2.hasFDerivAt
  have hdg_re := hg_cont.1.hasFDerivAt
  have hdg_im := hg_cont.2.hasFDerivAt
  have hprod := (hdf_re.mul hdg_re).add (hdf_im.mul hdg_im)
  have hlin1 := (hdf_re.mul_const (gre x)).add (hdf_im.mul_const (gim x))
  have hlin2 := (hdg_re.mul_const (fre x)).add (hdg_im.mul_const (fim x))
  have heq1 : (fun y ↦ (f y * starRingEnd ℂ (g x)).re) =
      fun y ↦ fre y * gre x + fim y * gim x := by
    ext y; simp [fre, fim, gre, gim, Complex.mul_re]
  have heq2 : (fun y ↦ (g y * starRingEnd ℂ (f x)).re) =
      fun y ↦ gre y * fre x + gim y * fim x := by
    ext y; simp [fre, fim, gre, gim, Complex.mul_re]
  have heq_tot : (fun y ↦ (f y * starRingEnd ℂ (g y)).re) =
      fun y ↦ fre y * gre y + fim y * gim y := by
    ext y; simp [fre, fim, gre, gim, Complex.mul_re]
  rw [hasGradientAt_iff_hasFDerivAt, heq1] at hgf
  rw [hasGradientAt_iff_hasFDerivAt, heq2] at hgg
  have hu1 := hgf.unique hlin1
  have hu2 := hgg.unique hlin2
  rw [hasGradientAt_iff_hasFDerivAt, heq_tot]
  refine hprod.congr_fderiv ?_
  ext v
  have hv1 := congrArg (fun L ↦ L v) hu1
  have hv2 := congrArg (fun L ↦ L v) hu2
  dsimp only [fre, fim, gre, gim] at hv1 hv2
  simp [InnerProductSpace.toDual_apply_apply] at hv1 hv2 ⊢
  linarith

/-- Inner product of $\bm{k}$ with $\bm{r}_{j+}^{(l)}$ and $\bm{r}_{j-}^{(l)}$ in terms of parity:
for even $l$, $\langle \bm{k}, \bm{r}_{j\pm}^{(l)} \rangle = \langle \bm{k}, \bm{r}_j \rangle + c$;
for odd $l$, $\langle \bm{k}, \bm{r}_{j\pm}^{(l)} \rangle = \langle \widehat{\bm{k}}, \bm{r}_j
\rangle + c$. -/
theorem inner_imagePos_parity (k y : EuclideanSpace ℝ (Fin 3)) (H : ℝ) (l : ℕ) :
    (Even l →
      ⟪k, imagePosPlus H y l⟫ = ⟪k, y⟫ + coordZ k * (2 * (((l + 1) / 2 : ℕ) : ℝ) * H) ∧
      ⟪k, imagePosMinus H y l⟫ = ⟪k, y⟫ + coordZ k * (-2 * ((l / 2 : ℕ) : ℝ) * H)) ∧
    (¬Even l →
      ⟪k, imagePosPlus H y l⟫ = ⟪reflectZ k, y⟫ + coordZ k * (2 * (((l + 1) / 2 : ℕ) : ℝ) * H) ∧
      ⟪k, imagePosMinus H y l⟫ = ⟪reflectZ k, y⟫ + coordZ k * (-2 * ((l / 2 : ℕ) : ℝ) * H)) := by
  refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
  · have hp : (-1 : ℝ) ^ l = 1 := he.neg_one_pow
    constructor
    · rw [inner_eq_coord, inner_eq_coord, coordX_imagePosPlus, coordY_imagePosPlus,
        coordZ_imagePosPlus, imageZPlus_def, hp]; ring
    · rw [inner_eq_coord, inner_eq_coord, coordX_imagePosMinus, coordY_imagePosMinus,
        coordZ_imagePosMinus, imageZMinus_def, hp]; ring
  · have hp : (-1 : ℝ) ^ l = -1 := (Nat.not_even_iff_odd.mp ho).neg_one_pow
    constructor
    · rw [inner_eq_coord, inner_eq_coord, coordX_imagePosPlus, coordY_imagePosPlus,
        coordZ_imagePosPlus, imageZPlus_def, hp, coordX_reflectZ, coordY_reflectZ,
        coordZ_reflectZ]
      ring
    · rw [inner_eq_coord, inner_eq_coord, coordX_imagePosMinus, coordY_imagePosMinus,
        coordZ_imagePosMinus, imageZMinus_def, hp, coordX_reflectZ, coordY_reflectZ,
        coordZ_reflectZ]
      ring

/-- **Exact Gradient Theorem for Eq. (3.22)** (`\label{eq::rhorhoM}`, `new.tex:705--711`):
for every wavevector $\bm{k} \in \mathbb{R}^3$, truncation level $M \in \mathbb{N}$, and particle
index $i$, the gradient of $\bm{r}_i \mapsto \mathrm{Re}(\rho_{\bm{k}} \bar{\rho}_{\bm{k}}^M)$
is given identically by `rhorhoMGrad k H γtop γbot M q r i`. -/
theorem hasGradientAt_rhorhoM (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    HasGradientAt
      (fun y ↦ (structureFactor k q (Function.update r i y) *
        dielectricStructureFactorConj k H γtop γbot M q (Function.update r i y)).re)
      (rhorhoMGrad k H γtop γbot M q r i) (r i) := by
  classical
  let f : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦ structureFactor k q (Function.update r i y)
  let g : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun y ↦ dielectricStructureFactor k H γtop γbot M q (Function.update r i y)
  have hfx : f (r i) = structureFactor k q r := by simp [f]
  have hgx : g (r i) = dielectricStructureFactor k H γtop γbot M q r := by simp [g]
  let f_rem : ℂ := ∑ j ∈ Finset.univ.erase i, (q j : ℂ) * Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ))
  have hf_eq : ∀ y, f y = (q i : ℂ) * Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) + f_rem := fun y ↦ by
    dsimp [f]
    rw [structureFactor_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  let g_rem : ℂ := ∑ j ∈ Finset.univ.erase i, (q j : ℂ) *
    (Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ)) +
      ∑ m ∈ Finset.range M,
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosPlus H (r j) (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosMinus H (r j) (m + 1)⟫ : ℂ))))
  have hg_eq : ∀ y, g y = (q i : ℂ) *
      (Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) +
        ∑ m ∈ Finset.range M,
          ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ)))) + g_rem := fun y ↦ by
    dsimp [g]
    rw [dielectricStructureFactor_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  -- 1. Gradient of `y ↦ (f y * conj (g (r i))).re`:
  have hgf : HasGradientAt (fun y ↦ (f y * starRingEnd ℂ (g (r i))).re)
      ((q i * (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * g (r i)).im) • k) (r i) := by
    have hpt : ∀ y, (f y * starRingEnd ℂ (g (r i))).re =
        q i * (Complex.exp (Complex.I * ((⟪k, y⟫ + 0 : ℝ) : ℂ)) * starRingEnd ℂ (g (r i))).re +
          (f_rem * starRingEnd ℂ (g (r i))).re := fun y ↦ by
      rw [hf_eq y, add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul]
      simp
    have hg0 := hasGradientAt_re_cexp_mul_conj k (r i) 0 (g (r i))
    rw [hasGradientAt_iff_hasFDerivAt] at hg0 ⊢
    have h1 := ((hg0.const_mul (q i)).add (hasFDerivAt_const (f_rem * starRingEnd ℂ (g (r i))).re
      (r i))).congr_of_eventuallyEq (Eventually.of_forall hpt)
    refine h1.congr_fderiv ?_
    rw [add_zero, ← (InnerProductSpace.toDual ℝ _).map_smul]
    congr 1
    simp only [add_zero, smul_smul]
  -- 2. Gradient of each layer `m` in `y ↦ (g y * conj (f (r i))).re`:
  let gl : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun m y ↦
    (((imageFactorPlus γtop γbot (m + 1) : ℂ) *
          Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) +
        (imageFactorMinus γtop γbot (m + 1) : ℂ) *
          Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ))) *
      starRingEnd ℂ (f (r i))).re
  let gl_grad : ℕ → EuclideanSpace ℝ (Fin 3) := fun m ↦
    let im_term := (((imageFactorPlus γtop γbot (m + 1) : ℂ) *
        Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
      (imageFactorMinus γtop γbot (m + 1) : ℂ) *
        Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ))) * f (r i)).im
    if Even (m + 1) then im_term • k else im_term • reflectZ k
  have hgl : ∀ m : ℕ, HasGradientAt (gl m) (gl_grad m) (r i) := fun m ↦ by
    have hpt : ∀ y, gl m y =
        imageFactorPlus γtop γbot (m + 1) *
            (Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) *
              starRingEnd ℂ (f (r i))).re +
          imageFactorMinus γtop γbot (m + 1) *
            (Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ)) *
              starRingEnd ℂ (f (r i))).re := fun y ↦ by
      dsimp [gl]
      rw [add_mul, Complex.add_re, mul_assoc, mul_assoc, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
    by_cases he : Even (m + 1)
    · have hp_in : ∀ y, ⟪k, imagePosPlus H y (m + 1)⟫ =
          ⟪k, y⟫ + coordZ k * (2 * (((m + 1 + 1) / 2 : ℕ) : ℝ) * H) :=
        fun y ↦ ((inner_imagePos_parity k y H (m + 1)).1 he).1
      have hm_in : ∀ y, ⟪k, imagePosMinus H y (m + 1)⟫ =
          ⟪k, y⟫ + coordZ k * (-2 * (((m + 1) / 2 : ℕ) : ℝ) * H) :=
        fun y ↦ ((inner_imagePos_parity k y H (m + 1)).1 he).2
      have gp := hasGradientAt_re_cexp_mul_conj k (r i)
        (coordZ k * (2 * (((m + 1 + 1) / 2 : ℕ) : ℝ) * H)) (f (r i))
      have gm := hasGradientAt_re_cexp_mul_conj k (r i)
        (coordZ k * (-2 * (((m + 1) / 2 : ℕ) : ℝ) * H)) (f (r i))
      rw [hasGradientAt_iff_hasFDerivAt] at gp gm ⊢
      have gp0 : HasFDerivAt
          (fun y ↦ (Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) *
            starRingEnd ℂ (f (r i))).re) _ (r i) :=
        gp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp only; rw [hp_in y])
      have gm0 : HasFDerivAt
          (fun y ↦ (Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ)) *
            starRingEnd ℂ (f (r i))).re) _ (r i) :=
        gm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp only; rw [hm_in y])
      have gp' := gp0.const_mul (imageFactorPlus γtop γbot (m + 1))
      have gm' := gm0.const_mul (imageFactorMinus γtop γbot (m + 1))
      have htot : HasFDerivAt (gl m) _ (r i) :=
        (gp'.add gm').congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; exact hpt y)
      refine htot.congr_fderiv ?_
      rw [← (InnerProductSpace.toDual ℝ _).map_smul, ← (InnerProductSpace.toDual ℝ _).map_smul,
        ← (InnerProductSpace.toDual ℝ _).map_add]
      congr 1
      dsimp [gl_grad]
      simp only [he, ↓reduceIte]
      rw [← hp_in (r i), ← hm_in (r i), add_mul, Complex.add_im, mul_assoc, mul_assoc,
        Complex.im_ofReal_mul, Complex.im_ofReal_mul, smul_smul, smul_smul, ← add_smul]
    · have hp_in : ∀ y, ⟪k, imagePosPlus H y (m + 1)⟫ =
          ⟪reflectZ k, y⟫ + coordZ k * (2 * (((m + 1 + 1) / 2 : ℕ) : ℝ) * H) :=
        fun y ↦ ((inner_imagePos_parity k y H (m + 1)).2 he).1
      have hm_in : ∀ y, ⟪k, imagePosMinus H y (m + 1)⟫ =
          ⟪reflectZ k, y⟫ + coordZ k * (-2 * (((m + 1) / 2 : ℕ) : ℝ) * H) :=
        fun y ↦ ((inner_imagePos_parity k y H (m + 1)).2 he).2
      have gp := hasGradientAt_re_cexp_mul_conj (reflectZ k) (r i)
        (coordZ k * (2 * (((m + 1 + 1) / 2 : ℕ) : ℝ) * H)) (f (r i))
      have gm := hasGradientAt_re_cexp_mul_conj (reflectZ k) (r i)
        (coordZ k * (-2 * (((m + 1) / 2 : ℕ) : ℝ) * H)) (f (r i))
      rw [hasGradientAt_iff_hasFDerivAt] at gp gm ⊢
      have gp0 : HasFDerivAt
          (fun y ↦ (Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) *
            starRingEnd ℂ (f (r i))).re) _ (r i) :=
        gp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp only; rw [hp_in y])
      have gm0 : HasFDerivAt
          (fun y ↦ (Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ)) *
            starRingEnd ℂ (f (r i))).re) _ (r i) :=
        gm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp only; rw [hm_in y])
      have gp' := gp0.const_mul (imageFactorPlus γtop γbot (m + 1))
      have gm' := gm0.const_mul (imageFactorMinus γtop γbot (m + 1))
      have htot : HasFDerivAt (gl m) _ (r i) :=
        (gp'.add gm').congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; exact hpt y)
      refine htot.congr_fderiv ?_
      rw [← (InnerProductSpace.toDual ℝ _).map_smul, ← (InnerProductSpace.toDual ℝ _).map_smul,
        ← (InnerProductSpace.toDual ℝ _).map_add]
      congr 1
      dsimp [gl_grad]
      simp only [he, ↓reduceIte]
      rw [← hp_in (r i), ← hm_in (r i), add_mul, Complex.add_im, mul_assoc, mul_assoc,
        Complex.im_ofReal_mul, Complex.im_ofReal_mul, smul_smul, smul_smul, ← add_smul]
  have hgl_sum : ∀ s : Finset ℕ,
      HasGradientAt (fun y ↦ ∑ m ∈ s, gl m y) (∑ m ∈ s, gl_grad m) (r i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using (hasGradientAt_const (c := (0 : ℝ)) (x := r i))
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [hasGradientAt_iff_hasFDerivAt] at ih ⊢
        have hm := hgl a
        rw [hasGradientAt_iff_hasFDerivAt] at hm
        refine (hm.add ih).congr_fderiv ?_
        rw [← (InnerProductSpace.toDual ℝ _).map_add]
  have hgg : HasGradientAt (fun y ↦ (g y * starRingEnd ℂ (f (r i))).re)
      ((q i) • (((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * f (r i)).im) • k +
        ∑ m ∈ Finset.range M, gl_grad m)) (r i) := by
    have hpt : ∀ y, (g y * starRingEnd ℂ (f (r i))).re =
        q i * ((Complex.exp (Complex.I * ((⟪k, y⟫ + 0 : ℝ) : ℂ)) * starRingEnd ℂ (f (r i))).re +
          ∑ m ∈ Finset.range M, gl m y) +
        (g_rem * starRingEnd ℂ (f (r i))).re := fun y ↦ by
      rw [hg_eq y, add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul, add_mul,
        Complex.add_re, Finset.sum_mul, Complex.re_sum]
      simp [gl]
    have hg0 := hasGradientAt_re_cexp_mul_conj k (r i) 0 (f (r i))
    have hgs := hgl_sum (Finset.range M)
    rw [hasGradientAt_iff_hasFDerivAt] at hg0 hgs ⊢
    have h1 := (((hg0.add hgs).const_mul (q i)).add
      (hasFDerivAt_const (g_rem * starRingEnd ℂ (f (r i))).re (r i))).congr_of_eventuallyEq
      (Eventually.of_forall hpt)
    refine h1.congr_fderiv ?_
    rw [add_zero, ← (InnerProductSpace.toDual ℝ _).map_add,
      ← (InnerProductSpace.toDual ℝ _).map_smul]
    congr 2
    simp only [add_zero]
  -- Differentiability of `f` and `g` real/imag parts:
  have hlin_diff : ∀ (w : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      DifferentiableAt ℝ (fun y ↦ ⟪w, y⟫ + c) (r i) := fun w c ↦ by
    have hd : DifferentiableAt ℝ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) w) (r i) :=
      ContinuousLinearMap.differentiableAt _
    exact hd.add (differentiableAt_const c)
  have hcexp_diff : ∀ (w : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      DifferentiableAt ℝ (fun y ↦ (Complex.exp (Complex.I * ((⟪w, y⟫ + c : ℝ) : ℂ))).re) (r i) ∧
        DifferentiableAt ℝ (fun y ↦ (Complex.exp (Complex.I * ((⟪w, y⟫ + c : ℝ) : ℂ))).im) (r i) :=
    fun w c ↦ by
      have hre : (fun y ↦ (Complex.exp (Complex.I * ((⟪w, y⟫ + c : ℝ) : ℂ))).re) =
          fun y ↦ Real.cos (⟪w, y⟫ + c) := by
        ext y
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have him : (fun y ↦ (Complex.exp (Complex.I * ((⟪w, y⟫ + c : ℝ) : ℂ))).im) =
          fun y ↦ Real.sin (⟪w, y⟫ + c) := by
        ext y
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, zero_mul, add_zero]
      rw [hre, him]
      exact ⟨Real.differentiable_cos.differentiableAt.comp _ (hlin_diff w c),
        Real.differentiable_sin.differentiableAt.comp _ (hlin_diff w c)⟩
  have hf_diff : DifferentiableAt ℝ (fun y ↦ (f y).re) (r i) ∧
      DifferentiableAt ℝ (fun y ↦ (f y).im) (r i) := by
    have hre : (fun y ↦ (f y).re) = fun y ↦
        q i * (Complex.exp (Complex.I * ((⟪k, y⟫ + 0 : ℝ) : ℂ))).re + f_rem.re := by
      ext y; rw [hf_eq y, Complex.add_re, Complex.re_ofReal_mul]; simp
    have him : (fun y ↦ (f y).im) = fun y ↦
        q i * (Complex.exp (Complex.I * ((⟪k, y⟫ + 0 : ℝ) : ℂ))).im + f_rem.im := by
      ext y; rw [hf_eq y, Complex.add_im, Complex.im_ofReal_mul]; simp
    rw [hre, him]
    exact ⟨((hcexp_diff k 0).1.const_mul _).add (differentiableAt_const _),
      ((hcexp_diff k 0).2.const_mul _).add (differentiableAt_const _)⟩
  have hg_diff : DifferentiableAt ℝ (fun y ↦ (g y).re) (r i) ∧
      DifferentiableAt ℝ (fun y ↦ (g y).im) (r i) := by
    have hlayer_diff : ∀ m : ℕ,
        DifferentiableAt ℝ (fun y ↦
          ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ))).re) (r i) ∧
        DifferentiableAt ℝ (fun y ↦
          ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ))).im) (r i) :=
      fun m ↦ by
        by_cases he : Even (m + 1)
        · have hp_in : ∀ y, ⟪k, imagePosPlus H y (m + 1)⟫ =
              ⟪k, y⟫ + coordZ k * (2 * (((m + 1 + 1) / 2 : ℕ) : ℝ) * H) :=
            fun y ↦ ((inner_imagePos_parity k y H (m + 1)).1 he).1
          have hm_in : ∀ y, ⟪k, imagePosMinus H y (m + 1)⟫ =
              ⟪k, y⟫ + coordZ k * (-2 * (((m + 1) / 2 : ℕ) : ℝ) * H) :=
            fun y ↦ ((inner_imagePos_parity k y H (m + 1)).1 he).2
          simp_rw [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
            hp_in, hm_in]
          exact ⟨((hcexp_diff k _).1.const_mul _).add ((hcexp_diff k _).1.const_mul _),
            ((hcexp_diff k _).2.const_mul _).add ((hcexp_diff k _).2.const_mul _)⟩
        · have hp_in : ∀ y, ⟪k, imagePosPlus H y (m + 1)⟫ =
              ⟪reflectZ k, y⟫ + coordZ k * (2 * (((m + 1 + 1) / 2 : ℕ) : ℝ) * H) :=
            fun y ↦ ((inner_imagePos_parity k y H (m + 1)).2 he).1
          have hm_in : ∀ y, ⟪k, imagePosMinus H y (m + 1)⟫ =
              ⟪reflectZ k, y⟫ + coordZ k * (-2 * (((m + 1) / 2 : ℕ) : ℝ) * H) :=
            fun y ↦ ((inner_imagePos_parity k y H (m + 1)).2 he).2
          simp_rw [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
            hp_in, hm_in]
          exact ⟨((hcexp_diff (reflectZ k) _).1.const_mul _).add
              ((hcexp_diff (reflectZ k) _).1.const_mul _),
            ((hcexp_diff (reflectZ k) _).2.const_mul _).add
              ((hcexp_diff (reflectZ k) _).2.const_mul _)⟩
    have hsum_re : DifferentiableAt ℝ (fun y ↦
        ∑ m ∈ Finset.range M, ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ))).re) (r i) := by
      have h : ∀ s : Finset ℕ, DifferentiableAt ℝ (fun y ↦
          ∑ m ∈ s, ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ))).re) (r i) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]; exact (hlayer_diff a).1.add ih
      exact h (Finset.range M)
    have hsum_im : DifferentiableAt ℝ (fun y ↦
        ∑ m ∈ Finset.range M, ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ))).im) (r i) := by
      have h : ∀ s : Finset ℕ, DifferentiableAt ℝ (fun y ↦
          ∑ m ∈ s, ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ))).im) (r i) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]; exact (hlayer_diff a).2.add ih
      exact h (Finset.range M)
    have hre : (fun y ↦ (g y).re) = fun y ↦
        q i * ((Complex.exp (Complex.I * ((⟪k, y⟫ + 0 : ℝ) : ℂ))).re +
          ∑ m ∈ Finset.range M, ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ))).re) + g_rem.re := by
      ext y; rw [hg_eq y, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re, Complex.re_sum]
      simp
    have him : (fun y ↦ (g y).im) = fun y ↦
        q i * ((Complex.exp (Complex.I * ((⟪k, y⟫ + 0 : ℝ) : ℂ))).im +
          ∑ m ∈ Finset.range M, ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosPlus H y (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosMinus H y (m + 1)⟫ : ℂ))).im) + g_rem.im := by
      ext y; rw [hg_eq y, Complex.add_im, Complex.im_ofReal_mul, Complex.add_im, Complex.im_sum]
      simp
    rw [hre, him]
    exact ⟨(((hcexp_diff k 0).1.add hsum_re).const_mul _).add (differentiableAt_const _),
      (((hcexp_diff k 0).2.add hsum_im).const_mul _).add (differentiableAt_const _)⟩
  -- Assemble via `hasGradientAt_re_mul_conj` and match `rhorhoMGrad`:
  have hprod_grad := hasGradientAt_re_mul_conj hf_diff hg_diff hgf hgg
  have hvec_eq :
      ((q i * (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * g (r i)).im) • k) +
        ((q i) • (((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * f (r i)).im) • k +
          ∑ m ∈ Finset.range M, gl_grad m)) =
      rhorhoMGrad k H γtop γbot M q r i := by
    have hsplit_m : (∑ m ∈ Finset.range M, gl_grad m) =
        (∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)), gl_grad m) +
          ∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)), gl_grad m :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun m ↦ Even (m + 1)) gl_grad).symm
    have heven_eq : (∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)), gl_grad m) =
        (((∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
          ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) *
          f (r i)).im) • k := by
      rw [Finset.sum_mul, Complex.im_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      dsimp [gl_grad]
      simp only [(Finset.mem_filter.mp hm).2, ↓reduceIte]
    have hodd_eq : (∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)), gl_grad m) =
        (((∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
          ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) *
          f (r i)).im) • reflectZ k := by
      rw [Finset.sum_mul, Complex.im_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      dsimp [gl_grad]
      simp only [(Finset.mem_filter.mp hm).2, ↓reduceIte]
    rw [hsplit_m, heven_eq, hodd_eq, hfx, hgx, rhorhoMGrad_def]
    simp only [smul_add, smul_smul, ← add_assoc, ← add_smul, mul_add, Complex.add_im]
    congr 2; ring
  rw [← hvec_eq]
  exact hprod_grad.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    dsimp [f, g]; rw [dielectricStructureFactorConj_def])

/-! ### 2. Dielectric IBC force and total Fourier force Eq. (3.21) -/

/-- Dielectric infinite boundary correction force $\bm{F}_{\mathrm{IBC}}^M(\bm{r}_i) =
-\nabla_{\bm{r}_i} U_{\mathrm{IBC}}^M$ (`new.tex:702`). -/
def dielectricIBCForce (Lx Ly Lz H γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  let D0 : ℝ := ∑ j, q j * coordZ (r j)
  let DM : ℝ := ∑ j, q j *
    (coordZ (r j) +
      ∑ m ∈ Finset.range M,
        (imageFactorPlus γtop γbot (m + 1) * imageZPlus H (coordZ (r j)) (m + 1) +
          imageFactorMinus γtop γbot (m + 1) * imageZMinus H (coordZ (r j)) (m + 1)))
  let cM : ℝ := 1 + ∑ m ∈ Finset.range M,
    (-1 : ℝ) ^ (m + 1) * (imageFactorPlus γtop γbot (m + 1) + imageFactorMinus γtop γbot (m + 1))
  vec3 0 0 (-(2 * π * q i / (Lx * Ly * Lz)) * (DM + cM * D0))

theorem dielectricIBCForce_def (Lx Ly Lz H γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    dielectricIBCForce Lx Ly Lz H γtop γbot M q r i =
      let D0 : ℝ := ∑ j, q j * coordZ (r j)
      let DM : ℝ := ∑ j, q j *
        (coordZ (r j) +
          ∑ m ∈ Finset.range M,
            (imageFactorPlus γtop γbot (m + 1) * imageZPlus H (coordZ (r j)) (m + 1) +
              imageFactorMinus γtop γbot (m + 1) * imageZMinus H (coordZ (r j)) (m + 1)))
      let cM : ℝ := 1 + ∑ m ∈ Finset.range M,
        (-1 : ℝ) ^ (m + 1) *
          (imageFactorPlus γtop γbot (m + 1) + imageFactorMinus γtop γbot (m + 1))
      vec3 0 0 (-(2 * π * q i / (Lx * Ly * Lz)) * (DM + cM * D0)) := (rfl)

/-- Proof that $\bm{F}_{\mathrm{IBC}}^M(\bm{r}_i) = -\nabla_{\bm{r}_i} U_{\mathrm{IBC}}^M$. -/
theorem hasGradientAt_dielectricIBCEnergy (Lx Ly Lz H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    HasGradientAt
      (fun y ↦ dielectricIBCEnergy Lx Ly Lz H γtop γbot M q (Function.update r i y))
      (-dielectricIBCForce Lx Ly Lz H γtop γbot M q r i) (r i) := by
  classical
  let ez : EuclideanSpace ℝ (Fin 3) := vec3 0 0 1
  let D0_rem : ℝ := ∑ j ∈ Finset.univ.erase i, q j * coordZ (r j)
  let DM_rem : ℝ := ∑ j ∈ Finset.univ.erase i, q j *
    (coordZ (r j) +
      ∑ m ∈ Finset.range M,
        (imageFactorPlus γtop γbot (m + 1) * imageZPlus H (coordZ (r j)) (m + 1) +
          imageFactorMinus γtop γbot (m + 1) * imageZMinus H (coordZ (r j)) (m + 1)))
  let cM : ℝ := 1 + ∑ m ∈ Finset.range M,
    (-1 : ℝ) ^ (m + 1) * (imageFactorPlus γtop γbot (m + 1) + imageFactorMinus γtop γbot (m + 1))
  let dM : ℝ := ∑ m ∈ Finset.range M,
    (imageFactorPlus γtop γbot (m + 1) * (2 * (((m + 1 + 1) / 2 : ℕ) : ℝ) * H) +
      imageFactorMinus γtop γbot (m + 1) * (-2 * (((m + 1) / 2 : ℕ) : ℝ) * H))
  let A : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ q i * ⟪ez, y⟫ + D0_rem
  let B : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ q i * (cM * ⟪ez, y⟫ + dM) + DM_rem
  have hcz_ez : ∀ y, coordZ y = ⟪ez, y⟫ := fun y ↦ by rw [inner_eq_coord]; simp [ez]
  have hA_eq : ∀ y, (∑ j, q j * coordZ (Function.update r i y j)) = A y := fun y ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    dsimp [A, D0_rem]
    congr 1
    · simp [hcz_ez]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hB_eq : ∀ y, (∑ j, q j *
      (coordZ (Function.update r i y j) +
        ∑ m ∈ Finset.range M,
          (imageFactorPlus γtop γbot (m + 1) *
              imageZPlus H (coordZ (Function.update r i y j)) (m + 1) +
            imageFactorMinus γtop γbot (m + 1) *
              imageZMinus H (coordZ (Function.update r i y j)) (m + 1)))) = B y := fun y ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    dsimp [B, DM_rem, cM, dM]
    congr 1
    · simp only [Function.update_self, hcz_ez]
      congr 1
      have hlin_z : ∀ z : ℝ,
          z + ∑ m ∈ Finset.range M,
            (imageFactorPlus γtop γbot (m + 1) * imageZPlus H z (m + 1) +
              imageFactorMinus γtop γbot (m + 1) * imageZMinus H z (m + 1)) =
          (1 + ∑ m ∈ Finset.range M, (-1 : ℝ) ^ (m + 1) *
              (imageFactorPlus γtop γbot (m + 1) + imageFactorMinus γtop γbot (m + 1))) * z +
            ∑ m ∈ Finset.range M,
              (imageFactorPlus γtop γbot (m + 1) * (2 * (((m + 1 + 1) / 2 : ℕ) : ℝ) * H) +
                imageFactorMinus γtop γbot (m + 1) * (-2 * (((m + 1) / 2 : ℕ) : ℝ) * H)) :=
        fun z ↦ by
          rw [add_mul, one_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [imageZPlus_def, imageZMinus_def]; ring
      exact hlin_z ⟪ez, y⟫
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hibc_eq : ∀ y, dielectricIBCEnergy Lx Ly Lz H γtop γbot M q (Function.update r i y) =
      (2 * π / (Lx * Ly * Lz)) * (A y * B y) := fun y ↦ by
    rw [dielectricIBCEnergy_def, hA_eq y, hB_eq y, mul_assoc]
  have hez_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪ez, y⟫)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) ez) (r i) :=
    ContinuousLinearMap.hasFDerivAt (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) ez)
  have hA_fd : HasFDerivAt A ((q i) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) ez)
      (r i) := (hez_fd.const_mul (q i)).add_const D0_rem
  have hB_fd : HasFDerivAt B
      ((q i * cM) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) ez) (r i) := by
    have h1 := ((hez_fd.const_mul cM).add_const dM).const_mul (q i)
    have h2 := h1.add_const DM_rem
    refine h2.congr_fderiv ?_
    rw [smul_smul]
  have hAB_fd : HasFDerivAt
      (fun y ↦ dielectricIBCEnergy Lx Ly Lz H γtop γbot M q (Function.update r i y)) _ (r i) :=
    ((hA_fd.mul hB_fd).const_mul (2 * π / (Lx * Ly * Lz))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply]; exact hibc_eq y)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hAB_fd.congr_fderiv ?_
  have hAri : A (r i) = ∑ j, q j * coordZ (r j) := by simpa using (hA_eq (r i)).symm
  have hBri : B (r i) = ∑ j, q j *
      (coordZ (r j) +
        ∑ m ∈ Finset.range M,
          (imageFactorPlus γtop γbot (m + 1) * imageZPlus H (coordZ (r j)) (m + 1) +
            imageFactorMinus γtop γbot (m + 1) * imageZMinus H (coordZ (r j)) (m + 1))) := by
    simpa using (hB_eq (r i)).symm
  ext v
  rw [dielectricIBCForce_def]
  dsimp only
  simp [InnerProductSpace.toDual_apply_apply, inner_eq_coord, ez, hAri, hBri]
  ring

/-- Dielectric long-range Fourier force $\bm{F}_{\mathrm{Fourier}}^{\mathrm{c}}(\bm{r}_i)$
(Eq. 3.21 `\label{eq::52}`, `new.tex:702`). -/
def dielectricFourierForce (Lx Ly Lz H α γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  -(2 * π / (Lx * Ly * Lz)) •
      (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
        let k := recipVec3D Lx Ly Lz n.1
        (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2) •
          rhorhoMGrad k H γtop γbot M q r i) +
    dielectricIBCForce Lx Ly Lz H γtop γbot M q r i

theorem dielectricFourierForce_def (Lx Ly Lz H α γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    dielectricFourierForce Lx Ly Lz H α γtop γbot M q r i =
      -(2 * π / (Lx * Ly * Lz)) •
          (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
            let k := recipVec3D Lx Ly Lz n.1
            (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2) •
              rhorhoMGrad k H γtop γbot M q r i) +
        dielectricIBCForce Lx Ly Lz H γtop γbot M q r i := (rfl)

/-- Uniform norm bound on `rhorhoMGrad` across all particle positions `r`. -/
theorem norm_rhorhoMGrad_le (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    ‖rhorhoMGrad k H γtop γbot M q r i‖ ≤
      2 * |q i| * (∑ j, |q j|) *
        (1 + ∑ m ∈ Finset.range M,
          (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|)) *
        ‖k‖ := by
  let C_img := ∑ m ∈ Finset.range M,
    (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|)
  let Q1 := ∑ j, |q j|
  have hsf_le : ‖structureFactor k q r‖ ≤ Q1 := norm_structureFactor_le k q r
  have hdsf_le : ‖dielectricStructureFactor k H γtop γbot M q r‖ ≤ Q1 * (1 + C_img) := by
    rw [dielectricStructureFactor_eq_layers]
    refine (norm_add_le _ _).trans ?_
    have hlayers : ‖∑ m ∈ Finset.range M,
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            structureFactor k q (fun j ↦ imagePosPlus H (r j) (m + 1)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            structureFactor k q (fun j ↦ imagePosMinus H (r j) (m + 1)))‖ ≤ Q1 * C_img := by
      dsimp [C_img]
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_comm Q1, add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (norm_structureFactor_le _ _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_structureFactor_le _ _ _) (abs_nonneg _))
    linarith
  have hce_unit : ∀ v : EuclideanSpace ℝ (Fin 3),
      ‖Complex.exp (-Complex.I * (⟪k, v⟫ : ℂ))‖ = 1 := fun v ↦ by
    have : -Complex.I * (⟪k, v⟫ : ℂ) = ((-⟪k, v⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hsub_norm : ∀ p : ℕ → Prop, [DecidablePred p] →
      ‖∑ m ∈ (Finset.range M).filter p,
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))‖ ≤
      ∑ m ∈ (Finset.range M).filter p,
        (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) :=
    fun p _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hce_unit, hce_unit, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs])
  rw [rhorhoMGrad_def]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_reflectZ, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  have b_even : |(Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
        (structureFactor k q r + dielectricStructureFactor k H γtop γbot M q r) +
      (∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) *
        structureFactor k q r).im| ≤
      Q1 * (2 + C_img) + Q1 * ∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
        (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) := by
    refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, hce_unit, one_mul, norm_mul]
    have h1 : ‖structureFactor k q r + dielectricStructureFactor k H γtop γbot M q r‖ ≤
        Q1 * (2 + C_img) := by
      have hid : Q1 * (2 + C_img) = Q1 + Q1 * (1 + C_img) := by ring
      linarith [(norm_add_le (structureFactor k q r)
        (dielectricStructureFactor k H γtop γbot M q r)).trans (add_le_add hsf_le hdsf_le), hid]
    have h2 : ‖∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))‖ *
        ‖structureFactor k q r‖ ≤
        Q1 * (∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
          (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|)) := by
      rw [mul_comm Q1]
      exact mul_le_mul (hsub_norm _) hsf_le (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
    exact add_le_add h1 h2
  have b_odd : |((∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
      ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r i) (m + 1)⟫ : ℂ)) +
        (imageFactorMinus γtop γbot (m + 1) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r i) (m + 1)⟫ : ℂ)))) *
      structureFactor k q r).im| ≤
      Q1 * ∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
        (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, mul_comm Q1]
    exact mul_le_mul (hsub_norm _) hsf_le (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hpart' : (∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
        (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|)) +
      (∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
        (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|)) =
      C_img :=
    Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun m ↦ Even (m + 1))
      (fun m ↦ |imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|)
  calc
    |q i| * _ * ‖k‖ + |q i| * _ * ‖k‖
        ≤ |q i| * (Q1 * (2 + C_img) + Q1 * ∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
            (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|)) * ‖k‖ +
          |q i| * (Q1 * ∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
            (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|)) *
            ‖k‖ := by gcongr
    _ = |q i| * Q1 * (2 + (
          (∑ m ∈ (Finset.range M).filter (fun m ↦ Even (m + 1)),
              (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|)) +
            (∑ m ∈ (Finset.range M).filter (fun m ↦ ¬Even (m + 1)),
              (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|))) +
          C_img) * ‖k‖ := by ring
    _ = 2 * |q i| * Q1 * (1 + C_img) * ‖k‖ := by rw [hpart']; ring

/-- Termwise Fréchet differentiability proving that `dielectricFourierForce` Eq. (3.21)
(`\label{eq::52}`, `new.tex:702`) is the exact negative gradient of the truncated dielectric 3D
reciprocal + IBC energy. -/
theorem hasGradientAt_dielectricMainEnergy {Lx Ly Lz H α γtop γbot : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hα : 0 < α) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    HasGradientAt
      (fun y ↦
        (2 * π / (Lx * Ly * Lz)) *
          (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
            let k := recipVec3D Lx Ly Lz n.1
            Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
              (structureFactor k q (Function.update r i y) *
                dielectricStructureFactorConj k H γtop γbot M q (Function.update r i y)).re) -
        (α / √π) * (∑ j, q j ^ 2) +
        dielectricIBCEnergy Lx Ly Lz H γtop γbot M q (Function.update r i y))
      (-dielectricFourierForce Lx Ly Lz H α γtop γbot M q r i) (r i) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let fn : {n : ℤ × ℤ × ℤ // n ≠ 0} → E3 → ℝ := fun n y ↦
    let k := recipVec3D Lx Ly Lz n.1
    Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
      (structureFactor k q (Function.update r i y) *
        dielectricStructureFactorConj k H γtop γbot M q (Function.update r i y)).re
  let gn : {n : ℤ × ℤ × ℤ // n ≠ 0} → E3 → E3 := fun n y ↦
    let k := recipVec3D Lx Ly Lz n.1
    (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2) •
      rhorhoMGrad k H γtop γbot M q (Function.update r i y) i
  let C_img := 1 + ∑ m ∈ Finset.range M,
    (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|)
  let Q1 := ∑ j, |q j|
  let un : {n : ℤ × ℤ × ℤ // n ≠ 0} → ℝ := fun n ↦
    let k := recipVec3D Lx Ly Lz n.1
    2 * |q i| * Q1 * C_img * (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖)
  have hun : Summable un := by
    let Lmax := max Lx (max Ly Lz)
    have hLmax : 0 < Lmax := lt_max_of_lt_left hLx
    have hs_dom := (summable_rbeNormConst hLx hLy hLz hα).mul_left
      (2 * |q i| * Q1 * C_img * (Lmax / (2 * π)))
    refine hs_dom.of_nonneg_of_le (fun _ ↦ by dsimp [un, Q1, C_img]; positivity) fun n ↦ ?_
    dsimp [un]
    let k := recipVec3D Lx Ly Lz n.1
    have hk_ge : 2 * π / Lmax ≤ ‖k‖ := two_pi_div_max_le_recipVec3D_norm hLx hLy hLz n.2
    have hinv_le : Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ≤
        (Lmax / (2 * π)) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) := by
      calc
        Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖
            ≤ Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / (2 * π / Lmax) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hk_ge
        _ = (Lmax / (2 * π)) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) := by field_simp
    have hC_nn : 0 ≤ 2 * |q i| * Q1 * C_img := by dsimp [Q1, C_img]; positivity
    calc
      2 * |q i| * Q1 * C_img * (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖)
          ≤ 2 * |q i| * Q1 * C_img * ((Lmax / (2 * π)) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2))) :=
            mul_le_mul_of_nonneg_left hinv_le hC_nn
      _ = _ := by ring
  have hfn_fderiv : ∀ n y, HasFDerivAt (fn n) (InnerProductSpace.toDual ℝ E3 (gn n y)) y :=
    fun n y ↦ by
      let r' := Function.update r i y
      have hupd : ∀ z, Function.update r' i z = Function.update r i z := fun z ↦ by simp [r']
      have hy_eq : r' i = y := Function.update_self i y r
      have hg := hasGradientAt_rhorhoM (recipVec3D Lx Ly Lz n.1) H γtop γbot M q r' i
      simp only [hupd, hy_eq] at hg
      rw [hasGradientAt_iff_hasFDerivAt] at hg
      have hm := hg.const_mul (Real.exp (-‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2)) /
        ‖recipVec3D Lx Ly Lz n.1‖ ^ 2)
      refine hm.congr_fderiv ?_
      rw [← (InnerProductSpace.toDual ℝ E3).map_smul]
  have hgn_norm : ∀ n y, ‖InnerProductSpace.toDual ℝ E3 (gn n y)‖ ≤ un n := fun n y ↦ by
    rw [LinearIsometryEquiv.norm_map]
    dsimp [gn, un]
    let k := recipVec3D Lx Ly Lz n.1
    have hk_ne : ‖k‖ ≠ 0 := (recipVec3D_norm_pos hLx hLy hLz n.2).ne'
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hbd := norm_rhorhoMGrad_le k H γtop γbot M q (Function.update r i y) i
    calc
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * _
          ≤ Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * (2 * |q i| * Q1 * C_img * ‖k‖) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 2 * |q i| * Q1 * C_img * (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖) := by
            field_simp [hk_ne]
  have hfn0 : Summable (fun n ↦ fn n (r i)) := by
    have hs_dom := (summable_exp_neg_sq_recipVec3D_div_sq hLx hLy hLz
      (show 0 < 1 / (4 * α ^ 2) by positivity)).mul_left (Q1 ^ 2 * C_img)
    refine Summable.of_abs (hs_dom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
    dsimp [fn]
    rw [Function.update_eq_self]
    let k := recipVec3D Lx Ly Lz n.1
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hre_bd : |(structureFactor k q r *
        dielectricStructureFactorConj k H γtop γbot M q r).re| ≤ Q1 ^ 2 * C_img := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, dielectricStructureFactorConj_def, RCLike.norm_conj,
        dielectricStructureFactor_eq_layers]
      have hdsf : ‖structureFactor k q r + ∑ m ∈ Finset.range M,
          ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              structureFactor k q (fun j ↦ imagePosPlus H (r j) (m + 1)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              structureFactor k q (fun j ↦ imagePosMinus H (r j) (m + 1)))‖ ≤ Q1 * C_img := by
        refine (norm_add_le _ _).trans ?_
        have h1 := norm_structureFactor_le k q r
        have h2 : ‖∑ m ∈ Finset.range M,
            ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
                structureFactor k q (fun j ↦ imagePosPlus H (r j) (m + 1)) +
              (imageFactorMinus γtop γbot (m + 1) : ℂ) *
                structureFactor k q (fun j ↦ imagePosMinus H (r j) (m + 1)))‖ ≤
            Q1 * ∑ m ∈ Finset.range M,
              (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) := by
          rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ (norm_add_le _ _).trans ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, mul_comm Q1, add_mul]
          have b1 := mul_le_mul_of_nonneg_left
            (norm_structureFactor_le k q (fun j ↦ imagePosPlus H (r j) (m + 1)))
            (abs_nonneg (imageFactorPlus γtop γbot (m + 1)))
          have b2 := mul_le_mul_of_nonneg_left
            (norm_structureFactor_le k q (fun j ↦ imagePosMinus H (r j) (m + 1)))
            (abs_nonneg (imageFactorMinus γtop γbot (m + 1)))
          dsimp only [Q1]
          exact add_le_add b1 b2
        dsimp [C_img]; linarith
      calc
        ‖structureFactor k q r‖ * _ ≤ Q1 * (Q1 * C_img) :=
          mul_le_mul (norm_structureFactor_le k q r) hdsf (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        _ = Q1 ^ 2 * C_img := by ring
    have he : -‖k‖ ^ 2 / (4 * α ^ 2) = -(1 / (4 * α ^ 2)) * ‖k‖ ^ 2 := by ring
    rw [he, mul_comm (Q1 ^ 2 * C_img)]
    exact mul_le_mul_of_nonneg_left hre_bd (by positivity)
  have htsum_fd := hasFDerivAt_tsum hun hfn_fderiv hgn_norm hfn0 (r i)
  have hgn_sum : Summable (fun n ↦ gn n (r i)) := by
    refine Summable.of_norm (hun.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have h := hgn_norm n (r i)
    rwa [LinearIsometryEquiv.norm_map] at h
  have hdual_tsum : (∑' n, InnerProductSpace.toDual ℝ E3 (gn n (r i))) =
      InnerProductSpace.toDual ℝ E3 (∑' n, gn n (r i)) :=
    ((InnerProductSpace.toDual ℝ E3).toContinuousLinearEquiv.toContinuousLinearMap.map_tsum
      hgn_sum).symm
  rw [hdual_tsum] at htsum_fd
  have hibc_fd := hasGradientAt_dielectricIBCEnergy Lx Ly Lz H γtop γbot M q r i
  rw [hasGradientAt_iff_hasFDerivAt] at hibc_fd ⊢
  have hfull := (((htsum_fd.const_mul (2 * π / (Lx * Ly * Lz))).sub
    (hasFDerivAt_const ((α / √π) * ∑ j, q j ^ 2) (r i))).add hibc_fd).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  refine hfull.congr_fderiv ?_
  have hgn_ri : (fun n ↦ gn n (r i)) = fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      let k := recipVec3D Lx Ly Lz n.1
      (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2) • rhorhoMGrad k H γtop γbot M q r i := by
    ext n; dsimp [gn]; rw [Function.update_eq_self]
  rw [sub_zero, ← (InnerProductSpace.toDual ℝ E3).map_smul,
    ← (InnerProductSpace.toDual ℝ E3).map_add]
  congr 1
  rw [dielectricFourierForce_def, ← hgn_ri]
  simp only [neg_add_rev, neg_smul, neg_neg]
  abel

end Papers.arxiv_2405_06333

end

end
