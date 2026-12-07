module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "On a planar random motion with asymptotically correlated components", arXiv:2408.01825,
   https://arxiv.org/abs/2408.01825. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2408_01825.InteriorPDE
public import TauCeti.Analysis.Complex.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

/-!
# Section 2 Hydrodynamic Limit, Characteristic ODE, and Vandermonde Inversion

Formalization of the hydrodynamic diffusion limit, the fourth-order
characteristic-function ODE, the `4 × 4` Vandermonde linear system, and the correlated bivariate
Gaussian transition density in Section 2 of Marchione and Orsingher,
*On a planar random motion with asymptotically correlated components* (`arXiv:2408.01825`).

## Main declarations

* `Papers.arxiv_2408_01825.hydroDiffusionOp`,
  `Papers.arxiv_2408_01825.fourthOrderPdeOp_div_cube_eq`,
  `Papers.arxiv_2408_01825.tendsto_fourthOrderPdeOp_div_cube`: hydrodynamic diffusion limit
  Eq. (9).
* `Papers.arxiv_2408_01825.charFreqA`, `Papers.arxiv_2408_01825.charFreqB`,
  `Papers.arxiv_2408_01825.telegraphChfFactor`,
  `Papers.arxiv_2408_01825.interiorChfFormula`,
  `Papers.arxiv_2408_01825.interiorChfTilde_solves_eulerOde`,
  `Papers.arxiv_2408_01825.vandermondeCoeffMatrix_mul_inv`,
  `Papers.arxiv_2408_01825.vandermondeInvMatrix_mul_init`: characteristic ODE
  Eq. (14) and Vandermonde matrix inversion Eqs. (16)–(17).
* `Papers.arxiv_2408_01825.hydroGaussianDensity`,
  `Papers.arxiv_2408_01825.hydroGaussianDensity_solves_hydroPde`: correlated bivariate Brownian
  transition density solving Eq. (9).

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`, Section 2):
  - Eq. (9): `hydroDiffusionOp`, `tendsto_fourthOrderPdeOp_div_cube`.
  - Theorem 1, Eqs. (10)–(17): `charFreqA`, `charFreqB`, `interiorChfFormula`,
    `interiorChfTilde_solves_eulerOde`, `vandermondeCoeffMatrix_mul_inv`.
  - Eq. (20): `hydroGaussianDensity`,
    `hydroGaussianDensity_solves_hydroPde`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Real Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2408_01825

private lemma partialX_congrOn {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ U) (h : Set.EqOn u v U) :
    partialX u p = partialX v p := by
  rw [partialX_def, partialX_def]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : Continuous (fun x : ℝ ↦ (x, p.2.1, p.2.2)) :=
    continuous_id.prodMk continuous_const
  filter_upwards [(hU.preimage hcont).mem_nhds hp] with x hx
  exact h hx

private lemma partialY_congrOn {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ U) (h : Set.EqOn u v U) :
    partialY u p = partialY v p := by
  rw [partialY_def, partialY_def]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : Continuous (fun y : ℝ ↦ (p.1, y, p.2.2)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  filter_upwards [(hU.preimage hcont).mem_nhds hp] with y hy
  exact h hy

private lemma partialT_congrOn {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ U) (h : Set.EqOn u v U) :
    partialT u p = partialT v p := by
  rw [partialT_def, partialT_def]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : Continuous (fun t : ℝ ↦ (p.1, p.2.1, t)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  filter_upwards [(hU.preimage hcont).mem_nhds hp] with t ht
  exact h ht

private lemma hasDerivAt_partialX {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun x ↦ u (x, p.2.1, p.2.2)) (partialX u p) p.1 := by
  rw [partialX_def]
  have hpath : ContDiff ℝ 1 (fun x : ℝ ↦ (x, p.2.1, p.2.2)) :=
    contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  have hcat : ContDiffAt ℝ 1 (fun x ↦ u (x, p.2.1, p.2.2)) p.1 :=
    (hu.contDiffAt (hU.mem_nhds hp)).comp p.1 hpath.contDiffAt
  exact (hcat.differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_partialY {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun y ↦ u (p.1, y, p.2.2)) (partialY u p) p.2.1 := by
  rw [partialY_def]
  have hpath : ContDiff ℝ 1 (fun y : ℝ ↦ (p.1, y, p.2.2)) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hcat : ContDiffAt ℝ 1 (fun y ↦ u (p.1, y, p.2.2)) p.2.1 :=
    (hu.contDiffAt (hU.mem_nhds hp)).comp p.2.1 hpath.contDiffAt
  exact (hcat.differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_partialT {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun t ↦ u (p.1, p.2.1, t)) (partialT u p) p.2.2 := by
  rw [partialT_def]
  have hpath : ContDiff ℝ 1 (fun t : ℝ ↦ (p.1, p.2.1, t)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hcat : ContDiffAt ℝ 1 (fun t ↦ u (p.1, p.2.1, t)) p.2.2 :=
    (hu.contDiffAt (hU.mem_nhds hp)).comp p.2.2 hpath.contDiffAt
  exact (hcat.differentiableAt one_ne_zero).hasDerivAt

private lemma contDiffOn_partialX (n : ℕ∞ω) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ (n + 1) u U) : ContDiffOn ℝ n (partialX u) U := by
  have heq : Set.EqOn (partialX u) (fun p ↦ fderiv ℝ u p (1, 0, 0)) U := by
    intro p hp
    rw [partialX_def]
    have hpath : HasDerivAt (fun x : ℝ ↦ (x, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk
        ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
    have hdiff : DifferentiableAt ℝ u p :=
      (hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
  exact ((hu.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).congr heq

private lemma contDiffOn_partialY (n : ℕ∞ω) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ (n + 1) u U) : ContDiffOn ℝ n (partialY u) U := by
  have heq : Set.EqOn (partialY u) (fun p ↦ fderiv ℝ u p (0, 1, 0)) U := by
    intro p hp
    rw [partialY_def]
    have hpath : HasDerivAt (fun y : ℝ ↦ (p.1, y, p.2.2)) (0, 1, 0) p.2.1 :=
      (hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
    have hdiff : DifferentiableAt ℝ u p :=
      (hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2.1 hpath).deriv
  exact ((hu.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).congr heq

private lemma contDiffOn_partialT (n : ℕ∞ω) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ (n + 1) u U) : ContDiffOn ℝ n (partialT u) U := by
  have heq : Set.EqOn (partialT u) (fun p ↦ fderiv ℝ u p (0, 0, 1)) U := by
    intro p hp
    rw [partialT_def]
    have hpath : HasDerivAt (fun t : ℝ ↦ (p.1, p.2.1, t)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    have hdiff : DifferentiableAt ℝ u p :=
      (hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2.2 hpath).deriv
  exact ((hu.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).congr heq

private lemma partialX_sub {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialX (fun q ↦ u q - v q) p = partialX u p - partialX v p := by
  rw [partialX_def]
  exact ((hasDerivAt_partialX hU hu hp).sub (hasDerivAt_partialX hU hv hp)).deriv

private lemma partialY_sub {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialY (fun q ↦ u q - v q) p = partialY u p - partialY v p := by
  rw [partialY_def]
  exact ((hasDerivAt_partialY hU hu hp).sub (hasDerivAt_partialY hU hv hp)).deriv

private lemma partialX_add {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialX (fun q ↦ u q + v q) p = partialX u p + partialX v p := by
  rw [partialX_def]
  exact ((hasDerivAt_partialX hU hu hp).add (hasDerivAt_partialX hU hv hp)).deriv

private lemma partialY_add {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialY (fun q ↦ u q + v q) p = partialY u p + partialY v p := by
  rw [partialY_def]
  exact ((hasDerivAt_partialY hU hu hp).add (hasDerivAt_partialY hU hv hp)).deriv

private lemma partialT_add {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialT (fun q ↦ u q + v q) p = partialT u p + partialT v p := by
  rw [partialT_def]
  exact ((hasDerivAt_partialT hU hu hp).add (hasDerivAt_partialT hU hv hp)).deriv

private lemma partialX_const_mul {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (a : ℝ)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) : partialX (fun q ↦ a * u q) p = a * partialX u p := by
  rw [partialX_def]
  exact ((hasDerivAt_partialX hU hu hp).const_mul a).deriv

private lemma partialY_const_mul {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (a : ℝ)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) : partialY (fun q ↦ a * u q) p = a * partialY u p := by
  rw [partialY_def]
  exact ((hasDerivAt_partialY hU hu hp).const_mul a).deriv

private lemma partialT_const_mul {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (a : ℝ)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) : partialT (fun q ↦ a * u q) p = a * partialT u p := by
  rw [partialT_def]
  exact ((hasDerivAt_partialT hU hu hp).const_mul a).deriv

/-! ### 2. Hydrodynamic diffusion PDE limit -/

/-- Limiting correlated bivariate diffusion operator:
`∂f/∂t - (1 / (8 p (1 - p))) Δf - ((2p - 1) / (4 p (1 - p))) ∂²f/(∂x∂y)`. -/
def hydroDiffusionOp (p : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  partialT f q - (1 / (8 * p * (1 - p))) * laplacianXY f q -
    ((2 * p - 1) / (4 * p * (1 - p))) * partialX (partialY f) q

/-- Definitional unfolding of `hydroDiffusionOp`. -/
theorem hydroDiffusionOp_def (p : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    hydroDiffusionOp p f q =
      partialT f q - (1 / (8 * p * (1 - p))) * laplacianXY f q -
        ((2 * p - 1) / (4 * p * (1 - p))) * partialX (partialY f) q := by rfl

/-- Exact algebraic expansion of `fourthOrderPdeOp lam p c f q / lam ^ 3` on an open set `U`
isolating the leading-order hydrodynamic diffusion operator and `O(1 / lam)` remainder terms. -/
theorem fourthOrderPdeOp_div_cube_eq {lam p c : ℝ} (hlam : lam ≠ 0) (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 4 f U)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ U) :
    fourthOrderPdeOp lam p c f q / lam ^ 3 =
      8 * p * (1 - p) * (partialT f q -
        (c ^ 2 / lam) * ((1 / (8 * p * (1 - p))) * laplacianXY f q +
          ((2 * p - 1) / (4 * p * (1 - p))) * partialX (partialY f) q)) +
        (1 / lam) * (6 * dampDtIter lam 2 f q - 24 * lam * partialT f q + 6 * lam ^ 2 * f q -
          2 * lam ^ 2 * (p ^ 2 + (1 - p) ^ 2) * (dampDtIter lam 2 f q - 2 * lam * partialT f q -
            lam ^ 2 * f q) / lam ^ 2) +
        (1 / lam ^ 2) * (4 * dampDtIter lam 3 f q - 12 * lam * dampDtIter lam 2 f q +
          24 * lam ^ 2 * partialT f q - 8 * lam ^ 3 * f q) +
        (1 / lam ^ 3) * (dampDtIter lam 4 f q - 4 * lam * dampDtIter lam 3 f q +
          6 * lam ^ 2 * dampDtIter lam 2 f q - 4 * lam ^ 3 * partialT f q + lam ^ 4 * f q) -
        (c ^ 2 / lam) * (1 / lam ^ 2) * laplacianXY (dampDtIter lam 2 f - fun r ↦ lam ^ 2 * f r) q +
        (c ^ 2 / lam) ^ 2 * (1 / lam) * partialX (partialX (partialY (partialY f))) q := by
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by decide)
  have hf2 : ContDiffOn ℝ 2 f U := hf.of_le (by decide)
  have hf3 : ContDiffOn ℝ 3 f U := hf.of_le (by decide)
  have h1mp : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have h8 : 8 * p * (1 - p) ≠ 0 := by positivity
  -- Expand `dampDtIter lam 1..4 f q` in terms of `partialT^k f q`
  have hd2_fun : Set.EqOn (dampDtIter lam 2 f)
      (fun r ↦ partialT (partialT f) r + 2 * lam * partialT f r + lam ^ 2 * f r) U := by
    intro r hr
    have hd1 : Set.EqOn (dampDt lam f) (fun s ↦ partialT f s + lam * f s) U :=
      fun s _ ↦ dampDt_def lam f s
    rw [dampDtIter_succ, dampDtIter_succ, dampDtIter_zero, dampDt_def,
      partialT_congrOn hU hr hd1, hd1 hr,
      partialT_add hU (contDiffOn_partialT 1 hU hf2) (contDiffOn_const.mul hf1) hr,
      partialT_const_mul hU hf1 lam hr]
    ring
  have hlap_sub : laplacianXY (dampDtIter lam 2 f - fun r ↦ lam ^ 2 * f r) q =
      laplacianXY (dampDtIter lam 2 f) q - lam ^ 2 * laplacianXY f q := by
    have hd2_cd : ContDiffOn ℝ 2 (dampDtIter lam 2 f) U := by
      refine (((contDiffOn_partialT 2 hU (contDiffOn_partialT 3 hU hf)).add
        ((contDiffOn_const (c := 2 * lam)).mul (contDiffOn_partialT 2 hU hf3))).add
        ((contDiffOn_const (c := lam ^ 2)).mul hf2)).congr ?_
      intro r hr; exact hd2_fun hr
    have hsub_fun : (dampDtIter lam 2 f - fun r ↦ lam ^ 2 * f r) =
        fun r ↦ dampDtIter lam 2 f r - lam ^ 2 * f r := rfl
    have hpx1 : Set.EqOn (partialX (fun r ↦ dampDtIter lam 2 f r - lam ^ 2 * f r))
        (fun r ↦ partialX (dampDtIter lam 2 f) r - lam ^ 2 * partialX f r) U := by
      intro r hr
      rw [partialX_sub hU (hd2_cd.of_le (by decide)) (contDiffOn_const.mul hf1) hr,
        partialX_const_mul hU hf1 (lam ^ 2) hr]
    have hpy1 : Set.EqOn (partialY (fun r ↦ dampDtIter lam 2 f r - lam ^ 2 * f r))
        (fun r ↦ partialY (dampDtIter lam 2 f) r - lam ^ 2 * partialY f r) U := by
      intro r hr
      rw [partialY_sub hU (hd2_cd.of_le (by decide)) (contDiffOn_const.mul hf1) hr,
        partialY_const_mul hU hf1 (lam ^ 2) hr]
    rw [laplacianXY_def, laplacianXY_def, laplacianXY_def, hsub_fun,
      partialX_congrOn hU hq hpx1, partialY_congrOn hU hq hpy1,
      partialX_sub hU (contDiffOn_partialX 1 hU hd2_cd)
        (contDiffOn_const.mul (contDiffOn_partialX 1 hU hf2)) hq,
      partialY_sub hU (contDiffOn_partialY 1 hU hd2_cd)
        (contDiffOn_const.mul (contDiffOn_partialY 1 hU hf2)) hq,
      partialX_const_mul hU (contDiffOn_partialX 1 hU hf2) (lam ^ 2) hq,
      partialY_const_mul hU (contDiffOn_partialY 1 hU hf2) (lam ^ 2) hq]
    ring
  rw [fourthOrderPdeOp_def, hlap_sub]
  field_simp [hlam, hp0, h1mp]
  ring

/-- Hydrodynamic limit: as `λ → +∞` with `λ / c² → 1`, the scaled
fourth-order operator `fourthOrderPdeOp lam p c f q / lam ^ 3` converges to
`8 p (1 - p) * hydroDiffusionOp p f q` for any `C^4` function `f` on an open neighborhood `U`
of `q`. -/
theorem tendsto_fourthOrderPdeOp_div_cube {ι : Type*} {l : Filter ι}
    {lam c : ι → ℝ} {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hlam : Tendsto lam l atTop)
    (hratio : Tendsto (fun i ↦ lam i / (c i) ^ 2) l (𝓝 1))
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 4 f U)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ U) :
    Tendsto (fun i ↦ fourthOrderPdeOp (lam i) p (c i) f q / (lam i) ^ 3) l
      (𝓝 (8 * p * (1 - p) * hydroDiffusionOp p f q)) := by
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by decide)
  have hf2 : ContDiffOn ℝ 2 f U := hf.of_le (by decide)
  have hf3 : ContDiffOn ℝ 3 f U := hf.of_le (by decide)
  have hc2_div_lam : Tendsto (fun i ↦ (c i) ^ 2 / lam i) l (𝓝 1) := by
    have hinv := hratio.inv₀ one_ne_zero
    simp only [inv_one, inv_div] at hinv
    exact hinv
  have hinv_lam : Tendsto (fun i ↦ (lam i)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlam
  have hinv_lam2 : Tendsto (fun i ↦ ((lam i) ^ 2)⁻¹) l (𝓝 0) := by
    simpa [sq] using hinv_lam.mul hinv_lam
  have hinv_lam3 : Tendsto (fun i ↦ ((lam i) ^ 3)⁻¹) l (𝓝 0) := by
    rw [← mul_zero (0 : ℝ)]
    refine (hinv_lam2.mul hinv_lam).congr fun i ↦ ?_
    ring
  have hinv_lam4 : Tendsto (fun i ↦ ((lam i) ^ 4)⁻¹) l (𝓝 0) := by
    rw [← mul_zero (0 : ℝ)]
    refine (hinv_lam3.mul hinv_lam).congr fun i ↦ ?_
    ring
  -- Express `fourthOrderPdeOp (lam i) p (c i) f q / (lam i) ^ 3` in terms of `partialT^k f q`
  have hd2_fun : ∀ a : ℝ, Set.EqOn (dampDtIter a 2 f)
      (fun r ↦ partialT (partialT f) r + 2 * a * partialT f r + a ^ 2 * f r) U := by
    intro a r hr
    have hd1 : Set.EqOn (dampDt a f) (fun s ↦ partialT f s + a * f s) U :=
      fun s _ ↦ dampDt_def a f s
    rw [dampDtIter_succ, dampDtIter_succ, dampDtIter_zero, dampDt_def,
      partialT_congrOn hU hr hd1, hd1 hr,
      partialT_add hU (contDiffOn_partialT 1 hU hf2) (contDiffOn_const.mul hf1) hr,
      partialT_const_mul hU hf1 a hr]
    ring
  have hd2_eq : ∀ a : ℝ, dampDtIter a 2 f q =
      partialT (partialT f) q + 2 * a * partialT f q + a ^ 2 * f q := fun a ↦
    hd2_fun a hq
  have hd3_fun : ∀ a : ℝ, Set.EqOn (dampDtIter a 3 f) (fun r ↦
      partialT (partialT (partialT f)) r + 3 * a * partialT (partialT f) r +
        3 * a ^ 2 * partialT f r + a ^ 3 * f r) U := by
    intro a r hr
    rw [dampDtIter_succ, dampDt_def, partialT_congrOn hU hr (hd2_fun a), hd2_fun a hr]
    have htt1 := contDiffOn_partialT 1 hU (contDiffOn_partialT 2 hU hf3)
    have ht1 := contDiffOn_partialT 1 hU hf2
    rw [partialT_add hU (htt1.add (contDiffOn_const.mul ht1)) (contDiffOn_const.mul hf1) hr,
      partialT_add hU htt1 (contDiffOn_const.mul ht1) hr,
      partialT_const_mul hU ht1 (2 * a) hr, partialT_const_mul hU hf1 (a ^ 2) hr]
    ring
  have hd3_eq : ∀ a : ℝ, dampDtIter a 3 f q =
      partialT (partialT (partialT f)) q + 3 * a * partialT (partialT f) q +
        3 * a ^ 2 * partialT f q + a ^ 3 * f q := fun a ↦
    hd3_fun a hq
  have hd4_eq : ∀ a : ℝ, dampDtIter a 4 f q =
      partialT (partialT (partialT (partialT f))) q + 4 * a * partialT (partialT (partialT f)) q +
        6 * a ^ 2 * partialT (partialT f) q + 4 * a ^ 3 * partialT f q + a ^ 4 * f q := by
    intro a
    rw [dampDtIter_succ, dampDt_def, partialT_congrOn hU hq (hd3_fun a), hd3_fun a hq]
    have httt1 :=
      contDiffOn_partialT 1 hU (contDiffOn_partialT 2 hU (contDiffOn_partialT 3 hU hf))
    have htt1 := contDiffOn_partialT 1 hU (contDiffOn_partialT 2 hU hf3)
    have ht1 := contDiffOn_partialT 1 hU hf2
    rw [partialT_add hU ((httt1.add (contDiffOn_const.mul htt1)).add
          (contDiffOn_const.mul ht1)) (contDiffOn_const.mul hf1) hq,
      partialT_add hU (httt1.add (contDiffOn_const.mul htt1)) (contDiffOn_const.mul ht1) hq,
      partialT_add hU httt1 (contDiffOn_const.mul htt1) hq,
      partialT_const_mul hU htt1 (3 * a) hq,
      partialT_const_mul hU ht1 (3 * a ^ 2) hq,
      partialT_const_mul hU hf1 (a ^ 3) hq]
    ring
  have hlap_d2 : ∀ a : ℝ, laplacianXY (dampDtIter a 2 f) q =
      laplacianXY (partialT (partialT f)) q + 2 * a * laplacianXY (partialT f) q +
        a ^ 2 * laplacianXY f q := by
    intro a
    have htt := contDiffOn_partialT 2 hU (contDiffOn_partialT 3 hU hf)
    have ht := contDiffOn_partialT 2 hU hf3
    have h1 := htt.add ((contDiffOn_const (c := 2 * a)).mul ht)
    have hx1 :=
      (contDiffOn_partialX 1 hU htt).add
        ((contDiffOn_const (c := 2 * a)).mul (contDiffOn_partialX 1 hU ht))
    have hy1 :=
      (contDiffOn_partialY 1 hU htt).add
        ((contDiffOn_const (c := 2 * a)).mul (contDiffOn_partialY 1 hU ht))
    have hpx_id : Set.EqOn
        (partialX fun r ↦ partialT (partialT f) r + 2 * a * partialT f r + a ^ 2 * f r)
        (fun r ↦ partialX (partialT (partialT f)) r + 2 * a * partialX (partialT f) r +
          a ^ 2 * partialX f r) U := by
      intro r hr
      rw [partialX_add hU (h1.of_le (by decide)) (contDiffOn_const.mul hf1) hr,
        partialX_add hU (htt.of_le (by decide)) (contDiffOn_const.mul (ht.of_le (by decide))) hr,
        partialX_const_mul hU (ht.of_le (by decide)) (2 * a) hr,
        partialX_const_mul hU hf1 (a ^ 2) hr]
    have hpy_id : Set.EqOn
        (partialY fun r ↦ partialT (partialT f) r + 2 * a * partialT f r + a ^ 2 * f r)
        (fun r ↦ partialY (partialT (partialT f)) r + 2 * a * partialY (partialT f) r +
          a ^ 2 * partialY f r) U := by
      intro r hr
      rw [partialY_add hU (h1.of_le (by decide)) (contDiffOn_const.mul hf1) hr,
        partialY_add hU (htt.of_le (by decide)) (contDiffOn_const.mul (ht.of_le (by decide))) hr,
        partialY_const_mul hU (ht.of_le (by decide)) (2 * a) hr,
        partialY_const_mul hU hf1 (a ^ 2) hr]
    have hpx2 : partialX (partialX (dampDtIter a 2 f)) q =
        partialX (fun r ↦ partialX (partialT (partialT f)) r + 2 * a * partialX (partialT f) r +
          a ^ 2 * partialX f r) q := by
      have h_in : Set.EqOn (partialX (dampDtIter a 2 f))
          (fun r ↦ partialX (partialT (partialT f)) r + 2 * a * partialX (partialT f) r +
            a ^ 2 * partialX f r) U := fun r hr ↦ by
        rw [partialX_congrOn hU hr (hd2_fun a), hpx_id hr]
      exact partialX_congrOn hU hq h_in
    have hpy2 : partialY (partialY (dampDtIter a 2 f)) q =
        partialY (fun r ↦ partialY (partialT (partialT f)) r + 2 * a * partialY (partialT f) r +
          a ^ 2 * partialY f r) q := by
      have h_in : Set.EqOn (partialY (dampDtIter a 2 f))
          (fun r ↦ partialY (partialT (partialT f)) r + 2 * a * partialY (partialT f) r +
            a ^ 2 * partialY f r) U := fun r hr ↦ by
        rw [partialY_congrOn hU hr (hd2_fun a), hpy_id hr]
      exact partialY_congrOn hU hq h_in
    rw [laplacianXY_def, laplacianXY_def, laplacianXY_def, laplacianXY_def, hpx2, hpy2,
      partialX_add hU hx1 (contDiffOn_const.mul (contDiffOn_partialX 1 hU hf2)) hq,
      partialX_add hU (contDiffOn_partialX 1 hU htt)
        (contDiffOn_const.mul (contDiffOn_partialX 1 hU ht)) hq,
      partialX_const_mul hU (contDiffOn_partialX 1 hU ht) (2 * a) hq,
      partialX_const_mul hU (contDiffOn_partialX 1 hU hf2) (a ^ 2) hq,
      partialY_add hU hy1 (contDiffOn_const.mul (contDiffOn_partialY 1 hU hf2)) hq,
      partialY_add hU (contDiffOn_partialY 1 hU htt)
        (contDiffOn_const.mul (contDiffOn_partialY 1 hU ht)) hq,
      partialY_const_mul hU (contDiffOn_partialY 1 hU ht) (2 * a) hq,
      partialY_const_mul hU (contDiffOn_partialY 1 hU hf2) (a ^ 2) hq]
    ring
  have h1mp : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have hev : ∀ᶠ i in l, fourthOrderPdeOp (lam i) p (c i) f q / (lam i) ^ 3 =
      8 * p * (1 - p) * partialT f q -
        ((c i) ^ 2 / lam i) * laplacianXY f q +
        2 * (1 - 2 * p) * ((c i) ^ 2 / lam i) * partialX (partialY f) q +
        (lam i)⁻¹ * (6 * partialT (partialT f) q -
          2 * (p ^ 2 + (1 - p) ^ 2) * partialT (partialT f) q) -
        2 * ((c i) ^ 2 / lam i) * (lam i)⁻¹ * laplacianXY (partialT f) q +
        ((lam i) ^ 2)⁻¹ * (4 * partialT (partialT (partialT f)) q) -
        ((c i) ^ 2 / lam i) * ((lam i) ^ 2)⁻¹ * laplacianXY (partialT (partialT f)) q +
        ((lam i) ^ 3)⁻¹ * partialT (partialT (partialT (partialT f))) q +
        ((c i) ^ 2 / lam i) ^ 2 * (lam i)⁻¹ * partialX (partialX (partialY (partialY f))) q := by
    filter_upwards [hlam.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
    have hli : lam i ≠ 0 := ne_of_gt hi
    rw [fourthOrderPdeOp_def, hd4_eq (lam i), hd2_eq (lam i), hlap_d2 (lam i)]
    field_simp [hli]
    ring
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hlim_expr : Tendsto (fun i ↦
      8 * p * (1 - p) * partialT f q -
        ((c i) ^ 2 / lam i) * laplacianXY f q +
        2 * (1 - 2 * p) * ((c i) ^ 2 / lam i) * partialX (partialY f) q +
        (lam i)⁻¹ * (6 * partialT (partialT f) q -
          2 * (p ^ 2 + (1 - p) ^ 2) * partialT (partialT f) q) -
        2 * ((c i) ^ 2 / lam i) * (lam i)⁻¹ * laplacianXY (partialT f) q +
        ((lam i) ^ 2)⁻¹ * (4 * partialT (partialT (partialT f)) q) -
        ((c i) ^ 2 / lam i) * ((lam i) ^ 2)⁻¹ * laplacianXY (partialT (partialT f)) q +
        ((lam i) ^ 3)⁻¹ * partialT (partialT (partialT (partialT f))) q +
        ((c i) ^ 2 / lam i) ^ 2 * (lam i)⁻¹ * partialX (partialX (partialY (partialY f))) q) l
      (𝓝 (8 * p * (1 - p) * partialT f q -
        1 * laplacianXY f q +
        2 * (1 - 2 * p) * 1 * partialX (partialY f) q +
        0 * (6 * partialT (partialT f) q -
          2 * (p ^ 2 + (1 - p) ^ 2) * partialT (partialT f) q) -
        2 * 1 * 0 * laplacianXY (partialT f) q +
        0 * (4 * partialT (partialT (partialT f)) q) -
        1 * 0 * laplacianXY (partialT (partialT f)) q +
        0 * partialT (partialT (partialT (partialT f))) q +
        1 ^ 2 * 0 * partialX (partialX (partialY (partialY f))) q)) := by
    refine ((((((((tendsto_const_nhds.sub (hc2_div_lam.mul tendsto_const_nhds)).add
      ((tendsto_const_nhds.mul hc2_div_lam).mul tendsto_const_nhds)).add
      (hinv_lam.mul tendsto_const_nhds)).sub
      (((tendsto_const_nhds.mul hc2_div_lam).mul hinv_lam).mul tendsto_const_nhds)).add
      (hinv_lam2.mul tendsto_const_nhds)).sub
      ((hc2_div_lam.mul hinv_lam2).mul tendsto_const_nhds)).add
      (hinv_lam3.mul tendsto_const_nhds)).add
      (((hc2_div_lam.pow 2).mul hinv_lam).mul tendsto_const_nhds))
  have htarget : 8 * p * (1 - p) * partialT f q -
      1 * laplacianXY f q +
      2 * (1 - 2 * p) * 1 * partialX (partialY f) q +
      0 * (6 * partialT (partialT f) q -
        2 * (p ^ 2 + (1 - p) ^ 2) * partialT (partialT f) q) -
      2 * 1 * 0 * laplacianXY (partialT f) q +
      0 * (4 * partialT (partialT (partialT f)) q) -
      1 * 0 * laplacianXY (partialT (partialT f)) q +
      0 * partialT (partialT (partialT (partialT f))) q +
      1 ^ 2 * 0 * partialX (partialX (partialY (partialY f))) q =
      8 * p * (1 - p) * hydroDiffusionOp p f q := by
    unfold hydroDiffusionOp
    field_simp [hp0, h1mp]
    ring
  rwa [htarget] at hlim_expr

/-! ### 3. Characteristic ODE, Vandermonde system, and Eq. (10) -/

/-- Characteristic frequency `A(α, β) = (1/2) √(4 λ² p² - c² (α - β)²)`. -/
def charFreqA (lam p c alpha beta : ℝ) : ℂ :=
  (1 / 2 : ℂ) * Complex.sqrt (4 * (lam : ℂ) ^ 2 * (p : ℂ) ^ 2 -
    (c : ℂ) ^ 2 * ((alpha : ℂ) - (beta : ℂ)) ^ 2)

/-- Definitional unfolding of `charFreqA`. -/
theorem charFreqA_def (lam p c alpha beta : ℝ) :
    charFreqA lam p c alpha beta =
      (1 / 2 : ℂ) * Complex.sqrt (4 * (lam : ℂ) ^ 2 * (p : ℂ) ^ 2 -
        (c : ℂ) ^ 2 * ((alpha : ℂ) - (beta : ℂ)) ^ 2) := by rfl

/-- Characteristic frequency `B(α, β) = (1/2) √(4 λ² (1 - p)² - c² (α + β)²)`. -/
def charFreqB (lam p c alpha beta : ℝ) : ℂ :=
  (1 / 2 : ℂ) * Complex.sqrt (4 * (lam : ℂ) ^ 2 * (1 - (p : ℂ)) ^ 2 -
    (c : ℂ) ^ 2 * ((alpha : ℂ) + (beta : ℂ)) ^ 2)

/-- Definitional unfolding of `charFreqB`. -/
theorem charFreqB_def (lam p c alpha beta : ℝ) :
    charFreqB lam p c alpha beta =
      (1 / 2 : ℂ) * Complex.sqrt (4 * (lam : ℂ) ^ 2 * (1 - (p : ℂ)) ^ 2 -
        (c : ℂ) ^ 2 * ((alpha : ℂ) + (beta : ℂ)) ^ 2) := by rfl

@[simp]
theorem charFreqA_sq (lam p c alpha beta : ℝ) :
    charFreqA lam p c alpha beta ^ 2 =
      (lam : ℂ) ^ 2 * (p : ℂ) ^ 2 -
        (1 / 4 : ℂ) * (c : ℂ) ^ 2 * ((alpha : ℂ) - (beta : ℂ)) ^ 2 := by
  unfold charFreqA
  rw [mul_pow, Complex.sq_sqrt]
  ring

@[simp]
theorem charFreqB_sq (lam p c alpha beta : ℝ) :
    charFreqB lam p c alpha beta ^ 2 =
      (lam : ℂ) ^ 2 * (1 - (p : ℂ)) ^ 2 -
        (1 / 4 : ℂ) * (c : ℂ) ^ 2 * ((alpha : ℂ) + (beta : ℂ)) ^ 2 := by
  unfold charFreqB
  rw [mul_pow, Complex.sq_sqrt]
  ring

/-- Analytic telegraph characteristic factor `cosh(z t) + μ (sinh(z t) / z)` with removable
singularity resolved at `z = 0` to `1 + μ t`. -/
def telegraphChfFactor (mu z : ℂ) (t : ℝ) : ℂ :=
  Complex.cosh (z * t) + mu * (if z = 0 then (t : ℂ) else Complex.sinh (z * t) / z)

/-- Definitional unfolding of `telegraphChfFactor`. -/
theorem telegraphChfFactor_def (mu z : ℂ) (t : ℝ) :
    telegraphChfFactor mu z t =
      Complex.cosh (z * t) + mu * (if z = 0 then (t : ℂ) else Complex.sinh (z * t) / z) := by rfl

/-- For `z ≠ 0`, `telegraphChfFactor mu z t` equals the exponential combination
`(1 / 2) * ((1 + mu / z) * exp (z * t) + (1 - mu / z) * exp (-z * t))`. -/
theorem telegraphChfFactor_eq_div {mu z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    telegraphChfFactor mu z t =
      (1 / 2 : ℂ) * ((1 + mu / z) * Complex.exp (z * t) +
        (1 - mu / z) * Complex.exp (-z * t)) := by
  simp only [telegraphChfFactor, hz, ↓reduceIte, Complex.cosh, Complex.sinh]
  field_simp [hz]
  ring

/-- Explicit joint characteristic function formula Eq. (10) of `(X(t), Y(t))`:
`e^{-λ t} · telegraphChfFactor (λ p) (A(α, β)) t · telegraphChfFactor (λ(1 - p)) (B(α, β)) t`. -/
def interiorChfFormula (lam p c alpha beta t : ℝ) : ℂ :=
  Complex.exp (-(lam : ℂ) * t) *
    telegraphChfFactor ((lam : ℂ) * p) (charFreqA lam p c alpha beta) t *
    telegraphChfFactor ((lam : ℂ) * (1 - p)) (charFreqB lam p c alpha beta) t

/-- Definitional unfolding of `interiorChfFormula`. -/
theorem interiorChfFormula_def (lam p c alpha beta t : ℝ) :
    interiorChfFormula lam p c alpha beta t =
      Complex.exp (-(lam : ℂ) * t) *
        telegraphChfFactor ((lam : ℂ) * p) (charFreqA lam p c alpha beta) t *
        telegraphChfFactor ((lam : ℂ) * (1 - p)) (charFreqB lam p c alpha beta) t := by rfl

/-- When `A(α, β) ≠ 0` and `B(α, β) ≠ 0`, `interiorChfFormula` matches the literal quotient
expression Eq. (10) of Theorem 1. -/
theorem interiorChfFormula_eq_div {lam p c alpha beta : ℝ}
    (hA : charFreqA lam p c alpha beta ≠ 0) (hB : charFreqB lam p c alpha beta ≠ 0) (t : ℝ) :
    interiorChfFormula lam p c alpha beta t =
      (Complex.exp (-(lam : ℂ) * t) / 4) *
        ((1 + (lam : ℂ) * p / charFreqA lam p c alpha beta) *
            Complex.exp (charFreqA lam p c alpha beta * t) +
          (1 - (lam : ℂ) * p / charFreqA lam p c alpha beta) *
            Complex.exp (-charFreqA lam p c alpha beta * t)) *
        ((1 + (lam : ℂ) * (1 - p) / charFreqB lam p c alpha beta) *
            Complex.exp (charFreqB lam p c alpha beta * t) +
          (1 - (lam : ℂ) * (1 - p) / charFreqB lam p c alpha beta) *
            Complex.exp (-charFreqB lam p c alpha beta * t)) := by
  unfold interiorChfFormula
  rw [telegraphChfFactor_eq_div hA t, telegraphChfFactor_eq_div hB t]
  ring

/-- Fourth-order Euler-type ODE operator for
`f̃(α, β, t) = e^{λ t} E[e^{i α X(t) + i β Y(t)}]`. -/
def eulerOdeOp (lam p c alpha beta : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (deriv (deriv (deriv g))) t -
    (2 * (lam : ℂ) ^ 2 * ((p : ℂ) ^ 2 + (1 - (p : ℂ)) ^ 2) -
      (c : ℂ) ^ 2 * ((alpha : ℂ) ^ 2 + (beta : ℂ) ^ 2)) * deriv (deriv g) t +
    ((c : ℂ) ^ 2 * alpha * beta - (lam : ℂ) ^ 2 * (1 - 2 * p)) ^ 2 * g t

/-- Definitional unfolding of `eulerOdeOp`. -/
theorem eulerOdeOp_def (lam p c alpha beta : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    eulerOdeOp lam p c alpha beta g t =
      deriv (deriv (deriv (deriv g))) t -
        (2 * (lam : ℂ) ^ 2 * ((p : ℂ) ^ 2 + (1 - (p : ℂ)) ^ 2) -
          (c : ℂ) ^ 2 * ((alpha : ℂ) ^ 2 + (beta : ℂ) ^ 2)) * deriv (deriv g) t +
        ((c : ℂ) ^ 2 * alpha * beta - (lam : ℂ) ^ 2 * (1 - 2 * p)) ^ 2 * g t := by rfl

private lemma hasDerivAt_telegraphChfFactor (mu z : ℂ) (t : ℝ) :
    HasDerivAt (telegraphChfFactor mu z)
      (z * Complex.sinh (z * t) + mu * Complex.cosh (z * t)) t := by
  by_cases hz : z = 0
  · subst hz
    have hfun : telegraphChfFactor mu 0 = fun s : ℝ ↦ 1 + mu * (s : ℂ) := by
      ext s; simp [telegraphChfFactor]
    rw [hfun]
    simpa using ((hasDerivAt_const t (1 : ℂ)).fun_add
      ((Complex.ofRealCLM.hasDerivAt).const_mul mu))
  · have hfun : telegraphChfFactor mu z = fun s : ℝ ↦
        Complex.cosh (z * s) + (mu / z) * Complex.sinh (z * s) := by
      ext s; simp [telegraphChfFactor, hz, div_eq_mul_inv, mul_left_comm, mul_comm]
    rw [hfun]
    have hinner : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
    have hcosh := (Complex.hasDerivAt_cosh (z * t)).comp t hinner
    have hsinh := (Complex.hasDerivAt_sinh (z * t)).comp t hinner
    refine (hcosh.fun_add (hsinh.const_mul (mu / z))).congr_deriv ?_
    field_simp [hz]

private lemma hasDerivAt_telegraphChfFactor_deriv (mu z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ z * Complex.sinh (z * s) + mu * Complex.cosh (z * s))
      (z ^ 2 * telegraphChfFactor mu z t) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
  have hsinh := (Complex.hasDerivAt_sinh (z * t)).comp t hinner
  have hcosh := (Complex.hasDerivAt_cosh (z * t)).comp t hinner
  refine ((hsinh.const_mul z).fun_add (hcosh.const_mul mu)).congr_deriv ?_
  by_cases hz : z = 0
  · subst hz; simp [telegraphChfFactor]
  · simp only [telegraphChfFactor, hz, ↓reduceIte]
    field_simp [hz]

/-- The untwisted characteristic function `f̃(α, β, t) = e^{λ t} interiorChfFormula` satisfies
the fourth-order ODE Eq. (14) and all four initial conditions at `t = 0`. -/
theorem interiorChfTilde_solves_eulerOde (lam p c alpha beta : ℝ) :
    let g : ℝ → ℂ := fun t ↦ Complex.exp ((lam : ℂ) * t) * interiorChfFormula lam p c alpha beta t
    (∀ t : ℝ, eulerOdeOp lam p c alpha beta g t = 0) ∧
      g 0 = 1 ∧
      deriv g 0 = (lam : ℂ) ∧
      deriv (deriv g) 0 = (lam : ℂ) ^ 2 - (c : ℂ) ^ 2 * ((alpha : ℂ) ^ 2 + (beta : ℂ) ^ 2) / 2 ∧
      deriv (deriv (deriv g)) 0 =
        (lam : ℂ) ^ 3 - (lam : ℂ) * (c : ℂ) ^ 2 *
          ((alpha : ℂ) ^ 2 - (1 - 2 * p) * alpha * beta + (beta : ℂ) ^ 2) := by
  intro g
  set muA : ℂ := (lam : ℂ) * p
  set muB : ℂ := (lam : ℂ) * (1 - p)
  set A : ℂ := charFreqA lam p c alpha beta
  set B : ℂ := charFreqB lam p c alpha beta
  set u : ℝ → ℂ := telegraphChfFactor muA A
  set v : ℝ → ℂ := telegraphChfFactor muB B
  set u' : ℝ → ℂ := fun t ↦ A * Complex.sinh (A * t) + muA * Complex.cosh (A * t)
  set v' : ℝ → ℂ := fun t ↦ B * Complex.sinh (B * t) + muB * Complex.cosh (B * t)
  have hg_eq : g = fun t ↦ u t * v t := by
    ext t
    dsimp only [g, interiorChfFormula, u, v, muA, muB, A, B]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      show (lam : ℂ) * t + -(lam : ℂ) * t = 0 by ring, Complex.exp_zero, one_mul]
  have hu : ∀ t, HasDerivAt u (u' t) t := hasDerivAt_telegraphChfFactor muA A
  have hv : ∀ t, HasDerivAt v (v' t) t := hasDerivAt_telegraphChfFactor muB B
  have hu' : ∀ t, HasDerivAt u' (A ^ 2 * u t) t := hasDerivAt_telegraphChfFactor_deriv muA A
  have hv' : ∀ t, HasDerivAt v' (B ^ 2 * v t) t := hasDerivAt_telegraphChfFactor_deriv muB B
  set g1 : ℝ → ℂ := fun t ↦ u' t * v t + u t * v' t
  set g2 : ℝ → ℂ := fun t ↦ (A ^ 2 + B ^ 2) * (u t * v t) + 2 * (u' t * v' t)
  set g3 : ℝ → ℂ := fun t ↦ (A ^ 2 + 3 * B ^ 2) * (u' t * v t) + (3 * A ^ 2 + B ^ 2) * (u t * v' t)
  set g4 : ℝ → ℂ := fun t ↦ ((A ^ 2 + B ^ 2) ^ 2 + 4 * A ^ 2 * B ^ 2) * (u t * v t) +
    4 * (A ^ 2 + B ^ 2) * (u' t * v' t)
  have hg1 : ∀ t, HasDerivAt g (g1 t) t := by
    intro t; rw [hg_eq]; exact (hu t).mul (hv t)
  have hg2 : ∀ t, HasDerivAt g1 (g2 t) t := by
    intro t
    have h := ((hu' t).mul (hv t)).add ((hu t).mul (hv' t))
    convert h using 1; simp only [g2]; ring
  have hg3 : ∀ t, HasDerivAt g2 (g3 t) t := by
    intro t
    have h := (((hu t).mul (hv t)).const_mul (A ^ 2 + B ^ 2)).add
      (((hu' t).mul (hv' t)).const_mul 2)
    convert h using 1; simp only [g3]; ring
  have hg4 : ∀ t, HasDerivAt g3 (g4 t) t := by
    intro t
    have h := (((hu' t).mul (hv t)).const_mul (A ^ 2 + 3 * B ^ 2)).add
      (((hu t).mul (hv' t)).const_mul (3 * A ^ 2 + B ^ 2))
    convert h using 1; simp only [g4]; ring
  have hd1 : deriv g = g1 := funext fun t ↦ (hg1 t).deriv
  have hd2 : deriv (deriv g) = g2 := by rw [hd1]; exact funext fun t ↦ (hg2 t).deriv
  have hd3 : deriv (deriv (deriv g)) = g3 := by rw [hd2]; exact funext fun t ↦ (hg3 t).deriv
  have hd4 : deriv (deriv (deriv (deriv g))) = g4 := by rw [hd3]; exact funext fun t ↦ (hg4 t).deriv
  have hA2 : A ^ 2 = (lam : ℂ) ^ 2 * (p : ℂ) ^ 2 -
      (1 / 4 : ℂ) * (c : ℂ) ^ 2 * ((alpha : ℂ) - (beta : ℂ)) ^ 2 := charFreqA_sq lam p c alpha beta
  have hB2 : B ^ 2 = (lam : ℂ) ^ 2 * (1 - (p : ℂ)) ^ 2 -
      (1 / 4 : ℂ) * (c : ℂ) ^ 2 * ((alpha : ℂ) + (beta : ℂ)) ^ 2 := charFreqB_sq lam p c alpha beta
  have hu0 : u 0 = 1 := by simp [u, telegraphChfFactor]
  have hv0 : v 0 = 1 := by simp [v, telegraphChfFactor]
  have hu'0 : u' 0 = muA := by simp [u']
  have hv'0 : v' 0 = muB := by simp [v']
  refine ⟨fun t ↦ ?_, ?_, ?_, ?_, ?_⟩
  · unfold eulerOdeOp
    rw [hd4, hd2, hg_eq]
    dsimp only [g4, g2]
    rw [hA2, hB2]
    ring
  · rw [hg_eq]; simp [hu0, hv0]
  · rw [hd1]; dsimp only [g1]; rw [hu0, hv0, hu'0, hv'0]; simp only [muA, muB]; ring
  · rw [hd2]; dsimp only [g2]; rw [hu0, hv0, hu'0, hv'0, hA2, hB2]; simp only [muA, muB]; ring
  · rw [hd3]; dsimp only [g3]; rw [hu0, hv0, hu'0, hv'0, hA2, hB2]; simp only [muA, muB]; ring

/-- `4 × 4` Vandermonde-type coefficient matrix for the four exponential
modes `A + B, A - B, -A - B, -A + B`. -/
def vandermondeCoeffMatrix (A B : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 1, 1;
     A + B, A - B, -A - B, -A + B;
     (A + B) ^ 2, (A - B) ^ 2, (A + B) ^ 2, (A - B) ^ 2;
     (A + B) ^ 3, (A - B) ^ 3, -(A + B) ^ 3, -(A - B) ^ 3]

/-- Definitional unfolding of `vandermondeCoeffMatrix`. -/
theorem vandermondeCoeffMatrix_def (A B : ℂ) :
    vandermondeCoeffMatrix A B =
      !![1, 1, 1, 1;
         A + B, A - B, -A - B, -A + B;
         (A + B) ^ 2, (A - B) ^ 2, (A + B) ^ 2, (A - B) ^ 2;
         (A + B) ^ 3, (A - B) ^ 3, -(A + B) ^ 3, -(A - B) ^ 3] := by rfl

/-- Explicit inverse matrix (Eq. (17), inverting Eq. (16)) of `vandermondeCoeffMatrix A B`. -/
def vandermondeInvMatrix (A B : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-(A - B) ^ 2 / (8 * A * B), -(A - B) ^ 2 / (8 * A * B * (A + B)),
       1 / (8 * A * B), 1 / (8 * A * B * (A + B));
     (A + B) ^ 2 / (8 * A * B), (A + B) ^ 2 / (8 * A * B * (A - B)),
       -1 / (8 * A * B), -1 / (8 * A * B * (A - B));
     -(A - B) ^ 2 / (8 * A * B), (A - B) ^ 2 / (8 * A * B * (A + B)),
       1 / (8 * A * B), -1 / (8 * A * B * (A + B));
     (A + B) ^ 2 / (8 * A * B), -(A + B) ^ 2 / (8 * A * B * (A - B)),
       -1 / (8 * A * B), 1 / (8 * A * B * (A - B))]

/-- Definitional unfolding of `vandermondeInvMatrix`. -/
theorem vandermondeInvMatrix_def (A B : ℂ) :
    vandermondeInvMatrix A B =
      !![-(A - B) ^ 2 / (8 * A * B), -(A - B) ^ 2 / (8 * A * B * (A + B)),
           1 / (8 * A * B), 1 / (8 * A * B * (A + B));
         (A + B) ^ 2 / (8 * A * B), (A + B) ^ 2 / (8 * A * B * (A - B)),
           -1 / (8 * A * B), -1 / (8 * A * B * (A - B));
         -(A - B) ^ 2 / (8 * A * B), (A - B) ^ 2 / (8 * A * B * (A + B)),
           1 / (8 * A * B), -1 / (8 * A * B * (A + B));
         (A + B) ^ 2 / (8 * A * B), -(A + B) ^ 2 / (8 * A * B * (A - B)),
           -1 / (8 * A * B), 1 / (8 * A * B * (A - B))] := by rfl

/-- Verification of Eqs. (16)–(17): `vandermondeCoeffMatrix A B *
vandermondeInvMatrix A B = 1` whenever `A ≠ 0`, `B ≠ 0`, `A + B ≠ 0`, and `A - B ≠ 0`. -/
theorem vandermondeCoeffMatrix_mul_inv {A B : ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAdd : A + B ≠ 0) (hSub : A - B ≠ 0) :
    vandermondeCoeffMatrix A B * vandermondeInvMatrix A B = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vandermondeCoeffMatrix, vandermondeInvMatrix, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    field_simp [hA, hB, hAdd, hSub] <;>
    ring

/-- Explicit coefficient vector `(k_0, k_1, k_2, k_3)` obtained from Eq. (17) by
multiplying `vandermondeInvMatrix A B` against the initial-value vector of Eq. (14). -/
theorem vandermondeInvMatrix_mul_init {lam p c alpha beta : ℝ}
    (hA : charFreqA lam p c alpha beta ≠ 0)
    (hB : charFreqB lam p c alpha beta ≠ 0)
    (hAdd : charFreqA lam p c alpha beta + charFreqB lam p c alpha beta ≠ 0)
    (hSub : charFreqA lam p c alpha beta - charFreqB lam p c alpha beta ≠ 0) :
    let A := charFreqA lam p c alpha beta
    let B := charFreqB lam p c alpha beta
    let rhs : Fin 4 → ℂ := ![1, (lam : ℂ),
      (lam : ℂ) ^ 2 - (c : ℂ) ^ 2 * ((alpha : ℂ) ^ 2 + (beta : ℂ) ^ 2) / 2,
      (lam : ℂ) ^ 3 - (lam : ℂ) * (c : ℂ) ^ 2 *
        ((alpha : ℂ) ^ 2 - (1 - 2 * p) * alpha * beta + (beta : ℂ) ^ 2)]
    (vandermondeInvMatrix A B).mulVec rhs =
      ![(1 / 4 : ℂ) * (1 + (lam : ℂ) * p / A) * (1 + (lam : ℂ) * (1 - p) / B),
        (1 / 4 : ℂ) * (1 + (lam : ℂ) * p / A) * (1 - (lam : ℂ) * (1 - p) / B),
        (1 / 4 : ℂ) * (1 - (lam : ℂ) * p / A) * (1 - (lam : ℂ) * (1 - p) / B),
        (1 / 4 : ℂ) * (1 - (lam : ℂ) * p / A) * (1 + (lam : ℂ) * (1 - p) / B)] := by
  intro A B rhs
  have hA2 : A ^ 2 = (lam : ℂ) ^ 2 * (p : ℂ) ^ 2 -
      (1 / 4 : ℂ) * (c : ℂ) ^ 2 * ((alpha : ℂ) - (beta : ℂ)) ^ 2 := charFreqA_sq lam p c alpha beta
  have hB2 : B ^ 2 = (lam : ℂ) ^ 2 * (1 - (p : ℂ)) ^ 2 -
      (1 / 4 : ℂ) * (c : ℂ) ^ 2 * ((alpha : ℂ) + (beta : ℂ)) ^ 2 := charFreqB_sq lam p c alpha beta
  have h_ic2 : (lam : ℂ) ^ 2 - (c : ℂ) ^ 2 * ((alpha : ℂ) ^ 2 + (beta : ℂ) ^ 2) / 2 =
      2 * (lam : ℂ) ^ 2 * (p : ℂ) * (1 - (p : ℂ)) + A ^ 2 + B ^ 2 := by
    rw [hA2, hB2]; ring
  have h_ic3 : (lam : ℂ) ^ 3 - (lam : ℂ) * (c : ℂ) ^ 2 *
      ((alpha : ℂ) ^ 2 - (1 - 2 * (p : ℂ)) * alpha * beta + (beta : ℂ) ^ 2) =
      2 * (lam : ℂ) * (A ^ 2 + B ^ 2) + (lam : ℂ) * (1 - 2 * (p : ℂ)) * (A ^ 2 - B ^ 2) := by
    rw [hA2, hB2]; ring
  have hrhs_eq : rhs = ![1, (lam : ℂ),
      2 * (lam : ℂ) ^ 2 * (p : ℂ) * (1 - (p : ℂ)) + A ^ 2 + B ^ 2,
      2 * (lam : ℂ) * (A ^ 2 + B ^ 2) + (lam : ℂ) * (1 - 2 * (p : ℂ)) * (A ^ 2 - B ^ 2)] := by
    dsimp only [rhs]; rw [h_ic2, h_ic3]
  have hA' : A ≠ 0 := hA
  have hB' : B ≠ 0 := hB
  have hAdd' : A + B ≠ 0 := hAdd
  have hSub' : A - B ≠ 0 := hSub
  rw [hrhs_eq]
  ext i
  fin_cases i <;>
    (simp [vandermondeInvMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four];
      field_simp [hA', hB', hAdd', hSub'];
      ring)

/-! ### 4. Correlated bivariate Gaussian transition density -/

/-- Limiting correlated bivariate Brownian transition density:
`(√(p(1 - p)) / (π t)) exp(-(x² + y² + 2 x y (1 - 2p)) / (2t))`. -/
def hydroGaussianDensity (p x y t : ℝ) : ℝ :=
  (Real.sqrt (p * (1 - p)) / (Real.pi * t)) *
    Real.exp (-(x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * p)) / (2 * t))

/-- Definitional unfolding of `hydroGaussianDensity`. -/
theorem hydroGaussianDensity_def (p x y t : ℝ) :
    hydroGaussianDensity p x y t =
      (Real.sqrt (p * (1 - p)) / (Real.pi * t)) *
        Real.exp (-(x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * p)) / (2 * t)) := by rfl

/-- The limiting bivariate Gaussian density Eq. (20) is a classical solution
to the correlated heat equation Eq. (9) for all `p ∈ (0, 1)`, `t > 0`, and
`(x, y) ∈ ℝ²`. -/
theorem hydroGaussianDensity_solves_hydroPde {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x y t : ℝ} (ht : 0 < t) :
    hydroDiffusionOp p (fun q ↦ hydroGaussianDensity p q.1 q.2.1 q.2.2) (x, y, t) = 0 := by
  have hp0' : p ≠ 0 := ne_of_gt hp0
  have h1mp : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  have ht' : t ≠ 0 := ne_of_gt ht
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  set C : ℝ := Real.sqrt (p * (1 - p)) / Real.pi
  set Q : ℝ × ℝ → ℝ := fun w ↦ w.1 ^ 2 + w.2 ^ 2 + 2 * w.1 * w.2 * (1 - 2 * p)
  have hfun : (fun q : ℝ × ℝ × ℝ ↦ hydroGaussianDensity p q.1 q.2.1 q.2.2) =
      fun q ↦ (C / q.2.2) * Real.exp (-Q (q.1, q.2.1) / (2 * q.2.2)) := by
    ext q
    simp only [hydroGaussianDensity, C, Q]
    ring
  have h_negQ_x : ∀ a b s : ℝ, s ≠ 0 →
      HasDerivAt (fun ξ : ℝ ↦ -Q (ξ, b) / (2 * s)) (-(a + b * (1 - 2 * p)) / s) a := by
    intro a b s hs
    have heq : (fun ξ : ℝ ↦ -Q (ξ, b) / (2 * s)) =
        fun ξ ↦ -(ξ ^ 2 + b ^ 2 + (2 * b * (1 - 2 * p)) * ξ) / (2 * s) := by
      ext ξ; dsimp only [Q]; ring
    rw [heq]
    have hQ : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2 + b ^ 2 + (2 * b * (1 - 2 * p)) * ξ)
        (2 * a ^ (2 - 1) + 0 + (2 * b * (1 - 2 * p)) * 1) a :=
      ((hasDerivAt_pow 2 a).fun_add (hasDerivAt_const a (b ^ 2))).fun_add
        ((hasDerivAt_id a).const_mul (2 * b * (1 - 2 * p)))
    refine (hQ.fun_neg.div_const (2 * s)).congr_deriv ?_
    field_simp [hs]; ring
  have h_negQ_y : ∀ a b s : ℝ, s ≠ 0 →
      HasDerivAt (fun η : ℝ ↦ -Q (a, η) / (2 * s)) (-(b + a * (1 - 2 * p)) / s) b := by
    intro a b s hs
    have heq : (fun η : ℝ ↦ -Q (a, η) / (2 * s)) =
        fun η ↦ -(a ^ 2 + η ^ 2 + (2 * a * (1 - 2 * p)) * η) / (2 * s) := by
      ext η; dsimp only [Q]; ring
    rw [heq]
    have hQ : HasDerivAt (fun η : ℝ ↦ a ^ 2 + η ^ 2 + (2 * a * (1 - 2 * p)) * η)
        (0 + 2 * b ^ (2 - 1) + (2 * a * (1 - 2 * p)) * 1) b :=
      ((hasDerivAt_const b (a ^ 2)).fun_add (hasDerivAt_pow 2 b)).fun_add
        ((hasDerivAt_id b).const_mul (2 * a * (1 - 2 * p)))
    refine (hQ.fun_neg.div_const (2 * s)).congr_deriv ?_
    field_simp [hs]; ring
  have h_exp_x : ∀ a b s : ℝ, s ≠ 0 →
      HasDerivAt (fun ξ : ℝ ↦ Real.exp (-Q (ξ, b) / (2 * s)))
        (Real.exp (-Q (a, b) / (2 * s)) * (-(a + b * (1 - 2 * p)) / s)) a := fun a b s hs ↦
    (Real.hasDerivAt_exp _).comp a (h_negQ_x a b s hs)
  have h_exp_y : ∀ a b s : ℝ, s ≠ 0 →
      HasDerivAt (fun η : ℝ ↦ Real.exp (-Q (a, η) / (2 * s)))
        (Real.exp (-Q (a, b) / (2 * s)) * (-(b + a * (1 - 2 * p)) / s)) b := fun a b s hs ↦
    (Real.hasDerivAt_exp _).comp b (h_negQ_y a b s hs)
  have hpx_val : ∀ a b s : ℝ, s ≠ 0 →
      partialX (fun q ↦ (C / q.2.2) * Real.exp (-Q (q.1, q.2.1) / (2 * q.2.2))) (a, b, s) =
        (C / s) * Real.exp (-Q (a, b) / (2 * s)) * (-(a + b * (1 - 2 * p)) / s) := by
    intro a b s hs
    rw [partialX_def, ((h_exp_x a b s hs).const_mul (C / s)).deriv]; ring
  have hpy_val : ∀ a b s : ℝ, s ≠ 0 →
      partialY (fun q ↦ (C / q.2.2) * Real.exp (-Q (q.1, q.2.1) / (2 * q.2.2))) (a, b, s) =
        (C / s) * Real.exp (-Q (a, b) / (2 * s)) * (-(b + a * (1 - 2 * p)) / s) := by
    intro a b s hs
    rw [partialY_def, ((h_exp_y a b s hs).const_mul (C / s)).deriv]; ring
  have hpt_val : partialT (fun q ↦ (C / q.2.2) * Real.exp (-Q (q.1, q.2.1) / (2 * q.2.2)))
      (x, y, t) =
      (C / t) * Real.exp (-Q (x, y) / (2 * t)) * (-1 / t + Q (x, y) / (2 * t ^ 2)) := by
    have hfun_t : (fun s : ℝ ↦ (C / s) * Real.exp (-Q (x, y) / (2 * s))) =
        fun s ↦ (C * s⁻¹) * Real.exp ((-Q (x, y) / 2) * s⁻¹) := by ext s; ring_nf
    rw [partialT_def, hfun_t]
    have h1 : HasDerivAt (fun s : ℝ ↦ C * s⁻¹) (C * -(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht').const_mul C
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp ((-Q (x, y) / 2) * s⁻¹))
        (Real.exp ((-Q (x, y) / 2) * t⁻¹) * ((-Q (x, y) / 2) * -(t ^ 2)⁻¹)) t :=
      (Real.hasDerivAt_exp _).comp t ((hasDerivAt_inv ht').const_mul (-Q (x, y) / 2))
    rw [(h1.fun_mul h2).deriv, show (-Q (x, y) / 2) * t⁻¹ = -Q (x, y) / (2 * t) by ring]
    field_simp [ht']
  have hpxx_val : partialX
      (partialX (fun q ↦ (C / q.2.2) * Real.exp (-Q (q.1, q.2.1) / (2 * q.2.2)))) (x, y, t) =
      (C / t) * Real.exp (-Q (x, y) / (2 * t)) *
        ((-(x + y * (1 - 2 * p)) / t) ^ 2 - 1 / t) := by
    have heq : (fun ξ : ℝ ↦
        partialX (fun q ↦ (C / q.2.2) * Real.exp (-Q (q.1, q.2.1) / (2 * q.2.2))) (ξ, y, t)) =
        fun ξ ↦ ((C / t) * Real.exp (-Q (ξ, y) / (2 * t))) * (-(ξ + y * (1 - 2 * p)) / t) := by
      ext ξ; exact hpx_val ξ y t ht'
    rw [partialX_def, heq]
    have h1 := (h_exp_x x y t ht').const_mul (C / t)
    have h2 : HasDerivAt (fun ξ : ℝ ↦ -(ξ + y * (1 - 2 * p)) / t) (-1 / t) x := by
      refine (((hasDerivAt_id x).fun_add
        (hasDerivAt_const x (y * (1 - 2 * p)))).fun_neg.div_const t).congr_deriv ?_
      ring
    rw [(h1.fun_mul h2).deriv]; ring
  have hpyy_val : partialY
      (partialY (fun q ↦ (C / q.2.2) * Real.exp (-Q (q.1, q.2.1) / (2 * q.2.2)))) (x, y, t) =
      (C / t) * Real.exp (-Q (x, y) / (2 * t)) *
        ((-(y + x * (1 - 2 * p)) / t) ^ 2 - 1 / t) := by
    have heq : (fun η : ℝ ↦
        partialY (fun q ↦ (C / q.2.2) * Real.exp (-Q (q.1, q.2.1) / (2 * q.2.2))) (x, η, t)) =
        fun η ↦ ((C / t) * Real.exp (-Q (x, η) / (2 * t))) * (-(η + x * (1 - 2 * p)) / t) := by
      ext η; exact hpy_val x η t ht'
    rw [partialY_def, heq]
    have h1 := (h_exp_y x y t ht').const_mul (C / t)
    have h2 : HasDerivAt (fun η : ℝ ↦ -(η + x * (1 - 2 * p)) / t) (-1 / t) y := by
      refine (((hasDerivAt_id y).fun_add
        (hasDerivAt_const y (x * (1 - 2 * p)))).fun_neg.div_const t).congr_deriv ?_
      ring
    rw [(h1.fun_mul h2).deriv]; ring
  have hpxy_val : partialX
      (partialY (fun q ↦ (C / q.2.2) * Real.exp (-Q (q.1, q.2.1) / (2 * q.2.2)))) (x, y, t) =
      (C / t) * Real.exp (-Q (x, y) / (2 * t)) *
        ((-(x + y * (1 - 2 * p)) / t) * (-(y + x * (1 - 2 * p)) / t) - (1 - 2 * p) / t) := by
    have heq : (fun ξ : ℝ ↦
        partialY (fun q ↦ (C / q.2.2) * Real.exp (-Q (q.1, q.2.1) / (2 * q.2.2))) (ξ, y, t)) =
        fun ξ ↦ ((C / t) * Real.exp (-Q (ξ, y) / (2 * t))) * (-(y + ξ * (1 - 2 * p)) / t) := by
      ext ξ; exact hpy_val ξ y t ht'
    rw [partialX_def, heq]
    have h1 := (h_exp_x x y t ht').const_mul (C / t)
    have h2 : HasDerivAt (fun ξ : ℝ ↦ -(y + ξ * (1 - 2 * p)) / t) (-(1 - 2 * p) / t) x := by
      refine (((hasDerivAt_const x y).fun_add
        ((hasDerivAt_id x).mul_const (1 - 2 * p))).fun_neg.div_const t).congr_deriv ?_
      ring
    rw [(h1.fun_mul h2).deriv]; ring
  rw [hfun]
  unfold hydroDiffusionOp
  rw [laplacianXY_def, hpt_val, hpxx_val, hpyy_val, hpxy_val]
  dsimp only [Q]
  field_simp [hp0', h1mp, ht']
  ring

end Papers.arxiv_2408_01825

end
