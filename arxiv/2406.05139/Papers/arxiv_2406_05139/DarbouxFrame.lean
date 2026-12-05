module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "A Geometric
   Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an
   Extended Darboux Frame Field in $E^{4}$", arXiv:2406.05139 (v1),
   https://arxiv.org/abs/2406.05139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.TripleCross
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Coordinate Partial Calculus, Ternary Cross Product, and Extended Darboux Frame

This module develops under standard Lean axioms the coordinate partial calculus on $\mathbb{R}^2$,
the Euclidean ternary cross product on $\mathbb{R}^4$, the Betchov–Da Rios equation, the oriented
hypersurface normal construction, and the Gram–Schmidt extended Darboux frame field of the second
kind (`ED²`-frame) from Section 1 of Ahmet Kazan and Mustafa Altın, arXiv:2406.05139 (v1):

1. **Coordinate partial calculus (`EuclideanSpace ℝ (Fin 2)`)**: `pt2`, `coordE0`, `coordE1`,
   `partialU`, `partialV`, `partialUU`, `partialUUU`, `partialUUUU`, Schwarz symmetry, smooth
   propagation, and algebraic derivative rules.
2. **Four-dimensional ternary cross product (`EuclideanSpace ℝ (Fin 4)`)**: `tripleCross4` with
   trilinearity, swap identities, determinant pairing, Gram-norm and linear-independence criteria,
   orthonormal expansion, and `ContDiffAt`/`ContDiffOn`/`ContDiff` propagation.
3. **Betchov–Da Rios equation and Gram–Schmidt `ED²`-frame**: `IsBetchovDaRiosSolutionOn`,
   `IsOrientedHypersurfaceNormalOn`, `gramSchmidtED2Raw`, `gramSchmidtED2E`, `ED2Frame`,
   `ed2_darboux_equations_of_gramSchmidt`, `ED2Frame.ofGramSchmidt` ($\kappa_n \ne 0$,
   $\tau_g^1 \ne 0$), and a curved-hypersurface witness `exists_orientedHypersurface_ed2Frame`.

## Main declarations

* `Papers.arxiv_2406_05139.pt2`, `coordE0`, `coordE1`, `partialU`, `partialV`, `partialUU`,
  `partialUUU`, `partialUUUU`, `partialV_partialU_eq_partialU_partialV`.
* `Papers.arxiv_2406_05139.tripleCross4`, `tripleCross4_ne_zero_iff_linearIndependent`,
  `norm_tripleCross4_of_orthonormal`, `eq_sum_orthonormal_four`, `contDiffAt_tripleCross4`,
  `contDiffOn_tripleCross4`, `contDiff_tripleCross4`.
* `Papers.arxiv_2406_05139.IsBetchovDaRiosSolutionOn`, `IsOrientedHypersurfaceNormalOn`,
  `gramSchmidtED2Raw`, `gramSchmidtED2E`, `not_linearIndependent_three_iff_collinear_N`,
  `gramSchmidtED2Raw_ne_zero_of_linearIndependent`, `contDiffAt_gramSchmidtED2E`,
  `contDiffOn_gramSchmidtED2E`, `ED2Frame`, `ED2Frame.ed2_darboux_equations_of_gramSchmidt`,
  `ED2Frame.ofGramSchmidt`, `ED2Frame.ofGramSchmidt_kn_ne_zero`,
  `ED2Frame.ofGramSchmidt_tg1_ne_zero`, `exists_orientedHypersurface_ed2Frame`.

## Source correspondence

* Section 1 (lines 88–194): Eq. `(1.1)` (`IsBetchovDaRiosSolutionOn`); hypersurface normal setup
  (`IsOrientedHypersurfaceNormalOn`); Gram–Schmidt orthonormalization (`gramSchmidtED2Raw`,
  `gramSchmidtED2E`, `ED2Frame.ofGramSchmidt`); Eq. `(1.2)` (`ED2Frame`,
  `ED2Frame.ed2_darboux_equations_of_gramSchmidt`).

## Formalization Notes

None for Section 1.
-/

@[expose] public section

open Matrix WithLp
open scoped ContDiff Matrix Real RealInnerProductSpace Topology

noncomputable section
namespace Papers.arxiv_2406_05139

/-! ### 1. Coordinate Partial Calculus on `EuclideanSpace ℝ (Fin 2)` -/

section PartialCalculus
/-- Construct a point `(u, v)` in `EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := toLp 2 ![u, v]
theorem pt2_def (u v : ℝ) : pt2 u v = toLp 2 ![u, v] := rfl
@[simp, grind =] theorem pt2_zero (u v : ℝ) : pt2 u v 0 = u := rfl
@[simp, grind =] theorem pt2_one (u v : ℝ) : pt2 u v 1 = v := rfl
@[simp] theorem pt2_self (p : EuclideanSpace ℝ (Fin 2)) : pt2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl
/-- Standard unit coordinate vector $(1, 0)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def coordE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
/-- Standard unit coordinate vector $(0, 1)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def coordE1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
theorem coordE0_def : coordE0 = EuclideanSpace.single (0 : Fin 2) 1 := rfl
theorem coordE1_def : coordE1 = EuclideanSpace.single (1 : Fin 2) 1 := rfl
section Defs
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- First directional partial derivative along `u` (coordinate `0`). -/
def partialU (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  deriv (fun u ↦ f (pt2 u (p 1))) (p 0)
/-- First directional partial derivative along `v` (coordinate `1`). -/
def partialV (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  deriv (fun v ↦ f (pt2 (p 0) v)) (p 1)
/-- Second iterated `u`-partial derivative `∂²f/∂u²`. -/
def partialUU (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  partialU (partialU f) p
/-- Third iterated `u`-partial derivative `∂³f/∂u³`. -/
def partialUUU (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  partialU (partialUU f) p
/-- Fourth iterated `u`-partial derivative `∂⁴f/∂u⁴`. -/
def partialUUUU (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  partialU (partialUUU f) p
theorem partialU_def (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) :
    partialU f p = deriv (fun u ↦ f (pt2 u (p 1))) (p 0) := rfl
theorem partialV_def (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) :
    partialV f p = deriv (fun v ↦ f (pt2 (p 0) v)) (p 1) := rfl
theorem partialUU_def (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) :
    partialUU f p = partialU (partialU f) p := rfl
theorem partialUUU_def (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) :
    partialUUU f p = partialU (partialUU f) p := rfl
theorem partialUUUU_def (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) :
    partialUUUU f p = partialU (partialUUU f) p := rfl
end Defs
private lemma hasDerivAt_pt2_u (u v : ℝ) : HasDerivAt (fun t ↦ pt2 t v) coordE0 u := by
  have hfun : (fun t ↦ pt2 t v) = fun t ↦ pt2 0 v + t • coordE0 := by
    funext t; ext i; fin_cases i <;> simp [coordE0]
  rw [hfun]
  simpa only [id_eq, one_smul] using ((hasDerivAt_id u).smul_const coordE0).const_add (pt2 0 v)
private lemma hasDerivAt_pt2_v (u v : ℝ) : HasDerivAt (fun t ↦ pt2 u t) coordE1 v := by
  have hfun : (fun t ↦ pt2 u t) = fun t ↦ pt2 u 0 + t • coordE1 := by
    funext t; ext i; fin_cases i <;> simp [coordE1]
  rw [hfun]
  simpa only [id_eq, one_smul] using ((hasDerivAt_id v).smul_const coordE1).const_add (pt2 u 0)
section NormedRules
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
/-- Fréchet-derivative representation of `partialU` and `partialV` at a differentiable point. -/
theorem partialU_eq_fderiv (hf : DifferentiableAt ℝ f p) :
    partialU f p = fderiv ℝ f p (EuclideanSpace.single (0 : Fin 2) 1) := by
  rw [partialU_def]
  have hf' : HasFDerivAt f (fderiv ℝ f p) (pt2 (p 0) (p 1)) := by
    simpa only [pt2_self p] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (p 0) (hasDerivAt_pt2_u (p 0) (p 1))).deriv
theorem partialV_eq_fderiv (hf : DifferentiableAt ℝ f p) :
    partialV f p = fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1) := by
  rw [partialV_def]
  have hf' : HasFDerivAt f (fderiv ℝ f p) (pt2 (p 0) (p 1)) := by
    simpa only [pt2_self p] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (p 1) (hasDerivAt_pt2_v (p 0) (p 1))).deriv
private lemma eventually_differentiableAt_of_contDiffAt {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffAt ℝ n f p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q := by
  filter_upwards [(hf.of_le hn).eventually (by simp)] with q hq; exact hq.differentiableAt_one

/-- Smoothness (`ContDiffAt`, `ContDiffOn`, and `ContDiff`) of `partialU` and `partialV`. -/
theorem contDiffAt_partialU (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (partialU f) p := by
  have h_eq : partialU f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q coordE0 := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt (by simp) hf] with q hq
    exact partialU_eq_fderiv hq
  exact ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq h_eq
theorem contDiffAt_partialV (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (partialV f) p := by
  have h_eq : partialV f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q coordE1 := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt (by simp) hf] with q hq
    exact partialV_eq_fderiv hq
  exact ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq h_eq
theorem contDiffOn_partialU {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (partialU f) U :=
  fun _ hp ↦ (contDiffAt_partialU (hf.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt
theorem contDiffOn_partialV {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (partialV f) U :=
  fun _ hp ↦ (contDiffAt_partialV (hf.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt
theorem contDiff_partialU (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialU f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialU hf.contDiffAt
theorem contDiff_partialV (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialV f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialV hf.contDiffAt

/-- Schwarz mixed-partial symmetry at a `C²` point of `f : EuclideanSpace ℝ (Fin 2) → F`. -/
theorem partialV_partialU_eq_partialU_partialV (hf : ContDiffAt ℝ 2 f p) :
    partialV (partialU f) p = partialU (partialV f) p := by
  have h_evU : partialU f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q coordE0 := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt (by norm_num) hf] with q hq
    exact partialU_eq_fderiv hq
  have h_evV : partialV f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q coordE1 := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt (by norm_num) hf] with q hq
    exact partialV_eq_fderiv hq
  have hdU : HasFDerivAt (partialU f) ((fderiv ℝ (fderiv ℝ f) p).flip coordE0) p :=
    (hf.hasFDerivAt_fderiv_apply le_rfl coordE0).congr_of_eventuallyEq h_evU
  have hdV : HasFDerivAt (partialV f) ((fderiv ℝ (fderiv ℝ f) p).flip coordE1) p :=
    (hf.hasFDerivAt_fderiv_apply le_rfl coordE1).congr_of_eventuallyEq h_evV
  rw [partialV_eq_fderiv hdU.differentiableAt, partialU_eq_fderiv hdV.differentiableAt,
    hdU.fderiv, hdV.fderiv]
  change fderiv ℝ (fderiv ℝ f) p coordE1 coordE0 = fderiv ℝ (fderiv ℝ f) p coordE0 coordE1
  exact (hf.isSymmSndFDerivAt (by simp)).eq coordE1 coordE0

/-- One-dimensional slice derivatives and local open-set congruence for `partialU`/`partialV`. -/
theorem hasDerivAt_partialU (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun u ↦ f (pt2 u (p 1))) (partialU f p) (p 0) := by
  rw [partialU_eq_fderiv hf]
  have hf' : HasFDerivAt f (fderiv ℝ f p) (pt2 (p 0) (p 1)) := by
    simpa only [pt2_self p] using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (p 0) (hasDerivAt_pt2_u (p 0) (p 1))
theorem hasDerivAt_partialV (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun v ↦ f (pt2 (p 0) v)) (partialV f p) (p 1) := by
  rw [partialV_eq_fderiv hf]
  have hf' : HasFDerivAt f (fderiv ℝ f p) (pt2 (p 0) (p 1)) := by
    simpa only [pt2_self p] using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (p 1) (hasDerivAt_pt2_v (p 0) (p 1))
theorem partialU_congr_on {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hp : p ∈ U)
    (hfg : ∀ q ∈ U, f q = g q) : partialU f p = partialU g p := by
  rw [partialU_def, partialU_def]
  have hp0 : pt2 (p 0) (p 1) ∈ U := by simpa [pt2_self] using hp
  have hev : ∀ᶠ u in 𝓝 (p 0), pt2 u (p 1) ∈ U :=
    (hasDerivAt_pt2_u (p 0) (p 1)).continuousAt.preimage_mem_nhds (hU.mem_nhds hp0)
  exact Filter.EventuallyEq.deriv_eq (hev.mono fun _ hu ↦ hfg _ hu)
theorem partialV_congr_on {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hp : p ∈ U)
    (hfg : ∀ q ∈ U, f q = g q) : partialV f p = partialV g p := by
  rw [partialV_def, partialV_def]
  have hp0 : pt2 (p 0) (p 1) ∈ U := by simpa [pt2_self] using hp
  have hev : ∀ᶠ v in 𝓝 (p 1), pt2 (p 0) v ∈ U :=
    (hasDerivAt_pt2_v (p 0) (p 1)).continuousAt.preimage_mem_nhds (hU.mem_nhds hp0)
  exact Filter.EventuallyEq.deriv_eq (hev.mono fun _ hv ↦ hfg _ hv)

theorem partialU_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ f q + g q) p = partialU f p + partialU g p :=
  ((hasDerivAt_partialU hf).fun_add (hasDerivAt_partialU hg)).deriv
theorem partialV_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialV (fun q ↦ f q + g q) p = partialV f p + partialV g p :=
  ((hasDerivAt_partialV hf).fun_add (hasDerivAt_partialV hg)).deriv
theorem partialU_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ f q - g q) p = partialU f p - partialU g p :=
  ((hasDerivAt_partialU hf).fun_sub (hasDerivAt_partialU hg)).deriv
theorem partialV_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialV (fun q ↦ f q - g q) p = partialV f p - partialV g p :=
  ((hasDerivAt_partialV hf).fun_sub (hasDerivAt_partialV hg)).deriv
theorem partialU_neg : partialU (fun q ↦ -f q) p = -partialU f p := by
  rw [partialU_def, partialU_def]; exact deriv.neg
theorem partialV_neg : partialV (fun q ↦ -f q) p = -partialV f p := by
  rw [partialV_def, partialV_def]; exact deriv.neg
theorem partialU_smul {c : EuclideanSpace ℝ (Fin 2) → ℝ} (hc : DifferentiableAt ℝ c p)
    (hf : DifferentiableAt ℝ f p) :
    partialU (fun q ↦ c q • f q) p = partialU c p • f p + c p • partialU f p := by
  rw [partialU_def]
  simpa only [pt2_self, add_comm] using
    ((hasDerivAt_partialU hc).fun_smul (hasDerivAt_partialU hf)).deriv
theorem partialV_smul {c : EuclideanSpace ℝ (Fin 2) → ℝ} (hc : DifferentiableAt ℝ c p)
    (hf : DifferentiableAt ℝ f p) :
    partialV (fun q ↦ c q • f q) p = partialV c p • f p + c p • partialV f p := by
  rw [partialV_def]
  simpa only [pt2_self, add_comm] using
    ((hasDerivAt_partialV hc).fun_smul (hasDerivAt_partialV hf)).deriv
theorem partialU_const (c : F) (p : EuclideanSpace ℝ (Fin 2)) : partialU (fun _ ↦ c) p = 0 := by
  simp only [partialU_def, deriv_const]
theorem partialV_const (c : F) (p : EuclideanSpace ℝ (Fin 2)) : partialV (fun _ ↦ c) p = 0 := by
  simp only [partialV_def, deriv_const]
theorem partialU_const_smul (c : ℝ) (hf : DifferentiableAt ℝ f p) :
    partialU (fun q ↦ c • f q) p = c • partialU f p :=
  ((hasDerivAt_partialU hf).const_smul c).deriv
theorem partialV_const_smul (c : ℝ) (hf : DifferentiableAt ℝ f p) :
    partialV (fun q ↦ c • f q) p = c • partialV f p :=
  ((hasDerivAt_partialV hf).const_smul c).deriv
end NormedRules

section RealAndInnerRules
variable {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
theorem partialU_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ f q * g q) p = partialU f p * g p + f p * partialU g p := by
  rw [partialU_def]
  simpa only [pt2_self] using ((hasDerivAt_partialU hf).fun_mul (hasDerivAt_partialU hg)).deriv
theorem partialV_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialV (fun q ↦ f q * g q) p = partialV f p * g p + f p * partialV g p := by
  rw [partialV_def]
  simpa only [pt2_self] using ((hasDerivAt_partialV hf).fun_mul (hasDerivAt_partialV hg)).deriv
theorem partialU_div (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    partialU (fun q ↦ f q / g q) p = (partialU f p * g p - f p * partialU g p) / (g p) ^ 2 := by
  have h := (hasDerivAt_partialU hf).fun_div (hasDerivAt_partialU hg)
    (by simpa only [pt2_self] using hg0)
  rw [partialU_def]; simpa only [pt2_self] using h.deriv
theorem partialV_div (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    partialV (fun q ↦ f q / g q) p = (partialV f p * g p - f p * partialV g p) / (g p) ^ 2 := by
  have h := (hasDerivAt_partialV hf).fun_div (hasDerivAt_partialV hg)
    (by simpa only [pt2_self] using hg0)
  rw [partialV_def]; simpa only [pt2_self] using h.deriv
theorem partialU_pow (hf : DifferentiableAt ℝ f p) (n : ℕ) :
    partialU (fun q ↦ f q ^ n) p = (n : ℝ) * f p ^ (n - 1) * partialU f p := by
  rw [partialU_def]
  simpa only [pt2_self, mul_assoc] using ((hasDerivAt_partialU hf).fun_pow n).deriv
theorem partialV_pow (hf : DifferentiableAt ℝ f p) (n : ℕ) :
    partialV (fun q ↦ f q ^ n) p = (n : ℝ) * f p ^ (n - 1) * partialV f p := by
  rw [partialV_def]
  simpa only [pt2_self, mul_assoc] using ((hasDerivAt_partialV hf).fun_pow n).deriv
theorem partialU_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f p) :
    partialU (fun q ↦ c * f q) p = c * partialU f p := ((hasDerivAt_partialU hf).const_mul c).deriv
theorem partialV_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f p) :
    partialV (fun q ↦ c * f q) p = c * partialV f p := ((hasDerivAt_partialV hf).const_mul c).deriv
end RealAndInnerRules

theorem partialU_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ ⟪f q, g q⟫) p = ⟪partialU f p, g p⟫ + ⟪f p, partialU g p⟫ := by
  rw [partialU_def]
  simpa only [pt2_self, add_comm] using
    ((hasDerivAt_partialU hf).inner ℝ (hasDerivAt_partialU hg)).deriv
theorem partialV_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialV (fun q ↦ ⟪f q, g q⟫) p = ⟪partialV f p, g p⟫ + ⟪f p, partialV g p⟫ := by
  rw [partialV_def]
  simpa only [pt2_self, add_comm] using
    ((hasDerivAt_partialV hf).inner ℝ (hasDerivAt_partialV hg)).deriv

end PartialCalculus

/-! ### 2. Four-Dimensional Euclidean Ternary Cross Product -/

section TripleCross4

/-- Ternary cross product $x \times y \times z$ in `EuclideanSpace ℝ (Fin 4)`, lifted from
`Matrix.tripleCross`. -/
def tripleCross4 (x y z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 (Matrix.tripleCross (ofLp x) (ofLp y) (ofLp z))
theorem tripleCross4_def (x y z : EuclideanSpace ℝ (Fin 4)) :
    tripleCross4 x y z = toLp 2 (Matrix.tripleCross (ofLp x) (ofLp y) (ofLp z)) := rfl
@[simp, grind =] theorem tripleCross4_apply (x y z : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    tripleCross4 x y z i = Matrix.tripleCross (ofLp x) (ofLp y) (ofLp z) i := rfl

section Algebra
variable (w x₁ x₂ x y₁ y₂ y z₁ z₂ z : EuclideanSpace ℝ (Fin 4))
theorem tripleCross4_add_left :
    tripleCross4 (x₁ + x₂) y z = tripleCross4 x₁ y z + tripleCross4 x₂ y z := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_add_left]
theorem tripleCross4_add_mid :
    tripleCross4 x (y₁ + y₂) z = tripleCross4 x y₁ z + tripleCross4 x y₂ z := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_add_mid]
theorem tripleCross4_add_right :
    tripleCross4 x y (z₁ + z₂) = tripleCross4 x y z₁ + tripleCross4 x y z₂ := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_add_right]
theorem tripleCross4_sub_left :
    tripleCross4 (x₁ - x₂) y z = tripleCross4 x₁ y z - tripleCross4 x₂ y z := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_sub_left]
theorem tripleCross4_sub_mid :
    tripleCross4 x (y₁ - y₂) z = tripleCross4 x y₁ z - tripleCross4 x y₂ z := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_sub_mid]
theorem tripleCross4_sub_right :
    tripleCross4 x y (z₁ - z₂) = tripleCross4 x y z₁ - tripleCross4 x y z₂ := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_sub_right]
@[simp] theorem tripleCross4_neg_left : tripleCross4 (-x) y z = -tripleCross4 x y z := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_neg_left]
@[simp] theorem tripleCross4_neg_mid : tripleCross4 x (-y) z = -tripleCross4 x y z := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_neg_mid]
@[simp] theorem tripleCross4_neg_right : tripleCross4 x y (-z) = -tripleCross4 x y z := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_neg_right]
@[simp] theorem tripleCross4_zero_left : tripleCross4 0 y z = 0 := by ext i; simp [tripleCross4]
@[simp] theorem tripleCross4_zero_mid : tripleCross4 x 0 z = 0 := by ext i; simp [tripleCross4]
@[simp] theorem tripleCross4_zero_right : tripleCross4 x y 0 = 0 := by ext i; simp [tripleCross4]
@[simp] theorem tripleCross4_self_left : tripleCross4 x x z = 0 := by ext i; simp [tripleCross4]
@[simp] theorem tripleCross4_self_right : tripleCross4 x y y = 0 := by ext i; simp [tripleCross4]
@[simp] theorem tripleCross4_self_outer : tripleCross4 x y x = 0 := by ext i; simp [tripleCross4]
theorem tripleCross4_swap_left : tripleCross4 y x z = -tripleCross4 x y z := by
  ext i; rw [tripleCross4_apply, Matrix.tripleCross_swap_left]; rfl
theorem tripleCross4_swap_right : tripleCross4 x z y = -tripleCross4 x y z := by
  ext i; rw [tripleCross4_apply, Matrix.tripleCross_swap_right]; rfl
theorem tripleCross4_swap_outer : tripleCross4 z y x = -tripleCross4 x y z := by
  ext i; rw [tripleCross4_apply, Matrix.tripleCross_swap_outer]; rfl
/-- Pairing `tripleCross4 x y z` against `w` computes `det ![ofLp w, ofLp x, ofLp y, ofLp z]`. -/
theorem inner_tripleCross4_eq_det :
    ⟪w, tripleCross4 x y z⟫ = Matrix.det ![ofLp w, ofLp x, ofLp y, ofLp z] := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact Matrix.tripleCross_dotProduct (ofLp x) (ofLp y) (ofLp z) (ofLp w)
@[simp] theorem inner_tripleCross4_left : ⟪x, tripleCross4 x y z⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact Matrix.tripleCross_dotProduct_self_first (ofLp x) (ofLp y) (ofLp z)
@[simp] theorem inner_tripleCross4_mid : ⟪y, tripleCross4 x y z⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact Matrix.tripleCross_dotProduct_self_second (ofLp x) (ofLp y) (ofLp z)
@[simp] theorem inner_tripleCross4_right : ⟪z, tripleCross4 x y z⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact Matrix.tripleCross_dotProduct_self_third (ofLp x) (ofLp y) (ofLp z)
@[simp] theorem tripleCross4_inner_left : ⟪tripleCross4 x y z, x⟫ = 0 := by
  rw [real_inner_comm, inner_tripleCross4_left]
@[simp] theorem tripleCross4_inner_mid : ⟪tripleCross4 x y z, y⟫ = 0 := by
  rw [real_inner_comm, inner_tripleCross4_mid]
@[simp] theorem tripleCross4_inner_right : ⟪tripleCross4 x y z, z⟫ = 0 := by
  rw [real_inner_comm, inner_tripleCross4_right]
/-- Gram-determinant formula for the squared norm of `tripleCross4 x y z`. -/
theorem norm_tripleCross4_sq :
    ‖tripleCross4 x y z‖ ^ 2 = (Matrix.gramMatrix3 (ofLp x) (ofLp y) (ofLp z)).det := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact Matrix.tripleCross_dotProduct_self (ofLp x) (ofLp y) (ofLp z)
end Algebra

@[simp] theorem tripleCross4_smul_left (c : ℝ) (x y z : EuclideanSpace ℝ (Fin 4)) :
    tripleCross4 (c • x) y z = c • tripleCross4 x y z := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_smul_left]
@[simp] theorem tripleCross4_smul_mid (c : ℝ) (x y z : EuclideanSpace ℝ (Fin 4)) :
    tripleCross4 x (c • y) z = c • tripleCross4 x y z := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_smul_mid]
@[simp] theorem tripleCross4_smul_right (c : ℝ) (x y z : EuclideanSpace ℝ (Fin 4)) :
    tripleCross4 x y (c • z) = c • tripleCross4 x y z := by
  ext i; simp [tripleCross4_def, Matrix.tripleCross_smul_right]
theorem tripleCross4_swap_first_two_eq_neg {N T E : EuclideanSpace ℝ (Fin 4)} :
    tripleCross4 T N E = -tripleCross4 N T E := tripleCross4_swap_left N T E

/-- `tripleCross4 x y z ≠ 0` if and only if `![x, y, z]` is linearly independent over `ℝ`. -/
theorem tripleCross4_ne_zero_iff_linearIndependent {x y z : EuclideanSpace ℝ (Fin 4)} :
    tripleCross4 x y z ≠ 0 ↔ LinearIndependent ℝ ![x, y, z] := by
  have hzero : tripleCross4 x y z = 0 ↔ Matrix.tripleCross (ofLp x) (ofLp y) (ofLp z) = 0 :=
    ⟨fun h ↦ by ext i; exact congrFun (congrArg ofLp h) i, fun h ↦ by ext i; exact congrFun h i⟩
  have hcomp : ![ofLp x, ofLp y, ofLp z] = (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) ∘ ![x, y, z] := by
    ext i j; fin_cases i <;> rfl
  rw [ne_eq, hzero, ← ne_eq, Matrix.tripleCross_ne_zero_iff_linearIndependent, hcomp]
  exact LinearMap.linearIndependent_iff (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap
    (LinearEquiv.ker _)

theorem tripleCross4_eq_zero_iff_not_linearIndependent {x y z : EuclideanSpace ℝ (Fin 4)} :
    tripleCross4 x y z = 0 ↔ ¬ LinearIndependent ℝ ![x, y, z] :=
  (not_iff_comm.mp tripleCross4_ne_zero_iff_linearIndependent).symm

private lemma dotProduct_of_real_inner {x y : EuclideanSpace ℝ (Fin 4)} :
    ofLp x ⬝ᵥ ofLp y = ⟪x, y⟫ := by
  simpa only [star_trivial, dotProduct_comm] using
    (EuclideanSpace.inner_eq_star_dotProduct x y).symm

private lemma norm_tripleCross4_orth_two {e₀ e₁ w : EuclideanSpace ℝ (Fin 4)}
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫ = 0)
    (h02 : ⟪e₀, w⟫ = 0) (h12 : ⟪e₁, w⟫ = 0) : ‖tripleCross4 e₀ e₁ w‖ = ‖w‖ := by
  have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, h01]
  have h20 : ⟪w, e₀⟫ = 0 := by rw [real_inner_comm, h02]
  have h21 : ⟪w, e₁⟫ = 0 := by rw [real_inner_comm, h12]
  have hsq : ‖tripleCross4 e₀ e₁ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_tripleCross4_sq, Matrix.gramMatrix3_def, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      dotProduct_of_real_inner, real_inner_self_eq_norm_sq, h0, h1, h01, h02, h12, h10, h20, h21]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For mutually orthonormal vectors `e₀, e₁, e₂` in `ℝ⁴`, `tripleCross4 e₀ e₁ e₂` has unit norm. -/
theorem norm_tripleCross4_of_orthonormal {e₀ e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) (h02 : ⟪e₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0) :
    ‖tripleCross4 e₀ e₁ e₂‖ = 1 := (norm_tripleCross4_orth_two h0 h1 h01 h02 h12).trans h2

/-- Expansion of any `v ∈ ℝ⁴` along an orthonormal basis `(e₀, e₁, e₂, e₃)` of `ℝ⁴`. -/
theorem eq_sum_orthonormal_four {e₀ e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 4)}
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) (h02 : ⟪e₀, e₂⟫ = 0) (h03 : ⟪e₀, e₃⟫ = 0)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    (v : EuclideanSpace ℝ (Fin 4)) :
    v = ⟪v, e₀⟫ • e₀ + ⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂ + ⟪v, e₃⟫ • e₃ := by
  let f : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![e₀, e₁, e₂, e₃]
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp [f, h0, h1, h2, h3, h01, h02, h03, h12, h13, h23, real_inner_comm]
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hf.linearIndependent).trans (by simp))
  let w := ∑ i : Fin 4, ⟪v, f i⟫ • f i
  have horth : ∀ k : Fin 4, ⟪v - w, f k⟫ = 0 := fun k ↦ by
    rw [inner_sub_left, sum_inner]
    simp [real_inner_smul_left, orthonormal_iff_ite.mp hf]
  have hvw_orth : v - w ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨k, rfl⟩; rw [real_inner_comm]; exact horth k
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hvw : v = w := sub_eq_zero.mp (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal' _ (v - w)).mp (hspan ▸ hvw_orth) (v - w) Submodule.mem_top))
  simpa [w, f, Fin.sum_univ_four, add_assoc] using hvw

private lemma det3_fn (a b c : Fin 3 → ℝ) :
    Matrix.det ![a, b, c] = a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
      a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 :=
  Matrix.det_fin_three (Matrix.of ![a, b, c])

private lemma contDiffWithinAt_det3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v w : E → Fin 3 → ℝ} {s : Set E} {p : E}
    (hu : ∀ j, ContDiffWithinAt ℝ ∞ (fun x ↦ u x j) s p)
    (hv : ∀ j, ContDiffWithinAt ℝ ∞ (fun x ↦ v x j) s p)
    (hw : ∀ j, ContDiffWithinAt ℝ ∞ (fun x ↦ w x j) s p) :
    ContDiffWithinAt ℝ ∞ (fun x ↦ Matrix.det ![u x, v x, w x]) s p := by
  have heq : (fun x ↦ Matrix.det ![u x, v x, w x]) = fun x ↦
      u x 0 * v x 1 * w x 2 - u x 0 * v x 2 * w x 1 - u x 1 * v x 0 * w x 2 +
        u x 1 * v x 2 * w x 0 + u x 2 * v x 0 * w x 1 - u x 2 * v x 1 * w x 0 :=
    funext fun x ↦ det3_fn (u x) (v x) (w x)
  rw [heq]
  exact (((((((hu 0).mul (hv 1)).mul (hw 2)).sub (((hu 0).mul (hv 2)).mul (hw 1))).sub
    (((hu 1).mul (hv 0)).mul (hw 2))).add (((hu 1).mul (hv 2)).mul (hw 0))).add
    (((hu 2).mul (hv 0)).mul (hw 1))).sub (((hu 2).mul (hv 1)).mul (hw 0))

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b c : E → EuclideanSpace ℝ (Fin 4)}
private lemma contDiffWithinAt_tripleCross4 {s : Set E} {p : E}
    (ha : ContDiffWithinAt ℝ ∞ a s p) (hb : ContDiffWithinAt ℝ ∞ b s p)
    (hc : ContDiffWithinAt ℝ ∞ c s p) :
    ContDiffWithinAt ℝ ∞ (fun x ↦ tripleCross4 (a x) (b x) (c x)) s p := by
  have coord (f : E → EuclideanSpace ℝ (Fin 4)) (hf : ContDiffWithinAt ℝ ∞ f s p) (k : Fin 4) :
      ContDiffWithinAt ℝ ∞ (fun x ↦ f x k) s p :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 4 ↦ ℝ) k).contDiff.contDiffAt).comp_contDiffWithinAt
      p hf
  have sub3 (f : E → EuclideanSpace ℝ (Fin 4)) (hf : ContDiffWithinAt ℝ ∞ f s p)
      (i₀ i₁ i₂ : Fin 4) (j : Fin 3) :
      ContDiffWithinAt ℝ ∞ (fun x ↦ (![f x i₀, f x i₁, f x i₂] : Fin 3 → ℝ) j) s p := by
    fin_cases j
    · exact coord f hf i₀
    · exact coord f hf i₁
    · exact coord f hf i₂
  have minor (i₀ i₁ i₂ : Fin 4) : ContDiffWithinAt ℝ ∞ (fun x ↦ Matrix.det
      ![![a x i₀, a x i₁, a x i₂], ![b x i₀, b x i₁, b x i₂], ![c x i₀, c x i₁, c x i₂]]) s p :=
    contDiffWithinAt_det3 (sub3 a ha i₀ i₁ i₂) (sub3 b hb i₀ i₁ i₂) (sub3 c hc i₀ i₁ i₂)
  have hc0 : ContDiffWithinAt ℝ ∞ (fun x ↦ tripleCross4 (a x) (b x) (c x) 0) s p :=
    (minor 1 2 3).congr (fun x _ ↦ Matrix.tripleCross_zero _ _ _) (Matrix.tripleCross_zero _ _ _)
  have hc1 : ContDiffWithinAt ℝ ∞ (fun x ↦ tripleCross4 (a x) (b x) (c x) 1) s p :=
    (minor 0 2 3).neg.congr (fun x _ ↦ Matrix.tripleCross_one _ _ _) (Matrix.tripleCross_one _ _ _)
  have hc2 : ContDiffWithinAt ℝ ∞ (fun x ↦ tripleCross4 (a x) (b x) (c x) 2) s p :=
    (minor 0 1 3).congr (fun x _ ↦ Matrix.tripleCross_two _ _ _) (Matrix.tripleCross_two _ _ _)
  have hc3 : ContDiffWithinAt ℝ ∞ (fun x ↦ tripleCross4 (a x) (b x) (c x) 3) s p :=
    (minor 0 1 2).neg.congr (fun x _ ↦ Matrix.tripleCross_three _ _ _)
      (Matrix.tripleCross_three _ _ _)
  have hfun : (fun x ↦ tripleCross4 (a x) (b x) (c x)) = fun x ↦
      tripleCross4 (a x) (b x) (c x) 0 • PiLp.single 2 0 1 +
        tripleCross4 (a x) (b x) (c x) 1 • PiLp.single 2 1 1 +
        tripleCross4 (a x) (b x) (c x) 2 • PiLp.single 2 2 1 +
        tripleCross4 (a x) (b x) (c x) 3 • PiLp.single 2 3 1 := by
    funext x; ext i; fin_cases i <;> simp
  rw [hfun]
  exact (((hc0.smul contDiffWithinAt_const).add (hc1.smul contDiffWithinAt_const)).add
    (hc2.smul contDiffWithinAt_const)).add (hc3.smul contDiffWithinAt_const)
/-- Smoothness (`ContDiffAt`, `ContDiffOn`, and `ContDiff`) of `tripleCross4` on `C^∞` maps. -/
theorem contDiffAt_tripleCross4 {p : E} (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (hc : ContDiffAt ℝ ∞ c p) : ContDiffAt ℝ ∞ (fun x ↦ tripleCross4 (a x) (b x) (c x)) p :=
  contDiffWithinAt_univ.mp (contDiffWithinAt_tripleCross4
    (contDiffWithinAt_univ.mpr ha) (contDiffWithinAt_univ.mpr hb) (contDiffWithinAt_univ.mpr hc))
theorem contDiffOn_tripleCross4 {s : Set E} (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s)
    (hc : ContDiffOn ℝ ∞ c s) : ContDiffOn ℝ ∞ (fun x ↦ tripleCross4 (a x) (b x) (c x)) s :=
  fun p hp ↦ contDiffWithinAt_tripleCross4 (ha p hp) (hb p hp) (hc p hp)
theorem contDiff_tripleCross4 (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun x ↦ tripleCross4 (a x) (b x) (c x)) :=
  contDiffOn_univ.mp (contDiffOn_tripleCross4 ha.contDiffOn hb.contDiffOn hc.contDiffOn)
end Smooth
end TripleCross4

/-! ### 3. Betchov–Da Rios Equation, Oriented Hypersurfaces, and Gram–Schmidt `ED²`-Frame -/

section ExtendedDarbouxFrame
/-- The Betchov–Da Rios equation $\Omega_v = \Omega_u \times \Omega_{uu} \times \Omega_{uuu}$ on a
subset $U \subset \mathbb{R}^2$. -/
def IsBetchovDaRiosSolutionOn (Ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
    (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ U, partialV Ω p = tripleCross4 (partialU Ω p) (partialUU Ω p) (partialUUU Ω p)
@[simp, grind =] theorem isBetchovDaRiosSolutionOn_iff
    (Ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
    (U : Set (EuclideanSpace ℝ (Fin 2))) : IsBetchovDaRiosSolutionOn Ω U ↔
    ∀ p ∈ U, partialV Ω p = tripleCross4 (partialU Ω p) (partialUU Ω p) (partialUUU Ω p) := Iff.rfl
/-- An oriented smooth hypersurface patch in $\mathbb{R}^4$: a smooth immersion
$\Phi : V \subset \mathbb{R}^3 \to \mathbb{R}^4$ on an open set $V$ oriented by an ambient vector
field $\mathcal{N} : \mathbb{R}^4 \to \mathbb{R}^4$ that is smooth along $\Phi(V)$, has unit norm
on $\Phi(V)$, and is everywhere orthogonal to $d\Phi_y(\mathbb{R}^3)$. -/
def IsOrientedHypersurfaceNormalOn (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (V : Set (EuclideanSpace ℝ (Fin 3)))
    (𝒩 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsOpen V ∧ ContDiffOn ℝ ∞ Φ V ∧ (∀ y ∈ V, Function.Injective (fderiv ℝ Φ y)) ∧
  (∀ y ∈ V, ContDiffAt ℝ ∞ 𝒩 (Φ y)) ∧ (∀ y ∈ V, ‖𝒩 (Φ y)‖ = 1) ∧
  (∀ y ∈ V, ∀ w : EuclideanSpace ℝ (Fin 3), ⟪fderiv ℝ Φ y w, 𝒩 (Φ y)⟫ = 0)
theorem isOrientedHypersurfaceNormalOn_def (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (V : Set (EuclideanSpace ℝ (Fin 3)))
    (𝒩 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) :
    IsOrientedHypersurfaceNormalOn Φ V 𝒩 ↔
      IsOpen V ∧ ContDiffOn ℝ ∞ Φ V ∧ (∀ y ∈ V, Function.Injective (fderiv ℝ Φ y)) ∧
      (∀ y ∈ V, ContDiffAt ℝ ∞ 𝒩 (Φ y)) ∧ (∀ y ∈ V, ‖𝒩 (Φ y)‖ = 1) ∧
      (∀ y ∈ V, ∀ w : EuclideanSpace ℝ (Fin 3), ⟪fderiv ℝ Φ y w, 𝒩 (Φ y)⟫ = 0) := Iff.rfl
section HypersurfaceCurves
variable {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)}
  {V : Set (EuclideanSpace ℝ (Fin 3))} {𝒩 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
/-- Smoothness, unit norm, orthogonality, and regularity along parameter curves into $\Phi(V)$. -/
theorem IsOrientedHypersurfaceNormalOn.contDiff_curve (hM : IsOrientedHypersurfaceNormalOn Φ V 𝒩)
    {γBar : ℝ → EuclideanSpace ℝ (Fin 3)} (hγBar : ContDiff ℝ ∞ γBar) (hmem : ∀ u, γBar u ∈ V) :
    ContDiff ℝ ∞ (Φ ∘ γBar) :=
  contDiff_iff_contDiffAt.mpr fun u ↦
    (hM.2.1.contDiffAt (hM.1.mem_nhds (hmem u))).comp u hγBar.contDiffAt
theorem IsOrientedHypersurfaceNormalOn.contDiff_normal_comp
    (hM : IsOrientedHypersurfaceNormalOn Φ V 𝒩)
    {γBar : ℝ → EuclideanSpace ℝ (Fin 3)} (hγBar : ContDiff ℝ ∞ γBar) (hmem : ∀ u, γBar u ∈ V) :
    ContDiff ℝ ∞ (𝒩 ∘ (Φ ∘ γBar)) :=
  contDiff_iff_contDiffAt.mpr fun u ↦
    (hM.2.2.2.1 (γBar u) (hmem u)).comp u (hM.contDiff_curve hγBar hmem).contDiffAt
theorem IsOrientedHypersurfaceNormalOn.unit_and_orth_along_curve
    (hM : IsOrientedHypersurfaceNormalOn Φ V 𝒩)
    {γBar : ℝ → EuclideanSpace ℝ (Fin 3)} (hγBar : ContDiff ℝ ∞ γBar) (hmem : ∀ u, γBar u ∈ V)
    (hunit : ∀ u, ‖deriv (Φ ∘ γBar) u‖ = 1) (u : ℝ) :
    ‖(𝒩 ∘ (Φ ∘ γBar)) u‖ = 1 ∧ ⟪deriv (Φ ∘ γBar) u, (𝒩 ∘ (Φ ∘ γBar)) u⟫ = 0 ∧
      deriv γBar u ≠ 0 := by
  have hdΦ : DifferentiableAt ℝ Φ (γBar u) :=
    (hM.2.1.contDiffAt (hM.1.mem_nhds (hmem u))).differentiableAt (by simp)
  have hdγ : DifferentiableAt ℝ γBar u := hγBar.differentiable (by simp) u
  have hchain : deriv (Φ ∘ γBar) u = fderiv ℝ Φ (γBar u) (deriv γBar u) :=
    (hdΦ.hasFDerivAt.comp_hasDerivAt u hdγ.hasDerivAt).deriv
  refine ⟨hM.2.2.2.2.1 (γBar u) (hmem u), ?_, ?_⟩
  · rw [hchain]; exact hM.2.2.2.2.2 (γBar u) (hmem u) (deriv γBar u)
  · intro hzero
    have hnorm : ‖deriv (Φ ∘ γBar) u‖ = 0 := by rw [hchain, hzero, map_zero, norm_zero]
    linarith [hunit u]
end HypersurfaceCurves
/-- Unnormalized Gram–Schmidt residual $v - \langle v, N \rangle N - \langle v, T \rangle T$. -/
def gramSchmidtED2Raw (N T v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  v - ⟪v, N⟫ • N - ⟪v, T⟫ • T
/-- Normalized Gram–Schmidt unit vector $E = \|J\|^{-1} J$. -/
def gramSchmidtED2E (N T v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ‖gramSchmidtED2Raw N T v‖⁻¹ • gramSchmidtED2Raw N T v
theorem gramSchmidtED2Raw_def (N T v : EuclideanSpace ℝ (Fin 4)) :
    gramSchmidtED2Raw N T v = v - ⟪v, N⟫ • N - ⟪v, T⟫ • T := rfl
theorem gramSchmidtED2E_def (N T v : EuclideanSpace ℝ (Fin 4)) :
    gramSchmidtED2E N T v = ‖gramSchmidtED2Raw N T v‖⁻¹ • gramSchmidtED2Raw N T v := rfl
@[simp] theorem tripleCross4_gramSchmidtED2Raw (N T v : EuclideanSpace ℝ (Fin 4)) :
    tripleCross4 N T (gramSchmidtED2Raw N T v) = tripleCross4 N T v := by
  simp only [gramSchmidtED2Raw_def, tripleCross4_sub_right, tripleCross4_smul_right,
    tripleCross4_self_outer, tripleCross4_self_right, smul_zero, sub_zero]
section GramSchmidtAlgebra
variable {N T v w : EuclideanSpace ℝ (Fin 4)}
theorem orth_gramSchmidtED2Raw_N (hN : ‖N‖ = 1) (hTN : ⟪T, N⟫ = 0) :
    ⟪gramSchmidtED2Raw N T v, N⟫ = 0 := by
  have hNN : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  rw [gramSchmidtED2Raw_def, inner_sub_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, hNN, hTN]; ring
theorem orth_T_gramSchmidtED2Raw (hT : ‖T‖ = 1) (hTN : ⟪T, N⟫ = 0) :
    ⟪T, gramSchmidtED2Raw N T v⟫ = 0 := by
  have hTT : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  have hNT : ⟪N, T⟫ = 0 := by rw [real_inner_comm, hTN]
  rw [real_inner_comm, gramSchmidtED2Raw_def, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, hNT, hTT]; ring
/-- Norm, linear-independence, and collinearity characterizations of `gramSchmidtED2Raw`. -/
theorem norm_tripleCross4_eq_norm_gramSchmidtED2Raw
    (hN : ‖N‖ = 1) (hT : ‖T‖ = 1) (hTN : ⟪T, N⟫ = 0) :
    ‖tripleCross4 N T v‖ = ‖gramSchmidtED2Raw N T v‖ := by
  rw [← tripleCross4_gramSchmidtED2Raw N T v]
  exact norm_tripleCross4_orth_two hN hT (by rw [real_inner_comm, hTN])
    (by rw [real_inner_comm]; exact orth_gramSchmidtED2Raw_N hN hTN)
    (orth_T_gramSchmidtED2Raw hT hTN)
theorem gramSchmidtED2Raw_ne_zero_of_linearIndependent (hli : LinearIndependent ℝ ![N, T, v]) :
    gramSchmidtED2Raw N T v ≠ 0 := by
  intro hzero
  have htc : tripleCross4 N T v = 0 := by
    rw [← tripleCross4_gramSchmidtED2Raw N T v, hzero, tripleCross4_zero_right]
  exact tripleCross4_ne_zero_iff_linearIndependent.mpr hli htc
theorem linearIndependent_three_iff_gramSchmidtED2Raw_ne_zero
    (hN : ‖N‖ = 1) (hT : ‖T‖ = 1) (hTN : ⟪T, N⟫ = 0) :
    LinearIndependent ℝ ![N, T, v] ↔ gramSchmidtED2Raw N T v ≠ 0 := by
  rw [← tripleCross4_ne_zero_iff_linearIndependent, ← norm_ne_zero_iff,
    norm_tripleCross4_eq_norm_gramSchmidtED2Raw hN hT hTN, norm_ne_zero_iff]
theorem not_linearIndependent_three_iff_collinear_N
    (hN : ‖N‖ = 1) (hT : ‖T‖ = 1) (hTN : ⟪T, N⟫ = 0) (hwT : ⟪w, T⟫ = 0) :
    ¬ LinearIndependent ℝ ![N, T, w] ↔ ∃ c : ℝ, w = c • N := by
  rw [linearIndependent_three_iff_gramSchmidtED2Raw_ne_zero hN hT hTN, not_not]
  constructor
  · intro hraw
    rw [gramSchmidtED2Raw_def, hwT, zero_smul, sub_zero, sub_eq_zero] at hraw; exact ⟨⟪w, N⟫, hraw⟩
  · rintro ⟨c, rfl⟩
    have hNN : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
    rw [gramSchmidtED2Raw_def, hwT, zero_smul, sub_zero, real_inner_smul_left, hNN, mul_one,
      sub_self]
theorem norm_gramSchmidtED2E (h : gramSchmidtED2Raw N T v ≠ 0) : ‖gramSchmidtED2E N T v‖ = 1 := by
  rw [gramSchmidtED2E_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
theorem norm_gramSchmidtED2E_of_linearIndependent (hli : LinearIndependent ℝ ![N, T, v]) :
    ‖gramSchmidtED2E N T v‖ = 1 :=
  norm_gramSchmidtED2E (gramSchmidtED2Raw_ne_zero_of_linearIndependent hli)
theorem orth_T_gramSchmidtED2E (hT : ‖T‖ = 1) (hTN : ⟪T, N⟫ = 0) :
    ⟪T, gramSchmidtED2E N T v⟫ = 0 := by
  rw [gramSchmidtED2E_def, real_inner_smul_right, orth_T_gramSchmidtED2Raw hT hTN, mul_zero]
theorem orth_gramSchmidtED2E_N (hN : ‖N‖ = 1) (hTN : ⟪T, N⟫ = 0) :
    ⟪gramSchmidtED2E N T v, N⟫ = 0 := by
  rw [gramSchmidtED2E_def, real_inner_smul_left, orth_gramSchmidtED2Raw_N hN hTN, mul_zero]
end GramSchmidtAlgebra
@[simp] theorem inner_tripleCross4_gramSchmidtED2E (N T v : EuclideanSpace ℝ (Fin 4)) :
    ⟪v, tripleCross4 N T (gramSchmidtED2E N T v)⟫ = 0 := by
  rw [gramSchmidtED2E_def, tripleCross4_smul_right, tripleCross4_gramSchmidtED2Raw,
    real_inner_smul_right, inner_tripleCross4_right, mul_zero]
/-- Combined orthonormality and binormal-orthogonality properties of `gramSchmidtED2E N T v`. -/
theorem gramSchmidtED2E_properties {N T v : EuclideanSpace ℝ (Fin 4)}
    (hN : ‖N‖ = 1) (hT : ‖T‖ = 1) (hTN : ⟪T, N⟫ = 0) (hraw : gramSchmidtED2Raw N T v ≠ 0) :
    ‖gramSchmidtED2E N T v‖ = 1 ∧ ⟪T, gramSchmidtED2E N T v⟫ = 0 ∧
      ⟪gramSchmidtED2E N T v, N⟫ = 0 ∧ ⟪v, tripleCross4 N T (gramSchmidtED2E N T v)⟫ = 0 :=
  ⟨norm_gramSchmidtED2E hraw, orth_T_gramSchmidtED2E hT hTN, orth_gramSchmidtED2E_N hN hTN,
    inner_tripleCross4_gramSchmidtED2E N T v⟩
theorem gramSchmidtED2E_properties_of_linearIndependent {N T v : EuclideanSpace ℝ (Fin 4)}
    (hN : ‖N‖ = 1) (hT : ‖T‖ = 1) (hTN : ⟪T, N⟫ = 0) (hli : LinearIndependent ℝ ![N, T, v]) :
    ‖gramSchmidtED2E N T v‖ = 1 ∧ ⟪T, gramSchmidtED2E N T v⟫ = 0 ∧
      ⟪gramSchmidtED2E N T v, N⟫ = 0 ∧ ⟪v, tripleCross4 N T (gramSchmidtED2E N T v)⟫ = 0 :=
  gramSchmidtED2E_properties hN hT hTN (gramSchmidtED2Raw_ne_zero_of_linearIndependent hli)
section GramSchmidtSmooth
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {N T v : X → EuclideanSpace ℝ (Fin 4)}
theorem contDiffAt_gramSchmidtED2Raw {x : X}
    (hN : ContDiffAt ℝ ∞ N x) (hT : ContDiffAt ℝ ∞ T x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y ↦ gramSchmidtED2Raw (N y) (T y) (v y)) x :=
  (hv.sub ((hv.inner ℝ hN).smul hN)).sub ((hv.inner ℝ hT).smul hT)
theorem contDiffOn_gramSchmidtED2Raw {s : Set X}
    (hN : ContDiffOn ℝ ∞ N s) (hT : ContDiffOn ℝ ∞ T s) (hv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun y ↦ gramSchmidtED2Raw (N y) (T y) (v y)) s :=
  (hv.sub ((hv.inner ℝ hN).smul hN)).sub ((hv.inner ℝ hT).smul hT)
/-- Smoothness (`ContDiffOn`, `ContDiffAt`, and `ContDiff`) of `gramSchmidtED2E` wherever
`gramSchmidtED2Raw` is nonzero. -/
theorem contDiffOn_gramSchmidtED2E {s : Set X}
    (hN : ContDiffOn ℝ ∞ N s) (hT : ContDiffOn ℝ ∞ T s) (hv : ContDiffOn ℝ ∞ v s)
    (hraw : ∀ x ∈ s, gramSchmidtED2Raw (N x) (T x) (v x) ≠ 0) :
    ContDiffOn ℝ ∞ (fun y ↦ gramSchmidtED2E (N y) (T y) (v y)) s := by
  let J := fun y ↦ gramSchmidtED2Raw (N y) (T y) (v y)
  have cJ : ContDiffOn ℝ ∞ J s := contDiffOn_gramSchmidtED2Raw hN hT hv
  have cJsq : ContDiffOn ℝ ∞ (fun y ↦ ⟪J y, J y⟫) s := cJ.inner ℝ cJ
  have cinv : ContDiffOn ℝ ∞ (fun y ↦ ‖J y‖⁻¹) s := by
    have hnorm : (fun y ↦ ‖J y‖⁻¹) = (fun r : ℝ ↦ (√r)⁻¹) ∘ (fun y ↦ ⟪J y, J y⟫) := by
      funext y; change ‖J y‖⁻¹ = (√⟪J y, J y⟫)⁻¹
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm]; intro x hx
    have hpos : 0 < ⟪J x, J x⟫ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hraw x hx))
    exact ((contDiffAt_id.sqrt hpos.ne').inv
      (Real.sqrt_ne_zero'.mpr hpos)).comp_contDiffWithinAt x (cJsq x hx)
  exact cinv.smul cJ
theorem contDiffAt_gramSchmidtED2E {x : X}
    (hN : ContDiffAt ℝ ∞ N x) (hT : ContDiffAt ℝ ∞ T x) (hv : ContDiffAt ℝ ∞ v x)
    (hraw : gramSchmidtED2Raw (N x) (T x) (v x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ gramSchmidtED2E (N y) (T y) (v y)) x := by
  let J := fun y ↦ gramSchmidtED2Raw (N y) (T y) (v y)
  have cJ : ContDiffAt ℝ ∞ J x := contDiffAt_gramSchmidtED2Raw hN hT hv
  have hpos : 0 < ⟪J x, J x⟫ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hraw)
  have hnorm : (fun y ↦ ‖J y‖⁻¹) = fun y ↦ (√⟪J y, J y⟫)⁻¹ := by
    funext y; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have cinv : ContDiffAt ℝ ∞ (fun y ↦ ‖J y‖⁻¹) x := by
    rw [hnorm]; exact ((cJ.inner ℝ cJ).sqrt hpos.ne').inv (Real.sqrt_ne_zero'.mpr hpos)
  exact cinv.smul cJ
theorem contDiff_gramSchmidtED2E (hN : ContDiff ℝ ∞ N) (hT : ContDiff ℝ ∞ T) (hv : ContDiff ℝ ∞ v)
    (hraw : ∀ x, gramSchmidtED2Raw (N x) (T x) (v x) ≠ 0) :
    ContDiff ℝ ∞ (fun y ↦ gramSchmidtED2E (N y) (T y) (v y)) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    contDiffAt_gramSchmidtED2E hN.contDiffAt hT.contDiffAt hv.contDiffAt (hraw x)
end GramSchmidtSmooth
private lemma contDiff_deriv_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) := by
  have heq : deriv g = fun u ↦ fderiv ℝ g u 1 := by funext u; rw [fderiv_eq_smul_deriv]; simp
  rw [heq]; exact (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
private lemma deriv_inner_unit_eq_zero {f : ℝ → EuclideanSpace ℝ (Fin 4)} {u : ℝ}
    (hf : DifferentiableAt ℝ f u) (h1 : ∀ s, ‖f s‖ = 1) : ⟪deriv f u, f u⟫ = 0 := by
  have h := ((hf.hasDerivAt).inner ℝ (hf.hasDerivAt)).unique
    ((hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      change ⟪f s, f s⟫ = 1; rw [real_inner_self_eq_norm_sq, h1 s, one_pow]))
  linarith [real_inner_comm (deriv f u) (f u)]
private lemma deriv_inner_orth_add_eq_zero {f g : ℝ → EuclideanSpace ℝ (Fin 4)} {u : ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) (h0 : ∀ s, ⟪f s, g s⟫ = 0) :
    ⟪deriv f u, g u⟫ + ⟪f u, deriv g u⟫ = 0 := by
  have h := ((hf.hasDerivAt).inner ℝ (hg.hasDerivAt)).unique
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall h0))
  linarith

/-- An extended Darboux frame field of the second kind (`ED²`-frame) along a smooth unit-speed
curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ with hypersurface unit normal $N(u)$ and Gram–Schmidt
unit normal vector $E(u)$, defining $D = N \times T \times E$ and curvature invariants
$\kappa_n = \langle T', N \rangle$, $\kappa_g^2 = \langle E', D \rangle$,
$\tau_g^1 = \langle E', N \rangle$. -/
structure ED2Frame where
  /-- Smooth unit-speed base curve $\gamma : \mathbb{R} \to \mathbb{R}^4$. -/
  gamma : ℝ → EuclideanSpace ℝ (Fin 4)
  /-- Hypersurface unit normal vector field $N$ along $\gamma$. -/
  N : ℝ → EuclideanSpace ℝ (Fin 4)
  /-- Gram–Schmidt orthonormal normal vector field $E$ along $\gamma$. -/
  E : ℝ → EuclideanSpace ℝ (Fin 4)
  contDiff_gamma : ContDiff ℝ ∞ gamma
  contDiff_N : ContDiff ℝ ∞ N
  contDiff_E : ContDiff ℝ ∞ E
  unit_tangent : ∀ u, ‖deriv gamma u‖ = 1
  unit_N : ∀ u, ‖N u‖ = 1
  unit_E : ∀ u, ‖E u‖ = 1
  orth_TN : ∀ u, ⟪deriv gamma u, N u⟫ = 0
  orth_TE : ∀ u, ⟪deriv gamma u, E u⟫ = 0
  orth_EN : ∀ u, ⟪E u, N u⟫ = 0
  accel_collinear_N : ∀ u, ∃ c : ℝ, deriv (deriv gamma) u = c • N u
  jerk_orth_D : ∀ u, ⟪deriv (deriv (deriv gamma)) u,
    tripleCross4 (N u) (deriv gamma u) (E u)⟫ = 0
  kn_ne_zero : ∀ u, ⟪deriv (deriv gamma) u, N u⟫ ≠ 0

namespace ED2Frame

/-- Unit tangent vector $T(u) = \gamma'(u)$. -/
def T (F : ED2Frame) (u : ℝ) : EuclideanSpace ℝ (Fin 4) := deriv F.gamma u
/-- Ternary-cross binormal vector $D(u) = N(u) \times T(u) \times E(u)$. -/
def D (F : ED2Frame) (u : ℝ) : EuclideanSpace ℝ (Fin 4) := tripleCross4 (F.N u) (F.T u) (F.E u)
/-- Normal curvature $\kappa_n(u) = \langle T'(u), N(u) \rangle$. -/
def kn (F : ED2Frame) (u : ℝ) : ℝ := ⟪deriv F.T u, F.N u⟫
/-- Second-order geodesic curvature $\kappa_g^2(u) = \langle E'(u), D(u) \rangle$. -/
def kg2 (F : ED2Frame) (u : ℝ) : ℝ := ⟪deriv F.E u, F.D u⟫
/-- First-order geodesic torsion $\tau_g^1(u) = \langle E'(u), N(u) \rangle$. -/
def tg1 (F : ED2Frame) (u : ℝ) : ℝ := ⟪deriv F.E u, F.N u⟫
theorem T_def (F : ED2Frame) (u : ℝ) : F.T u = deriv F.gamma u := rfl
theorem D_def (F : ED2Frame) (u : ℝ) : F.D u = tripleCross4 (F.N u) (F.T u) (F.E u) := rfl
theorem kn_def (F : ED2Frame) (u : ℝ) : F.kn u = ⟪deriv F.T u, F.N u⟫ := rfl
theorem kg2_def (F : ED2Frame) (u : ℝ) : F.kg2 u = ⟪deriv F.E u, F.D u⟫ := rfl
theorem tg1_def (F : ED2Frame) (u : ℝ) : F.tg1 u = ⟪deriv F.E u, F.N u⟫ := rfl

section FrameBasic
variable (F : ED2Frame) (u : ℝ)
@[simp] theorem unit_T : ‖F.T u‖ = 1 := F.unit_tangent u
@[simp] theorem unit_D : ‖F.D u‖ = 1 :=
  norm_tripleCross4_of_orthonormal (F.unit_N u) (F.unit_tangent u) (F.unit_E u)
    (by rw [real_inner_comm]; exact F.orth_TN u)
    (by rw [real_inner_comm]; exact F.orth_EN u) (F.orth_TE u)
@[simp] theorem orth_TD : ⟪F.T u, F.D u⟫ = 0 := inner_tripleCross4_mid _ _ _
@[simp] theorem orth_DT : ⟪F.D u, F.T u⟫ = 0 := tripleCross4_inner_mid _ _ _
@[simp] theorem orth_ED : ⟪F.E u, F.D u⟫ = 0 := inner_tripleCross4_right _ _ _
@[simp] theorem orth_DE : ⟪F.D u, F.E u⟫ = 0 := tripleCross4_inner_right _ _ _
@[simp] theorem orth_ND : ⟪F.N u, F.D u⟫ = 0 := inner_tripleCross4_left _ _ _
@[simp] theorem orth_DN : ⟪F.D u, F.N u⟫ = 0 := tripleCross4_inner_left _ _ _
@[simp] theorem orth_TN' : ⟪F.T u, F.N u⟫ = 0 := F.orth_TN u
@[simp] theorem orth_NT : ⟪F.N u, F.T u⟫ = 0 := by rw [real_inner_comm]; exact F.orth_TN u
@[simp] theorem orth_TE' : ⟪F.T u, F.E u⟫ = 0 := F.orth_TE u
@[simp] theorem orth_ET : ⟪F.E u, F.T u⟫ = 0 := by rw [real_inner_comm]; exact F.orth_TE u
@[simp] theorem orth_EN' : ⟪F.E u, F.N u⟫ = 0 := F.orth_EN u
@[simp] theorem orth_NE : ⟪F.N u, F.E u⟫ = 0 := by rw [real_inner_comm]; exact F.orth_EN u
theorem contDiff_T : ContDiff ℝ ∞ F.T := contDiff_deriv_real F.contDiff_gamma
theorem contDiff_D : ContDiff ℝ ∞ F.D :=
  contDiff_tripleCross4 F.contDiff_N F.contDiff_T F.contDiff_E
theorem contDiff_kn : ContDiff ℝ ∞ F.kn := (contDiff_deriv_real F.contDiff_T).inner ℝ F.contDiff_N
theorem contDiff_kg2 : ContDiff ℝ ∞ F.kg2 := (contDiff_deriv_real F.contDiff_E).inner ℝ F.contDiff_D
theorem contDiff_tg1 : ContDiff ℝ ∞ F.tg1 := (contDiff_deriv_real F.contDiff_E).inner ℝ F.contDiff_N
theorem kn_ne_zero' : F.kn u ≠ 0 := F.kn_ne_zero u
end FrameBasic

/-- Extended Darboux frame derivative equations along a unit-speed curve in $\mathbb{R}^4$:
$T' = \kappa_n N$, $E' = \kappa_g^2 D + \tau_g^1 N$, $D' = -\kappa_g^2 E$, and
$N' = -\kappa_n T - \tau_g^1 E$. -/
theorem ed2_darboux_equations_of_gramSchmidt (F : ED2Frame) (u : ℝ) :
    deriv F.T u = F.kn u • F.N u ∧ deriv F.E u = F.kg2 u • F.D u + F.tg1 u • F.N u ∧
    deriv F.D u = (-F.kg2 u) • F.E u ∧ deriv F.N u = (-F.kn u) • F.T u - F.tg1 u • F.E u := by
  have dT : DifferentiableAt ℝ F.T u := F.contDiff_T.differentiable (by simp) u
  have dE : DifferentiableAt ℝ F.E u := F.contDiff_E.differentiable (by simp) u
  have dN : DifferentiableAt ℝ F.N u := F.contDiff_N.differentiable (by simp) u
  have dD : DifferentiableAt ℝ F.D u := F.contDiff_D.differentiable (by simp) u
  have dkn : DifferentiableAt ℝ F.kn u := F.contDiff_kn.differentiable (by simp) u
  have hT_fun : ∀ s, deriv F.T s = F.kn s • F.N s := fun s ↦ by
    obtain ⟨c, hc⟩ := F.accel_collinear_N s
    have hc' : deriv F.T s = c • F.N s := hc
    have hkn : F.kn s = c := by
      rw [kn, hc', real_inner_smul_left, real_inner_self_eq_norm_sq, F.unit_N s, one_pow, mul_one]
    rw [hc', hkn]
  have hT_eq : deriv F.T u = F.kn u • F.N u := hT_fun u
  have hT_E : ⟪deriv F.T u, F.E u⟫ = 0 := by rw [hT_eq, real_inner_smul_left, F.orth_NE u, mul_zero]
  have hT_D : ⟪deriv F.T u, F.D u⟫ = 0 := by rw [hT_eq, real_inner_smul_left, F.orth_ND u, mul_zero]
  have hN_D : ⟪deriv F.N u, F.D u⟫ = 0 := by
    have hd_knN : HasDerivAt (fun s ↦ F.kn s • F.N s)
        (deriv F.kn u • F.N u + F.kn u • deriv F.N u) u := by
      simpa only [add_comm] using (dkn.hasDerivAt).fun_smul (dN.hasDerivAt)
    have hd3 : deriv (deriv F.T) u = deriv F.kn u • F.N u + F.kn u • deriv F.N u := by
      rw [funext hT_fun]; exact hd_knN.deriv
    have hjerk := F.jerk_orth_D u; change ⟪deriv (deriv F.T) u, F.D u⟫ = 0 at hjerk
    rw [hd3, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      F.orth_ND u, mul_zero, zero_add] at hjerk
    exact (mul_eq_zero.mp hjerk).resolve_left (F.kn_ne_zero u)
  have hE_T : ⟪deriv F.E u, F.T u⟫ = 0 := by
    rw [real_inner_comm]; linarith [deriv_inner_orth_add_eq_zero dT dE F.orth_TE]
  have hD_T : ⟪deriv F.D u, F.T u⟫ = 0 := by
    rw [real_inner_comm]; linarith [deriv_inner_orth_add_eq_zero dT dD F.orth_TD]
  have hD_N : ⟪deriv F.D u, F.N u⟫ = 0 := by
    rw [real_inner_comm]; linarith [deriv_inner_orth_add_eq_zero dN dD F.orth_ND]
  have hD_E : ⟪deriv F.D u, F.E u⟫ = -F.kg2 u := by
    rw [real_inner_comm]; change ⟪F.E u, deriv F.D u⟫ = -⟪deriv F.E u, F.D u⟫
    linarith [deriv_inner_orth_add_eq_zero dE dD F.orth_ED]
  have hN_T : ⟪deriv F.N u, F.T u⟫ = -F.kn u := by
    rw [real_inner_comm]; change ⟪F.T u, deriv F.N u⟫ = -⟪deriv F.T u, F.N u⟫
    linarith [deriv_inner_orth_add_eq_zero dT dN F.orth_TN]
  have hN_E : ⟪deriv F.N u, F.E u⟫ = -F.tg1 u := by
    rw [real_inner_comm]; change ⟪F.E u, deriv F.N u⟫ = -⟪deriv F.E u, F.N u⟫
    linarith [deriv_inner_orth_add_eq_zero dE dN F.orth_EN]
  have hexp := fun v ↦ eq_sum_orthonormal_four (F.unit_T u) (F.unit_E u) (F.unit_D u)
    (F.unit_N u) (F.orth_TE' u) (F.orth_TD u) (F.orth_TN' u) (F.orth_ED u) (F.orth_EN' u)
    (F.orth_DN u) v
  refine ⟨hT_eq, ?_, ?_, ?_⟩
  · have h := hexp (deriv F.E u)
    rw [hE_T, deriv_inner_unit_eq_zero dE F.unit_E, ← kg2_def, ← tg1_def] at h
    simpa [add_assoc] using h
  · have h := hexp (deriv F.D u)
    rw [hD_T, hD_E, deriv_inner_unit_eq_zero dD F.unit_D, hD_N] at h; simpa using h
  · have h := hexp (deriv F.N u)
    rw [hN_T, hN_E, hN_D, deriv_inner_unit_eq_zero dN F.unit_N] at h; simpa [sub_eq_add_neg] using h

private lemma accel_eq_kn_smul_N_of_linDep {gamma N : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : ContDiff ℝ ∞ gamma) (hunitT : ∀ u, ‖deriv gamma u‖ = 1)
    (hunitN : ∀ u, ‖N u‖ = 1) (horthTN : ∀ u, ⟪deriv gamma u, N u⟫ = 0)
    (hdep : ∀ u, ¬ LinearIndependent ℝ ![N u, deriv gamma u, deriv (deriv gamma) u]) (u : ℝ) :
    deriv (deriv gamma) u = ⟪deriv (deriv gamma) u, N u⟫ • N u := by
  have hwT := deriv_inner_unit_eq_zero ((contDiff_deriv_real hγ).differentiable (by simp) u) hunitT
  obtain ⟨c, hc⟩ := (not_linearIndependent_three_iff_collinear_N
    (hunitN u) (hunitT u) (horthTN u) hwT).mp (hdep u)
  have hkc : ⟪deriv (deriv gamma) u, N u⟫ = c := by
    rw [hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hunitN u, one_pow, mul_one]
  rw [hkc]; exact hc

private lemma jerk_eq_of_linDep_accel {gamma N : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : ContDiff ℝ ∞ gamma) (hN : ContDiff ℝ ∞ N)
    (hunitT : ∀ u, ‖deriv gamma u‖ = 1) (hunitN : ∀ u, ‖N u‖ = 1)
    (horthTN : ∀ u, ⟪deriv gamma u, N u⟫ = 0)
    (hdep : ∀ u, ¬ LinearIndependent ℝ ![N u, deriv gamma u, deriv (deriv gamma) u]) (u : ℝ) :
    deriv (deriv (deriv gamma)) u =
      deriv (fun s ↦ ⟪deriv (deriv gamma) s, N s⟫) u • N u +
        ⟪deriv (deriv gamma) u, N u⟫ • deriv N u := by
  have cTT := contDiff_deriv_real (contDiff_deriv_real hγ)
  have dkn : DifferentiableAt ℝ (fun s ↦ ⟪deriv (deriv gamma) s, N s⟫) u :=
    (cTT.inner ℝ hN).differentiable (by simp) u
  have dN : DifferentiableAt ℝ N u := hN.differentiable (by simp) u
  have hfun : deriv (deriv gamma) = fun s ↦ ⟪deriv (deriv gamma) s, N s⟫ • N s :=
    funext (accel_eq_kn_smul_N_of_linDep hγ hunitT hunitN horthTN hdep)
  have hd : deriv (fun s ↦ ⟪deriv (deriv gamma) s, N s⟫ • N s) u =
      deriv (fun s ↦ ⟪deriv (deriv gamma) s, N s⟫) u • N u +
        ⟪deriv (deriv gamma) u, N u⟫ • deriv N u := by
    simpa only [add_comm] using ((dkn.hasDerivAt).fun_smul (dN.hasDerivAt)).deriv
  exact (congrArg (fun f ↦ deriv f u) hfun).trans hd

section OfGramSchmidt
variable (gamma N : ℝ → EuclideanSpace ℝ (Fin 4))
  (contDiff_gamma : ContDiff ℝ ∞ gamma) (contDiff_N : ContDiff ℝ ∞ N)
  (unit_tangent : ∀ u, ‖deriv gamma u‖ = 1) (unit_N : ∀ u, ‖N u‖ = 1)
  (orth_TN : ∀ u, ⟪deriv gamma u, N u⟫ = 0)
  (linDep_accel : ∀ u, ¬ LinearIndependent ℝ ![N u, deriv gamma u, deriv (deriv gamma) u])
  (linIndep_jerk : ∀ u,
    LinearIndependent ℝ ![N u, deriv gamma u, deriv (deriv (deriv gamma)) u])

/-- Construct an `ED2Frame` canonically via Gram–Schmidt orthonormalization from smooth `gamma` and
`N` whenever `![N u, deriv gamma u, deriv (deriv gamma) u]` is linearly dependent and
`![N u, deriv gamma u, deriv (deriv (deriv gamma)) u]` is linearly independent for all `u`. -/
def ofGramSchmidt : ED2Frame where
  gamma := gamma
  N := N
  E := fun u ↦ gramSchmidtED2E (N u) (deriv gamma u) (deriv (deriv (deriv gamma)) u)
  contDiff_gamma := by exact contDiff_gamma
  contDiff_N := by exact contDiff_N
  contDiff_E := by
    have cT := contDiff_deriv_real contDiff_gamma
    exact contDiff_gramSchmidtED2E contDiff_N cT (contDiff_deriv_real (contDiff_deriv_real cT))
      fun u ↦ gramSchmidtED2Raw_ne_zero_of_linearIndependent (linIndep_jerk u)
  unit_tangent := by exact unit_tangent
  unit_N := by exact unit_N
  unit_E := by intro u; exact norm_gramSchmidtED2E_of_linearIndependent (linIndep_jerk u)
  orth_TN := by exact orth_TN
  orth_TE := by intro u; exact orth_T_gramSchmidtED2E (unit_tangent u) (orth_TN u)
  orth_EN := by intro u; exact orth_gramSchmidtED2E_N (unit_N u) (orth_TN u)
  accel_collinear_N := by
    intro u; exact ⟨⟪deriv (deriv gamma) u, N u⟫,
      accel_eq_kn_smul_N_of_linDep contDiff_gamma unit_tangent unit_N orth_TN linDep_accel u⟩
  jerk_orth_D := by intro u; exact inner_tripleCross4_gramSchmidtED2E (N u) (deriv gamma u) _
  kn_ne_zero := by
    intro u hkn0
    have hjerk := jerk_eq_of_linDep_accel contDiff_gamma contDiff_N unit_tangent unit_N
      orth_TN linDep_accel u
    rw [hkn0, zero_smul, add_zero] at hjerk
    have htc : tripleCross4 (N u) (deriv gamma u) (deriv (deriv (deriv gamma)) u) = 0 := by
      rw [hjerk, tripleCross4_smul_right, tripleCross4_self_outer, smul_zero]
    exact tripleCross4_ne_zero_iff_linearIndependent.mpr (linIndep_jerk u) htc

@[simp, grind =] theorem ofGramSchmidt_gamma :
    (ofGramSchmidt gamma N contDiff_gamma contDiff_N unit_tangent unit_N orth_TN
      linDep_accel linIndep_jerk).gamma = gamma := rfl
@[simp, grind =] theorem ofGramSchmidt_N :
    (ofGramSchmidt gamma N contDiff_gamma contDiff_N unit_tangent unit_N orth_TN
      linDep_accel linIndep_jerk).N = N := rfl
@[simp, grind =] theorem ofGramSchmidt_E (u : ℝ) :
    (ofGramSchmidt gamma N contDiff_gamma contDiff_N unit_tangent unit_N orth_TN
      linDep_accel linIndep_jerk).E u =
      gramSchmidtED2E (N u) (deriv gamma u) (deriv (deriv (deriv gamma)) u) := rfl

/-- For the Gram–Schmidt `ED²`-frame, both $\kappa_n(u)$ and $\tau_g^1(u)$ are nowhere zero. -/
theorem ofGramSchmidt_kn_ne_zero (u : ℝ) :
    (ofGramSchmidt gamma N contDiff_gamma contDiff_N unit_tangent unit_N orth_TN
      linDep_accel linIndep_jerk).kn u ≠ 0 :=
  (ofGramSchmidt gamma N contDiff_gamma contDiff_N unit_tangent unit_N orth_TN
    linDep_accel linIndep_jerk).kn_ne_zero u
theorem ofGramSchmidt_tg1_ne_zero (u : ℝ) :
    (ofGramSchmidt gamma N contDiff_gamma contDiff_N unit_tangent unit_N orth_TN
      linDep_accel linIndep_jerk).tg1 u ≠ 0 := by
  set F := ofGramSchmidt gamma N contDiff_gamma contDiff_N unit_tangent unit_N orth_TN
    linDep_accel linIndep_jerk
  intro htg0
  have hN_der := (F.ed2_darboux_equations_of_gramSchmidt u).2.2.2
  change deriv N u = (-F.kn u) • deriv gamma u - F.tg1 u • F.E u at hN_der
  rw [htg0, zero_smul, sub_zero] at hN_der
  have hjerk := jerk_eq_of_linDep_accel contDiff_gamma contDiff_N unit_tangent unit_N
    orth_TN linDep_accel u
  rw [hN_der] at hjerk
  have htc : tripleCross4 (N u) (deriv gamma u) (deriv (deriv (deriv gamma)) u) = 0 := by
    simp only [hjerk, tripleCross4_add_right, tripleCross4_smul_right, tripleCross4_self_outer,
      tripleCross4_self_right, smul_zero, add_zero]
  exact tripleCross4_ne_zero_iff_linearIndependent.mpr (linIndep_jerk u) htc
end OfGramSchmidt

/-- Construct an `ED2Frame` directly from a smooth parameter curve $\bar{\gamma} : \mathbb{R} \to V$
on an oriented hypersurface $(\Phi, V, \mathcal{N})$ in $\mathbb{R}^4$ whose spatial image
$\gamma = \Phi \circ \bar{\gamma}$ has unit speed, linearly dependent $\{N, T, \gamma''\}$, and
linearly independent $\{N, T, \gamma'''\}$. -/
def ofOrientedHypersurfaceCurve
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)}
    {V : Set (EuclideanSpace ℝ (Fin 3))} {𝒩 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hM : IsOrientedHypersurfaceNormalOn Φ V 𝒩) (γBar : ℝ → EuclideanSpace ℝ (Fin 3))
    (hγBar : ContDiff ℝ ∞ γBar) (hmem : ∀ u, γBar u ∈ V)
    (unit_tangent : ∀ u, ‖deriv (Φ ∘ γBar) u‖ = 1)
    (linDep_accel : ∀ u, ¬ LinearIndependent ℝ
      ![(𝒩 ∘ (Φ ∘ γBar)) u, deriv (Φ ∘ γBar) u, deriv (deriv (Φ ∘ γBar)) u])
    (linIndep_jerk : ∀ u, LinearIndependent ℝ
      ![(𝒩 ∘ (Φ ∘ γBar)) u, deriv (Φ ∘ γBar) u, deriv (deriv (deriv (Φ ∘ γBar))) u]) :
    ED2Frame :=
  ofGramSchmidt (Φ ∘ γBar) (𝒩 ∘ (Φ ∘ γBar))
    (hM.contDiff_curve hγBar hmem) (hM.contDiff_normal_comp hγBar hmem) unit_tangent
    (fun u ↦ (hM.unit_and_orth_along_curve hγBar hmem unit_tangent u).1)
    (fun u ↦ (hM.unit_and_orth_along_curve hγBar hmem unit_tangent u).2.1)
    linDep_accel linIndep_jerk

end ED2Frame

/-! ### 4. Curved-Hypersurface Realization of `IsOrientedHypersurfaceNormalOn` and `ED2Frame` -/

private abbrev cylE4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := PiLp.single 2 i (1 : ℝ)
private abbrev cylE3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 i (1 : ℝ)
private def cylPhi (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  Real.cos (y 0) • cylE4 0 + Real.sin (y 0) • cylE4 1 + y 1 • cylE4 2 + y 2 • cylE4 3
private def cylNormal (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  x 0 • cylE4 0 + x 1 • cylE4 1
private def cylGammaBar (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((3 / 5 : ℝ) * u) • cylE3 0 + ((4 / 5 : ℝ) * u) • cylE3 1

private lemma isOrientedHypersurfaceNormalOn_cyl :
    IsOrientedHypersurfaceNormalOn cylPhi Set.univ cylNormal := by
  let p3 := fun i : Fin 3 ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
  let p4 := fun i : Fin 4 ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 4 ↦ ℝ) i
  have hdf (y : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt cylPhi _ y :=
    ((((p3 0).hasFDerivAt.cos.smul_const (cylE4 0)).fun_add
      ((p3 0).hasFDerivAt.sin.smul_const (cylE4 1))).fun_add
      ((p3 1).hasFDerivAt.smul_const (cylE4 2))).fun_add
      ((p3 2).hasFDerivAt.smul_const (cylE4 3))
  refine ⟨isOpen_univ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((((Real.contDiff_cos.comp (p3 0).contDiff).smul contDiff_const).add
      ((Real.contDiff_sin.comp (p3 0).contDiff).smul contDiff_const)).add
      ((p3 1).contDiff.smul contDiff_const)).add ((p3 2).contDiff.smul contDiff_const)).contDiffOn
  · intro y _ w₁ w₂ hw; rw [(hdf y).fderiv] at hw
    have h0 : -Real.sin (y 0) * w₁ 0 = -Real.sin (y 0) * w₂ 0 := by
      simpa [p3, cylE4] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hw
    have h1 : Real.cos (y 0) * w₁ 0 = Real.cos (y 0) * w₂ 0 := by
      simpa [p3, cylE4] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hw
    have hw0 : (w₁ 0 - w₂ 0) ^ 2 = 0 := by
      linear_combination (-Real.sin (y 0) * (w₁ 0 - w₂ 0)) * sub_eq_zero.mpr h0 +
        (Real.cos (y 0) * (w₁ 0 - w₂ 0)) * sub_eq_zero.mpr h1 -
        (w₁ 0 - w₂ 0) ^ 2 * Real.sin_sq_add_cos_sq (y 0)
    ext i; fin_cases i
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw0)
    · simpa [p3, cylE4] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hw
    · simpa [p3, cylE4] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hw
  · intro y _
    exact (((p4 0).contDiff.smul contDiff_const).add
      ((p4 1).contDiff.smul contDiff_const)).contDiffAt
  · intro y _
    have hsq : ‖cylNormal (cylPhi y)‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four, cylNormal, cylPhi, cylE4, Real.cos_sq_add_sin_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · intro y _ w
    rw [(hdf y).fderiv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_four]
    simp [p3, cylNormal, cylPhi, cylE4]; ring

private lemma hasDerivAt_cos_lin (a c u : ℝ) :
    HasDerivAt (fun s ↦ c * Real.cos (a * s)) (-(c * a) * Real.sin (a * u)) u := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) (a * 1) u := (hasDerivAt_id u).const_mul a
  convert (hlin.cos).const_mul c using 1; ring

private lemma hasDerivAt_sin_lin (a c u : ℝ) :
    HasDerivAt (fun s ↦ c * Real.sin (a * s)) ((c * a) * Real.cos (a * u)) u := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) (a * 1) u := (hasDerivAt_id u).const_mul a
  convert (hlin.sin).const_mul c using 1; ring

/-- Joint non-vacuity witness: the curved circular cylinder $S^1 \times \mathbb{R}^2 \subset
\mathbb{R}^4$ and geodesic helix $\bar{\gamma}(u) = (\frac{3}{5} u, \frac{4}{5} u, 0)$ satisfy all
hypotheses of `IsOrientedHypersurfaceNormalOn` and `ED2Frame.ofOrientedHypersurfaceCurve`, with
nowhere-vanishing $\kappa_n$ and $\tau_g^1$. -/
theorem exists_orientedHypersurface_ed2Frame :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
      (V : Set (EuclideanSpace ℝ (Fin 3)))
      (𝒩 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (F : ED2Frame),
      IsOrientedHypersurfaceNormalOn Φ V 𝒩 ∧ (∀ u, F.kn u ≠ 0) ∧ (∀ u, F.tg1 u ≠ 0) := by
  have hM := isOrientedHypersurfaceNormalOn_cyl
  have hγBar : ContDiff ℝ ∞ cylGammaBar :=
    ((contDiff_const.mul contDiff_id).smul contDiff_const).add
      ((contDiff_const.mul contDiff_id).smul contDiff_const)
  let γ := cylPhi ∘ cylGammaBar
  have hγ_eq : γ = fun u ↦ (1 * Real.cos ((3 / 5 : ℝ) * u)) • cylE4 0 +
      (1 * Real.sin ((3 / 5 : ℝ) * u)) • cylE4 1 + ((4 / 5 : ℝ) * u) • cylE4 2 := by
    funext u; ext i; fin_cases i <;> simp [γ, cylPhi, cylGammaBar, cylE4, cylE3]
  have hd1 : deriv γ = fun u ↦ (-(3 / 5 : ℝ) * Real.sin ((3 / 5 : ℝ) * u)) • cylE4 0 +
      ((3 / 5 : ℝ) * Real.cos ((3 / 5 : ℝ) * u)) • cylE4 1 + (4 / 5 : ℝ) • cylE4 2 := by
    funext u; rw [hγ_eq]
    have hlin4 : HasDerivAt (fun s : ℝ ↦ (4 / 5 : ℝ) * s) ((4 / 5 : ℝ) * 1) u :=
      (hasDerivAt_id u).const_mul (4 / 5 : ℝ)
    have h := (((hasDerivAt_cos_lin (3 / 5) 1 u).smul_const (cylE4 0)).fun_add
      ((hasDerivAt_sin_lin (3 / 5) 1 u).smul_const (cylE4 1))).fun_add
      (hlin4.smul_const (cylE4 2))
    convert h.deriv using 1; norm_num
  have hd2 : deriv (deriv γ) = fun u ↦ (-(9 / 25 : ℝ) * Real.cos ((3 / 5 : ℝ) * u)) • cylE4 0 +
      (-(9 / 25 : ℝ) * Real.sin ((3 / 5 : ℝ) * u)) • cylE4 1 := by
    funext u; rw [hd1]
    have h := (((hasDerivAt_sin_lin (3 / 5) (-(3 / 5)) u).smul_const (cylE4 0)).fun_add
      ((hasDerivAt_cos_lin (3 / 5) (3 / 5) u).smul_const (cylE4 1))).fun_add
      (hasDerivAt_const u ((4 / 5 : ℝ) • cylE4 2))
    convert h.deriv using 1; norm_num
  have hd3 : deriv (deriv (deriv γ)) = fun u ↦
      ((27 / 125 : ℝ) * Real.sin ((3 / 5 : ℝ) * u)) • cylE4 0 +
        (-(27 / 125 : ℝ) * Real.cos ((3 / 5 : ℝ) * u)) • cylE4 1 := by
    funext u; rw [hd2]
    have h := ((hasDerivAt_cos_lin (3 / 5) (-(9 / 25)) u).smul_const (cylE4 0)).fun_add
      ((hasDerivAt_sin_lin (3 / 5) (-(9 / 25)) u).smul_const (cylE4 1))
    convert h.deriv using 1; norm_num
  have hunit : ∀ u, ‖deriv γ u‖ = 1 := fun u ↦ by
    have hsq : ‖deriv γ u‖ ^ 2 = 1 ^ 2 := by
      rw [hd1, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, cylE4]
      linear_combination (9 / 25 : ℝ) * Real.sin_sq_add_cos_sq (3 / 5 * u)
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hdep : ∀ u, ¬ LinearIndependent ℝ
      ![(cylNormal ∘ γ) u, deriv γ u, deriv (deriv γ) u] := fun u ↦ by
    rw [← tripleCross4_eq_zero_iff_not_linearIndependent]
    have hcol : deriv (deriv γ) u = (-(9 / 25 : ℝ)) • (cylNormal ∘ γ) u := by
      rw [hd2]; simp only [Function.comp_apply, hγ_eq]
      ext i; fin_cases i <;> simp [cylNormal, cylE4]
    rw [hcol, tripleCross4_smul_right, tripleCross4_self_outer, smul_zero]
  have hindep : ∀ u, LinearIndependent ℝ
      ![(cylNormal ∘ γ) u, deriv γ u, deriv (deriv (deriv γ)) u] := fun u ↦ by
    rw [← tripleCross4_ne_zero_iff_linearIndependent]; intro hzero
    have hcoord3 : tripleCross4 ((cylNormal ∘ γ) u) (deriv γ u)
        (deriv (deriv (deriv γ)) u) 3 = -(108 / 625 : ℝ) := by
      rw [hd3, hd1]; simp only [Function.comp_apply, hγ_eq]
      rw [tripleCross4_apply, Matrix.tripleCross_three, det3_fn]; simp [cylNormal, cylE4]
      linear_combination -(108 / 625 : ℝ) * Real.cos_sq_add_sin_sq (3 / 5 * u)
    rw [hzero] at hcoord3; norm_num at hcoord3
  let F := ED2Frame.ofOrientedHypersurfaceCurve hM cylGammaBar hγBar (fun _ ↦ Set.mem_univ _)
    hunit hdep hindep
  exact ⟨cylPhi, Set.univ, cylNormal, F, hM, F.kn_ne_zero',
    ED2Frame.ofGramSchmidt_tg1_ne_zero _ _ _ _ _ _ _ _ _⟩

end ExtendedDarbouxFrame

end Papers.arxiv_2406_05139

end
