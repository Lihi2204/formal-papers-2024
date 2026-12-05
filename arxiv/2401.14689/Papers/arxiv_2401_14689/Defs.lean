module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Multiplier
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Shared Carriers, Operators, Eigenmodes, and Abstract Matrix Setup

Core definitions for `arXiv:2401.14689` (`PD7.tex`):
Sobolev spaces `X = L^2(𝕋, ℂ^2)` and `Y = H^1(𝕋, ℂ^2)`, complex sesquilinear and symplectic
forms, reversibility involution `ρ̄`, even/odd Fourier projections, Stokes wave coefficient
families `(p_ε, a_ε)` and their fourth-order deep-water Taylor expansion `(apexp)`, linearized
operators `B(μ, ε)` and `L_{μ,ε} = J B(μ, ε)`, unperturbed eigenmodes `{f_j^σ(μ)}`,
analytic big-O remainders, and Assumption H (`\label{H}`) for `2 × 2` Hamiltonian matrices.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Sobolev spaces, sesquilinear and symplectic forms, reversibility, parity -/

/-- The period `2π` of the spatial torus `𝕋 = ℝ / 2πℤ`. -/
def twoPi : ℝ := 2 * Real.pi
theorem twoPi_def : twoPi = 2 * Real.pi := by rfl

/-- Positivity of `2π` for `TauCeti.CircleSobolev` derivative operators. -/
scoped instance factTwoPiPos : Fact (0 < twoPi) := ⟨by rw [twoPi_def]; exact Real.two_pi_pos⟩

/-- The two-dimensional complex Euclidean fiber `ℂ^2`. -/
abbrev E2 : Type := EuclideanSpace ℂ (Fin 2)
/-- The Hilbert space `X = L^2(𝕋, ℂ^2)` represented via Fourier coefficients. -/
abbrev XSpace : Type := TauCeti.CircleSobolev 0 E2
/-- The Sobolev domain `Y = H^1(𝕋, ℂ^2)` represented via Fourier coefficients. -/
abbrev YSpace : Type := TauCeti.CircleSobolev 1 E2

/-- Extensionality for vectors in `ℂ^2`. -/
theorem ext_E2 {a b : E2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i <;> assumption

/-- The continuous dense inclusion `Y ↪ X`. -/
def inclYX : YSpace →L[ℂ] XSpace := CircleSobolev.inclusion (by norm_num)
theorem inclYX_def : inclYX = CircleSobolev.inclusion (E := E2) (by norm_num) := by rfl

@[simp] theorem coeff_inclYX (u : YSpace) (n : ℤ) : (inclYX u).coeff n = u.coeff n := by
  rw [inclYX_def, CircleSobolev.coeff_inclusion]

theorem inclYX_injective : Function.Injective inclYX := by
  rw [inclYX_def]; exact CircleSobolev.inclusion_injective (by norm_num)

@[simp] theorem inclYX_single (n : ℤ) (v : E2) :
    inclYX (CircleSobolev.single n v) = CircleSobolev.single n v := by
  simp [inclYX_def]

/-- The inclusion `H^1(𝕋, ℂ^2) ↪ L^2(𝕋, ℂ^2)` has dense range. -/
theorem denseRange_inclYX : DenseRange inclYX := fun f ↦
  mem_closure_of_tendsto (CircleSobolev.hasSum_single f) <| Filter.Eventually.of_forall fun S ↦
    ⟨∑ n ∈ S, CircleSobolev.single n (f.coeff n), by simp [inclYX_def]⟩

/-- Complex sesquilinear inner product `(f, g)` linear in `f` and conjugate-linear in `g`. -/
def sesqForm (f g : XSpace) : ℂ := inner ℂ g f
theorem sesqForm_def (f g : XSpace) : sesqForm f g = inner ℂ g f := by rfl

theorem hasSum_sesqForm (f g : XSpace) :
    HasSum (fun n : ℤ ↦ f.coeff n 0 * star (g.coeff n 0) + f.coeff n 1 * star (g.coeff n 1))
      (sesqForm f g) := by
  simpa [sesqForm_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    mul_comm] using CircleSobolev.hasSum_inner g f

/-- Fourier-coefficient expansion of `sesqForm`. -/
theorem sesqForm_eq_tsum (f g : XSpace) :
    sesqForm f g =
      ∑' n : ℤ, (f.coeff n 0 * star (g.coeff n 0) + f.coeff n 1 * star (g.coeff n 1)) :=
  (hasSum_sesqForm f g).tsum_eq.symm

@[simp] theorem sesqForm_add_left (f₁ f₂ g : XSpace) :
    sesqForm (f₁ + f₂) g = sesqForm f₁ g + sesqForm f₂ g := by
  simpa [sesqForm_def] using inner_add_right g f₁ f₂
@[simp] theorem sesqForm_smul_left (c : ℂ) (f g : XSpace) :
    sesqForm (c • f) g = c * sesqForm f g := by
  simpa [sesqForm_def] using inner_smul_right g f c
@[simp] theorem sesqForm_add_right (f g₁ g₂ : XSpace) :
    sesqForm f (g₁ + g₂) = sesqForm f g₁ + sesqForm f g₂ := by
  simpa [sesqForm_def] using inner_add_left g₁ g₂ f
@[simp] theorem sesqForm_smul_right (c : ℂ) (f g : XSpace) :
    sesqForm f (c • g) = star c * sesqForm f g := by
  simpa [sesqForm_def] using inner_smul_left g f c
@[simp] theorem sesqForm_zero_left (g : XSpace) : sesqForm 0 g = 0 := by
  simp [sesqForm_def]
@[simp] theorem sesqForm_zero_right (f : XSpace) : sesqForm f 0 = 0 := by
  simp [sesqForm_def]
@[simp] theorem sesqForm_neg_left (f g : XSpace) : sesqForm (-f) g = -sesqForm f g := by
  simp [sesqForm_def]
@[simp] theorem sesqForm_neg_right (f g : XSpace) : sesqForm f (-g) = -sesqForm f g := by
  simp [sesqForm_def]

theorem sesqForm_symm (f g : XSpace) : sesqForm g f = star (sesqForm f g) := by
  rw [sesqForm_def, sesqForm_def, Complex.star_def, inner_conj_symm]
theorem sesqForm_self_eq_norm_sq (f : XSpace) : (sesqForm f f).re = ‖f‖ ^ 2 := by
  rw [sesqForm_def, norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl

private def mapCoeffMem {s : ℝ} (T : E2 → E2) (C : ℝ) (hC : ∀ u, ‖T u‖ ≤ C * ‖u‖)
    (a : CircleSobolev s E2) : CircleSobolev s E2 :=
  ⟨fun n ↦ T (a.coeff n), CircleSobolev.memℓp_of_forall_le (a := a) (C := C) fun n ↦
    (mul_le_mul_of_nonneg_left (hC _) (CircleSobolev.weight_nonneg s n)).trans_eq (by ring)⟩

private theorem norm_mapCoeffMem {s : ℝ} (T : E2 → E2) (C : ℝ) (hC : ∀ u, ‖T u‖ ≤ C * ‖u‖)
    (a : CircleSobolev s E2) : ‖mapCoeffMem T C hC a‖ ≤ C * ‖a‖ :=
  CircleSobolev.norm_le_of_forall_le (a := a) (C := C) fun n ↦
    (mul_le_mul_of_nonneg_left (hC _) (CircleSobolev.weight_nonneg s n)).trans_eq (by ring)

/-- Lift a bounded `ℂ`-linear fiber operator `T : ℂ^2 →L[ℂ] ℂ^2` modewise to `H^s(𝕋, ℂ^2)`. -/
def mapCoeffCLM {s : ℝ} (T : E2 →L[ℂ] E2) :
    CircleSobolev s E2 →L[ℂ] CircleSobolev s E2 :=
  LinearMap.mkContinuous
    { toFun := mapCoeffMem T ‖T‖ T.le_opNorm
      map_add' := fun _ _ ↦ CircleSobolev.ext (funext fun _ ↦ T.map_add _ _)
      map_smul' := fun _ _ ↦ CircleSobolev.ext (funext fun _ ↦ T.map_smul _ _) }
    ‖T‖ (norm_mapCoeffMem T ‖T‖ T.le_opNorm)

/-- Lift a bounded `ℝ`-linear fiber operator `T : ℂ^2 →L[ℝ] ℂ^2` modewise to `H^s(𝕋, ℂ^2)`. -/
def mapCoeffRealCLM {s : ℝ} (T : E2 →L[ℝ] E2) :
    CircleSobolev s E2 →L[ℝ] CircleSobolev s E2 :=
  LinearMap.mkContinuous
    { toFun := mapCoeffMem T ‖T‖ T.le_opNorm
      map_add' := fun _ _ ↦ CircleSobolev.ext (funext fun _ ↦ T.map_add _ _)
      map_smul' := fun _ _ ↦ CircleSobolev.ext (funext fun _ ↦ T.map_smul _ _) }
    ‖T‖ (norm_mapCoeffMem T ‖T‖ T.le_opNorm)

@[simp] theorem coeff_mapCoeffCLM {s : ℝ} (T : E2 →L[ℂ] E2) (a : CircleSobolev s E2) (n : ℤ) :
    (mapCoeffCLM T a).coeff n = T (a.coeff n) := by rfl
@[simp] theorem coeff_mapCoeffRealCLM {s : ℝ} (T : E2 →L[ℝ] E2) (a : CircleSobolev s E2)
    (n : ℤ) : (mapCoeffRealCLM T a).coeff n = T (a.coeff n) := by rfl

/-- The standard `2 × 2` symplectic matrix `[[0, 1], [-1, 0]]` on `ℂ^2`. -/
def cJ2 : E2 →L[ℂ] E2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 ![u 1, -u 0]
      map_add' := fun _ _ ↦ ext_E2 rfl (by simp; ring)
      map_smul' := fun _ _ ↦ ext_E2 rfl (by simp) }
    1 fun u ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 <| by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; ring_nf; rfl

@[simp] theorem cJ2_apply_zero (u : E2) : cJ2 u 0 = u 1 := by rfl
@[simp] theorem cJ2_apply_one (u : E2) : cJ2 u 1 = -u 0 := by rfl
@[simp] theorem cJ2_apply_cJ2 (u : E2) : cJ2 (cJ2 u) = -u := ext_E2 (by simp) (by simp)
theorem cJ2_comp_cJ2 : cJ2.comp cJ2 = -1 := by ext1 u; simp
theorem cJ2_adjoint : ContinuousLinearMap.adjoint cJ2 = -cJ2 := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

/-- The symplectic operator `J` on `X = L^2(𝕋, ℂ^2)`. -/
def cJX : XSpace →L[ℂ] XSpace := mapCoeffCLM cJ2
/-- The symplectic operator `J` on `Y = H^1(𝕋, ℂ^2)`. -/
def cJY : YSpace →L[ℂ] YSpace := mapCoeffCLM cJ2

@[simp] theorem coeff_cJX (f : XSpace) (n : ℤ) : (cJX f).coeff n = cJ2 (f.coeff n) := by rfl
@[simp] theorem coeff_cJY (u : YSpace) (n : ℤ) : (cJY u).coeff n = cJ2 (u.coeff n) := by rfl
@[simp] theorem cJX_apply_cJX (f : XSpace) : cJX (cJX f) = -f :=
  CircleSobolev.ext <| funext fun _ ↦ by simp
@[simp] theorem cJY_apply_cJY (u : YSpace) : cJY (cJY u) = -u :=
  CircleSobolev.ext <| funext fun _ ↦ by simp
theorem cJX_comp_cJX : cJX.comp cJX = -1 := by ext1 f; simp
theorem cJY_comp_cJY : cJY.comp cJY = -1 := by ext1 u; simp
@[simp] theorem inclYX_cJY (u : YSpace) : inclYX (cJY u) = cJX (inclYX u) :=
  CircleSobolev.ext <| funext fun _ ↦ by simp
theorem sesqForm_cJX_left (f g : XSpace) : sesqForm (cJX f) g = -sesqForm f (cJX g) :=
  (hasSum_sesqForm (cJX f) g).unique <| (hasSum_sesqForm f (cJX g)).neg.congr_fun fun n ↦ by
    simp [star_neg]
theorem sesqForm_cJX_cJX (f g : XSpace) : sesqForm (cJX f) (cJX g) = sesqForm f g := by
  rw [sesqForm_cJX_left, cJX_apply_cJX, sesqForm_neg_right, neg_neg]

/-- The complex symplectic form `W_c(f, g) = (J f, g)` on `X = L^2(𝕋, ℂ^2)`. -/
def sympForm (f g : XSpace) : ℂ := sesqForm (cJX f) g
theorem sympForm_def (f g : XSpace) : sympForm f g = sesqForm (cJX f) g := by rfl
@[simp] theorem sympForm_add_left (f₁ f₂ g : XSpace) :
    sympForm (f₁ + f₂) g = sympForm f₁ g + sympForm f₂ g := by simp [sympForm_def]
@[simp] theorem sympForm_smul_left (c : ℂ) (f g : XSpace) :
    sympForm (c • f) g = c * sympForm f g := by simp [sympForm_def]
@[simp] theorem sympForm_add_right (f g₁ g₂ : XSpace) :
    sympForm f (g₁ + g₂) = sympForm f g₁ + sympForm f g₂ := by simp [sympForm_def]
@[simp] theorem sympForm_smul_right (c : ℂ) (f g : XSpace) :
    sympForm f (c • g) = star c * sympForm f g := by simp [sympForm_def]
theorem sympForm_symm (f g : XSpace) : sympForm g f = -star (sympForm f g) := by
  rw [sympForm_def, sesqForm_cJX_left, sesqForm_symm, sympForm_def]

/-- Non-degeneracy of the complex symplectic form `W_c`. -/
theorem eq_zero_of_forall_sympForm {f : XSpace} (hf : ∀ g : XSpace, sympForm f g = 0) :
    f = 0 := by
  have h := congrArg Complex.re (hf (cJX f))
  rw [sympForm_def, sesqForm_self_eq_norm_sq, Complex.zero_re] at h
  have hneg := congrArg cJX (norm_eq_zero.1 (sq_eq_zero_iff.1 h))
  rwa [cJX_apply_cJX, map_zero, neg_eq_zero] at hneg

private def revRhoVecCLM : E2 →L[ℝ] E2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 ![star (u 0), -star (u 1)]
      map_add' := fun _ _ ↦ ext_E2 (by simp) (by simp; ring)
      map_smul' := fun _ _ ↦ ext_E2 (by simp [Complex.conj_ofReal])
        (by simp [Complex.conj_ofReal]) }
    1 fun u ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 <| by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The reversibility involution `ρ̄` on `X = L^2(𝕋, ℂ^2)`. -/
def revRhoX : XSpace →L[ℝ] XSpace := mapCoeffRealCLM revRhoVecCLM
/-- The reversibility involution `ρ̄` on `Y = H^1(𝕋, ℂ^2)`. -/
def revRhoY : YSpace →L[ℝ] YSpace := mapCoeffRealCLM revRhoVecCLM

@[simp] theorem coeff_revRhoX_zero (f : XSpace) (n : ℤ) :
    (revRhoX f).coeff n 0 = star (f.coeff n 0) := by rfl
@[simp] theorem coeff_revRhoX_one (f : XSpace) (n : ℤ) :
    (revRhoX f).coeff n 1 = -star (f.coeff n 1) := by rfl
@[simp] theorem coeff_revRhoY_zero (u : YSpace) (n : ℤ) :
    (revRhoY u).coeff n 0 = star (u.coeff n 0) := by rfl
@[simp] theorem coeff_revRhoY_one (u : YSpace) (n : ℤ) :
    (revRhoY u).coeff n 1 = -star (u.coeff n 1) := by rfl
@[simp] theorem revRhoX_revRhoX (f : XSpace) : revRhoX (revRhoX f) = f :=
  CircleSobolev.ext <| funext fun _ ↦ ext_E2 (by simp) (by simp)
@[simp] theorem revRhoY_revRhoY (u : YSpace) : revRhoY (revRhoY u) = u :=
  CircleSobolev.ext <| funext fun _ ↦ ext_E2 (by simp) (by simp)
theorem revRhoX_smul (c : ℂ) (f : XSpace) : revRhoX (c • f) = star c • revRhoX f :=
  CircleSobolev.ext <| funext fun _ ↦ ext_E2 (by simp) (by simp)
theorem revRhoY_smul (c : ℂ) (u : YSpace) : revRhoY (c • u) = star c • revRhoY u :=
  CircleSobolev.ext <| funext fun _ ↦ ext_E2 (by simp) (by simp)
@[simp] theorem inclYX_revRhoY (u : YSpace) : inclYX (revRhoY u) = revRhoX (inclYX u) :=
  CircleSobolev.ext <| funext fun _ ↦ ext_E2 (by simp) (by simp)
theorem sesqForm_revRhoX (f g : XSpace) :
    sesqForm (revRhoX f) (revRhoX g) = star (sesqForm f g) :=
  (hasSum_sesqForm (revRhoX f) (revRhoX g)).unique <| by
    simpa [Complex.conjCLE_apply, mul_comm] using
      (hasSum_sesqForm f g).mapL (Complex.conjCLE : ℂ →L[ℝ] ℂ)
theorem cJX_revRhoX (f : XSpace) : cJX (revRhoX f) = -revRhoX (cJX f) :=
  CircleSobolev.ext <| funext fun _ ↦ ext_E2 (by simp) (by simp)
theorem cJY_revRhoY (u : YSpace) : cJY (revRhoY u) = -revRhoY (cJY u) :=
  CircleSobolev.ext <| funext fun _ ↦ ext_E2 (by simp) (by simp)

private def projEvenFun {s : ℝ} (a : CircleSobolev s E2) : CircleSobolev s E2 :=
  ⟨fun n ↦ if Even n then a.coeff n else 0,
    CircleSobolev.memℓp_of_forall_le (a := a) (C := 1) fun n ↦ by
      by_cases hn : Even n <;>
        simp [hn, mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg _)]⟩

/-- Projection onto even Fourier harmonics on `H^s(𝕋, ℂ^2)`. -/
def projEven {s : ℝ} : CircleSobolev s E2 →L[ℂ] CircleSobolev s E2 :=
  LinearMap.mkContinuous
    { toFun := projEvenFun
      map_add' := fun _ _ ↦ CircleSobolev.ext <| funext fun n ↦ by
        by_cases hn : Even n <;> simp [projEvenFun, hn]
      map_smul' := fun _ _ ↦ CircleSobolev.ext <| funext fun n ↦ by
        by_cases hn : Even n <;> simp [projEvenFun, hn] }
    1 fun a ↦ CircleSobolev.norm_le_of_forall_le (a := a) (C := 1) fun n ↦ by
      by_cases hn : Even n <;>
        simp [projEvenFun, hn, mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg _)]

/-- Projection onto odd Fourier harmonics on `H^s(𝕋, ℂ^2)`. -/
def projOdd {s : ℝ} : CircleSobolev s E2 →L[ℂ] CircleSobolev s E2 := 1 - projEven

@[simp] theorem coeff_projEven {s : ℝ} (a : CircleSobolev s E2) (n : ℤ) :
    (projEven a).coeff n = if Even n then a.coeff n else 0 := by rfl
@[simp] theorem coeff_projOdd {s : ℝ} (a : CircleSobolev s E2) (n : ℤ) :
    (projOdd a).coeff n = if Even n then 0 else a.coeff n := by
  by_cases hn : Even n <;> simp [projOdd, hn]
theorem projEven_comp_projEven {s : ℝ} : (projEven (s := s)).comp projEven = projEven := by
  ext1 a; refine CircleSobolev.ext <| funext fun n ↦ by by_cases hn : Even n <;> simp [hn]
theorem projOdd_comp_projOdd {s : ℝ} : (projOdd (s := s)).comp projOdd = projOdd := by
  ext1 a; refine CircleSobolev.ext <| funext fun n ↦ by by_cases hn : Even n <;> simp [hn]
theorem projEven_comp_projOdd {s : ℝ} : (projEven (s := s)).comp projOdd = 0 := by
  ext1 a; refine CircleSobolev.ext <| funext fun n ↦ by by_cases hn : Even n <;> simp [hn]
theorem projOdd_comp_projEven {s : ℝ} : (projOdd (s := s)).comp projEven = 0 := by
  ext1 a; refine CircleSobolev.ext <| funext fun n ↦ by by_cases hn : Even n <;> simp [hn]
theorem projEven_add_projOdd {s : ℝ} : (projEven (s := s)) + projOdd = 1 := by simp [projOdd]
theorem cJX_projEven (f : XSpace) : cJX (projEven f) = projEven (cJX f) :=
  CircleSobolev.ext <| funext fun n ↦ by by_cases hn : Even n <;> simp [hn]
theorem cJY_projEven (u : YSpace) : cJY (projEven u) = projEven (cJY u) :=
  CircleSobolev.ext <| funext fun n ↦ by by_cases hn : Even n <;> simp [hn]
theorem revRhoX_projEven (f : XSpace) : revRhoX (projEven f) = projEven (revRhoX f) :=
  CircleSobolev.ext <| funext fun n ↦ ext_E2 (by by_cases hn : Even n <;> simp [hn])
    (by by_cases hn : Even n <;> simp [hn])
theorem revRhoY_projEven (u : YSpace) : revRhoY (projEven u) = projEven (revRhoY u) :=
  CircleSobolev.ext <| funext fun n ↦ ext_E2 (by by_cases hn : Even n <;> simp [hn])
    (by by_cases hn : Even n <;> simp [hn])
theorem sesqForm_projEven_left (f g : XSpace) :
    sesqForm (projEven f) g = sesqForm f (projEven g) :=
  (hasSum_sesqForm (projEven f) g).unique <| (hasSum_sesqForm f (projEven g)).congr_fun fun n ↦ by
    by_cases hn : Even n <;> simp [hn]
@[simp] theorem inclYX_projEven (u : YSpace) : inclYX (projEven u) = projEven (inclYX u) :=
  CircleSobolev.ext <| funext fun n ↦ by by_cases hn : Even n <;> simp [hn]

/-! ### 2. Scalar multipliers, block operators, Stokes waves, and `L_{μ,ε}` -/

theorem mulOpCLM_bound_aux (g : CircleSobolev 2 ℂ) :
    Summable (fun m ↦ CircleSobolev.weight 1 m * ‖g.coeff m‖) ∧
      ∑' m, CircleSobolev.weight 1 m * ‖g.coeff m‖ ≤
        √(∑' m, CircleSobolev.weight (-2) m) * ‖g‖ := by
  have hsq (m : ℤ) : CircleSobolev.weight (-1) m ^ (2 : ℝ) = CircleSobolev.weight (-2) m := by
    rw [Real.rpow_two, sq, ← CircleSobolev.weight_add]; norm_num
  have hg := CircleSobolev.hasSum_sq_weight_mul_norm_coeff g
  simp only [← Real.rpow_two] at hg
  obtain ⟨h1, h2⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun m ↦ CircleSobolev.weight_nonneg (-1) m)
    (fun m ↦ mul_nonneg (CircleSobolev.weight_nonneg 2 m) (norm_nonneg _))
    (by simpa only [hsq] using CircleSobolev.summable_weight (r := -2) (by norm_num)) hg.summable
  have key (m : ℤ) : CircleSobolev.weight (-1) m * (CircleSobolev.weight 2 m * ‖g.coeff m‖) =
      CircleSobolev.weight 1 m * ‖g.coeff m‖ := by
    rw [← mul_assoc, ← CircleSobolev.weight_add]; norm_num
  simp only [key] at h1 h2
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [hg.tsum_eq, tsum_congr hsq, ← Real.rpow_mul (norm_nonneg _), Real.sqrt_eq_rpow]; norm_num

theorem summable_weight_mul_norm_of_le_one {s : ℝ} (hs : |s| ≤ 1)
    (g : CircleSobolev 2 ℂ) : Summable fun m ↦ CircleSobolev.weight |s| m * ‖g.coeff m‖ :=
  (mulOpCLM_bound_aux g).1.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun m ↦ mul_le_mul_of_nonneg_right (CircleSobolev.weight_le_weight hs m) (norm_nonneg _))

/-- Pointwise multiplication by `g ∈ H^2(𝕋, ℂ)` as a bounded linear operator `H^s →L[ℂ] H^s`
for `|s| ≤ 1`, bounded continuously in `g`. -/
def mulOpCLM {s : ℝ} (hs : |s| ≤ 1) :
    CircleSobolev 2 ℂ →L[ℂ] (CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ CircleSobolev.mulFourierSeries g.coeff
      map_add' := fun g₁ g₂ ↦ CircleSobolev.mulFourierSeries_add
        (summable_weight_mul_norm_of_le_one hs g₁) (summable_weight_mul_norm_of_le_one hs g₂)
      map_smul' := fun c _ ↦ CircleSobolev.mulFourierSeries_smul c }
    √(∑' m, CircleSobolev.weight (-2) m) fun g ↦
      (CircleSobolev.opNorm_mulFourierSeries_le
        (summable_weight_mul_norm_of_le_one hs g)).trans <|
        le_trans ((summable_weight_mul_norm_of_le_one hs g).tsum_le_tsum
          (fun m ↦ mul_le_mul_of_nonneg_right (CircleSobolev.weight_le_weight hs m)
            (norm_nonneg _)) (mulOpCLM_bound_aux g).1) (mulOpCLM_bound_aux g).2

theorem mulOpCLM_def {s : ℝ} (hs : |s| ≤ 1) (g : CircleSobolev 2 ℂ) :
    mulOpCLM hs g = CircleSobolev.mulFourierSeries g.coeff := by rfl

@[simp] theorem coeff_mulOpCLM {s : ℝ} (hs : |s| ≤ 1) (g : CircleSobolev 2 ℂ)
    (u : CircleSobolev s ℂ) (n : ℤ) :
    (mulOpCLM hs g u).coeff n = ∑' m : ℤ, g.coeff m * u.coeff (n - m) := by
  simpa [mulOpCLM_def, smul_eq_mul] using
    CircleSobolev.coeff_mulFourierSeries (summable_weight_mul_norm_of_le_one hs g) u n
@[simp] theorem mulOpCLM_zero {s : ℝ} (hs : |s| ≤ 1) : mulOpCLM (s := s) hs 0 = 0 := map_zero _
theorem inclusion_mulOpCLM {s t : ℝ} (hts : t ≤ s) (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (g : CircleSobolev 2 ℂ) (u : CircleSobolev s ℂ) :
    CircleSobolev.inclusion hts (mulOpCLM hs g u) =
      mulOpCLM ht g (CircleSobolev.inclusion hts u) :=
  CircleSobolev.inclusion_mulFourierSeries hts (summable_weight_mul_norm_of_le_one hs g)
    (summable_weight_mul_norm_of_le_one ht g) u
theorem incl10_mulOpCLM (g : CircleSobolev 2 ℂ) (u : CircleSobolev 1 ℂ) :
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (mulOpCLM (s := 1) (by norm_num) g u) =
      mulOpCLM (s := 0) (by norm_num) g (CircleSobolev.inclusion (by norm_num) u) :=
  inclusion_mulOpCLM (by norm_num) (by norm_num) (by norm_num) g u

private theorem norm_coeff_apply_le (u : E2) (i : Fin 2) : ‖u i‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i)

private def compSFun (s : ℝ) (i : Fin 2) (u : CircleSobolev s E2) : CircleSobolev s ℂ :=
  ⟨fun n ↦ u.coeff n i, (CircleSobolev.memℓp_weight_smul_iff _).2 <|
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ pow_le_pow_left₀
      (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_coeff_apply_le _ i) (CircleSobolev.weight_nonneg s n)) 2)
      (CircleSobolev.hasSum_sq_weight_mul_norm_coeff u).summable⟩

/-- Coordinate projection `H^s(𝕋, ℂ^2) →L[ℂ] H^s(𝕋, ℂ)`. -/
def compS (s : ℝ) (i : Fin 2) : CircleSobolev s E2 →L[ℂ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun := compSFun s i
      map_add' := fun _ _ ↦ CircleSobolev.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ CircleSobolev.ext (funext fun _ ↦ rfl) }
    1 fun u ↦ by
      rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      exact hasSum_le (fun n ↦ pow_le_pow_left₀
        (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_coeff_apply_le _ i) (CircleSobolev.weight_nonneg s n)) 2)
        (CircleSobolev.hasSum_sq_weight_mul_norm_coeff (compSFun s i u))
        (CircleSobolev.hasSum_sq_weight_mul_norm_coeff u)

private theorem norm_toLp_pi_single (i : Fin 2) (z : ℂ) :
    ‖(WithLp.toLp 2 (Pi.single i z) : E2)‖ = ‖z‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; fin_cases i <;> simp

private def embedSFun (s : ℝ) (i : Fin 2) (a : CircleSobolev s ℂ) : CircleSobolev s E2 :=
  ⟨fun n ↦ WithLp.toLp 2 (Pi.single i (a.coeff n)),
    (CircleSobolev.memℓp_weight_smul_iff _).2 <|
      (CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).summable.congr fun n ↦ by
        rw [norm_toLp_pi_single]⟩

/-- Coordinate embedding `H^s(𝕋, ℂ) →L[ℂ] H^s(𝕋, ℂ^2)`. -/
def embedS (s : ℝ) (i : Fin 2) : CircleSobolev s ℂ →L[ℂ] CircleSobolev s E2 :=
  LinearMap.mkContinuous
    { toFun := embedSFun s i
      map_add' := fun _ _ ↦ CircleSobolev.ext <| funext fun _ ↦ by
        ext j; fin_cases i <;> fin_cases j <;> simp [embedSFun]
      map_smul' := fun _ _ ↦ CircleSobolev.ext <| funext fun _ ↦ by
        ext j; fin_cases i <;> fin_cases j <;> simp [embedSFun] }
    1 fun a ↦ by
      rw [one_mul]
      have h := (CircleSobolev.hasSum_sq_weight_mul_norm_coeff (embedSFun s i a)).unique
        ((CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).congr_fun fun n ↦ by
          change (CircleSobolev.weight s n * ‖(WithLp.toLp 2 (Pi.single i (a.coeff n)) : E2)‖)
            ^ 2 = _; rw [norm_toLp_pi_single])
      exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h).le

@[simp] theorem coeff_compS (s : ℝ) (i : Fin 2) (u : CircleSobolev s E2) (n : ℤ) :
    (compS s i u).coeff n = u.coeff n i := by rfl
@[simp] theorem coeff_embedS_self (s : ℝ) (i : Fin 2) (a : CircleSobolev s ℂ) (n : ℤ) :
    (embedS s i a).coeff n i = a.coeff n := by fin_cases i <;> simp [embedS, embedSFun]
@[simp] theorem coeff_embedS_ne {s : ℝ} {i j : Fin 2} (hij : j ≠ i) (a : CircleSobolev s ℂ)
    (n : ℤ) : (embedS s i a).coeff n j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [embedS, embedSFun]

/-- Assemble a `2 × 2` block matrix of scalar Sobolev operators `H^s(𝕋, ℂ^2) →L H^t(𝕋, ℂ^2)`. -/
def blockMatOp {s t : ℝ} (A₀₀ A₀₁ A₁₀ A₁₁ : CircleSobolev s ℂ →L[ℂ] CircleSobolev t ℂ) :
    CircleSobolev s E2 →L[ℂ] CircleSobolev t E2 :=
  (embedS t 0).comp (A₀₀.comp (compS s 0) + A₀₁.comp (compS s 1)) +
    (embedS t 1).comp (A₁₀.comp (compS s 0) + A₁₁.comp (compS s 1))
theorem blockMatOp_def {s t : ℝ} (A₀₀ A₀₁ A₁₀ A₁₁ : CircleSobolev s ℂ →L[ℂ] CircleSobolev t ℂ) :
    blockMatOp A₀₀ A₀₁ A₁₀ A₁₁ =
      (embedS t 0).comp (A₀₀.comp (compS s 0) + A₀₁.comp (compS s 1)) +
        (embedS t 1).comp (A₁₀.comp (compS s 0) + A₁₁.comp (compS s 1)) := by rfl

@[simp] theorem coeff_blockMatOp_zero {s t : ℝ}
    (A₀₀ A₀₁ A₁₀ A₁₁ : CircleSobolev s ℂ →L[ℂ] CircleSobolev t ℂ) (u : CircleSobolev s E2)
    (n : ℤ) : (blockMatOp A₀₀ A₀₁ A₁₀ A₁₁ u).coeff n 0 =
      (A₀₀ (compS s 0 u)).coeff n + (A₀₁ (compS s 1 u)).coeff n := by simp [blockMatOp_def]
@[simp] theorem coeff_blockMatOp_one {s t : ℝ}
    (A₀₀ A₀₁ A₁₀ A₁₁ : CircleSobolev s ℂ →L[ℂ] CircleSobolev t ℂ) (u : CircleSobolev s E2)
    (n : ℤ) : (blockMatOp A₀₀ A₀₁ A₁₀ A₁₁ u).coeff n 1 =
      (A₁₀ (compS s 0 u)).coeff n + (A₁₁ (compS s 1 u)).coeff n := by simp [blockMatOp_def]

theorem sesqForm_eq_inner_compS (f g : XSpace) :
    sesqForm f g = inner ℂ (compS 0 0 g) (compS 0 0 f) + inner ℂ (compS 0 1 g) (compS 0 1 f) := by
  have h0 : HasSum (fun n : ℤ ↦ f.coeff n 0 * star (g.coeff n 0))
      (inner ℂ (compS 0 0 g) (compS 0 0 f)) := by
    simpa [CircleSobolev.weight_zero_left, mul_comm] using
      CircleSobolev.hasSum_inner (compS 0 0 g) (compS 0 0 f)
  have h1 : HasSum (fun n : ℤ ↦ f.coeff n 1 * star (g.coeff n 1))
      (inner ℂ (compS 0 1 g) (compS 0 1 f)) := by
    simpa [CircleSobolev.weight_zero_left, mul_comm] using
      CircleSobolev.hasSum_inner (compS 0 1 g) (compS 0 1 f)
  exact (hasSum_sesqForm f g).unique (h0.add h1)

/-- The Fourier sign multiplier `sgn^+(j)`: `1` for `j ≥ 0` and `-1` for `j < 0`. -/
def sgnPlus (j : ℤ) : ℝ := if 0 ≤ j then 1 else -1
theorem sgnPlus_def (j : ℤ) : sgnPlus j = if 0 ≤ j then 1 else -1 := by rfl
/-- The left-sided sign multiplier `sgn^-(j)`: `-1` for `j ≤ 0` and `1` for `j > 0`. -/
def sgnMinus (j : ℤ) : ℝ := if j ≤ 0 then -1 else 1
theorem sgnMinus_def (j : ℤ) : sgnMinus j = if j ≤ 0 then -1 else 1 := by rfl
/-- The sign multiplier `sgn(j + μ₀)`: `1` when `j + μ₀ ≥ 0` and `-1` when `j + μ₀ < 0`. -/
def sgnAt (μ₀ : ℝ) (j : ℤ) : ℝ := if 0 ≤ (j : ℝ) + μ₀ then 1 else -1
theorem sgnAt_def (μ₀ : ℝ) (j : ℤ) : sgnAt μ₀ j = if 0 ≤ (j : ℝ) + μ₀ then 1 else -1 := by rfl

/-- Diagonal Fourier multiplier `(w j)` bounded by `C * (1 + |j|)` from `H^1(𝕋, ℂ)` to `H^0`. -/
def fourierDiagOp (w : ℤ → ℝ) (C : ℝ) (hC : ∀ j : ℤ, |w j| ≤ C * (1 + |(j : ℝ)|)) :
    CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun j ↦ (w j : ℂ) * u.coeff j,
        CircleSobolev.memℓp_of_forall_le (a := u) (C := C) fun j ↦ by
          rw [CircleSobolev.weight_zero_left, one_mul, CircleSobolev.weight_def, Real.rpow_one,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hC j) (norm_nonneg _)⟩
      map_add' := fun _ _ ↦ CircleSobolev.ext <| funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ CircleSobolev.ext <| funext fun _ ↦ by simp; ring }
    C fun u ↦ CircleSobolev.norm_le_of_forall_le (a := u) (C := C) fun j ↦ by
      rw [CircleSobolev.weight_zero_left, one_mul, CircleSobolev.weight_def, Real.rpow_one]
      change ‖(w j : ℂ) * u.coeff j‖ ≤ C * ((1 + |(j : ℝ)|) * ‖u.coeff j‖)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC j) (norm_nonneg _)

private def unitDiagOp (w : ℤ → ℝ) (hw : ∀ j, |w j| ≤ 1) :
    CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  fourierDiagOp w 1 fun j ↦ (hw j).trans (by linarith [abs_nonneg (j : ℝ)])

/-- The nonlocal Fourier multiplier `|D + μ| : H^1(𝕋, ℂ) →L[ℂ] H^0(𝕋, ℂ)`. -/
def absPlusMuOp (μ : ℝ) : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  fourierDiagOp (fun j ↦ |(j : ℝ) + μ|) (1 + |μ|) fun j ↦ by
    rw [abs_abs]; nlinarith [abs_nonneg (j : ℝ), abs_nonneg μ, abs_add_le (j : ℝ) μ]
/-- The Fourier sign multiplier `sgn^+(D) : H^1(𝕋, ℂ) →L[ℂ] H^0(𝕋, ℂ)`. -/
def sgnPlusOp : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  unitDiagOp sgnPlus fun j ↦ by rw [sgnPlus_def]; split_ifs <;> norm_num
/-- The left-sided Fourier sign multiplier `sgn^-(D) : H^1(𝕋, ℂ) →L[ℂ] H^0(𝕋, ℂ)`. -/
def sgnMinusOp : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  unitDiagOp sgnMinus fun j ↦ by rw [sgnMinus_def]; split_ifs <;> norm_num
/-- The Fourier sign multiplier `sgn(D + μ₀) : H^1(𝕋, ℂ) →L[ℂ] H^0(𝕋, ℂ)`. -/
def sgnAtOp (μ₀ : ℝ) : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  unitDiagOp (sgnAt μ₀) fun j ↦ by rw [sgnAt_def]; split_ifs <;> norm_num

@[simp] theorem coeff_fourierDiagOp (w : ℤ → ℝ) (C : ℝ)
    (hC : ∀ j : ℤ, |w j| ≤ C * (1 + |(j : ℝ)|)) (u : CircleSobolev 1 ℂ) (j : ℤ) :
    (fourierDiagOp w C hC u).coeff j = (w j : ℂ) * u.coeff j := by rfl
@[simp] theorem coeff_absPlusMuOp (μ : ℝ) (u : CircleSobolev 1 ℂ) (j : ℤ) :
    (absPlusMuOp μ u).coeff j = ((|(j : ℝ) + μ| : ℝ) : ℂ) * u.coeff j := by rfl
@[simp] theorem coeff_sgnPlusOp (u : CircleSobolev 1 ℂ) (j : ℤ) :
    (sgnPlusOp u).coeff j = (sgnPlus j : ℂ) * u.coeff j := by rfl
@[simp] theorem coeff_sgnMinusOp (u : CircleSobolev 1 ℂ) (j : ℤ) :
    (sgnMinusOp u).coeff j = (sgnMinus j : ℂ) * u.coeff j := by rfl
@[simp] theorem coeff_sgnAtOp (μ₀ : ℝ) (u : CircleSobolev 1 ℂ) (j : ℤ) :
    (sgnAtOp μ₀ u).coeff j = (sgnAt μ₀ j : ℂ) * u.coeff j := by rfl

theorem norm_absPlusMuOp_le (μ : ℝ) (u : CircleSobolev 1 ℂ) :
    ‖absPlusMuOp μ u‖ ≤ (1 + |μ|) * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans <| mul_le_mul_of_nonneg_right
    (by rw [absPlusMuOp, fourierDiagOp]; exact LinearMap.mkContinuous_norm_le _ (by positivity) _)
    (norm_nonneg _)

/-- Real evenness of Fourier coefficients (`g` real-valued and even on `𝕋`). -/
def IsRealEvenCoeff (g : CircleSobolev 2 ℂ) : Prop :=
  ∀ n : ℤ, (g.coeff n).im = 0 ∧ g.coeff (-n) = g.coeff n
theorem isRealEvenCoeff_def (g : CircleSobolev 2 ℂ) :
    IsRealEvenCoeff g ↔ ∀ n : ℤ, (g.coeff n).im = 0 ∧ g.coeff (-n) = g.coeff n := Iff.rfl

/-- Small-amplitude Stokes wave family `(p_ε, a_ε)` in `H^2(𝕋, ℂ)` real-analytic at `ε = 0`. -/
structure StokesWaveFamily where
  /-- Velocity-potential coefficient function `p_ε ∈ H^2(𝕋, ℂ)` in `(WW)`. -/
  p : ℝ → CircleSobolev 2 ℂ
  /-- Surface-elevation coefficient function `a_ε ∈ H^2(𝕋, ℂ)` in `(WW)`. -/
  a : ℝ → CircleSobolev 2 ℂ
  analytic_p : AnalyticAt ℝ p 0
  analytic_a : AnalyticAt ℝ a 0
  p_zero : p 0 = 0
  a_zero : a 0 = 0
  realEven_p : ∀ ε : ℝ, IsRealEvenCoeff (p ε)
  realEven_a : ∀ ε : ℝ, IsRealEvenCoeff (a ε)

/-- Explicit deep-water Stokes Fourier coefficients `p_n^{[\kappa]}` for `n = 1..4` (`pklakl`). -/
def stokesPCoeff (n : ℕ) (κ : ℤ) : ℝ :=
  match n with
  | 1 => if |κ| = 1 then -2 else 0
  | 2 => if κ = 0 then 3 else if |κ| = 2 then -2 else 0
  | 3 => if |κ| = 1 then 3 else if |κ| = 3 then -3 else 0
  | 4 => if κ = 0 then 1 / 4 else if |κ| = 2 then 4 else if |κ| = 4 then -16 / 3 else 0
  | _ => 0

/-- Explicit deep-water Stokes Fourier coefficients `a_n^{[\kappa]}` for `n = 1..4` (`pklakl`). -/
def stokesACoeff (n : ℕ) (κ : ℤ) : ℝ :=
  match n with
  | 1 => if |κ| = 1 then -2 else 0
  | 2 => if κ = 0 then 4 else if |κ| = 2 then -2 else 0
  | 3 => if |κ| = 1 then 4 else if |κ| = 3 then -3 else 0
  | 4 => if κ = 0 then -2 else if |κ| = 2 then 4 else if |κ| = 4 then -16 / 3 else 0
  | _ => 0

theorem stokesPCoeff_def (n : ℕ) (κ : ℤ) :
    stokesPCoeff n κ =
      match n with
      | 1 => if |κ| = 1 then -2 else 0
      | 2 => if κ = 0 then 3 else if |κ| = 2 then -2 else 0
      | 3 => if |κ| = 1 then 3 else if |κ| = 3 then -3 else 0
      | 4 =>
        if κ = 0 then 1 / 4 else if |κ| = 2 then 4 else if |κ| = 4 then -16 / 3 else 0
      | _ => 0 := by rfl

theorem stokesACoeff_def (n : ℕ) (κ : ℤ) :
    stokesACoeff n κ =
      match n with
      | 1 => if |κ| = 1 then -2 else 0
      | 2 => if κ = 0 then 4 else if |κ| = 2 then -2 else 0
      | 3 => if |κ| = 1 then 4 else if |κ| = 3 then -3 else 0
      | 4 =>
        if κ = 0 then -2 else if |κ| = 2 then 4 else if |κ| = 4 then -16 / 3 else 0
      | _ => 0 := by rfl

theorem stokesPCoeff_neg (n : ℕ) (κ : ℤ) : stokesPCoeff n (-κ) = stokesPCoeff n κ := by
  rcases n with _ | _ | _ | _ | _ | n <;> simp [stokesPCoeff]

theorem stokesACoeff_neg (n : ℕ) (κ : ℤ) : stokesACoeff n (-κ) = stokesACoeff n κ := by
  rcases n with _ | _ | _ | _ | _ | n <;> simp [stokesACoeff]

/-- The `n`-th Taylor coefficient `p_n ∈ H^2(𝕋, ℂ)` in `(pfunction)`. -/
def stokesP (n : ℕ) : CircleSobolev 2 ℂ :=
  ∑ κ ∈ Finset.Icc (-4 : ℤ) 4, CircleSobolev.single κ (((stokesPCoeff n κ / 2 : ℝ) : ℂ))

/-- The `n`-th Taylor coefficient `a_n ∈ H^2(𝕋, ℂ)` in `(afunction)`. -/
def stokesA (n : ℕ) : CircleSobolev 2 ℂ :=
  ∑ κ ∈ Finset.Icc (-4 : ℤ) 4, CircleSobolev.single κ (((stokesACoeff n κ / 2 : ℝ) : ℂ))

theorem stokesP_def (n : ℕ) :
    stokesP n = ∑ κ ∈ Finset.Icc (-4 : ℤ) 4,
      CircleSobolev.single κ (((stokesPCoeff n κ / 2 : ℝ) : ℂ)) := by rfl
theorem stokesA_def (n : ℕ) :
    stokesA n = ∑ κ ∈ Finset.Icc (-4 : ℤ) 4,
      CircleSobolev.single κ (((stokesACoeff n κ / 2 : ℝ) : ℂ)) := by rfl

/-- Fourth-order deep-water Stokes Taylor expansion `(apexp)` (`pfunction`–`afunction`). -/
def HasStokesExpansion (S : StokesWaveFamily) : Prop :=
  (∀ n ∈ ({1, 2, 3, 4} : Finset ℕ),
    iteratedDeriv n S.p 0 = (n.factorial : ℝ) • stokesP n ∧
    iteratedDeriv n S.a 0 = (n.factorial : ℝ) • stokesA n)
theorem hasStokesExpansion_def (S : StokesWaveFamily) :
    HasStokesExpansion S ↔ ∀ n ∈ ({1, 2, 3, 4} : Finset ℕ),
      iteratedDeriv n S.p 0 = (n.factorial : ℝ) • stokesP n ∧
      iteratedDeriv n S.a 0 = (n.factorial : ℝ) • stokesA n := Iff.rfl

/-- The shifted derivative operator `∂_x + i μ : H^1(𝕋, ℂ) →L[ℂ] H^0(𝕋, ℂ)`. -/
def derivMuOp (μ : ℂ) : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  CircleSobolev.derivative twoPi (by norm_num) + (I * μ) • CircleSobolev.inclusion (by norm_num)
theorem derivMuOp_def (μ : ℂ) :
    derivMuOp μ = CircleSobolev.derivative twoPi (by norm_num) +
      (I * μ) • CircleSobolev.inclusion (by norm_num) := by rfl

@[simp] theorem coeff_derivMuOp (μ : ℂ) (u : CircleSobolev 1 ℂ) (n : ℤ) :
    (derivMuOp μ u).coeff n = I * ((n : ℂ) + μ) * u.coeff n := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp [derivMuOp_def, twoPi_def]; field_simp

/-- The self-adjoint Hamiltonian operator `B(μ, ε) : Y →L[ℂ] X` in `(WW)`. -/
def BOp (S : StokesWaveFamily) (μ ε : ℝ) : YSpace →L[ℂ] XSpace :=
  let mA0 := (1 : CircleSobolev 0 ℂ →L[ℂ] _) + mulOpCLM (by norm_num) (S.a ε)
  let mP0 := (1 : CircleSobolev 0 ℂ →L[ℂ] _) + mulOpCLM (by norm_num) (S.p ε)
  let mP1 := (1 : CircleSobolev 1 ℂ →L[ℂ] _) + mulOpCLM (by norm_num) (S.p ε)
  let i10 := CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)
  blockMatOp (mA0.comp i10) (-(mP0.comp (derivMuOp μ))) ((derivMuOp μ).comp mP1) (absPlusMuOp μ)
theorem BOp_def (S : StokesWaveFamily) (μ ε : ℝ) :
    BOp S μ ε =
      blockMatOp
        (((1 : CircleSobolev 0 ℂ →L[ℂ] _) + mulOpCLM (by norm_num) (S.a ε)).comp
          (CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)))
        (-(((1 : CircleSobolev 0 ℂ →L[ℂ] _) + mulOpCLM (by norm_num) (S.p ε)).comp (derivMuOp μ)))
        ((derivMuOp μ).comp ((1 : CircleSobolev 1 ℂ →L[ℂ] _) + mulOpCLM (by norm_num) (S.p ε)))
        (absPlusMuOp μ) := by rfl

/-- The linearized Stokes operator `L_{μ,ε} = J B(μ, ε) : Y →L[ℂ] X` in `(WW)`. -/
def LOp (S : StokesWaveFamily) (μ ε : ℝ) : YSpace →L[ℂ] XSpace := cJX.comp (BOp S μ ε)
theorem LOp_def (S : StokesWaveFamily) (μ ε : ℝ) : LOp S μ ε = cJX.comp (BOp S μ ε) := by rfl

/-- The unperturbed self-adjoint operator `B(μ, 0) : Y →L[ℂ] X`. -/
def B0 (μ : ℝ) : YSpace →L[ℂ] XSpace :=
  blockMatOp (CircleSobolev.inclusion (by norm_num)) (-derivMuOp μ) (derivMuOp μ) (absPlusMuOp μ)
theorem B0_def (μ : ℝ) :
    B0 μ = blockMatOp (CircleSobolev.inclusion (by norm_num)) (-derivMuOp μ) (derivMuOp μ)
      (absPlusMuOp μ) := by rfl

/-- The unperturbed linearized operator `L_{μ,0} = J B(μ, 0) : Y →L[ℂ] X`. -/
def L0 (μ : ℝ) : YSpace →L[ℂ] XSpace := cJX.comp (B0 μ)
theorem L0_def (μ : ℝ) : L0 μ = cJX.comp (B0 μ) := by rfl

theorem BOp_zero (S : StokesWaveFamily) (μ : ℝ) : BOp S μ 0 = B0 μ := by
  simp [BOp_def, B0_def, S.a_zero, S.p_zero, ContinuousLinearMap.one_def]
theorem LOp_zero (S : StokesWaveFamily) (μ : ℝ) : LOp S μ 0 = L0 μ := by
  rw [LOp_def, BOp_zero, L0_def]

@[simp] theorem coeff_B0_zero (μ : ℝ) (u : YSpace) (n : ℤ) :
    (B0 μ u).coeff n 0 = u.coeff n 0 - I * ((n : ℂ) + (μ : ℂ)) * u.coeff n 1 := by
  simp [B0_def, sub_eq_add_neg]
@[simp] theorem coeff_B0_one (μ : ℝ) (u : YSpace) (n : ℤ) :
    (B0 μ u).coeff n 1 =
      I * ((n : ℂ) + (μ : ℂ)) * u.coeff n 0 + ((|(n : ℝ) + μ| : ℝ) : ℂ) * u.coeff n 1 := by
  simp [B0_def]
@[simp] theorem coeff_L0_zero (μ : ℝ) (u : YSpace) (n : ℤ) :
    (L0 μ u).coeff n 0 =
      I * ((n : ℂ) + (μ : ℂ)) * u.coeff n 0 + ((|(n : ℝ) + μ| : ℝ) : ℂ) * u.coeff n 1 := by
  simp [L0_def]
@[simp] theorem coeff_L0_one (μ : ℝ) (u : YSpace) (n : ℤ) :
    (L0 μ u).coeff n 1 = -u.coeff n 0 + I * ((n : ℂ) + (μ : ℂ)) * u.coeff n 1 := by
  simp [L0_def]; ring

/-- The unbounded linearized Stokes operator `L_{μ,ε} : X →ₗ.[ℂ] X` with dense domain `Y`. -/
def LUnbounded (S : StokesWaveFamily) (μ ε : ℝ) : XSpace →ₗ.[ℂ] XSpace where
  domain := LinearMap.range inclYX.toLinearMap
  toFun := (LOp S μ ε).toLinearMap.comp
    (LinearEquiv.ofInjective inclYX.toLinearMap inclYX_injective).symm.toLinearMap

@[simp] theorem mem_domain_LUnbounded (S : StokesWaveFamily) (μ ε : ℝ) (x : XSpace) :
    x ∈ (LUnbounded S μ ε).domain ↔ ∃ u : YSpace, inclYX u = x := by rfl

@[simp] theorem LUnbounded_apply (S : StokesWaveFamily) (μ ε : ℝ) (u : YSpace) :
    LUnbounded S μ ε ⟨inclYX u, (mem_domain_LUnbounded S μ ε _).2 ⟨u, rfl⟩⟩ = LOp S μ ε u := by
  simp only [LUnbounded, LinearPMap.mk_apply, LinearMap.coe_comp,
    ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, Function.comp_apply]
  congr 1; exact (LinearEquiv.ofInjective inclYX.toLinearMap inclYX_injective).symm_apply_apply u

/-! ### 3. Unperturbed eigenvalues, eigenmodes, and collision parameters -/

/-- Sign index `σ ∈ {+, -}` labeling the two unperturbed spectral branches. -/
inductive Sign : Type | pos | neg deriving DecidableEq, Repr

namespace Sign
/-- Integer representation `±1` of `σ`. -/
def toInt : Sign → ℤ | .pos => 1 | .neg => -1
/-- Real representation `±1` of `σ`. -/
def toReal : Sign → ℝ | .pos => 1 | .neg => -1
/-- Complex representation `±1` of `σ`. -/
def toComplex : Sign → ℂ | .pos => 1 | .neg => -1
/-- Principal square root `√σ` (`√+ = 1`, `√- = i`). -/
def cSqrt : Sign → ℂ | .pos => 1 | .neg => I
/-- Opposite sign `-σ`. -/
def flip : Sign → Sign | .pos => .neg | .neg => .pos
@[simp] theorem toInt_pos : toInt .pos = 1 := by rfl
@[simp] theorem toInt_neg : toInt .neg = -1 := by rfl
@[simp] theorem toReal_pos : toReal .pos = 1 := by rfl
@[simp] theorem toReal_neg : toReal .neg = -1 := by rfl
@[simp] theorem toComplex_pos : toComplex .pos = 1 := by rfl
@[simp] theorem toComplex_neg : toComplex .neg = -1 := by rfl
@[simp] theorem cSqrt_pos : cSqrt .pos = 1 := by rfl
@[simp] theorem cSqrt_neg : cSqrt .neg = I := by rfl
@[simp] theorem flip_pos : flip .pos = .neg := by rfl
@[simp] theorem flip_neg : flip .neg = .pos := by rfl
/-- Branch square-root identities `(idsqrtsigma)` (`PD7.tex` L1764–1767). -/
theorem idsqrtsigma (σ σ' : Sign) :
    (σ.flip.cSqrt * star σ'.flip.cSqrt = σ.toComplex * σ'.toComplex * (σ.cSqrt * star σ'.cSqrt)) ∧
    (I * σ.flip.cSqrt * star σ'.cSqrt = -σ.toComplex * σ.cSqrt * star σ'.cSqrt) ∧
    (-I * σ.cSqrt * star σ'.flip.cSqrt = -σ'.toComplex * σ.cSqrt * star σ'.cSqrt) := by
  cases σ <;> cases σ' <;> simp
end Sign

/-- Dispersion modulus `Ω_j(μ) = √|j + μ|`. -/
def OmegaVal (j : ℤ) (μ : ℝ) : ℝ := Real.sqrt |(j : ℝ) + μ|
theorem OmegaVal_def (j : ℤ) (μ : ℝ) : OmegaVal j μ = Real.sqrt |(j : ℝ) + μ| := by rfl
theorem OmegaVal_nonneg (j : ℤ) (μ : ℝ) : 0 ≤ OmegaVal j μ := Real.sqrt_nonneg _
/-- Unperturbed frequency `ω_j^σ(μ) = j + μ - σ √|j + μ|`. -/
def omegaVal (j : ℤ) (σ : Sign) (μ : ℝ) : ℝ := (j : ℝ) + μ - σ.toReal * OmegaVal j μ
theorem omegaVal_def (j : ℤ) (σ : Sign) (μ : ℝ) :
    omegaVal j σ μ = (j : ℝ) + μ - σ.toReal * OmegaVal j μ := by rfl

/-- Fiber eigenvector `(2 Ω_j(μ))^{-1/2} (-√σ Ω_j(μ), √(-σ))` in `ℂ^2` (`0` if `j + μ = 0`). -/
def fEigVec (j : ℤ) (σ : Sign) (μ : ℝ) : E2 :=
  ((1 / Real.sqrt (2 * OmegaVal j μ) : ℝ) : ℂ) •
    WithLp.toLp 2 ![-(σ.cSqrt * (OmegaVal j μ : ℂ)), σ.flip.cSqrt]
theorem fEigVec_def (j : ℤ) (σ : Sign) (μ : ℝ) :
    fEigVec j σ μ = ((1 / Real.sqrt (2 * OmegaVal j μ) : ℝ) : ℂ) •
      WithLp.toLp 2 ![-(σ.cSqrt * (OmegaVal j μ : ℂ)), σ.flip.cSqrt] := by rfl
@[simp] theorem fEigVec_apply_zero (j : ℤ) (σ : Sign) (μ : ℝ) :
    fEigVec j σ μ 0 = -(((1 / Real.sqrt (2 * OmegaVal j μ) : ℝ) : ℂ) *
      σ.cSqrt * (OmegaVal j μ : ℂ)) := by
  rw [fEigVec_def]; simp [mul_assoc]
@[simp] theorem fEigVec_apply_one (j : ℤ) (σ : Sign) (μ : ℝ) :
    fEigVec j σ μ 1 = ((1 / Real.sqrt (2 * OmegaVal j μ) : ℝ) : ℂ) * σ.flip.cSqrt := by
  rw [fEigVec_def]; simp

/-- Unperturbed eigenvector `f_j^σ(μ) ∈ H^1(𝕋, ℂ^2)` (`def:fsigmaj`). -/
def fEig (j : ℤ) (σ : Sign) (μ : ℝ) : YSpace := CircleSobolev.single j (fEigVec j σ μ)
theorem fEig_def (j : ℤ) (σ : Sign) (μ : ℝ) :
    fEig j σ μ = CircleSobolev.single j (fEigVec j σ μ) := by rfl
@[simp] theorem coeff_fEig (j : ℤ) (σ : Sign) (μ : ℝ) (n : ℤ) :
    (fEig j σ μ).coeff n = if n = j then fEigVec j σ μ else 0 := by
  rw [fEig_def, CircleSobolev.coeff_single, Pi.single_apply]

/-- Collision eigenvalue frequency `ω_*^{(p)} = (p^2 - 1) / 4` (`intcollision`). -/
def omegaStar (p : ℕ) : ℝ := ((p : ℝ) ^ 2 - 1) / 4
theorem omegaStar_def (p : ℕ) : omegaStar p = ((p : ℝ) ^ 2 - 1) / 4 := by rfl
/-- Collision Floquet parameter `μ̄_p` (`1/4` for even `p`, `0` for odd `p`). -/
def muBar (p : ℕ) : ℝ := if Even p then 1 / 4 else 0
theorem muBar_def (p : ℕ) : muBar p = if Even p then 1 / 4 else 0 := by rfl
/-- Lower colliding Fourier mode `k_p` (`n^2 - n` for `p = 2n`, `n^2` for `p = 2n + 1`). -/
def kIdx (p : ℕ) : ℤ := if Even p then (p / 2 : ℤ) ^ 2 - (p / 2 : ℤ) else (p / 2 : ℤ) ^ 2
theorem kIdx_def (p : ℕ) :
    kIdx p = if Even p then (p / 2 : ℤ) ^ 2 - (p / 2 : ℤ) else (p / 2 : ℤ) ^ 2 := by rfl
/-- Upper colliding Fourier mode `k'_p = k_p + p`. -/
def kPrimeIdx (p : ℕ) : ℤ := kIdx p + p
theorem kPrimeIdx_def (p : ℕ) : kPrimeIdx p = kIdx p + p := by rfl

/-- Primary collision order `p = 2` for the first modulational-instability isola (`choicek`). -/
def p0 : ℕ := 2
/-- Lower colliding Fourier mode `k₀ = 0` at `p = 2` (`choicek`). -/
def k0 : ℤ := kIdx 2
/-- Upper colliding Fourier mode `k'₀ = 2` at `p = 2` (`choicek`). -/
def k0' : ℤ := kPrimeIdx 2
/-- Primary collision Floquet parameter `μ_* = 1/4` (`choicek`). -/
def muStar : ℝ := 1 / 4
/-- Primary collision eigenvalue frequency `ω_*^{(2)} = 3/4` (`choicek`). -/
def omegaStar2 : ℝ := omegaStar 2

theorem p0_eq : p0 = 2 := by rfl
theorem k0_eq : k0 = 0 := by simp [k0, kIdx_def]
theorem k0'_eq : k0' = 2 := by simp [k0', kPrimeIdx_def, kIdx_def]
theorem muStar_eq : muStar = 1 / 4 := by rfl
theorem omegaStar2_eq : omegaStar2 = 3 / 4 := by norm_num [omegaStar2, omegaStar_def]

/-! ### 4. Analytic big-O remainders and Assumption H (`\label{H}`) -/

/-- Bivariate real-analytic big-O remainder `r(δ^{m₁} ε^{n₁}, …, δ^{mₚ} ε^{nₚ})` near `0`. -/
def IsAnalyticBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ × ℝ → E) (M : List (ℕ × ℕ)) : Prop :=
  AnalyticAt ℝ R 0 ∧ ∃ C > (0 : ℝ),
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, ‖R p‖ ≤ C * (M.map fun mn ↦ |p.1| ^ mn.1 * |p.2| ^ mn.2).sum
theorem IsAnalyticBigO_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ × ℝ → E) (M : List (ℕ × ℕ)) : IsAnalyticBigO R M ↔ AnalyticAt ℝ R 0 ∧
      ∃ C > (0 : ℝ), ∀ᶠ p : ℝ × ℝ in 𝓝 0,
        ‖R p‖ ≤ C * (M.map fun mn ↦ |p.1| ^ mn.1 * |p.2| ^ mn.2).sum := Iff.rfl

/-- Univariate real-analytic big-O remainder `r(ε^m)` near `0`. -/
def IsAnalyticBigO1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ → E) (m : ℕ) : Prop :=
  AnalyticAt ℝ R 0 ∧ ∃ C > (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝 0, ‖R ε‖ ≤ C * |ε| ^ m
theorem IsAnalyticBigO1_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ → E) (m : ℕ) : IsAnalyticBigO1 R m ↔ AnalyticAt ℝ R 0 ∧
      ∃ C > (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝 0, ‖R ε‖ ≤ C * |ε| ^ m := Iff.rfl

/-- Analyticity and Taylor-expansion hypotheses (`\label{H}`) for `L(μ, ε) = J B(μ, ε)`. -/
structure InstabilityAssumptionH where
  /-- Upper diagonal entry `α(μ, ε)` of the reduced Hamiltonian matrix `B̃(μ, ε)`. -/
  α : ℝ × ℝ → ℝ
  /-- Off-diagonal entry `β(μ, ε)` of the reduced Hamiltonian matrix `B̃(μ, ε)`. -/
  β : ℝ × ℝ → ℝ
  /-- Lower diagonal entry `γ(μ, ε)` of the reduced Hamiltonian matrix `B̃(μ, ε)`. -/
  γ : ℝ × ℝ → ℝ
  /-- Collision Floquet parameter `μ_*`. -/
  muStar : ℝ
  /-- Collision eigenvalue frequency `ω_*`. -/
  omegaStar : ℝ
  /-- Negative linear slope `-α₁` of `α₀(δ)`. -/
  α₁ : ℝ
  /-- Positive linear slope `γ₁` of `γ₀(δ)`. -/
  γ₁ : ℝ
  /-- Quadratic `ε^2`-coefficient `α₂` of `α(μ_* + δ, ε)`. -/
  α₂ : ℝ
  /-- Quadratic `ε^2`-coefficient `β₁` of `β(μ_* + δ, ε)`. -/
  β₁ : ℝ
  /-- Cubic `δ ε^2`-coefficient `β₂` of `β(μ_* + δ, ε)`. -/
  β₂ : ℝ
  /-- Quartic `ε^4`-coefficient `β₃` of `β(μ_* + δ, ε)`. -/
  β₃ : ℝ
  /-- Quadratic `ε^2`-coefficient `γ₂` of `γ(μ_* + δ, ε)`. -/
  γ₂ : ℝ
  /-- Unperturbed upper branch `α₀(δ) = -α(μ_* + δ, 0)`. -/
  α₀ : ℝ → ℝ
  /-- Unperturbed lower branch `γ₀(δ) = γ(μ_* + δ, 0)`. -/
  γ₀ : ℝ → ℝ
  (analytic_α : AnalyticAt ℝ α (muStar, 0)) (analytic_β : AnalyticAt ℝ β (muStar, 0))
  (analytic_γ : AnalyticAt ℝ γ (muStar, 0))
  (analytic_α₀ : AnalyticAt ℝ α₀ 0) (analytic_γ₀ : AnalyticAt ℝ γ₀ 0)
  α₀_exp : IsAnalyticBigO1 (fun δ ↦ α₀ δ - (omegaStar - α₁ * δ)) 2
  γ₀_exp : IsAnalyticBigO1 (fun δ ↦ γ₀ δ - (omegaStar + γ₁ * δ)) 2
  expa : IsAnalyticBigO (fun p ↦ α (muStar + p.1, p.2) - (-α₀ p.1 + α₂ * p.2 ^ 2))
    [(0, 3), (1, 2), (2, 1)]
  expb : IsAnalyticBigO
    (fun p ↦ β (muStar + p.1, p.2) - (β₁ * p.2 ^ 2 + β₂ * p.1 * p.2 ^ 2 + β₃ * p.2 ^ 4))
    [(0, 5), (1, 3), (2, 2), (3, 1)]
  expc : IsAnalyticBigO (fun p ↦ γ (muStar + p.1, p.2) - (γ₀ p.1 + γ₂ * p.2 ^ 2))
    [(0, 3), (1, 2), (2, 1)]
  pos_T₁ : 0 < α₁ + γ₁

/-- First-order trace slope `T₁ = α₁ + γ₁` (`\label{alpha1gamma1}`). -/
def T₁ (H : InstabilityAssumptionH) : ℝ := H.α₁ + H.γ₁
theorem T₁_def (H : InstabilityAssumptionH) : T₁ H = H.α₁ + H.γ₁ := by rfl
/-- Second-order trace coefficient `T₂ = α₂ + γ₂` (`\label{alpha1gamma1}`). -/
def T₂ (H : InstabilityAssumptionH) : ℝ := H.α₂ + H.γ₂
theorem T₂_def (H : InstabilityAssumptionH) : T₂ H = H.α₂ + H.γ₂ := by rfl
theorem T₁_pos (H : InstabilityAssumptionH) : 0 < T₁ H := H.pos_T₁

/-- The `2 × 2` Hamiltonian-reversible matrix `L(μ, ε)` (`\label{tocomputematrix1}`). -/
def matL (H : InstabilityAssumptionH) (μ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(Complex.I * H.α (μ, ε)) | 0, 1 => (H.β (μ, ε) : ℂ)
    | 1, 0 => (H.β (μ, ε) : ℂ)       | 1, 1 => Complex.I * H.γ (μ, ε)
theorem matL_def (H : InstabilityAssumptionH) (μ ε : ℝ) :
    matL H μ ε = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(Complex.I * H.α (μ, ε)) | 0, 1 => (H.β (μ, ε) : ℂ)
      | 1, 0 => (H.β (μ, ε) : ℂ)       | 1, 1 => Complex.I * H.γ (μ, ε) := by rfl

/-- Trace combination `T(μ, ε) = α(μ, ε) + γ(μ, ε)`. -/
def traceT (H : InstabilityAssumptionH) (μ ε : ℝ) : ℝ := H.α (μ, ε) + H.γ (μ, ε)
theorem traceT_def (H : InstabilityAssumptionH) (μ ε : ℝ) :
    traceT H μ ε = H.α (μ, ε) + H.γ (μ, ε) := by rfl
/-- Upper boundary defining function `d₊(μ, ε) = T(μ, ε) + 2 β(μ, ε)`. -/
def dPlus (H : InstabilityAssumptionH) (μ ε : ℝ) : ℝ := traceT H μ ε + 2 * H.β (μ, ε)
theorem dPlus_def (H : InstabilityAssumptionH) (μ ε : ℝ) :
    dPlus H μ ε = traceT H μ ε + 2 * H.β (μ, ε) := by rfl
/-- Lower boundary defining function `d₋(μ, ε) = T(μ, ε) - 2 β(μ, ε)`. -/
def dMinus (H : InstabilityAssumptionH) (μ ε : ℝ) : ℝ := traceT H μ ε - 2 * H.β (μ, ε)
theorem dMinus_def (H : InstabilityAssumptionH) (μ ε : ℝ) :
    dMinus H μ ε = traceT H μ ε - 2 * H.β (μ, ε) := by rfl
/-- Imaginary shift `S(μ, ε) = γ(μ, ε) - α(μ, ε)` of the eigenvalues of `L(μ, ε)`. -/
def sumS (H : InstabilityAssumptionH) (μ ε : ℝ) : ℝ := H.γ (μ, ε) - H.α (μ, ε)
theorem sumS_def (H : InstabilityAssumptionH) (μ ε : ℝ) :
    sumS H μ ε = H.γ (μ, ε) - H.α (μ, ε) := by rfl
/-- Instability discriminant `D(μ, ε) = 4 β(μ, ε)^2 - T(μ, ε)^2`. -/
def discrD (H : InstabilityAssumptionH) (μ ε : ℝ) : ℝ :=
  4 * H.β (μ, ε) ^ 2 - traceT H μ ε ^ 2
theorem discrD_def (H : InstabilityAssumptionH) (μ ε : ℝ) :
    discrD H μ ε = 4 * H.β (μ, ε) ^ 2 - traceT H μ ε ^ 2 := by rfl

/-- Upper eigenvalue `λ⁺(μ, ε) = i S/2 + √D/2` (`\label{eigenvalues}`). -/
def eigPlus (H : InstabilityAssumptionH) (μ ε : ℝ) : ℂ :=
  let D := discrD H μ ε; let S := sumS H μ ε
  if 0 ≤ D then ((Real.sqrt D / 2 : ℝ) : ℂ) + Complex.I * ((S / 2 : ℝ) : ℂ)
  else Complex.I * (((S + Real.sqrt (-D)) / 2 : ℝ) : ℂ)
theorem eigPlus_def (H : InstabilityAssumptionH) (μ ε : ℝ) : eigPlus H μ ε =
    if 0 ≤ discrD H μ ε
    then ((Real.sqrt (discrD H μ ε) / 2 : ℝ) : ℂ) + Complex.I * ((sumS H μ ε / 2 : ℝ) : ℂ)
    else Complex.I * (((sumS H μ ε + Real.sqrt (-discrD H μ ε)) / 2 : ℝ) : ℂ) := by rfl

/-- Lower eigenvalue `λ⁻(μ, ε) = i S/2 - √D/2` (`\label{eigenvalues}`). -/
def eigMinus (H : InstabilityAssumptionH) (μ ε : ℝ) : ℂ :=
  let D := discrD H μ ε; let S := sumS H μ ε
  if 0 ≤ D then ((-Real.sqrt D / 2 : ℝ) : ℂ) + Complex.I * ((S / 2 : ℝ) : ℂ)
  else Complex.I * (((S - Real.sqrt (-D)) / 2 : ℝ) : ℂ)
theorem eigMinus_def (H : InstabilityAssumptionH) (μ ε : ℝ) : eigMinus H μ ε =
    if 0 ≤ discrD H μ ε
    then ((-Real.sqrt (discrD H μ ε) / 2 : ℝ) : ℂ) + Complex.I * ((sumS H μ ε / 2 : ℝ) : ℂ)
    else Complex.I * (((sumS H μ ε - Real.sqrt (-discrD H μ ε)) / 2 : ℝ) : ℂ) := by rfl

end Papers.arxiv_2401_14689

end
