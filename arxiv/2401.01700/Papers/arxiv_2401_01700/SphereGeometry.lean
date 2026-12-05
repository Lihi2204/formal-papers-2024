module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Grabowska, Paweł Korzeb, Kuba
   Krawczyk, "Tulczyjew triple on the Atiyah algebroid with connection", arXiv:2401.01700 (v1),
   https://arxiv.org/abs/2401.01700. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2401_01700.PrincipalConnection
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.Topology.Grassmannian.SphereBundle.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Geometry of the Oriented Frame Bundle of the 2-Sphere

Formalizes the concrete geometric constructions of Section 4.13 (`main.tex` L688–854) of
Grabowska–Korzeb–Krawczyk, *Tulczyjew triple on the Atiyah algebroid with connection*
(`arXiv:2401.01700v1`):

* The oriented orthonormal frame bundle `P_{S²} ≃ SO(3)` over `S² ⊂ ℝ³`, its projection
  `π_{P_{S²}} : SO(3) → S²` (`TauCeti.specialOrthogonalSphereMap 2`), left `SO(3)` action, and
  hat isomorphism `so(3) ≃ₗ[ℝ] ℝ³` (`TauCeti.soThreeEquiv ℝ`).
* The `SO(2)` rotation embedding `λ_{n⃗}` around axis `n⃗`, the commutation law
  `\eqref{eq:SO2_SO3_comm}`, the right `SO(2)` structure action (repaired from `λ_{n⃗}⁻¹ · p` to
  `λ_{n⃗} · p` so that `ω_{P_{S²}}(σ(x)) = x`), the tangent action `\eqref{eq:tangent_action_SO2}`,
  and an explicit counterexample for the sign discrepancy in §4.13 (`main.tex` L725–729).
* The tangent projection `Tπ_{P_{S²}}((n⃗, f), x⃗) = x⃗ × n⃗`, vertical and horizontal subbundles
  with orthogonal projections `pr_V, pr_H`, the canonical `SO(3)`-invariant principal connection
  1-form `ω_{P_{S²}}((n⃗, f), x⃗) = ⟨n⃗ | x⃗⟩`, horizontal lift `v⃗^H_p = (p, n⃗ × v⃗)`, and an
  explicit counterexample showing that verticality requires `|⟨n⃗ | x⃗⟩| = ‖x⃗‖` (`main.tex`
  L754–756).
* The four Lie-bracket terms (`main.tex` L784–797) yielding the curvature 2-form
  `Ω_{P_{S²}}(X, Y) = ⟨n⃗ | y⃗ × x⃗⟩`, horizontal curvature `Ω_p(v⃗, w⃗) = ⟨n⃗ | w⃗ × v⃗⟩`, dual
  pairing `a Ω_p(v⃗, w⃗) = a ⟨v⃗ × n⃗ | w⃗⟩`, a non-flatness witness `Ω_p(e₀, e₁) = -1 ≠ 0`, and a
  smooth non-flat `PrincipalConnection` instance on a principal `Multiplicative ℝ`-bundle over `ℝ²`.
-/

public section

noncomputable section

open Bundle Filter Manifold Matrix MulOpposite Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2401_01700

/-! ### Section 1: The 2-sphere `S²`, frame bundle `P_{S²}`, and `so(3) ≃ ℝ³` -/

/-- The unit 2-sphere `S² ⊂ ℝ³` (`main.tex` L692). -/
abbrev SphereTwo : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The oriented orthonormal frame bundle `P_{S²}` identified with `SO(3)` (`main.tex` L694),
where column `0` is `n⃗ ∈ S²` and columns `1, 2` are the oriented orthonormal frame
`(f⃗₁, f⃗₂)` spanning `T_{n⃗} S²`. -/
abbrev SphereFrameBundle : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The structure group `SO(2)` of the oriented orthonormal frame bundle `P_{S²}`. -/
abbrev SO2 : Type := Matrix.specialOrthogonalGroup (Fin 2) ℝ

/-- Bundle projection `π_{P_{S²}} : P_{S²} → S²`, mapping `p ∈ SO(3)` to `n⃗ = p e₀ ∈ S²`. -/
def sphereFrameProj (p : SphereFrameBundle) : SphereTwo := TauCeti.specialOrthogonalSphereMap 2 p

@[simp] theorem sphereFrameProj_apply (p : SphereFrameBundle) :
    sphereFrameProj p = TauCeti.specialOrthogonalSphereMap 2 p := (rfl)

/-- The unit vector `n⃗ ∈ ℝ³` (as `Fin 3 → ℝ`) of a frame `p ∈ P_{S²}` (`main.tex` L694). -/
def sphereFrameBaseVec (p : SphereFrameBundle) : Fin 3 → ℝ :=
  WithLp.ofLp (sphereFrameProj p : EuclideanSpace ℝ (Fin 3))

@[simp] theorem sphereFrameBaseVec_apply (p : SphereFrameBundle) :
    sphereFrameBaseVec p = (p : Matrix (Fin 3) (Fin 3) ℝ).col 0 := by
  simp [sphereFrameBaseVec, sphereFrameProj, TauCeti.coe_specialOrthogonalSphereMap]

/-- First tangent frame vector `f⃗₁ = p e₁ ∈ ℝ³` of `p ∈ P_{S²}` (`main.tex` L694). -/
def sphereFrameVec1 (p : SphereFrameBundle) : Fin 3 → ℝ := (p : Matrix (Fin 3) (Fin 3) ℝ).col 1

/-- Second tangent frame vector `f⃗₂ = p e₂ ∈ ℝ³` of `p ∈ P_{S²}` (`main.tex` L694). -/
def sphereFrameVec2 (p : SphereFrameBundle) : Fin 3 → ℝ := (p : Matrix (Fin 3) (Fin 3) ℝ).col 2

@[simp] theorem sphereFrameVec1_apply (p : SphereFrameBundle) :
    sphereFrameVec1 p = (p : Matrix (Fin 3) (Fin 3) ℝ).col 1 := (rfl)

@[simp] theorem sphereFrameVec2_apply (p : SphereFrameBundle) :
    sphereFrameVec2 p = (p : Matrix (Fin 3) (Fin 3) ℝ).col 2 := (rfl)

theorem sphereFrameBaseVec_dot_self (p : SphereFrameBundle) :
    sphereFrameBaseVec p ⬝ᵥ sphereFrameBaseVec p = 1 := by
  have hmem : (p : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (p : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simpa [Matrix.mem_orthogonalGroup_iff'] using p.2.1
  simpa [Matrix.mul_apply, dotProduct, Matrix.col, sphereFrameBaseVec_apply] using
    congrFun (congrFun hmem 0) 0

theorem sphereFrameBaseVec_norm (p : SphereFrameBundle) :
    ‖WithLp.toLp 2 (sphereFrameBaseVec p)‖ = 1 := by
  simpa [sphereFrameBaseVec] using (mem_sphere_zero_iff_norm.mp (sphereFrameProj p).2)

theorem sphereFrameBaseVec_dot_vec1 (p : SphereFrameBundle) :
    sphereFrameBaseVec p ⬝ᵥ sphereFrameVec1 p = 0 := by
  have hmem : (p : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (p : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simpa [Matrix.mem_orthogonalGroup_iff'] using p.2.1
  simpa [Matrix.mul_apply, dotProduct, Matrix.col, sphereFrameBaseVec_apply,
    sphereFrameVec1_apply] using congrFun (congrFun hmem 0) 1

theorem sphereFrameBaseVec_dot_vec2 (p : SphereFrameBundle) :
    sphereFrameBaseVec p ⬝ᵥ sphereFrameVec2 p = 0 := by
  have hmem : (p : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (p : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simpa [Matrix.mem_orthogonalGroup_iff'] using p.2.1
  simpa [Matrix.mul_apply, dotProduct, Matrix.col, sphereFrameBaseVec_apply,
    sphereFrameVec2_apply] using congrFun (congrFun hmem 0) 2

theorem sphereFrameBaseVec_cross_vec1 (p : SphereFrameBundle) :
    sphereFrameBaseVec p ⨯₃ sphereFrameVec1 p = sphereFrameVec2 p := by
  have hcol (i : Fin 3) : (p : Matrix (Fin 3) (Fin 3) ℝ).col i =
      (p : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single i 1 := by rw [Matrix.mulVec_single_one]
  rw [sphereFrameBaseVec_apply, sphereFrameVec1_apply, sphereFrameVec2_apply, hcol 0, hcol 1,
    hcol 2, Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup p.2]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

/-- The hat isomorphism `ℝ³ ≃ₗ[ℝ] so(3)` (`main.tex` L708–721), reusing `TauCeti.soThreeEquiv ℝ`.
-/
abbrev hatEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ := TauCeti.soThreeEquiv ℝ

/-- Left `SO(3)` action on `P_{S²}` (`main.tex` L700): `(χ, p) ↦ χ * p`. -/
def sphereFrameLeftAct (χ p : SphereFrameBundle) : SphereFrameBundle := χ * p

@[simp] theorem sphereFrameLeftAct_apply (χ p : SphereFrameBundle) :
    sphereFrameLeftAct χ p = χ * p := (rfl)

theorem sphereFrameBaseVec_leftAct (χ p : SphereFrameBundle) :
    sphereFrameBaseVec (sphereFrameLeftAct χ p) =
      (χ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereFrameBaseVec p := by
  simpa [sphereFrameBaseVec, sphereFrameProj, sphereFrameLeftAct] using
    TauCeti.ofLp_specialOrthogonalSphereMap_mul (n := 2) χ p

theorem sphereFrameVec1_leftAct (χ p : SphereFrameBundle) :
    sphereFrameVec1 (sphereFrameLeftAct χ p) =
      (χ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereFrameVec1 p := by
  rw [sphereFrameVec1_apply, sphereFrameVec1_apply, sphereFrameLeftAct_apply,
    ← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one, Submonoid.coe_mul,
    Matrix.mulVec_mulVec]

theorem sphereFrameVec2_leftAct (χ p : SphereFrameBundle) :
    sphereFrameVec2 (sphereFrameLeftAct χ p) =
      (χ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereFrameVec2 p := by
  rw [sphereFrameVec2_apply, sphereFrameVec2_apply, sphereFrameLeftAct_apply,
    ← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one, Submonoid.coe_mul,
    Matrix.mulVec_mulVec]

/-- The left `SO(3)` action on `P_{S²}` is free and transitive (`main.tex` L702). -/
theorem sphereFrameLeftAct_free_transitive (p q : SphereFrameBundle) :
    ∃! χ : SphereFrameBundle, sphereFrameLeftAct χ p = q :=
  ⟨q * p⁻¹, by simp [sphereFrameLeftAct], fun χ hχ ↦ by
    simpa [sphereFrameLeftAct] using congrArg (· * p⁻¹) hχ⟩

/-- Adjoint equivariance of the hat map (`main.tex` L722): for `χ ∈ SO(3)` and `n ∈ ℝ³`, the matrix
representing `χ n` is `Ad_χ(N) = χ N χ⁻¹`. -/
theorem hatEquiv_mulVec_eq_conj (χ : SphereFrameBundle) (n : Fin 3 → ℝ) :
    (hatEquiv ((χ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ n) : Matrix (Fin 3) (Fin 3) ℝ) =
      (χ : Matrix (Fin 3) (Fin 3) ℝ) * (hatEquiv n : Matrix (Fin 3) (Fin 3) ℝ) *
        (χ⁻¹ : SphereFrameBundle) := by
  have hinv : (χ : Matrix (Fin 3) (Fin 3) ℝ) * (χ⁻¹ : SphereFrameBundle) = 1 := by
    have h := congrArg (fun g : SphereFrameBundle ↦ (g : Matrix (Fin 3) (Fin 3) ℝ))
      (mul_inv_cancel χ)
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using h
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  simp only [Matrix.toLin'_apply, TauCeti.coe_soThreeEquiv, TauCeti.crossProductMatrix_mulVec,
    ← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup χ.2, Matrix.mulVec_mulVec, hinv,
    Matrix.one_mulVec]

/-- Exponential map `so(3) → SO(3)` parametrized by `x ∈ ℝ³` via `exp(x̂)`. -/
def so3Exp (x : Fin 3 → ℝ) : SphereFrameBundle :=
  ⟨NormedSpace.exp (hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ),
    Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _ (hatEquiv x).2⟩

@[simp] theorem coe_so3Exp (x : Fin 3 → ℝ) :
    (so3Exp x : Matrix (Fin 3) (Fin 3) ℝ) =
      NormedSpace.exp (hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ) := (rfl)

@[simp] theorem so3Exp_zero : so3Exp 0 = 1 := by ext i j; simp [so3Exp]

private theorem hasDerivAt_exp_smul_entry_left (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (i j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  let : NormedRing (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpNormedAlgebra
  let : CompleteSpace (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpCompleteSpace
  let : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := TauCeti.normedAlgebraRatOfReal
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t := hasDerivAt_exp_smul_const' A t
  let evalIJ : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h := evalIJ.hasFDerivAt.comp_hasDerivAt t hexp
  exact h

/-- Entrywise derivative of the left `SO(3)`-action curve `t ↦ exp(t X) · p` at `t = 0` is
`(X p) i j` (`main.tex` L704). -/
theorem hasDerivAt_so3Exp_mul_entry (x : Fin 3 → ℝ) (p : SphereFrameBundle) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ ((so3Exp (t • x) * p : SphereFrameBundle) : Matrix _ _ ℝ) i j)
      (((hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ) * (p : Matrix (Fin 3) (Fin 3) ℝ)) i j) 0 := by
  have hfun : (fun t : ℝ ↦ ((so3Exp (t • x) * p : SphereFrameBundle) : Matrix _ _ ℝ) i j) =
      (fun t : ℝ ↦ ∑ k : Fin 3,
        NormedSpace.exp (t • (hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ)) i k *
          (p : Matrix (Fin 3) (Fin 3) ℝ) k j) := by
    funext t; simp [Matrix.mul_apply, so3Exp, map_smul]
  rw [hfun]
  have hcomp (k : Fin 3) :
      HasDerivAt
        (fun t : ℝ ↦ NormedSpace.exp (t • (hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ)) i k *
          (p : Matrix (Fin 3) (Fin 3) ℝ) k j)
        ((hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ) i k *
          (p : Matrix (Fin 3) (Fin 3) ℝ) k j) 0 := by
    have h0 := hasDerivAt_exp_smul_entry_left (hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ) 0 i k
    simp only [zero_smul, NormedSpace.exp_zero, mul_one] at h0
    exact h0.mul_const _
  simpa only [Matrix.mul_apply] using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hcomp k

/-! ### Section 2: `SO(2)` axis-rotation embedding, commutation law, and right action -/

private theorem so2_comm (a b : SO2) : a * b = b * a := by
  have ha := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp a.2
  have hb := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp b.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, hb.1, hb.2.1] <;> ring

private theorem fromBlocksOne_comm (a b : SO2) :
    SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 a *
        SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 b =
      SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 b *
        SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 a := by
  rw [← map_mul, ← map_mul, so2_comm]

/-- Rotation by `λ ∈ SO(2)` around the axis `n⃗ = π(p)` (`main.tex` L725):
`λ_{n⃗} = p · diag(1, λ) · p⁻¹`. -/
def axisRotationAt (p : SphereFrameBundle) (lam : SO2) : SphereFrameBundle :=
  p * SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 lam * p⁻¹

theorem axisRotationAt_eq_of_proj_eq {p q : SphereFrameBundle}
    (hpq : sphereFrameProj p = sphereFrameProj q) (lam : SO2) :
    axisRotationAt p lam = axisRotationAt q lam := by
  have hstab : p⁻¹ * q ∈ (SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2).range := by
    rw [← TauCeti.specialOrthogonalSphereMap_eq_specialOrthogonalSphereMap_one_iff (n := 2)]
    apply Subtype.ext; apply WithLp.ofLp_injective
    rw [TauCeti.ofLp_specialOrthogonalSphereMap_mul (n := 2) p⁻¹ q]
    have hq : WithLp.ofLp (TauCeti.specialOrthogonalSphereMap 2 q : EuclideanSpace ℝ (Fin 3)) =
        WithLp.ofLp (TauCeti.specialOrthogonalSphereMap 2 p : EuclideanSpace ℝ (Fin 3)) :=
      congrArg (fun z : SphereTwo ↦ WithLp.ofLp (z : EuclideanSpace ℝ (Fin 3))) hpq.symm
    rw [hq, ← TauCeti.ofLp_specialOrthogonalSphereMap_mul (n := 2) p⁻¹ p, inv_mul_cancel]
  rcases hstab with ⟨mu, hmu⟩
  have hq_eq : q = p * SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 mu := by
    rw [hmu, mul_inv_cancel_left]
  set L : SphereFrameBundle := SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 lam
  set M : SphereFrameBundle := SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 mu
  have hLM : M * L = L * M := fromBlocksOne_comm mu lam
  rw [hq_eq, axisRotationAt, axisRotationAt]
  change p * L * p⁻¹ = p * M * L * (p * M)⁻¹
  rw [_root_.mul_inv_rev]
  calc p * L * p⁻¹
      = p * (L * (M * M⁻¹)) * p⁻¹ := by simp
    _ = p * ((M * L) * M⁻¹) * p⁻¹ := by rw [← mul_assoc L M M⁻¹, ← hLM]
    _ = p * M * L * (M⁻¹ * p⁻¹) := by simp [mul_assoc]

/-- The rotation `λ_{n⃗}` around axis `n⃗ ∈ S²` (`main.tex` L725), independent of the chosen
frame `p` over `n⃗`. -/
def axisRotation (n : SphereTwo) (lam : SO2) : SphereFrameBundle :=
  axisRotationAt (TauCeti.surjective_specialOrthogonalSphereMap (n := 2) n).choose lam

theorem axisRotation_proj (p : SphereFrameBundle) (lam : SO2) :
    axisRotation (sphereFrameProj p) lam = axisRotationAt p lam :=
  axisRotationAt_eq_of_proj_eq
    (TauCeti.surjective_specialOrthogonalSphereMap (n := 2) (sphereFrameProj p)).choose_spec lam

theorem axisRotation_fixes_axis (p : SphereFrameBundle) (lam : SO2) :
    (axisRotation (sphereFrameProj p) lam : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereFrameBaseVec p =
      sphereFrameBaseVec p := by
  rw [axisRotation_proj]
  have h1 : (axisRotationAt p lam : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereFrameBaseVec p =
      sphereFrameBaseVec (axisRotationAt p lam * p) := by
    simpa [sphereFrameLeftAct] using (sphereFrameBaseVec_leftAct (axisRotationAt p lam) p).symm
  rw [h1, axisRotationAt]
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hblk : sphereFrameProj (SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 lam) =
      sphereFrameProj 1 :=
    (TauCeti.specialOrthogonalSphereMap_eq_specialOrthogonalSphereMap_one_iff (n := 2)).mpr
      ⟨lam, rfl⟩
  have hvec : sphereFrameBaseVec (SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 lam) =
      sphereFrameBaseVec 1 := by
    unfold sphereFrameBaseVec; rw [hblk]
  rw [← sphereFrameLeftAct_apply, sphereFrameBaseVec_leftAct, hvec,
    ← sphereFrameBaseVec_leftAct, sphereFrameLeftAct_apply, mul_one]

/-- Commutation law `\eqref{eq:SO2_SO3_comm}` (`main.tex` L738):
`χ · λ_{n⃗} = λ_{χ n⃗} · χ`. -/
theorem axisRotation_comm (χ p : SphereFrameBundle) (lam : SO2) :
    χ * axisRotation (sphereFrameProj p) lam =
      axisRotation (sphereFrameProj (sphereFrameLeftAct χ p)) lam * χ := by
  rw [axisRotation_proj, axisRotation_proj, axisRotationAt, axisRotationAt,
    sphereFrameLeftAct_apply]
  simp [mul_assoc]

/-- Repaired right `SO(2)` structure action on `P_{S²}`:
`p ◁ λ := λ_{n⃗} · p = p · diag(1, λ)` (cf. `main.tex` L725 and Erratum #3). -/
def sphereFrameRightAct (p : SphereFrameBundle) (lam : SO2) : SphereFrameBundle :=
  axisRotation (sphereFrameProj p) lam * p

theorem sphereFrameRightAct_eq_mul_fromBlocksOne (p : SphereFrameBundle) (lam : SO2) :
    sphereFrameRightAct p lam = p * SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 lam := by
  rw [sphereFrameRightAct, axisRotation_proj, axisRotationAt]; simp [mul_assoc]

theorem sphereFrameProj_rightAct (p : SphereFrameBundle) (lam : SO2) :
    sphereFrameProj (sphereFrameRightAct p lam) = sphereFrameProj p := by
  apply Subtype.ext; apply WithLp.ofLp_injective
  change sphereFrameBaseVec (sphereFrameRightAct p lam) = sphereFrameBaseVec p
  rw [sphereFrameRightAct, ← sphereFrameLeftAct_apply, sphereFrameBaseVec_leftAct,
    axisRotation_fixes_axis]

theorem sphereFrameBaseVec_rightAct (p : SphereFrameBundle) (lam : SO2) :
    sphereFrameBaseVec (sphereFrameRightAct p lam) = sphereFrameBaseVec p := by
  unfold sphereFrameBaseVec; rw [sphereFrameProj_rightAct]

theorem sphereFrameRightAct_one (p : SphereFrameBundle) : sphereFrameRightAct p 1 = p := by
  rw [sphereFrameRightAct_eq_mul_fromBlocksOne, map_one, mul_one]

theorem sphereFrameRightAct_mul (p : SphereFrameBundle) (a b : SO2) :
    sphereFrameRightAct (sphereFrameRightAct p a) b = sphereFrameRightAct p (a * b) := by
  rw [sphereFrameRightAct_eq_mul_fromBlocksOne, sphereFrameRightAct_eq_mul_fromBlocksOne,
    sphereFrameRightAct_eq_mul_fromBlocksOne, map_mul, mul_assoc]

/-- The left `SO(3)` action and right `SO(2)` action commute on `P_{S²}`. -/
theorem sphereFrameLeftAct_rightAct_comm (χ p : SphereFrameBundle) (lam : SO2) :
    sphereFrameLeftAct χ (sphereFrameRightAct p lam) =
      sphereFrameRightAct (sphereFrameLeftAct χ p) lam := by
  rw [sphereFrameRightAct_eq_mul_fromBlocksOne, sphereFrameRightAct_eq_mul_fromBlocksOne,
    sphereFrameLeftAct_apply, sphereFrameLeftAct_apply, mul_assoc]

/-- Tangent action of `SO(2)` on the left-trivialized tangent bundle `P_{S²} × ℝ³`
(`\eqref{eq:tangent_action_SO2}`, `main.tex` L743): `(p, x⃗) ◁ λ = (p ◁ λ, x⃗)`. -/
def sphereFrameTangentRightAct (p : SphereFrameBundle) (x : Fin 3 → ℝ) (lam : SO2) :
    SphereFrameBundle × (Fin 3 → ℝ) := (sphereFrameRightAct p lam, x)

@[simp] theorem sphereFrameTangentRightAct_apply (p : SphereFrameBundle) (x : Fin 3 → ℝ)
    (lam : SO2) : sphereFrameTangentRightAct p x lam = (sphereFrameRightAct p lam, x) := (rfl)

/-- Proof of `\eqref{eq:tangent_action_SO2}` (`main.tex` L743) via curve differentiation:
`d/dt|_{t=0} ((exp(t X) · p) ◁ λ) = d/dt|_{t=0} (exp(t X) · (p ◁ λ)) = X · (p ◁ λ)`. -/
theorem hasDerivAt_tangent_rightAct_entry (p : SphereFrameBundle) (x : Fin 3 → ℝ) (lam : SO2)
    (i j : Fin 3) :
    HasDerivAt
      (fun t : ℝ ↦ (sphereFrameRightAct (so3Exp (t • x) * p) lam : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (((hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ) *
        (sphereFrameRightAct p lam : Matrix (Fin 3) (Fin 3) ℝ)) i j) 0 := by
  have hfun : (fun t : ℝ ↦
        (sphereFrameRightAct (so3Exp (t • x) * p) lam : Matrix (Fin 3) (Fin 3) ℝ) i j) =
      (fun t : ℝ ↦ ((so3Exp (t • x) * sphereFrameRightAct p lam : SphereFrameBundle) :
        Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    funext t
    have hcomm := sphereFrameLeftAct_rightAct_comm (so3Exp (t • x)) p lam
    rw [sphereFrameLeftAct_apply, sphereFrameLeftAct_apply] at hcomm
    exact congrArg (fun g : SphereFrameBundle ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) i j) hcomm.symm
  rw [hfun]
  exact hasDerivAt_so3Exp_mul_entry x (sphereFrameRightAct p lam) i j

/-- The canonical 1-parameter subgroup `t ↦ exp(t x E_{12}) ∈ SO(2)` generated by `x ∈ ℝ ≃ so(2)`.
-/
def so2Exp (x : ℝ) : SO2 :=
  ⟨!![Real.cos x, -Real.sin x; Real.sin x, Real.cos x], by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    exact ⟨rfl, by simp, by simpa [sq] using Real.cos_sq_add_sin_sq x⟩⟩

@[simp] theorem coe_so2Exp (x : ℝ) :
    (so2Exp x : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.cos x, -Real.sin x; Real.sin x, Real.cos x] :=
  (rfl)

private theorem fromBlocksOne_so2Exp_apply (t : ℝ) :
    (SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 (so2Exp t) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using SpecialOrthogonalGroup.fromBlocksOne_apply_castAdd_castAdd (R := ℝ) (r := 1)
      (m := 2) (so2Exp t) 0 0
  · simpa using SpecialOrthogonalGroup.fromBlocksOne_apply_castAdd_natAdd (R := ℝ) (r := 1)
      (m := 2) (so2Exp t) 0 0
  · simpa using SpecialOrthogonalGroup.fromBlocksOne_apply_castAdd_natAdd (R := ℝ) (r := 1)
      (m := 2) (so2Exp t) 0 1
  · simpa using SpecialOrthogonalGroup.fromBlocksOne_apply_natAdd_castAdd (R := ℝ) (r := 1)
      (m := 2) (so2Exp t) 0 0
  · simpa [so2Exp] using SpecialOrthogonalGroup.fromBlocksOne_apply_natAdd_natAdd (R := ℝ)
      (r := 1) (m := 2) (so2Exp t) 0 0
  · simpa [so2Exp] using SpecialOrthogonalGroup.fromBlocksOne_apply_natAdd_natAdd (R := ℝ)
      (r := 1) (m := 2) (so2Exp t) 0 1
  · simpa using SpecialOrthogonalGroup.fromBlocksOne_apply_natAdd_castAdd (R := ℝ) (r := 1)
      (m := 2) (so2Exp t) 1 0
  · simpa [so2Exp] using SpecialOrthogonalGroup.fromBlocksOne_apply_natAdd_natAdd (R := ℝ)
      (r := 1) (m := 2) (so2Exp t) 1 0
  · simpa [so2Exp] using SpecialOrthogonalGroup.fromBlocksOne_apply_natAdd_natAdd (R := ℝ)
      (r := 1) (m := 2) (so2Exp t) 1 1

private theorem fromBlocksOne_so2Exp_eq_so3Exp (θ : ℝ) :
    SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 (so2Exp θ) = so3Exp (θ • Pi.single 0 1) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := (hatEquiv (Pi.single 0 1) : Matrix (Fin 3) (Fin 3) ℝ)
  have hA : A = !![0, 0, 0; 0, 0, -1; 0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, TauCeti.coe_soThreeEquiv, TauCeti.crossProductMatrix_apply]
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
    !![1, 0, 0; 0, Real.cos s, -Real.sin s; 0, Real.sin s, Real.cos s]
  have hM_deriv (t : ℝ) (i j : Fin 3) : HasDerivAt (fun s ↦ M s i j) ((M t * A) i j) t := by
    fin_cases i <;> fin_cases j
    · simpa [M, hA, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const t (1 : ℝ)
    · simpa [M, hA, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const t (0 : ℝ)
    · simpa [M, hA, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const t (0 : ℝ)
    · simpa [M, hA, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const t (0 : ℝ)
    · simpa [M, hA, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_cos t
    · simpa [M, hA, Matrix.mul_apply, Fin.sum_univ_three] using (Real.hasDerivAt_sin t).fun_neg
    · simpa [M, hA, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const t (0 : ℝ)
    · simpa [M, hA, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_sin t
    · simpa [M, hA, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_cos t
  have hE_deriv (t : ℝ) (i j : Fin 3) :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) i j)
        (((-A) * NormedSpace.exp ((-t) • A)) i j) t := by
    have h1 := hasDerivAt_exp_smul_entry_left A (-t) i j
    have h2 := h1.comp t (hasDerivAt_id t).fun_neg
    simpa [Function.comp_def, Matrix.neg_mul] using h2
  let f : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ M s * NormedSpace.exp ((-s) • A)
  have hf_entry (i j : Fin 3) (t : ℝ) : HasDerivAt (fun s ↦ f s i j) 0 t := by
    have hterm (k : Fin 3) :
        HasDerivAt (fun s ↦ M s i k * NormedSpace.exp ((-s) • A) k j)
          ((M t * A) i k * NormedSpace.exp ((-t) • A) k j +
            M t i k * (((-A) * NormedSpace.exp ((-t) • A)) k j)) t :=
      (hM_deriv t i k).fun_mul (hE_deriv t k j)
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    have hzero :
        (∑ k : Fin 3, ((M t * A) i k * NormedSpace.exp ((-t) • A) k j +
          M t i k * (((-A) * NormedSpace.exp ((-t) • A)) k j))) = 0 := by
      rw [Finset.sum_add_distrib]
      change ((M t * A) * NormedSpace.exp ((-t) • A)) i j +
        (M t * ((-A) * NormedSpace.exp ((-t) • A))) i j = 0
      rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      simp
    rw [hzero] at hsum
    exact hsum
  have hconst_entry (i j : Fin 3) : f θ i j = f 0 i j :=
    is_const_of_deriv_eq_zero (fun t ↦ (hf_entry i j t).differentiableAt)
      (fun t ↦ (hf_entry i j t).deriv) θ 0
  have hconst : f θ = 1 := by
    ext i j; rw [hconst_entry i j]
    fin_cases i <;> fin_cases j <;> simp [f, M, NormedSpace.exp_zero]
  let g : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
    NormedSpace.exp ((-s) • A) * NormedSpace.exp (s • A)
  have hg_entry (i j : Fin 3) (t : ℝ) : HasDerivAt (fun s ↦ g s i j) 0 t := by
    have hterm (k : Fin 3) :
        HasDerivAt (fun s ↦ NormedSpace.exp ((-s) • A) i k * NormedSpace.exp (s • A) k j)
          (((-A) * NormedSpace.exp ((-t) • A)) i k * NormedSpace.exp (t • A) k j +
            NormedSpace.exp ((-t) • A) i k * (A * NormedSpace.exp (t • A)) k j) t :=
      (hE_deriv t i k).fun_mul (hasDerivAt_exp_smul_entry_left A t k j)
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    have hcomm_e : (-A) * NormedSpace.exp ((-t) • A) = NormedSpace.exp ((-t) • A) * (-A) := by
      let : NormedRing (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpNormedRing
      let : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpNormedAlgebra
      let : CompleteSpace (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpCompleteSpace
      let : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := TauCeti.normedAlgebraRatOfReal
      exact ((Commute.refl A).neg_left.smul_right (-t)).exp_right.eq
    have hzero :
        (∑ k : Fin 3, (((-A) * NormedSpace.exp ((-t) • A)) i k * NormedSpace.exp (t • A) k j +
          NormedSpace.exp ((-t) • A) i k * (A * NormedSpace.exp (t • A)) k j)) = 0 := by
      rw [Finset.sum_add_distrib]
      change (((-A) * NormedSpace.exp ((-t) • A)) * NormedSpace.exp (t • A)) i j +
        (NormedSpace.exp ((-t) • A) * (A * NormedSpace.exp (t • A))) i j = 0
      rw [hcomm_e, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp
    rw [hzero] at hsum
    exact hsum
  have hexp_inv : NormedSpace.exp ((-θ) • A) * NormedSpace.exp (θ • A) = 1 := by
    have hconst_g (i j : Fin 3) : g θ i j = g 0 i j :=
      is_const_of_deriv_eq_zero (fun t ↦ (hg_entry i j t).differentiableAt)
        (fun t ↦ (hg_entry i j t).deriv) θ 0
    ext i j; simpa [g, NormedSpace.exp_zero] using hconst_g i j
  have hmul := congrArg (· * NormedSpace.exp (θ • A)) hconst
  simp only [f, Matrix.mul_assoc, hexp_inv, Matrix.mul_one, Matrix.one_mul] at hmul
  apply Subtype.ext; rw [fromBlocksOne_so2Exp_apply]
  simpa [M, A, so3Exp, map_smul] using hmul

/-- Rotation around axis `n⃗ = π(p)` by angle `θ` equals `exp(θ N)` where `N = hatEquiv n⃗`. -/
theorem axisRotation_so2Exp (p : SphereFrameBundle) (θ : ℝ) :
    axisRotation (sphereFrameProj p) (so2Exp θ) = so3Exp (θ • sphereFrameBaseVec p) := by
  rw [axisRotation_proj, axisRotationAt, fromBlocksOne_so2Exp_eq_so3Exp]
  apply Subtype.ext
  have hmul_inv : (p : Matrix (Fin 3) (Fin 3) ℝ) * (p⁻¹ : SphereFrameBundle) = 1 := by
    have h := congrArg (fun g : SphereFrameBundle ↦ (g : Matrix (Fin 3) (Fin 3) ℝ))
      (mul_inv_cancel p)
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using h
  have hinv_mul : ((p⁻¹ : SphereFrameBundle) : Matrix (Fin 3) (Fin 3) ℝ) *
      (p : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    have h := congrArg (fun g : SphereFrameBundle ↦ (g : Matrix (Fin 3) (Fin 3) ℝ))
      (inv_mul_cancel p)
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using h
  have hunit : IsUnit (p : Matrix (Fin 3) (Fin 3) ℝ) :=
    ⟨⟨p.1, (p⁻¹ : SphereFrameBundle).1, hmul_inv, hinv_mul⟩, rfl⟩
  have hp_inv : ((p⁻¹ : SphereFrameBundle) : Matrix (Fin 3) (Fin 3) ℝ) =
      (p : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ := (Matrix.inv_eq_right_inv hmul_inv).symm
  have hconj := Matrix.exp_conj (p : Matrix (Fin 3) (Fin 3) ℝ)
    (hatEquiv (θ • Pi.single 0 1) : Matrix (Fin 3) (Fin 3) ℝ) hunit
  have hmul_p : (p : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (θ • Pi.single 0 1) =
      θ • sphereFrameBaseVec p := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_single_one, sphereFrameBaseVec_apply]
  have hhat := hatEquiv_mulVec_eq_conj p (θ • Pi.single 0 1)
  rw [hmul_p, hp_inv] at hhat
  simp only [Submonoid.coe_mul, coe_so3Exp, hp_inv]
  rw [← hconj, ← hhat]

/-- Fundamental vector field of the repaired right `SO(2)` action (`p ◁ λ = λ_{n⃗} · p`):
`d/dt|_{t=0} (p ◁ exp(t x)) = x N p`, represented in `P_{S²} × ℝ³` by `(p, x n⃗)`. -/
theorem hasDerivAt_sphereFrameRightAct_so2Exp_entry (p : SphereFrameBundle) (x : ℝ)
    (i j : Fin 3) :
    HasDerivAt
      (fun t : ℝ ↦ (sphereFrameRightAct p (so2Exp (t * x)) : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (((hatEquiv (x • sphereFrameBaseVec p) : Matrix (Fin 3) (Fin 3) ℝ) *
        (p : Matrix (Fin 3) (Fin 3) ℝ)) i j) 0 := by
  have hfun : (fun t : ℝ ↦
        (sphereFrameRightAct p (so2Exp (t * x)) : Matrix (Fin 3) (Fin 3) ℝ) i j) =
      (fun t : ℝ ↦ ((so3Exp (t • (x • sphereFrameBaseVec p)) * p : SphereFrameBundle) :
        Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    funext t
    have heq : sphereFrameRightAct p (so2Exp (t * x)) =
        so3Exp (t • (x • sphereFrameBaseVec p)) * p := by
      rw [sphereFrameRightAct, axisRotation_so2Exp, smul_smul]
    exact congrArg (fun g : SphereFrameBundle ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) i j) heq
  rw [hfun]
  exact hasDerivAt_so3Exp_mul_entry (x • sphereFrameBaseVec p) p i j

/-- The paper's un-repaired right `SO(2)` action (`main.tex` L725):
`p ◁_paper λ := λ_{n⃗}⁻¹ · p`. -/
def paperSphereFrameRightAct (p : SphereFrameBundle) (lam : SO2) : SphereFrameBundle :=
  (axisRotation (sphereFrameProj p) lam)⁻¹ * p

/-- Fundamental vector field of the paper's un-repaired action (`main.tex` L729):
`d/dt|_{t=0} (p ◁_paper exp(t x)) = -x N p`, represented in `P_{S²} × ℝ³` by `(p, -x n⃗)`. -/
theorem hasDerivAt_paperSphereFrameRightAct_so2Exp_entry (p : SphereFrameBundle) (x : ℝ)
    (i j : Fin 3) :
    HasDerivAt
      (fun t : ℝ ↦ (paperSphereFrameRightAct p (so2Exp (t * x)) : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (((hatEquiv (-(x • sphereFrameBaseVec p)) : Matrix (Fin 3) (Fin 3) ℝ) *
        (p : Matrix (Fin 3) (Fin 3) ℝ)) i j) 0 := by
  have hinv_so2 (θ : ℝ) : (so2Exp θ)⁻¹ = so2Exp (-θ) := by
    apply inv_eq_of_mul_eq_one_right; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
    · simpa [sq] using Real.cos_sq_add_sin_sq θ
    · ring
    · ring
    · simpa [sq, add_comm] using Real.cos_sq_add_sin_sq θ
  have hfun : (fun t : ℝ ↦
        (paperSphereFrameRightAct p (so2Exp (t * x)) : Matrix (Fin 3) (Fin 3) ℝ) i j) =
      (fun t : ℝ ↦ ((so3Exp (t • (-(x • sphereFrameBaseVec p))) * p : SphereFrameBundle) :
        Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    funext t
    have heq : paperSphereFrameRightAct p (so2Exp (t * x)) =
        so3Exp (t • (-(x • sphereFrameBaseVec p))) * p := by
      rw [paperSphereFrameRightAct, axisRotation_proj, axisRotationAt]
      have hinv : (p * SpecialOrthogonalGroup.fromBlocksOne ℝ 1 2 (so2Exp (t * x)) * p⁻¹)⁻¹ =
          axisRotation (sphereFrameProj p) (so2Exp (-(t * x))) := by
        rw [axisRotation_proj, axisRotationAt, ← hinv_so2, map_inv]; simp [mul_assoc]
      rw [hinv, axisRotation_so2Exp, smul_neg, smul_smul, neg_smul]
    exact congrArg (fun g : SphereFrameBundle ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) i j) heq
  rw [hfun]
  exact hasDerivAt_so3Exp_mul_entry (-(x • sphereFrameBaseVec p)) p i j

/-! ### Section 3: Tangent projection, vertical/horizontal subbundles, connection 1-form, lift -/

/-- Tangent projection `Tπ_{P_{S²}}((n⃗, f), x⃗) = x⃗ × n⃗` (`main.tex` L752). -/
def sphereFrameTangentProj (p : SphereFrameBundle) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  x ⨯₃ sphereFrameBaseVec p

@[simp] theorem sphereFrameTangentProj_apply (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    sphereFrameTangentProj p x = x ⨯₃ sphereFrameBaseVec p := (rfl)

/-- Proof of `main.tex` L752 via curve differentiation:
`d/dt|_{t=0} π_{P_{S²}}(exp(t X) · p) = X n⃗ = x⃗ × n⃗`. -/
theorem hasDerivAt_sphereFrameBaseVec_so3Exp_mul_coord (p : SphereFrameBundle) (x : Fin 3 → ℝ)
    (i : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ sphereFrameBaseVec (so3Exp (t • x) * p) i)
      (sphereFrameTangentProj p x i) 0 := by
  have hval : ((hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ) * (p : Matrix (Fin 3) (Fin 3) ℝ)) i 0 =
      sphereFrameTangentProj p x i := by
    have hcol : ((hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ) *
        (p : Matrix (Fin 3) (Fin 3) ℝ)).col 0 = sphereFrameTangentProj p x := by
      rw [sphereFrameTangentProj_apply, sphereFrameBaseVec_apply, ← Matrix.mulVec_single_one,
        ← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, TauCeti.coe_soThreeEquiv,
        TauCeti.crossProductMatrix_mulVec]
    exact congrFun hcol i
  have hfun : (fun t : ℝ ↦ sphereFrameBaseVec (so3Exp (t • x) * p) i) =
      (fun t : ℝ ↦
        ((so3Exp (t • x) * p : SphereFrameBundle) : Matrix (Fin 3) (Fin 3) ℝ) i 0) := by
    funext t; rw [sphereFrameBaseVec_apply]; rfl
  rw [hfun, ← hval]
  exact hasDerivAt_so3Exp_mul_entry x p i 0

/-- Tangent projection lands in `T_{n⃗} S² = {v⃗ ∈ ℝ³ | ⟨n⃗ | v⃗⟩ = 0}`. -/
theorem sphereFrameBaseVec_dot_tangentProj (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    sphereFrameBaseVec p ⬝ᵥ sphereFrameTangentProj p x = 0 := by
  rw [sphereFrameTangentProj_apply, dot_cross_self]

/-- Vertical vectors at `p ∈ P_{S²}`: `ker(Tπ_{P_{S²}}) = {x⃗ ∈ ℝ³ | x⃗ × n⃗ = 0}`. -/
def IsVerticalSphereFrame (p : SphereFrameBundle) (x : Fin 3 → ℝ) : Prop :=
  sphereFrameTangentProj p x = 0

@[simp] theorem isVerticalSphereFrame_iff (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    IsVerticalSphereFrame p x ↔ x ⨯₃ sphereFrameBaseVec p = 0 := Iff.rfl

private theorem norm_sq_cross_add_dot_sq (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) + (u ⬝ᵥ v) ^ 2 = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  rw [cross_dot_cross, dotProduct_comm v u]; ring

private theorem dot_self_eq_norm_sq (v : Fin 3 → ℝ) :
    v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; ring

/-- Repaired characterization of the vertical bundle (`main.tex` L754–756, Erratum #4):
`x⃗ × n⃗ = 0 ↔ |⟨n⃗ | x⃗⟩| = ‖x⃗‖`. -/
theorem isVerticalSphereFrame_iff_abs_dot_eq_norm (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    IsVerticalSphereFrame p x ↔ |sphereFrameBaseVec p ⬝ᵥ x| = ‖WithLp.toLp 2 x‖ := by
  have hn : sphereFrameBaseVec p ⬝ᵥ sphereFrameBaseVec p = 1 := sphereFrameBaseVec_dot_self p
  have hlag := norm_sq_cross_add_dot_sq x (sphereFrameBaseVec p)
  rw [hn, mul_one, dotProduct_comm x (sphereFrameBaseVec p)] at hlag
  constructor
  · intro h
    rw [isVerticalSphereFrame_iff] at h
    rw [h, dotProduct_zero, zero_add, dot_self_eq_norm_sq] at hlag
    have hsq : |sphereFrameBaseVec p ⬝ᵥ x| ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
      simpa [sq_abs] using hlag
    nlinarith [abs_nonneg (sphereFrameBaseVec p ⬝ᵥ x), norm_nonneg (WithLp.toLp 2 x)]
  · intro h
    rw [isVerticalSphereFrame_iff]
    have hsq : (sphereFrameBaseVec p ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := by
      rw [dot_self_eq_norm_sq, ← sq_abs, h]
    have hzero : (x ⨯₃ sphereFrameBaseVec p) ⬝ᵥ (x ⨯₃ sphereFrameBaseVec p) = 0 := by linarith
    rw [dot_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hzero
    exact WithLp.toLp_injective 2 (by simpa using hzero)

/-- Algebraic characterization of vertical vectors: `x⃗ × n⃗ = 0 ↔ ∃ c : ℝ, x⃗ = c • n⃗`. -/
theorem isVerticalSphereFrame_iff_exists_smul (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    IsVerticalSphereFrame p x ↔ ∃ c : ℝ, x = c • sphereFrameBaseVec p := by
  constructor
  · intro h
    refine ⟨sphereFrameBaseVec p ⬝ᵥ x, ?_⟩
    have h0 : x ⨯₃ sphereFrameBaseVec p = 0 := (isVerticalSphereFrame_iff p x).mp h
    have hcross : (x ⨯₃ sphereFrameBaseVec p) ⨯₃ sphereFrameBaseVec p = 0 := by
      rw [h0, map_zero, LinearMap.zero_apply]
    have hbac := cross_cross_eq_smul_sub_smul x (sphereFrameBaseVec p) (sphereFrameBaseVec p)
    rw [sphereFrameBaseVec_dot_self, one_smul, dotProduct_comm x (sphereFrameBaseVec p)] at hbac
    exact (sub_eq_zero.mp (hbac.symm.trans hcross)).symm
  · rintro ⟨c, rfl⟩
    rw [isVerticalSphereFrame_iff, map_smul, LinearMap.smul_apply, cross_self, smul_zero]

/-- **Erratum #4 counterexample** (`main.tex` L754–756):
For `p = 1 ∈ SO(3)` (`n⃗ = e₀`) and `x⃗ = -e₀`, `x⃗` is vertical (`x⃗ × n⃗ = 0`), yet
`⟨n⃗ | x⃗⟩ = -1 ≠ 1 = ‖x⃗‖`. -/
theorem erratum4_vertical_counterexample :
    let p : SphereFrameBundle := 1
    let x : Fin 3 → ℝ := -sphereFrameBaseVec p
    IsVerticalSphereFrame p x ∧
      sphereFrameBaseVec p ⬝ᵥ x ≠ ‖WithLp.toLp 2 x‖ ∧
      |sphereFrameBaseVec p ⬝ᵥ x| = ‖WithLp.toLp 2 x‖ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isVerticalSphereFrame_iff_exists_smul]; exact ⟨-1, by simp⟩
  · have hdot : sphereFrameBaseVec (1 : SphereFrameBundle) ⬝ᵥ
        (-sphereFrameBaseVec (1 : SphereFrameBundle)) = -1 := by
      rw [dotProduct_neg, sphereFrameBaseVec_dot_self]
    have hnorm : ‖WithLp.toLp 2 (-sphereFrameBaseVec (1 : SphereFrameBundle))‖ = 1 := by
      rw [show WithLp.toLp 2 (-sphereFrameBaseVec (1 : SphereFrameBundle)) =
        -(WithLp.toLp 2 (sphereFrameBaseVec (1 : SphereFrameBundle))) from rfl,
        norm_neg, sphereFrameBaseVec_norm]
    rw [hdot, hnorm]; norm_num
  · rw [← isVerticalSphereFrame_iff_abs_dot_eq_norm, isVerticalSphereFrame_iff_exists_smul]
    exact ⟨-1, by simp⟩

/-- Vertical projection `pr_V((n⃗, f), x⃗) = ⟨n⃗ | x⃗⟩ n⃗` (`main.tex` L760). -/
def sphereFramePrV (p : SphereFrameBundle) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (sphereFrameBaseVec p ⬝ᵥ x) • sphereFrameBaseVec p

/-- Horizontal projection `pr_H((n⃗, f), x⃗) = x⃗ - ⟨n⃗ | x⃗⟩ n⃗` (`main.tex` L761). -/
def sphereFramePrH (p : SphereFrameBundle) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  x - (sphereFrameBaseVec p ⬝ᵥ x) • sphereFrameBaseVec p

@[simp] theorem sphereFramePrV_apply (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    sphereFramePrV p x = (sphereFrameBaseVec p ⬝ᵥ x) • sphereFrameBaseVec p := (rfl)

@[simp] theorem sphereFramePrH_apply (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    sphereFramePrH p x = x - (sphereFrameBaseVec p ⬝ᵥ x) • sphereFrameBaseVec p := (rfl)

theorem sphereFramePrV_add_prH (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    sphereFramePrV p x + sphereFramePrH p x = x := by
  simp [sphereFramePrV_apply, sphereFramePrH_apply]

theorem sphereFramePrV_dot_prH (p : SphereFrameBundle) (x y : Fin 3 → ℝ) :
    sphereFramePrV p x ⬝ᵥ sphereFramePrH p y = 0 := by
  rw [sphereFramePrV_apply, sphereFramePrH_apply, dotProduct_sub, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, sphereFrameBaseVec_dot_self, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

theorem sphereFramePrV_idempotent (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    sphereFramePrV p (sphereFramePrV p x) = sphereFramePrV p x := by
  rw [sphereFramePrV_apply, sphereFramePrV_apply, dotProduct_smul, sphereFrameBaseVec_dot_self,
    smul_eq_mul, mul_one]

theorem sphereFramePrH_idempotent (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    sphereFramePrH p (sphereFramePrH p x) = sphereFramePrH p x := by
  rw [sphereFramePrH_apply, sphereFramePrH_apply, dotProduct_sub, dotProduct_smul,
    sphereFrameBaseVec_dot_self, smul_eq_mul, mul_one, sub_self, zero_smul, sub_zero]

/-- The canonical `SO(3)`-invariant connection 1-form on `P_{S²}` (`main.tex` L765):
`ω_{P_{S²}}((n⃗, f), x⃗) := ⟨n⃗ | x⃗⟩ ∈ ℝ ≃ so(2)`. -/
def sphereConnForm (p : SphereFrameBundle) (x : Fin 3 → ℝ) : ℝ := sphereFrameBaseVec p ⬝ᵥ x

@[simp] theorem sphereConnForm_apply (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    sphereConnForm p x = sphereFrameBaseVec p ⬝ᵥ x := (rfl)

/-- Principality / `SO(2)`-invariance of `ω_{P_{S²}}` (`main.tex` L769–770):
`(R_λ^* ω_{P_{S²}})(p, x⃗) = ω_{P_{S²}}(p ◁ λ, x⃗) = ω_{P_{S²}}(p, x⃗)`. -/
theorem sphereConnForm_rightAct (p : SphereFrameBundle) (x : Fin 3 → ℝ) (lam : SO2) :
    sphereConnForm (sphereFrameRightAct p lam) x = sphereConnForm p x := by
  rw [sphereConnForm_apply, sphereConnForm_apply, sphereFrameBaseVec_rightAct]

/-- Reproducing property of `ω_{P_{S²}}` on the fundamental vector field `σ(x)_p = (p, x n⃗)` of
the repaired right `SO(2)` action `p ◁ λ = λ_{n⃗} · p`: `ω_{P_{S²}}(p, x n⃗) = x`. -/
theorem sphereConnForm_fundamental (p : SphereFrameBundle) (x : ℝ) :
    sphereConnForm p (x • sphereFrameBaseVec p) = x := by
  rw [sphereConnForm_apply, dotProduct_smul, sphereFrameBaseVec_dot_self, smul_eq_mul, mul_one]

/-- **Erratum #3 counterexample** (`main.tex` L725–729):
With the un-repaired right action `p ◁_paper λ = λ_{n⃗}⁻¹ · p`, the fundamental vector field at
`x = 1` is `σ_paper(1)_p = -N p ↔ (p, -n⃗)` (`hasDerivAt_paperSphereFrameRightAct_so2Exp_entry`),
so `ω_{P_{S²}}(p, -n⃗) = -1 ≠ 1`, violating `ω(σ(x)) = x`. -/
theorem erratum3_fundamental_sign_counterexample (p : SphereFrameBundle) :
    sphereConnForm p (-(1 : ℝ) • sphereFrameBaseVec p) = -1 ∧
      sphereConnForm p (-(1 : ℝ) • sphereFrameBaseVec p) ≠ (1 : ℝ) := by
  have h : sphereConnForm p (-(1 : ℝ) • sphereFrameBaseVec p) = -1 := by
    rw [sphereConnForm_apply, dotProduct_smul, sphereFrameBaseVec_dot_self, smul_eq_mul, mul_one]
  exact ⟨h, by rw [h]; norm_num⟩

/-- Left `SO(3)`-invariance of `ω_{P_{S²}}`: `ω_{P_{S²}}(χ · p, χ x⃗) = ω_{P_{S²}}(p, x⃗)`. -/
theorem sphereConnForm_leftAct (χ p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    sphereConnForm (sphereFrameLeftAct χ p) ((χ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) =
      sphereConnForm p x := by
  rw [sphereConnForm_apply, sphereFrameBaseVec_leftAct, Matrix.dotProduct_mulVec]
  have hvecMul :
      ((χ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereFrameBaseVec p) ᵥ*
        (χ : Matrix (Fin 3) (Fin 3) ℝ) =
      ((χ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (χ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
        sphereFrameBaseVec p := by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
  have hmem : (χ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (χ : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simpa [Matrix.mem_orthogonalGroup_iff'] using χ.2.1
  rw [hvecMul, hmem, Matrix.one_mulVec, sphereConnForm_apply]

/-- Horizontal lift of a tangent vector `v⃗ ∈ T_{n⃗} S²` to `p ∈ P_{S²}` (`main.tex` L772):
`v⃗^H_p := (p, n⃗ × v⃗)`. -/
def sphereHorLift (p : SphereFrameBundle) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sphereFrameBaseVec p ⨯₃ v

@[simp] theorem sphereHorLift_apply (p : SphereFrameBundle) (v : Fin 3 → ℝ) :
    sphereHorLift p v = sphereFrameBaseVec p ⨯₃ v := (rfl)

/-- The horizontal lift `v⃗^H_p = n⃗ × v⃗` is horizontal: `ω_{P_{S²}}(p, n⃗ × v⃗) = 0`
(`main.tex` L772). -/
theorem sphereConnForm_horLift (p : SphereFrameBundle) (v : Fin 3 → ℝ) :
    sphereConnForm p (sphereHorLift p v) = 0 := by
  rw [sphereConnForm_apply, sphereHorLift_apply, dot_self_cross]

/-- The horizontal lift projects back to `v⃗`: for `v⃗ ∈ T_{n⃗} S²` (`⟨n⃗ | v⃗⟩ = 0`),
`Tπ_{P_{S²}}(p, v⃗^H_p) = (n⃗ × v⃗) × n⃗ = v⃗` (`main.tex` L772). -/
theorem sphereFrameTangentProj_horLift (p : SphereFrameBundle) {v : Fin 3 → ℝ}
    (hv : sphereFrameBaseVec p ⬝ᵥ v = 0) :
    sphereFrameTangentProj p (sphereHorLift p v) = v := by
  rw [sphereFrameTangentProj_apply, sphereHorLift_apply, cross_cross_eq_smul_sub_smul,
    sphereFrameBaseVec_dot_self, dotProduct_comm v (sphereFrameBaseVec p), hv, one_smul,
    zero_smul, sub_zero]

/-- Explicit trivialization `i_{TP_{S²}} : P_{S²} × ℝ³ → P_{S²} × ℝ³ × ℝ` (`main.tex` L813–815):
`((n⃗, f), x⃗) ↦ ((n⃗, f), x⃗ × n⃗, ⟨n⃗ | x⃗⟩)`. -/
def sphereFrameTangentTriv (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    SphereFrameBundle × (Fin 3 → ℝ) × ℝ :=
  (p, sphereFrameTangentProj p x, sphereConnForm p x)

/-- Inverse of `i_{TP_{S²}}`: `(p, v⃗, r) ↦ (p, n⃗ × v⃗ + r n⃗)`. -/
def sphereFrameTangentTrivInv (p : SphereFrameBundle) (v : Fin 3 → ℝ) (r : ℝ) : Fin 3 → ℝ :=
  sphereHorLift p v + r • sphereFrameBaseVec p

theorem sphereFrameTangentTrivInv_left_inv (p : SphereFrameBundle) (x : Fin 3 → ℝ) :
    sphereFrameTangentTrivInv p (sphereFrameTangentProj p x) (sphereConnForm p x) = x := by
  rw [sphereFrameTangentTrivInv, sphereHorLift_apply, sphereFrameTangentProj_apply,
    sphereConnForm_apply, cross_cross_eq_smul_sub_smul', sphereFrameBaseVec_dot_self,
    dotProduct_comm x (sphereFrameBaseVec p), one_smul, sub_add_cancel]

theorem sphereFrameTangentTriv_right_inv (p : SphereFrameBundle) {v : Fin 3 → ℝ}
    (hv : sphereFrameBaseVec p ⬝ᵥ v = 0) (r : ℝ) :
    sphereFrameTangentTriv p (sphereFrameTangentTrivInv p v r) = (p, v, r) := by
  simp only [sphereFrameTangentTriv, sphereFrameTangentTrivInv, sphereFrameTangentProj_apply,
    sphereConnForm_apply, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self, smul_zero,
      add_zero]
    exact sphereFrameTangentProj_horLift p hv
  · rw [dotProduct_add, dotProduct_smul, sphereFrameBaseVec_dot_self, smul_eq_mul, mul_one,
      sphereHorLift_apply, dot_self_cross, zero_add]

/-! ### Section 4: Vector-field brackets, curvature 2-form `Ω_{P_{S²}}`, and dual core term -/

/-- Directional derivative of `f : P_{S²} → ℝ` along a left-trivialized vector field
`V : P_{S²} → ℝ³` at `p ∈ P_{S²}`: `V(f)(p) := d/dt|_{t=0} f(exp(t V(p)) · p)`. -/
def sphereFrameDirDeriv (V : SphereFrameBundle → Fin 3 → ℝ) (f : SphereFrameBundle → ℝ)
    (p : SphereFrameBundle) : ℝ :=
  deriv (fun t : ℝ ↦ f (so3Exp (t • V p) * p)) 0

/-- Vector-field Lie bracket on `P_{S²}` in the left `so(3) ≃ ℝ³` trivialization (`main.tex`
L784): `[U, V](p) = V(p) × U(p) + (U(V)(p) - V(U)(p))`. -/
def sphereFrameVfBracket (U V : SphereFrameBundle → Fin 3 → ℝ)
    (p : SphereFrameBundle) : Fin 3 → ℝ :=
  V p ⨯₃ U p +
    (fun i ↦ sphereFrameDirDeriv U (fun q ↦ V q i) p - sphereFrameDirDeriv V (fun q ↦ U q i) p)

/-- Tautological vertical vector field `N(p) = n⃗` (`main.tex` L778). -/
def tautologicalVerticalField : SphereFrameBundle → Fin 3 → ℝ := sphereFrameBaseVec

private theorem dot_cross_eq_neg_dot_cross (a b c : Fin 3 → ℝ) :
    (a ⨯₃ b) ⬝ᵥ c = -(b ⬝ᵥ (a ⨯₃ c)) := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring

private theorem hasDerivAt_dot_baseVec_so3Exp_mul (p : SphereFrameBundle) (u v : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ sphereFrameBaseVec (so3Exp (t • u) * p) ⬝ᵥ v)
      (-(sphereFrameBaseVec p ⬝ᵥ (u ⨯₃ v))) 0 := by
  have hcomp (j : Fin 3) :
      HasDerivAt (fun t : ℝ ↦ sphereFrameBaseVec (so3Exp (t • u) * p) j * v j)
        ((u ⨯₃ sphereFrameBaseVec p) j * v j) 0 :=
    (hasDerivAt_sphereFrameBaseVec_so3Exp_mul_coord p u j).mul_const (v j)
  have hsum : HasDerivAt (fun t : ℝ ↦ sphereFrameBaseVec (so3Exp (t • u) * p) ⬝ᵥ v)
      ((u ⨯₃ sphereFrameBaseVec p) ⬝ᵥ v) 0 := by
    simpa only [dotProduct] using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hcomp j
  rwa [dot_cross_eq_neg_dot_cross] at hsum

/-- Directional derivative of `q ↦ ⟨n⃗(q) | x⃗⟩` along the fundamental vector field `Y`
(`main.tex` L787–788): `Y(⟨n⃗ | x⃗⟩)(p) = -⟨n⃗ | y⃗ × x⃗⟩`. -/
theorem sphereFrameDirDeriv_const_dot (y x : Fin 3 → ℝ) (p : SphereFrameBundle) :
    sphereFrameDirDeriv (fun _ ↦ y) (fun q ↦ sphereFrameBaseVec q ⬝ᵥ x) p =
      -(sphereFrameBaseVec p ⬝ᵥ (y ⨯₃ x)) :=
  (hasDerivAt_dot_baseVec_so3Exp_mul p y x).deriv

/-- Directional derivative of `q ↦ ⟨n⃗(q) | x⃗⟩` along the tautological vertical field `N`:
`N(⟨n⃗ | x⃗⟩)(p) = 0` (`main.tex` L796). -/
theorem sphereFrameDirDeriv_vertical_dot (x : Fin 3 → ℝ) (p : SphereFrameBundle) :
    sphereFrameDirDeriv tautologicalVerticalField (fun q ↦ sphereFrameBaseVec q ⬝ᵥ x) p = 0 := by
  have h := sphereFrameDirDeriv_const_dot (sphereFrameBaseVec p) x p
  simp only [sphereFrameDirDeriv, tautologicalVerticalField] at h ⊢
  rw [h, dot_self_cross, neg_zero]

/-- Bracket item 1 (`main.tex` L784): `[X, Y] = [Y, X]_{so(3)} = y⃗ × x⃗`. -/
theorem sphereFrameVfBracket_const (x y : Fin 3 → ℝ) (p : SphereFrameBundle) :
    sphereFrameVfBracket (fun _ ↦ x) (fun _ ↦ y) p = y ⨯₃ x := by
  ext i; simp [sphereFrameVfBracket, sphereFrameDirDeriv]

/-- The tautological vertical field `N` commutes with every rotation generator `Y`
(`main.tex` L785): `[N, Y] = 0`. -/
theorem sphereFrameVfBracket_vertical_const (y : Fin 3 → ℝ) (p : SphereFrameBundle) :
    sphereFrameVfBracket tautologicalVerticalField (fun _ ↦ y) p = 0 := by
  ext i
  have hdir : sphereFrameDirDeriv (fun _ ↦ y) (fun q ↦ tautologicalVerticalField q i) p =
      (y ⨯₃ sphereFrameBaseVec p) i :=
    (hasDerivAt_sphereFrameBaseVec_so3Exp_mul_coord p y i).deriv
  have h0 : sphereFrameDirDeriv tautologicalVerticalField (fun _ ↦ y i) p = 0 := by
    simp [sphereFrameDirDeriv]
  simp only [sphereFrameVfBracket, Pi.add_apply, Pi.zero_apply]
  rw [h0, hdir, zero_sub, tautologicalVerticalField, add_neg_cancel]

private theorem sphereFrameDirDeriv_prV_coord (u x : Fin 3 → ℝ) (p : SphereFrameBundle)
    (i : Fin 3) :
    sphereFrameDirDeriv (fun _ ↦ u) (fun q ↦ sphereFramePrV q x i) p =
      -(sphereFrameBaseVec p ⬝ᵥ (u ⨯₃ x)) * sphereFrameBaseVec p i +
        (sphereFrameBaseVec p ⬝ᵥ x) * (u ⨯₃ sphereFrameBaseVec p) i := by
  have hprod :=
    (hasDerivAt_dot_baseVec_so3Exp_mul p u x).fun_mul
      (hasDerivAt_sphereFrameBaseVec_so3Exp_mul_coord p u i)
  have hd := hprod.deriv
  simp only [zero_smul, so3Exp_zero, one_mul, sphereFrameTangentProj_apply] at hd
  simpa only [sphereFrameDirDeriv, sphereFramePrV_apply, Pi.smul_apply, smul_eq_mul] using hd

/-- Bracket item 2 (`main.tex` L787–789): `[⟨n⃗ | x⃗⟩ N, Y] = ⟨n⃗ | y⃗ × x⃗⟩ n⃗`. -/
theorem sphereFrameVfBracket_projV_const (x y : Fin 3 → ℝ) (p : SphereFrameBundle) :
    sphereFrameVfBracket (fun q ↦ sphereFramePrV q x) (fun _ ↦ y) p =
      (sphereFrameBaseVec p ⬝ᵥ (y ⨯₃ x)) • sphereFrameBaseVec p := by
  ext i
  have hdir := sphereFrameDirDeriv_prV_coord y x p i
  have h0 : sphereFrameDirDeriv (fun q ↦ sphereFramePrV q x) (fun _ ↦ y i) p = 0 := by
    simp [sphereFrameDirDeriv]
  simp only [sphereFrameVfBracket, Pi.add_apply, h0, hdir, zero_sub, Pi.smul_apply, smul_eq_mul]
  rw [sphereFramePrV_apply, map_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Bracket item 3 (`main.tex` L792): `[X, ⟨n⃗ | y⃗⟩ N] = ⟨n⃗ | y⃗ × x⃗⟩ n⃗`. -/
theorem sphereFrameVfBracket_const_projV (x y : Fin 3 → ℝ) (p : SphereFrameBundle) :
    sphereFrameVfBracket (fun _ ↦ x) (fun q ↦ sphereFramePrV q y) p =
      (sphereFrameBaseVec p ⬝ᵥ (y ⨯₃ x)) • sphereFrameBaseVec p := by
  have hswap := sphereFrameVfBracket_projV_const y x p
  ext i
  have hanti : sphereFrameVfBracket (fun _ ↦ x) (fun q ↦ sphereFramePrV q y) p i =
      -(sphereFrameVfBracket (fun q ↦ sphereFramePrV q y) (fun _ ↦ x) p i) := by
    simp only [sphereFrameVfBracket, Pi.add_apply]
    have hcr : (sphereFramePrV p y ⨯₃ x) i = -((x ⨯₃ sphereFramePrV p y) i) := by
      rw [← cross_anticomm]; rfl
    rw [hcr]; ring
  rw [hanti, hswap]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← cross_anticomm y x, dotProduct_neg]; ring

/-- Bracket item 4 (`main.tex` L796): `[⟨n⃗ | x⃗⟩ N, ⟨n⃗ | y⃗⟩ N] = 0`. -/
theorem sphereFrameVfBracket_projV_projV (x y : Fin 3 → ℝ) (p : SphereFrameBundle) :
    sphereFrameVfBracket (fun q ↦ sphereFramePrV q x) (fun q ↦ sphereFramePrV q y) p = 0 := by
  have hdir (a b : Fin 3 → ℝ) (i : Fin 3) :
      sphereFrameDirDeriv (fun q ↦ sphereFramePrV q a) (fun q ↦ sphereFramePrV q b i) p = 0 := by
    have h := sphereFrameDirDeriv_prV_coord (sphereFramePrV p a) b p i
    change sphereFrameDirDeriv (fun _ ↦ sphereFramePrV p a) (fun q ↦ sphereFramePrV q b i) p = 0
    rw [h, sphereFramePrV_apply]
    simp only [map_smul, LinearMap.smul_apply, cross_self, dotProduct_smul, dot_self_cross,
      smul_zero, Pi.zero_apply, mul_zero, zero_mul, add_zero, neg_zero]
  ext i
  simp only [sphereFrameVfBracket, Pi.add_apply, Pi.zero_apply, hdir, sub_self, add_zero]
  simp only [sphereFramePrV_apply, map_smul, LinearMap.smul_apply, cross_self, smul_zero,
    Pi.zero_apply]

/-- Full horizontal-part bracket (`main.tex` L780–801):
`[pr_H X, pr_H Y](p) = y⃗ × x⃗ - 2 ⟨n⃗ | y⃗ × x⃗⟩ n⃗`. -/
theorem sphereFrameVfBracket_prH (x y : Fin 3 → ℝ) (p : SphereFrameBundle) :
    sphereFrameVfBracket (fun q ↦ sphereFramePrH q x) (fun q ↦ sphereFramePrH q y) p =
      y ⨯₃ x - (2 * (sphereFrameBaseVec p ⬝ᵥ (y ⨯₃ x))) • sphereFrameBaseVec p := by
  have hdir (u v : Fin 3 → ℝ) (i : Fin 3) :
      sphereFrameDirDeriv (fun q ↦ sphereFramePrH q u) (fun q ↦ sphereFramePrH q v i) p =
        (sphereFrameBaseVec p ⬝ᵥ (u ⨯₃ v)) * sphereFrameBaseVec p i -
          (sphereFrameBaseVec p ⬝ᵥ v) * (u ⨯₃ sphereFrameBaseVec p) i := by
    have hsub := (hasDerivAt_const (0 : ℝ) (v i)).fun_sub
      ((hasDerivAt_dot_baseVec_so3Exp_mul p (sphereFramePrH p u) v).fun_mul
        (hasDerivAt_sphereFrameBaseVec_so3Exp_mul_coord p (sphereFramePrH p u) i))
    have hd := hsub.deriv
    simp only [zero_smul, so3Exp_zero, one_mul, zero_sub, sphereFrameTangentProj_apply] at hd
    have htan : sphereFramePrH p u ⨯₃ sphereFrameBaseVec p = u ⨯₃ sphereFrameBaseVec p := by
      simp [sphereFramePrH_apply, cross_self]
    have hdot_u : sphereFrameBaseVec p ⬝ᵥ (sphereFramePrH p u ⨯₃ v) =
        sphereFrameBaseVec p ⬝ᵥ (u ⨯₃ v) := by
      simp [sphereFramePrH_apply, dotProduct_sub, dotProduct_smul, dot_self_cross]
    rw [htan, hdot_u] at hd
    change deriv (fun t : ℝ ↦
        v i - (sphereFrameBaseVec (so3Exp (t • sphereFramePrH p u) * p) ⬝ᵥ v) *
          sphereFrameBaseVec (so3Exp (t • sphereFramePrH p u) * p) i) 0 = _
    rw [hd]; ring
  ext i
  simp only [sphereFrameVfBracket, Pi.add_apply, hdir, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcross_prH : (sphereFramePrH p y ⨯₃ sphereFramePrH p x) i =
      (y ⨯₃ x) i - (sphereFrameBaseVec p ⬝ᵥ x) * (y ⨯₃ sphereFrameBaseVec p) i +
        (sphereFrameBaseVec p ⬝ᵥ y) * (x ⨯₃ sphereFrameBaseVec p) i := by
    have hswap : (sphereFrameBaseVec p ⨯₃ x) i = -((x ⨯₃ sphereFrameBaseVec p) i) := by
      rw [← cross_anticomm]; rfl
    simp only [sphereFramePrH_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, cross_self, smul_zero, sub_zero, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hswap]
    ring
  have hxy : sphereFrameBaseVec p ⬝ᵥ (x ⨯₃ y) = -(sphereFrameBaseVec p ⬝ᵥ (y ⨯₃ x)) := by
    rw [← cross_anticomm y x, dotProduct_neg]
  rw [hcross_prH, hxy]; ring

/-- Curvature 2-form `Ω_{P_{S²}}` via `\eqref{alternative_omega}` (`main.tex` L801):
`Ω_{P_{S²}}(X, Y) := -ω_{P_{S²}}([pr_H X, pr_H Y])`. -/
def sphereCurvature (p : SphereFrameBundle) (x y : Fin 3 → ℝ) : ℝ :=
  -sphereConnForm p
    (sphereFrameVfBracket (fun q ↦ sphereFramePrH q x) (fun q ↦ sphereFramePrH q y) p)

/-- Explicit curvature formula (`main.tex` L801): `Ω_{P_{S²}}(X, Y) = ⟨n⃗ | y⃗ × x⃗⟩`. -/
theorem sphereCurvature_eq_dot_cross (p : SphereFrameBundle) (x y : Fin 3 → ℝ) :
    sphereCurvature p x y = sphereFrameBaseVec p ⬝ᵥ (y ⨯₃ x) := by
  rw [sphereCurvature, sphereFrameVfBracket_prH, sphereConnForm_apply, dotProduct_sub,
    dotProduct_smul, sphereFrameBaseVec_dot_self, smul_eq_mul, mul_one]; ring

/-- Horizontal curvature `Ω_p(v⃗, w⃗) := Ω_{P_{S²}}(v⃗^H_p, w⃗^H_p)` (`main.tex` L806). -/
def sphereCurvatureHor (p : SphereFrameBundle) (v w : Fin 3 → ℝ) : ℝ :=
  sphereCurvature p (sphereHorLift p v) (sphereHorLift p w)

/-- Explicit horizontal curvature formula (`main.tex` L806):
`Ω_p(v⃗, w⃗) = ⟨n⃗ | (n⃗ × w⃗) × (n⃗ × v⃗)⟩ = ⟨n⃗ | w⃗ × v⃗⟩`. -/
theorem sphereCurvatureHor_eq (p : SphereFrameBundle) (v w : Fin 3 → ℝ) :
    sphereCurvatureHor p v w = sphereFrameBaseVec p ⬝ᵥ (w ⨯₃ v) := by
  rw [sphereCurvatureHor, sphereCurvature_eq_dot_cross, sphereHorLift_apply, sphereHorLift_apply]
  have htriple :
      (sphereFrameBaseVec p ⨯₃ w) ⨯₃ (sphereFrameBaseVec p ⨯₃ v) =
        (sphereFrameBaseVec p ⬝ᵥ (w ⨯₃ v)) • sphereFrameBaseVec p := by
    ext i; fin_cases i <;>
      simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [htriple, dotProduct_smul, sphereFrameBaseVec_dot_self, smul_eq_mul, mul_one]

/-- Dual curvature core pairing (`main.tex` L835–839):
`a · Ω_p(v⃗, w⃗) = a · ⟨v⃗ × n⃗ | w⃗⟩`. -/
theorem sphereCurvatureHor_dual_pairing (p : SphereFrameBundle) (a : ℝ) (v w : Fin 3 → ℝ) :
    a * sphereCurvatureHor p v w = a * ((v ⨯₃ sphereFrameBaseVec p) ⬝ᵥ w) := by
  rw [sphereCurvatureHor_eq]; congr 1
  rw [triple_product_permutation, dotProduct_comm w (v ⨯₃ sphereFrameBaseVec p)]

/-- Skew-symmetry of `Ω_p`: `Ω_p(v⃗, w⃗) = -Ω_p(w⃗, v⃗)`. -/
theorem sphereCurvatureHor_skew (p : SphereFrameBundle) (v w : Fin 3 → ℝ) :
    sphereCurvatureHor p v w = -sphereCurvatureHor p w v := by
  rw [sphereCurvatureHor_eq, sphereCurvatureHor_eq, ← cross_anticomm v w, dotProduct_neg]

/-- **Non-flatness witness for `Ω_{P_{S²}}`**: for a frame `p` over `n⃗ = e₂`, tangent vectors
`v⃗ = e₀, w⃗ = e₁ ∈ T_{e₂} S²` satisfy `Ω_p(e₀, e₁) = ⟨e₂ | e₁ × e₀⟩ = -1 ≠ 0`. -/
theorem sphereCurvatureHor_nonflat_witness :
    ∃ (p : SphereFrameBundle) (v w : Fin 3 → ℝ),
      sphereFrameBaseVec p = ![0, 0, 1] ∧ sphereFrameBaseVec p ⬝ᵥ v = 0 ∧
      sphereFrameBaseVec p ⬝ᵥ w = 0 ∧ sphereCurvatureHor p v w = -1 ∧
      sphereCurvatureHor p v w ≠ 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  have hM_so3 : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, by simp [M, Matrix.det_fin_three]⟩
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨⟨M, hM_so3⟩, ![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [sphereFrameBaseVec_apply, M, Matrix.col]
  · simp [sphereFrameBaseVec_apply, M, Matrix.col, dotProduct, Fin.sum_univ_three]
  · simp [sphereFrameBaseVec_apply, M, Matrix.col, dotProduct, Fin.sum_univ_three]
  · rw [sphereCurvatureHor_eq]
    simp [sphereFrameBaseVec_apply, M, Matrix.col, dotProduct, cross_apply, Fin.sum_univ_three]
  · rw [sphereCurvatureHor_eq]
    simp [sphereFrameBaseVec_apply, M, Matrix.col, dotProduct, cross_apply, Fin.sum_univ_three]

/-! ### Section 5: Non-flat `PrincipalConnection` witness on a smooth `PrincipalBundle` -/

section NonFlatPrincipalConnectionWitness

private abbrev MagTotal : Type :=
  ManifoldTotalSpace (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ))

private abbrev MagModel := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)

private def magDiffeo :
    MagTotal ≃ₘ^∞⟮MagModel, MagModel⟯ ((ℝ × ℝ) × Multiplicative ℝ) :=
  ManifoldTotalSpace.diffeomorphProd ∞ (ℝ × ℝ) (Multiplicative ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)

private def magCoordX : C^∞⟮MagModel, MagTotal; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ (magDiffeo p).1.1, (contDiff_fst.contMDiff.comp contMDiff_fst).comp magDiffeo.contMDiff⟩

private def magCoordY : C^∞⟮MagModel, MagTotal; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ (magDiffeo p).1.2, (contDiff_snd.contMDiff.comp contMDiff_fst).comp magDiffeo.contMDiff⟩

private def magCoordT : C^∞⟮MagModel, MagTotal; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ Multiplicative.toAdd (magDiffeo p).2,
    (contMDiff_id (I := 𝓘(ℝ, ℝ))).comp (contMDiff_snd.comp magDiffeo.contMDiff)⟩

/-- Smooth magnetic connection 1-form `ω = x dy + dt` on the trivial principal
`(Multiplicative ℝ)`-bundle over `ℝ × ℝ`, constructed via `SmoothForm.mpullback`. -/
private def magneticConnForm : SmoothForm MagModel MagTotal ℝ 1 :=
  SmoothForm.funSMulₗ magCoordX
      (SmoothForm.mpullback magCoordY magCoordY.contMDiff SmoothForm.realLineCoordForm) +
    SmoothForm.mpullback magCoordT magCoordT.contMDiff SmoothForm.realLineCoordForm

private theorem mfderiv_magCoordX (p : MagTotal) (v : TangentSpace MagModel p) :
    mfderiv MagModel 𝓘(ℝ, ℝ) magCoordX p v =
      (mfderiv MagModel MagModel magDiffeo p v).1.1 := by
  have hfst : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) (magDiffeo p).1
      (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt
  have h1 := mfderiv_comp_apply_of_eq (f := Prod.fst ∘ magDiffeo) p
    hfst.mdifferentiableAt
    ((contMDiff_fst.comp magDiffeo.contMDiff).mdifferentiable (by simp) p) rfl v
  have h2 := mfderiv_comp_apply_of_eq p
    (mdifferentiable_fst (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ)) (magDiffeo p))
    (magDiffeo.contMDiff.mdifferentiable (by simp) p) rfl v
  rw [hfst.mfderiv] at h1
  rw [mfderiv_fst] at h2
  change mfderiv MagModel 𝓘(ℝ, ℝ) (Prod.fst ∘ (Prod.fst ∘ magDiffeo)) p v = _
  rw [h1, h2]; rfl

private theorem mfderiv_magCoordY (p : MagTotal) (v : TangentSpace MagModel p) :
    mfderiv MagModel 𝓘(ℝ, ℝ) magCoordY p v =
      (mfderiv MagModel MagModel magDiffeo p v).1.2 := by
  have hsnd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℝ × ℝ → ℝ) (magDiffeo p).1
      (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt
  have h1 := mfderiv_comp_apply_of_eq (f := Prod.fst ∘ magDiffeo) p
    hsnd.mdifferentiableAt
    ((contMDiff_fst.comp magDiffeo.contMDiff).mdifferentiable (by simp) p) rfl v
  have h2 := mfderiv_comp_apply_of_eq p
    (mdifferentiable_fst (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ)) (magDiffeo p))
    (magDiffeo.contMDiff.mdifferentiable (by simp) p) rfl v
  rw [hsnd.mfderiv] at h1
  rw [mfderiv_fst] at h2
  change mfderiv MagModel 𝓘(ℝ, ℝ) (Prod.snd ∘ (Prod.fst ∘ magDiffeo)) p v = _
  rw [h1, h2]; rfl

private theorem mfderiv_magCoordT (p : MagTotal) (v : TangentSpace MagModel p) :
    mfderiv MagModel 𝓘(ℝ, ℝ) magCoordT p v =
      (mfderiv MagModel MagModel magDiffeo p v).2 := by
  have h1 := mfderiv_comp_apply_of_eq p
    (mdifferentiable_snd (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ))
      (M := ℝ × ℝ) (M' := Multiplicative ℝ) (magDiffeo p))
    (magDiffeo.contMDiff.mdifferentiable (by simp) p) rfl v
  rw [mfderiv_snd] at h1
  exact h1

private theorem magneticConnForm_apply (p : MagTotal) (v : TangentSpace MagModel p) :
    magneticConnForm.1 p ![v] =
      (magDiffeo p).1.1 * (mfderiv MagModel MagModel magDiffeo p v).1.2 +
        (mfderiv MagModel MagModel magDiffeo p v).2 := by
  have hY : (show ℝ from mfderiv MagModel 𝓘(ℝ, ℝ) magCoordY p v) =
      (mfderiv MagModel MagModel magDiffeo p v).1.2 := mfderiv_magCoordY p v
  have hT : (show ℝ from mfderiv MagModel 𝓘(ℝ, ℝ) magCoordT p v) =
      (mfderiv MagModel MagModel magDiffeo p v).2 := mfderiv_magCoordT p v
  change (SmoothForm.funSMulₗ magCoordX
      (SmoothForm.mpullback magCoordY magCoordY.contMDiff SmoothForm.realLineCoordForm)).1 p ![v] +
    (SmoothForm.mpullback magCoordT magCoordT.contMDiff SmoothForm.realLineCoordForm).1 p ![v] = _
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    SmoothForm.mpullback_apply, SmoothForm.mpullback_apply,
    SmoothForm.realLineCoordForm_apply, SmoothForm.realLineCoordForm_apply]
  change (magDiffeo p).1.1 * (show ℝ from mfderiv MagModel 𝓘(ℝ, ℝ) magCoordY p v) +
    (show ℝ from mfderiv MagModel 𝓘(ℝ, ℝ) magCoordT p v) = _
  rw [hY, hT]

private theorem mfderiv_diffeo_op_smul (g : Multiplicative ℝ) (p : MagTotal)
    (v : TangentSpace MagModel p) :
    mfderiv MagModel MagModel magDiffeo (op g • p)
        (mfderiv MagModel MagModel (fun y : MagTotal ↦ op g • y) p v) =
      mfderiv MagModel MagModel magDiffeo p v := by
  have hcomp : magDiffeo ∘ (fun y : MagTotal ↦ op g • y) =
      (fun q : (ℝ × ℝ) × Multiplicative ℝ ↦ (q.1, q.2 * g)) ∘ magDiffeo := by
    funext y
    obtain ⟨⟨b, u⟩, rfl⟩ :=
      (ManifoldTotalSpace.homeomorph (Multiplicative ℝ)
        (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ))).surjective y
    have hsm : (op g • u : Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ) b) = u * g :=
      TauCeti.PrincipalBundle.division_eq_iff.1
        ((TauCeti.PrincipalBundle.division_trivial u (u * g)).trans (inv_mul_cancel_left u g))
    simp only [Function.comp_apply, magDiffeo, ManifoldTotalSpace.smul_homeomorph,
      ManifoldTotalSpace.diffeomorphProd_homeomorph, hsm]
  have h1 := mfderiv_comp_apply_of_eq p
    (magDiffeo.contMDiff.mdifferentiable (by simp) _)
    ((contMDiff_const_smul (I := MagModel) (n := ∞) (op g) p).mdifferentiableAt (by simp)) rfl v
  rw [hcomp] at h1
  have hshift : HasMFDerivAt MagModel MagModel
      (fun q : (ℝ × ℝ) × Multiplicative ℝ ↦ (q.1, q.2 * g)) (magDiffeo p)
      (ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ)) := by
    change HasMFDerivAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.2 + Multiplicative.toAdd g)) (magDiffeo p)
      (ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ))
    have hadd : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ q + ((0, 0), Multiplicative.toAdd g))
        (ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ)) (magDiffeo p) :=
      (hasFDerivAt_id _).add_const ((0, 0), Multiplicative.toAdd g)
    have heq : (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.2 + Multiplicative.toAdd g)) =
        (fun q : (ℝ × ℝ) × ℝ ↦ q + ((0, 0), Multiplicative.toAdd g)) := by
      funext q; ext <;> simp
    rw [heq]; exact hadd.hasMFDerivAt
  have h2 := mfderiv_comp_apply_of_eq p hshift.mdifferentiableAt
    (magDiffeo.contMDiff.mdifferentiable (by simp) _) rfl v
  rw [hshift.mfderiv] at h2
  exact h1.symm.trans h2

/-- A genuine smooth principal connection on the smooth principal `(Multiplicative ℝ)`-bundle over
`ℝ × ℝ` with connection 1-form `ω = x dy + dt`, whose curvature is `Ω = dx ∧ dy ≠ 0`. -/
def magneticPrincipalConnection :
    PrincipalConnection 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Multiplicative ℝ)
      (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) where
  form := magneticConnForm
  apply_fundamental p X := by
    rw [magneticConnForm_apply]
    have hfund := TauCeti.PrincipalBundle.mfderiv_diffeomorphProd_rightFundamentalVectorField
      (IB := 𝓘(ℝ, ℝ × ℝ)) (IG := 𝓘(ℝ, ℝ)) (n := ∞) (by simp) p X
    change mfderiv MagModel MagModel magDiffeo p
        (rightFundamentalVectorField MagModel X p) =
      ((0 : ℝ × ℝ), mulInvariantVectorField (I := 𝓘(ℝ, ℝ)) X (magDiffeo p).2) at hfund
    rw [hfund]
    have hinv : (show ℝ from mulInvariantVectorField (I := 𝓘(ℝ, ℝ)) X (magDiffeo p).2) =
        (show ℝ from X) := by
      let c : ℝ := Multiplicative.toAdd (magDiffeo p).2
      have hadd : HasFDerivAt (fun h : ℝ ↦ c + h) (ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) :=
        (hasFDerivAt_id (0 : ℝ)).const_add c
      have hm : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h : ℝ ↦ c + h) (0 : ℝ)
          (ContinuousLinearMap.id ℝ ℝ) := hadd.hasMFDerivAt
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h : ℝ ↦ c + h) (0 : ℝ) (show ℝ from X) =
        (show ℝ from X)
      rw [hm.mfderiv]; rfl
    change (magDiffeo p).1.1 * (0 : ℝ) +
      (show ℝ from mulInvariantVectorField (I := 𝓘(ℝ, ℝ)) X (magDiffeo p).2) = (show ℝ from X)
    rw [hinv, mul_zero, zero_add]
  equivariant g p v := by
    have hadj : ∀ (y : GroupLieAlgebra 𝓘(ℝ, ℝ) (Multiplicative ℝ)),
        Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, ℝ)) g⁻¹ y = y := by
      intro y
      rw [Lie.adjointContinuousLinearMap_apply]
      have hconj : (Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ)) (n := 1) g⁻¹ :
          Multiplicative ℝ → Multiplicative ℝ) = id :=
        funext fun x ↦ by simp [Lie.conjDiffeomorph_apply, mul_comm]
      rw [hconj, mfderiv_id]; rfl
    have hbase : (magDiffeo (op g • p)).1 = (magDiffeo p).1 := by
      obtain ⟨⟨b, u⟩, rfl⟩ :=
        (ManifoldTotalSpace.homeomorph (Multiplicative ℝ)
          (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ))).surjective p
      simp [magDiffeo, ManifoldTotalSpace.smul_homeomorph]
    refine (Eq.trans ?_ (hadj (show GroupLieAlgebra 𝓘(ℝ, ℝ) (Multiplicative ℝ) from
      magneticConnForm.1 p ![v])).symm)
    change magneticConnForm.1 (op g • p)
        ![mfderiv MagModel MagModel (fun y : MagTotal ↦ op g • y) p v] =
      magneticConnForm.1 p ![v]
    rw [magneticConnForm_apply, magneticConnForm_apply, mfderiv_diffeo_op_smul, hbase]

/-- **Non-flatness witness for `PrincipalConnection`**:
`magneticPrincipalConnection` on the genuine smooth principal `(Multiplicative ℝ)`-bundle over
`ℝ × ℝ` has nonzero curvature `Ω_p((1, 0), (0, 1)) = 1 ≠ 0` at `p = ((0, 0), 1)`. -/
theorem magneticPrincipalConnection_nonflat :
    let p₀ : ManifoldTotalSpace (Multiplicative ℝ)
        (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) :=
      ManifoldTotalSpace.homeomorph (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ))
        ⟨((0 : ℝ), (0 : ℝ)), (1 : Multiplicative ℝ)⟩
    let v₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ)
        (principalProj (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) p₀) :=
      ((1 : ℝ), (0 : ℝ))
    let v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ)
        (principalProj (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) p₀) :=
      ((0 : ℝ), (1 : ℝ))
    (show ℝ from magneticPrincipalConnection.curvatureHor p₀ v₁ v₂) = 1 ∧
      magneticPrincipalConnection.curvatureHor p₀ v₁ v₂ ≠ 0 := by
  intro p₀ e₁ e₂
  have hcurv : (show ℝ from magneticPrincipalConnection.curvatureHor p₀ e₁ e₂) = 1 := by
    have hstep : magneticPrincipalConnection.curvatureHor p₀ e₁ e₂ =
        (magneticPrincipalConnection.curvature p₀)
          ![magneticPrincipalConnection.horizontalLift p₀ e₁,
            magneticPrincipalConnection.horizontalLift p₀ e₂] :=
      PrincipalConnection.curvatureHor_apply magneticPrincipalConnection p₀ e₁ e₂
    have hcurv_eq : (show ℝ from magneticPrincipalConnection.curvatureHor p₀ e₁ e₂) =
        (show ℝ from (magneticPrincipalConnection.curvature p₀)
          ![magneticPrincipalConnection.horizontalLift p₀ e₁,
            magneticPrincipalConnection.horizontalLift p₀ e₂]) :=
      congrArg (fun x : GroupLieAlgebra 𝓘(ℝ, ℝ) (Multiplicative ℝ) ↦ (show ℝ from x)) hstep
    rw [hcurv_eq, PrincipalConnection.curvature_apply_pair,
      PrincipalConnection.horizontalProj_horizontalLift,
      PrincipalConnection.horizontalProj_horizontalLift]
    set v₁ := magneticPrincipalConnection.horizontalLift p₀ e₁
    set v₂ := magneticPrincipalConnection.horizontalLift p₀ e₂
    have hproj_eq : principalProj (Multiplicative ℝ)
        (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) = Prod.fst ∘ magDiffeo := by
      funext x
      obtain ⟨⟨b, u⟩, rfl⟩ :=
        (ManifoldTotalSpace.homeomorph (Multiplicative ℝ)
          (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ))).surjective x
      simp [magDiffeo]
    have hbase_v (w : TangentSpace 𝓘(ℝ, ℝ × ℝ)
        (principalProj (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) p₀)) :
        (mfderiv MagModel MagModel magDiffeo p₀
          (magneticPrincipalConnection.horizontalLift p₀ w)).1 = w := by
      have hpr := magneticPrincipalConnection.mfderiv_principalProj_horizontalLift p₀ w
      rw [hproj_eq] at hpr
      have hc := mfderiv_comp_apply_of_eq p₀
        (mdifferentiable_fst (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ)) (magDiffeo p₀))
        (magDiffeo.contMDiff.mdifferentiable (by simp) _) rfl
        (magneticPrincipalConnection.horizontalLift p₀ w)
      rw [mfderiv_fst] at hc
      exact hc.symm.trans hpr
    have hX_deriv (v : TangentSpace MagModel p₀) :
        mvfderiv MagModel (fun q ↦ magCoordX q) p₀ v =
          (mfderiv MagModel MagModel magDiffeo p₀ v).1.1 := by
      rw [mvfderiv_apply_eq_mfderiv_apply]; exact mfderiv_magCoordX p₀ v
    have hY_apply (v : TangentSpace MagModel p₀) :
        (SmoothForm.mpullback magCoordY magCoordY.contMDiff SmoothForm.realLineCoordForm).1 p₀
          ![v] = (mfderiv MagModel MagModel magDiffeo p₀ v).1.2 := by
      rw [SmoothForm.mpullback_apply, SmoothForm.realLineCoordForm_apply, Matrix.cons_val_zero]
      exact mfderiv_magCoordY p₀ v
    have hclosed (f : C^∞⟮MagModel, MagTotal; 𝓘(ℝ, ℝ), ℝ⟯) :
        mextDeriv (SmoothForm.mpullback f f.contMDiff SmoothForm.realLineCoordForm).1 = 0 := by
      rw [SmoothForm.coe_mpullback]
      exact TauCeti.IsSmoothForm.mextDeriv_mpullback_eq_zero
        (SmoothForm.realLineCoordForm.isSmoothForm.of_le (by simp))
        (TauCeti.mextDeriv_eq_zero_of_finrank_le (by simp) _) (f.contMDiff.of_le (by simp))
    let α₁ : SmoothForm MagModel MagTotal ℝ 1 :=
      SmoothForm.funSMulₗ magCoordX
        (SmoothForm.mpullback magCoordY magCoordY.contMDiff SmoothForm.realLineCoordForm)
    let α₂ : SmoothForm MagModel MagTotal ℝ 1 :=
      SmoothForm.mpullback magCoordT magCoordT.contMDiff SmoothForm.realLineCoordForm
    change mextDeriv (α₁ + α₂).1 p₀ ![v₁, v₂] = 1
    have hd_add : mextDeriv (α₁ + α₂).1 p₀ = mextDeriv α₁.1 p₀ + mextDeriv α₂.1 p₀ := by
      rw [← mextDerivₗ_apply, map_add, SmoothForm.add_toRoughForm, Pi.add_apply,
        mextDerivₗ_apply, mextDerivₗ_apply]
    rw [hd_add, ContinuousAlternatingMap.add_apply, hclosed magCoordT, Pi.zero_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, add_zero]
    have hα₁ : α₁.1 = fun q ↦ magCoordX q •
        (SmoothForm.mpullback magCoordY magCoordY.contMDiff SmoothForm.realLineCoordForm).1 q :=
      SmoothForm.coe_funSMulₗ magCoordX _
    have hd_smul := TauCeti.mextDeriv_fun_smul_apply
      (f := fun q ↦ magCoordX q)
      (α := (SmoothForm.mpullback magCoordY magCoordY.contMDiff SmoothForm.realLineCoordForm).1)
      (magCoordX.contMDiff.mdifferentiable (by simp) p₀)
      ((SmoothForm.mpullback magCoordY magCoordY.contMDiff
        SmoothForm.realLineCoordForm).mdifferentiableAt p₀) v₁ v₂
    rw [hα₁, hd_smul, hclosed magCoordY, Pi.zero_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, mul_zero, add_zero, hX_deriv, hX_deriv, hY_apply, hY_apply]
    have hv1 : (mfderiv MagModel MagModel magDiffeo p₀ v₁).1 = ((1 : ℝ), (0 : ℝ)) := hbase_v e₁
    have hv2 : (mfderiv MagModel MagModel magDiffeo p₀ v₂).1 = ((0 : ℝ), (1 : ℝ)) := hbase_v e₂
    rw [hv1, hv2]; norm_num
  refine ⟨hcurv, ?_⟩
  intro hzero
  have h0 : (show ℝ from magneticPrincipalConnection.curvatureHor p₀ e₁ e₂) = 0 :=
    congrArg (fun x : GroupLieAlgebra 𝓘(ℝ, ℝ) (Multiplicative ℝ) ↦ (show ℝ from x)) hzero
  have h10 : (1 : ℝ) = 0 := hcurv.symm.trans h0
  norm_num at h10

end NonFlatPrincipalConnectionWitness

end Papers.arxiv_2401_01700
