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

public import Papers.arxiv_2401_01700.AtiyahTulczyjewTriple
public import Papers.arxiv_2401_01700.SphereGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Frame Bundle of the 2-Sphere: Trivialized Triple, Rigid-Body Dynamics, Reduction, and Errata

Formalizes Sections 4.13–4.14 and 5.10–5.11 (`main.tex` lines 731–734, 811–878, and 1196–1243) of
Grabowska–Korzeb–Krawczyk, *Tulczyjew triple on the Atiyah algebroid with connection*
(`arXiv:2401.01700v1`), together with public counterexample theorems for Errata #1, #2, #5, and #6
(complementing Errata #3 and #4 in `SphereGeometry.lean`), under standard Lean axioms:

* **§4.13 (`main.tex` L731–734, L817–853)**: Curve and homotopy realizations of `TS²` and `T(TS²)`,
  the sphere canonical flip `κ_{S²}(n⃗, v⃗, w⃗, u⃗) = (n⃗, w⃗, v⃗, u⃗)`, classical sphere Tulczyjew
  maps `α_{S²}`, `β_{S²}`, `γ_{TS²}`, frame-bundle trivialized flip `κ̃_{P_{S²}}`, dual curvature
  core `a ⟨v⃗ × n⃗ | pr_3(·)⟩`, `α̃_{P_{S²}}`, repaired `β̃_{P_{S²}}`, and
  `erratum5_sphere_beta_swap_counterexample`.
* **§4.14 (`main.tex` L855–877)**: Axially symmetric rigid-body Lagrangian `L`, curve-derivative
  evaluation of `dL`, unreduced dynamics `𝒟̃`, and equivalence with the Euler–Lagrange equations
  `\eqref{eq:E-L_frame}` (`I_⊥ v̇ = c n⃗ - I_{ax} r (v⃗ × n⃗)`, `I_{ax} ṙ = 0`).
* **§§5.10–5.11 (`main.tex` L1196–1243)**: Abelian `SO(2)` orbit projections `μ_{TA(P_{S²})}` and
  `μ_{TA^*(P_{S²})}`, reduced canonical flip relation `κ̃_{A(P_{S²})}`, reduced Tulczyjew map
  `ε̃_{A(P_{S²})}`, repaired reduced symplectic map `η̃_{A(P_{S²})}` +
  `erratum6_sphere_eta_sign_counterexample`, `SO(2)`-invariance of `L`, reduced Lagrangian `l`, and
  reduced dynamics `d̃ = ε̃_{A(P_{S²})} ∘ dl`.
* **Errata #1 & #2 Counterexamples (`main.tex` L312/L435 and L683)**: Public counterexample
  theorems `erratum1_curvature_bracket_counterexample` and
  `erratum2_hamiltonian_dynamics_counterexample` on the smooth non-flat
  `magneticPrincipalConnection`.
-/

public section

noncomputable section

open Bundle Filter Manifold Matrix MulOpposite Set TauCeti VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2401_01700

/-! ### Section 1: Ambient tangent/iterated bundles of `S²`, curves, homotopy, and `κ_{S²}` -/

/-- Ambient unit vector `n⃗ ∈ ℝ³` of a point `n ∈ S²`. -/
@[expose] def sphereBaseVec (n : SphereTwo) : Fin 3 → ℝ :=
  WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3))

@[simp]
theorem sphereBaseVec_specialOrthogonalSphereMap (p : SphereFrameBundle) :
    sphereBaseVec (TauCeti.specialOrthogonalSphereMap 2 p) =
      (p : Matrix (Fin 3) (Fin 3) ℝ).col 0 := by
  rw [sphereBaseVec, TauCeti.coe_specialOrthogonalSphereMap, WithLp.ofLp_toLp]

theorem sphereBaseVec_proj (p : SphereFrameBundle) :
    sphereBaseVec (sphereFrameProj p) = sphereFrameBaseVec p := by
  rw [sphereFrameProj_apply, sphereBaseVec_specialOrthogonalSphereMap, sphereFrameBaseVec_apply]

theorem sphereFrameProj_surjective : Function.Surjective sphereFrameProj := by
  intro n
  obtain ⟨p, hp⟩ := TauCeti.surjective_specialOrthogonalSphereMap (n := 2) n
  exact ⟨p, (sphereFrameProj_apply p).trans hp⟩

theorem sphereBaseVec_dot_self (n : SphereTwo) : sphereBaseVec n ⬝ᵥ sphereBaseVec n = 1 := by
  obtain ⟨p, rfl⟩ := sphereFrameProj_surjective n
  rw [sphereBaseVec_proj]
  exact sphereFrameBaseVec_dot_self p

theorem so3_mulVec_dot (g : SphereFrameBundle) (u v : Fin 3 → ℝ) :
    ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) ⬝ᵥ ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = u ⬝ᵥ v := by
  have hmem : (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simpa [Matrix.mem_orthogonalGroup_iff'] using g.2.1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hmem,
    Matrix.one_mulVec]

theorem so3Exp_mulVec_self (t : ℝ) (n : SphereTwo) :
    (so3Exp (t • sphereBaseVec n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereBaseVec n =
      sphereBaseVec n := by
  obtain ⟨p, rfl⟩ := sphereFrameProj_surjective n
  rw [sphereBaseVec_proj, ← axisRotation_so2Exp p t]
  exact axisRotation_fixes_axis p (so2Exp t)

/-- Coordinate derivative of `t ↦ exp(t X) v⃗` at `t = 0` is `(x⃗ × v⃗)_i`
(`main.tex` L722, L731). -/
theorem hasDerivAt_so3Exp_mulVec_coord (x v : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ ((so3Exp (t • x) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) i)
      ((x ⨯₃ v) i) 0 := by
  have hterm (k : Fin 3) :
      HasDerivAt
        (fun t : ℝ ↦ (so3Exp (t • x) : Matrix (Fin 3) (Fin 3) ℝ) i k * v k)
        (((hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ) i k) * v k) 0 := by
    have h0 := hasDerivAt_so3Exp_mul_entry x 1 i k
    simp only [mul_one, OneMemClass.coe_one] at h0
    exact h0.mul_const (v k)
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k : Fin 3, (so3Exp (t • x) : Matrix (Fin 3) (Fin 3) ℝ) i k * v k)
      (((hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) i) 0 := by
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  have hcross : ((hatEquiv x : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) i = (x ⨯₃ v) i := by
    rw [TauCeti.coe_soThreeEquiv, TauCeti.crossProductMatrix_mulVec]
  rwa [hcross] at hsum

/-- Ambient tangent bundle `TS² = {(n⃗, v⃗) ∈ S² × ℝ³ | ⟨n⃗ | v⃗⟩ = 0}` (`main.tex` L731). -/
@[ext]
structure SphereTangent where
  /-- Base point `n⃗ ∈ S²`. -/
  n : SphereTwo
  /-- Ambient velocity `v⃗ ∈ ℝ³`. -/
  v : Fin 3 → ℝ
  /-- Tangency condition `⟨n⃗ | v⃗⟩ = 0`. -/
  orth_v : sphereBaseVec n ⬝ᵥ v = 0

/-- Every `(n⃗, v⃗) ∈ TS²` is represented by `t ↦ exp(t X) n⃗` with `X n⃗ = x⃗ × n⃗ = v⃗`
(`main.tex` L731). -/
theorem exists_so3Exp_curve_for_sphereTangent (V : SphereTangent) :
    ∃ x : Fin 3 → ℝ,
      x ⨯₃ sphereBaseVec V.n = V.v ∧
      ∀ i : Fin 3,
        HasDerivAt
          (fun t : ℝ ↦ ((so3Exp (t • x) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereBaseVec V.n) i)
          (V.v i) 0 := by
  refine ⟨sphereBaseVec V.n ⨯₃ V.v, ?_, fun i ↦ ?_⟩
  · rw [cross_cross_eq_smul_sub_smul, sphereBaseVec_dot_self, dotProduct_comm V.v _, V.orth_v,
      one_smul, zero_smul, sub_zero]
  · have hd := hasDerivAt_so3Exp_mulVec_coord (sphereBaseVec V.n ⨯₃ V.v) (sphereBaseVec V.n) i
    have hx : (sphereBaseVec V.n ⨯₃ V.v) ⨯₃ sphereBaseVec V.n = V.v := by
      rw [cross_cross_eq_smul_sub_smul, sphereBaseVec_dot_self, dotProduct_comm V.v _, V.orth_v,
        one_smul, zero_smul, sub_zero]
    rwa [hx] at hd

/-- Ambient double tangent bundle
`T(TS²) = {(n⃗, v⃗, w⃗, u⃗) ∈ S² × (ℝ³)³ | ⟨n⃗ | v⃗⟩ = 0, ⟨n⃗ | w⃗⟩ = 0, ⟨n⃗ | u⃗⟩ + ⟨v⃗ | w⃗⟩ = 0}`
(`main.tex` L731–733, L823). -/
@[ext]
structure SphereDoubleTangent where
  /-- Base point `n⃗ ∈ S²`. -/
  n : SphereTwo
  /-- Primary tangent vector `v⃗ ∈ T_{n⃗} S²` (`τ_{TS²}(V) = (n⃗, v⃗)`). -/
  v : Fin 3 → ℝ
  /-- Secondary tangent vector `w⃗ ∈ T_{n⃗} S²` (`Tτ_{S²}(V) = (n⃗, w⃗)`). -/
  w : Fin 3 → ℝ
  /-- Second-order velocity vector `u⃗ ∈ ℝ³`. -/
  u : Fin 3 → ℝ
  /-- Primary tangency `⟨n⃗ | v⃗⟩ = 0`. -/
  orth_v : sphereBaseVec n ⬝ᵥ v = 0
  /-- Secondary tangency `⟨n⃗ | w⃗⟩ = 0`. -/
  orth_w : sphereBaseVec n ⬝ᵥ w = 0
  /-- Second-order tangency `⟨n⃗ | u⃗⟩ + ⟨v⃗ | w⃗⟩ = 0`. -/
  orth_u : sphereBaseVec n ⬝ᵥ u + v ⬝ᵥ w = 0

/-- Curve velocity formula for `t ↦ (exp(t Y) n⃗, (1 + y t) exp(t Y) exp(t x N) v⃗)` in `TS²`
(`main.tex` L731–732): its derivative at `t = 0` is `(Y n⃗, (Y + x N + y) v⃗)`. -/
theorem hasDerivAt_sphereDoubleTangent_curve (n : SphereTwo) {v : Fin 3 → ℝ}
    (hv : sphereBaseVec n ⬝ᵥ v = 0) (y_vec : Fin 3 → ℝ) (x_sc y_sc : ℝ) :
    let w := y_vec ⨯₃ sphereBaseVec n
    let u := y_vec ⨯₃ v + x_sc • (sphereBaseVec n ⨯₃ v) + y_sc • v
    (sphereBaseVec n ⬝ᵥ w = 0 ∧ sphereBaseVec n ⬝ᵥ u + v ⬝ᵥ w = 0) ∧
    (∀ i : Fin 3,
      HasDerivAt
        (fun t : ℝ ↦ ((so3Exp (t • y_vec) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereBaseVec n) i)
        (w i) 0) ∧
    (∀ i : Fin 3,
      HasDerivAt
        (fun t : ℝ ↦ ((1 + y_sc * t) •
          ((so3Exp (t • y_vec) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            ((so3Exp ((t * x_sc) • sphereBaseVec n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v))) i)
        (u i) 0) := by
  intro w u
  refine ⟨⟨dot_cross_self y_vec (sphereBaseVec n), ?_⟩,
    fun i ↦ hasDerivAt_so3Exp_mulVec_coord y_vec (sphereBaseVec n) i, fun i ↦ ?_⟩
  · dsimp only [w, u]
    simp only [dotProduct_add, dotProduct_smul, dot_self_cross, hv, smul_eq_mul, mul_zero,
      add_zero]
    rw [triple_product_permutation (sphereBaseVec n), triple_product_permutation v,
      ← cross_anticomm (sphereBaseVec n) v, dotProduct_neg, neg_add_cancel]
  · have hrot_v (k : Fin 3) :
        HasDerivAt
          (fun t : ℝ ↦ ((so3Exp ((t * x_sc) • sphereBaseVec n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) k)
          ((x_sc • (sphereBaseVec n ⨯₃ v)) k) 0 := by
      have h0 := hasDerivAt_so3Exp_mulVec_coord (x_sc • sphereBaseVec n) v k
      have hfun : (fun t : ℝ ↦
            ((so3Exp ((t * x_sc) • sphereBaseVec n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) k) =
          (fun t : ℝ ↦
            ((so3Exp (t • (x_sc • sphereBaseVec n)) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) k) := by
        funext t; rw [smul_smul]
      rw [hfun]
      simpa only [map_smul, LinearMap.smul_apply] using h0
    have hprod_term (k : Fin 3) :
        HasDerivAt
          (fun t : ℝ ↦ (so3Exp (t • y_vec) : Matrix (Fin 3) (Fin 3) ℝ) i k *
            ((so3Exp ((t * x_sc) • sphereBaseVec n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) k)
          (((hatEquiv y_vec : Matrix (Fin 3) (Fin 3) ℝ) i k) * v k +
            (1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (x_sc • (sphereBaseVec n ⨯₃ v)) k) 0 := by
      have hA := hasDerivAt_so3Exp_mul_entry y_vec 1 i k
      simp only [mul_one, OneMemClass.coe_one] at hA
      have hB := hrot_v k
      have hB0 : ((so3Exp (((0 : ℝ) * x_sc) • sphereBaseVec n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) k =
          v k := by simp
      have hA0 : (so3Exp ((0 : ℝ) • y_vec) : Matrix (Fin 3) (Fin 3) ℝ) i k =
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i k := by simp
      have hm := hA.fun_mul hB
      rwa [hB0, hA0] at hm
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hprod_term k
    have hsum_val :
        (∑ k : Fin 3, (((hatEquiv y_vec : Matrix (Fin 3) (Fin 3) ℝ) i k) * v k +
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (x_sc • (sphereBaseVec n ⨯₃ v)) k)) =
        (y_vec ⨯₃ v) i + (x_sc • (sphereBaseVec n ⨯₃ v)) i := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ k : Fin 3, ((hatEquiv y_vec : Matrix (Fin 3) (Fin 3) ℝ) i k) * v k) =
          (y_vec ⨯₃ v) i := by
        change ((hatEquiv y_vec : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) i = (y_vec ⨯₃ v) i
        rw [TauCeti.coe_soThreeEquiv, TauCeti.crossProductMatrix_mulVec]
      have h2 : (∑ k : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) i k *
            (x_sc • (sphereBaseVec n ⨯₃ v)) k) =
          (x_sc • (sphereBaseVec n ⨯₃ v)) i := by
        change ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (x_sc • (sphereBaseVec n ⨯₃ v))) i = _
        rw [Matrix.one_mulVec]
      rw [h1, h2]
    rw [hsum_val] at hsum
    have hsc : HasDerivAt (fun t : ℝ ↦ 1 + y_sc * t) y_sc 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul y_sc).const_add 1
    have htot := hsc.fun_mul hsum
    have hsum0 : (∑ k : Fin 3, (so3Exp ((0 : ℝ) • y_vec) : Matrix (Fin 3) (Fin 3) ℝ) i k *
        ((so3Exp (((0 : ℝ) * x_sc) • sphereBaseVec n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) k) =
        v i := by
      simp only [zero_smul, zero_mul, so3Exp_zero, OneMemClass.coe_one, Matrix.one_mulVec]
      exact congrFun (Matrix.one_mulVec v) i
    rw [hsum0] at htot
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    · dsimp only [u]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Homotopy realization `h(s, t) = exp(s Y) exp(s x N) exp(t (1 + y s) X) n⃗` (`main.tex` L732):
for `X n⃗ = v⃗` and `Y n⃗ = w⃗`, `d/dt|_{t=0} h(s, t)` equals `(1 + y s) exp(s Y) exp(s x N) v⃗`
while `h(s, 0) = exp(s Y) n⃗` has `s`-velocity `w⃗` at `s = 0`. -/
theorem hasDerivAt_sphereDoubleTangent_homotopy (n : SphereTwo)
    (x_vec y_vec : Fin 3 → ℝ) (x_sc y_sc : ℝ) :
    let v := x_vec ⨯₃ sphereBaseVec n
    let w := y_vec ⨯₃ sphereBaseVec n
    let h : ℝ → ℝ → (Fin 3 → ℝ) := fun s t ↦
      ((so3Exp (s • y_vec) * so3Exp ((s * x_sc) • sphereBaseVec n) *
        so3Exp ((t * (1 + y_sc * s)) • x_vec) : SphereFrameBundle) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        sphereBaseVec n
    (∀ (s : ℝ) (i : Fin 3),
      HasDerivAt (fun t : ℝ ↦ h s t i)
        (((1 + y_sc * s) •
          ((so3Exp (s • y_vec) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            ((so3Exp ((s * x_sc) • sphereBaseVec n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v))) i) 0) ∧
    (∀ i : Fin 3, HasDerivAt (fun s : ℝ ↦ h s 0 i) (w i) 0) := by
  intro v w h
  refine ⟨fun s i ↦ ?_, fun i ↦ ?_⟩
  · let M : Matrix (Fin 3) (Fin 3) ℝ :=
      (so3Exp (s • y_vec) * so3Exp ((s * x_sc) • sphereBaseVec n) : SphereFrameBundle)
    have hfun : (fun t : ℝ ↦ h s t i) =
        fun t : ℝ ↦ ∑ k : Fin 3, M i k *
          ((so3Exp (t • ((1 + y_sc * s) • x_vec)) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            sphereBaseVec n) k := by
      funext t
      have hsm : (t * (1 + y_sc * s)) • x_vec = t • ((1 + y_sc * s) • x_vec) := by
        rw [smul_smul]
      dsimp only [h, M]
      rw [hsm, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      rfl
    rw [hfun]
    have hterm (k : Fin 3) :
        HasDerivAt
          (fun t : ℝ ↦ M i k *
            ((so3Exp (t • ((1 + y_sc * s) • x_vec)) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              sphereBaseVec n) k)
          (M i k * (((1 + y_sc * s) • x_vec) ⨯₃ sphereBaseVec n) k) 0 :=
      (hasDerivAt_so3Exp_mulVec_coord ((1 + y_sc * s) • x_vec) (sphereBaseVec n) k).const_mul
        (M i k)
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    refine hsum.congr_deriv ?_
    change (M *ᵥ (((1 + y_sc * s) • x_vec) ⨯₃ sphereBaseVec n)) i = _
    rw [map_smul, LinearMap.smul_apply, Matrix.mulVec_smul]
    dsimp only [M, v]
    rw [Submonoid.coe_mul, Matrix.mulVec_mulVec]
  · have h0 : (fun s : ℝ ↦ h s 0 i) =
        fun s : ℝ ↦ ((so3Exp (s • y_vec) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereBaseVec n) i := by
      funext s
      dsimp only [h]
      rw [zero_mul, zero_smul, so3Exp_zero, mul_one, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
        so3Exp_mulVec_self]
    rw [h0]
    exact hasDerivAt_so3Exp_mulVec_coord y_vec (sphereBaseVec n) i

/-- Canonical flip `κ_{S²}(n⃗, v⃗, w⃗, u⃗) = (n⃗, w⃗, v⃗, u⃗)` on `T(TS²)` (`main.tex` L733). -/
@[expose] def sphereCanonicalFlip (V : SphereDoubleTangent) : SphereDoubleTangent where
  n := V.n
  v := V.w
  w := V.v
  u := V.u
  orth_v := V.orth_w
  orth_w := V.orth_v
  orth_u := by rw [dotProduct_comm V.w V.v]; exact V.orth_u

@[simp]
theorem sphereCanonicalFlip_involutive (V : SphereDoubleTangent) :
    sphereCanonicalFlip (sphereCanonicalFlip V) = V := by
  cases V; rfl

/-! ### Section 2: Classical sphere Tulczyjew maps and frame-bundle triple (§4.13) -/

/-- Ambient representative `(n⃗, α⃗, v⃗, β⃗)` of an element `Φ ∈ T(T^*S²)` with
`Tπ_{S²}(Φ) = (n⃗, v⃗)` (`main.tex` L843, L869). -/
@[ext]
structure SphereTangentCotangent where
  /-- Base point `n⃗ ∈ S²`. -/
  n : SphereTwo
  /-- Base covector representative `α⃗ ∈ ℝ³`. -/
  α : Fin 3 → ℝ
  /-- Base tangent velocity `v⃗ ∈ T_{n⃗} S²`. -/
  v : Fin 3 → ℝ
  /-- Covector velocity `β⃗ ∈ ℝ³`. -/
  β : Fin 3 → ℝ
  /-- Tangency `⟨n⃗ | v⃗⟩ = 0`. -/
  orth_v : sphereBaseVec n ⬝ᵥ v = 0

/-- Ambient representative `(n⃗, v⃗, γ⃗, δ⃗)` of an element `Ψ ∈ T^*(TS²)` over `(n⃗, v⃗) ∈ TS²`
(`main.tex` L839, L867). -/
@[ext]
structure SphereCotangentTangent where
  /-- Base point `n⃗ ∈ S²`. -/
  n : SphereTwo
  /-- Base tangent vector `v⃗ ∈ T_{n⃗} S²`. -/
  v : Fin 3 → ℝ
  /-- Base-direction covector component `γ⃗ ∈ ℝ³` (pairing with `w⃗ = pr_3(V)`). -/
  γ : Fin 3 → ℝ
  /-- Fiber-direction covector component `δ⃗ ∈ ℝ³` (pairing with `u⃗`). -/
  δ : Fin 3 → ℝ
  /-- Tangency `⟨n⃗ | v⃗⟩ = 0`. -/
  orth_v : sphereBaseVec n ⬝ᵥ v = 0

/-- Ambient representative `(n⃗, α⃗, ξ⃗, η⃗)` of an element `Θ ∈ T^*(T^*S²)` with
`ξ_{TS²}(Θ) = (n⃗, η⃗)` (`main.tex` L1228). -/
@[ext]
structure SphereDoubleCotangent where
  /-- Base point `n⃗ ∈ S²`. -/
  n : SphereTwo
  /-- Base covector representative `α⃗ ∈ ℝ³`. -/
  α : Fin 3 → ℝ
  /-- Base-direction covector component `ξ⃗ ∈ ℝ³`. -/
  ξ : Fin 3 → ℝ
  /-- Secondary base tangent vector `η⃗ ∈ T_{n⃗} S²` (`ξ_{TS²}(Θ) = (n⃗, η⃗)`). -/
  η : Fin 3 → ℝ
  /-- Tangency `⟨n⃗ | η⃗⟩ = 0`. -/
  orth_eta : sphereBaseVec n ⬝ᵥ η = 0

/-- Core addition `Φ ˙+ μ⃗` on `SphereTangentCotangent`. -/
@[expose] def SphereTangentCotangent.coreAdd (Φ : SphereTangentCotangent) (μ : Fin 3 → ℝ) :
    SphereTangentCotangent :=
  ⟨Φ.n, Φ.α, Φ.v, Φ.β + μ, Φ.orth_v⟩

/-- Core subtraction `Φ ˙- μ⃗` on `SphereTangentCotangent`. -/
@[expose] def SphereTangentCotangent.coreSub (Φ : SphereTangentCotangent) (μ : Fin 3 → ℝ) :
    SphereTangentCotangent :=
  ⟨Φ.n, Φ.α, Φ.v, Φ.β - μ, Φ.orth_v⟩

/-- Core addition `Ψ ˙+ μ⃗` on `SphereCotangentTangent` (`main.tex` L839, L847). -/
@[expose] def SphereCotangentTangent.coreAdd (Ψ : SphereCotangentTangent) (μ : Fin 3 → ℝ) :
    SphereCotangentTangent :=
  ⟨Ψ.n, Ψ.v, Ψ.γ + μ, Ψ.δ, Ψ.orth_v⟩

/-- Core subtraction `Ψ ˙- μ⃗` on `SphereCotangentTangent`. -/
@[expose] def SphereCotangentTangent.coreSub (Ψ : SphereCotangentTangent) (μ : Fin 3 → ℝ) :
    SphereCotangentTangent :=
  ⟨Ψ.n, Ψ.v, Ψ.γ - μ, Ψ.δ, Ψ.orth_v⟩

/-- Core addition `Θ ˙+ μ⃗` on `SphereDoubleCotangent`. -/
@[expose] def SphereDoubleCotangent.coreAdd (Θ : SphereDoubleCotangent) (μ : Fin 3 → ℝ) :
    SphereDoubleCotangent :=
  ⟨Θ.n, Θ.α, Θ.ξ + μ, Θ.η, Θ.orth_eta⟩

/-- Core subtraction `Θ ˙- μ⃗` on `SphereDoubleCotangent` (`main.tex` L851). -/
@[expose] def SphereDoubleCotangent.coreSub (Θ : SphereDoubleCotangent) (μ : Fin 3 → ℝ) :
    SphereDoubleCotangent :=
  ⟨Θ.n, Θ.α, Θ.ξ - μ, Θ.η, Θ.orth_eta⟩

/-- Classical Tulczyjew map `α_{S²}(n⃗, α⃗, v⃗, β⃗) = (n⃗, v⃗, β⃗, α⃗)` (`main.tex` L847, L869). -/
@[expose] def sphereAlpha (Φ : SphereTangentCotangent) : SphereCotangentTangent :=
  ⟨Φ.n, Φ.v, Φ.β, Φ.α, Φ.orth_v⟩

/-- Inverse `α_{S²}⁻¹(n⃗, v⃗, γ⃗, δ⃗) = (n⃗, δ⃗, v⃗, γ⃗)` (`main.tex` L1223, L1240). -/
@[expose] def sphereAlphaInv (Ψ : SphereCotangentTangent) : SphereTangentCotangent :=
  ⟨Ψ.n, Ψ.δ, Ψ.v, Ψ.γ, Ψ.orth_v⟩

/-- Classical symplectic map `β_{S²}(n⃗, α⃗, v⃗, β⃗) = (n⃗, α⃗, -β⃗, v⃗)` (`main.tex` L851). -/
@[expose] def sphereBeta (Φ : SphereTangentCotangent) : SphereDoubleCotangent :=
  ⟨Φ.n, Φ.α, -Φ.β, Φ.v, Φ.orth_v⟩

/-- Inverse `β_{S²}⁻¹(n⃗, α⃗, ξ⃗, η⃗) = (n⃗, α⃗, η⃗, -ξ⃗)` (`main.tex` L1228). -/
@[expose] def sphereBetaInv (Θ : SphereDoubleCotangent) : SphereTangentCotangent :=
  ⟨Θ.n, Θ.α, Θ.η, -Θ.ξ, Θ.orth_eta⟩

/-- Classical Dufour map `γ_{TS²} = α_{S²} ∘ β_{S²}⁻¹`. -/
@[expose] def sphereDufourGamma (Θ : SphereDoubleCotangent) : SphereCotangentTangent :=
  sphereAlpha (sphereBetaInv Θ)

/-- Inverse Dufour map `γ_{TS²}⁻¹ = β_{S²} ∘ α_{S²}⁻¹`. -/
@[expose] def sphereDufourGammaInv (Ψ : SphereCotangentTangent) : SphereDoubleCotangent :=
  sphereBeta (sphereAlphaInv Ψ)

@[simp]
theorem sphereAlpha_left_inv (Φ : SphereTangentCotangent) :
    sphereAlphaInv (sphereAlpha Φ) = Φ := by cases Φ; rfl

@[simp]
theorem sphereAlpha_right_inv (Ψ : SphereCotangentTangent) :
    sphereAlpha (sphereAlphaInv Ψ) = Ψ := by cases Ψ; rfl

@[simp]
theorem sphereBeta_left_inv (Φ : SphereTangentCotangent) :
    sphereBetaInv (sphereBeta Φ) = Φ := by cases Φ; simp [sphereBeta, sphereBetaInv]

@[simp]
theorem sphereBeta_right_inv (Θ : SphereDoubleCotangent) :
    sphereBeta (sphereBetaInv Θ) = Θ := by cases Θ; simp [sphereBeta, sphereBetaInv]

/-- Defining pairing identity of `α_{S²}` with `κ_{S²}`:
`⟨α_{S²}(Φ), V⟩ = ⟨Φ.β | V.w⟩ + ⟨Φ.α | V.u⟩ = ⟨⟨Φ, κ_{S²}(V)⟩⟩`. -/
theorem sphereAlpha_pairing_flip (Φ : SphereTangentCotangent) (V : SphereDoubleTangent)
    (hn : Φ.n = V.n) (hv : Φ.v = V.v) :
    let Ψ := sphereAlpha Φ
    let U := sphereCanonicalFlip V
    Ψ.γ ⬝ᵥ V.w + Ψ.δ ⬝ᵥ V.u = Φ.β ⬝ᵥ U.v + Φ.α ⬝ᵥ U.u := by
  have _ := hn; have _ := hv; rfl

/-- Annihilator invariance on `T^*(TS²)` (`main.tex` L867): adding `c n⃗` to `γ⃗` does not change
the pairing `⟨γ⃗ | w⃗⟩ + ⟨δ⃗ | u⃗⟩` on any `V ∈ T(TS²)` over `(n⃗, v⃗)`. -/
theorem sphereCotangentTangent_annihilator_pairing (Ψ : SphereCotangentTangent)
    (V : SphereDoubleTangent) (hn : Ψ.n = V.n) (c : ℝ) :
    (Ψ.γ + c • sphereBaseVec Ψ.n) ⬝ᵥ V.w + Ψ.δ ⬝ᵥ V.u = Ψ.γ ⬝ᵥ V.w + Ψ.δ ⬝ᵥ V.u := by
  rw [add_dotProduct, smul_dotProduct, hn, V.orth_w, smul_eq_mul, mul_zero, add_zero]

/-- Trivialized `T(TP_{S²})` carrier `P_{S²} ×_{S²} T(TS²) × ℝ³` (`\eqref{eq:ex_TTP}`,
`main.tex` L818, L823). -/
@[ext]
structure TrivSphereFrameTTP where
  /-- Frame `p ∈ P_{S²}`. -/
  p : SphereFrameBundle
  /-- Iterated sphere tangent vector `V = (n⃗, v⃗, w⃗, u⃗) ∈ T(TS²)`. -/
  V : SphereDoubleTangent
  /-- Fibered-product condition `π_{P_{S²}}(p) = n⃗`. -/
  hp : sphereFrameProj p = V.n
  /-- Primary `so(2) ≃ ℝ` component `x`. -/
  x : ℝ
  /-- Secondary `so(2) ≃ ℝ` component `y`. -/
  y : ℝ
  /-- Core `so(2) ≃ ℝ` component `z`. -/
  z : ℝ

/-- Trivialized canonical flip `κ̃_{P_{S²}}` (`main.tex` L827):
`(p, (n⃗, v⃗, w⃗, u⃗), x, y, z) ↦ (p, (n⃗, w⃗, v⃗, u⃗), y, x, z + ⟨n⃗ | w⃗ × v⃗⟩)`. -/
@[expose] def trivKappaSphereFrame (q : TrivSphereFrameTTP) : TrivSphereFrameTTP where
  p := q.p
  V := sphereCanonicalFlip q.V
  hp := q.hp
  x := q.y
  y := q.x
  z := q.z + (sphereBaseVec q.V.n ⬝ᵥ (q.V.w ⨯₃ q.V.v))

/-- Agreement of `trivKappaSphereFrame` with `\eqref{eq:triv_kapp}` (`main.tex` L461, L827):
its core shift equals `sphereCurvatureHor p v⃗ w⃗ + 0` (since `so(2) ≃ ℝ` is commutative). -/
theorem trivKappaSphereFrame_z_eq_curvatureHor (q : TrivSphereFrameTTP) :
    (trivKappaSphereFrame q).z = q.z + sphereCurvatureHor q.p q.V.v q.V.w := by
  dsimp only [trivKappaSphereFrame]
  rw [sphereCurvatureHor_eq, ← sphereBaseVec_proj, q.hp]

@[simp]
theorem trivKappaSphereFrame_involutive (q : TrivSphereFrameTTP) :
    trivKappaSphereFrame (trivKappaSphereFrame q) = q := by
  rcases q with ⟨p, V, hp, x, y, z⟩
  refine TrivSphereFrameTTP.ext rfl (sphereCanonicalFlip_involutive V) rfl rfl ?_
  dsimp only [trivKappaSphereFrame, sphereCanonicalFlip]
  rw [← cross_anticomm V.w V.v, dotProduct_neg]
  ring

/-- Dual curvature core covector `a (v⃗ × n⃗)` on `S²` (`main.tex` L835–839). -/
@[expose] def sphereDualCurvatureVec (n : SphereTwo) (v : Fin 3 → ℝ) (a : ℝ) : Fin 3 → ℝ :=
  a • (v ⨯₃ sphereBaseVec n)

/-- Pairing identity `main.tex` L835–836:
`⟨a (v⃗ × n⃗) | pr_3(V)⟩ = a Ω_p(v⃗, pr_3(V))`. -/
theorem sphereDualCurvatureVec_pairing (p : SphereFrameBundle) (V : SphereDoubleTangent)
    (hp : sphereFrameProj p = V.n) (a : ℝ) :
    sphereDualCurvatureVec V.n V.v a ⬝ᵥ V.w = a * sphereCurvatureHor p V.v V.w := by
  dsimp only [sphereDualCurvatureVec]
  rw [smul_dotProduct, smul_eq_mul, sphereCurvatureHor_dual_pairing, ← sphereBaseVec_proj, hp]

/-- Trivialized `T(T^*P_{S²})` carrier (`main.tex` L843–847). -/
@[ext]
structure TrivSphereFrameTTStarP where
  /-- Frame `p ∈ P_{S²}`. -/
  p : SphereFrameBundle
  /-- Base element `Φ ∈ T(T^*S²)`. -/
  Φ : SphereTangentCotangent
  /-- Fibered-product condition `π_{P_{S²}}(p) = Φ.n`. -/
  hp : sphereFrameProj p = Φ.n
  /-- Primary `so(2)^* ≃ ℝ` component `a`. -/
  a : ℝ
  /-- Secondary `so(2) ≃ ℝ` component `y`. -/
  y : ℝ
  /-- Core `so(2)^* ≃ ℝ` velocity `b`. -/
  b : ℝ

/-- Trivialized `T^*(TP_{S²})` carrier (`main.tex` L847). -/
@[ext]
structure TrivSphereFrameTStarTP where
  /-- Frame `p ∈ P_{S²}`. -/
  p : SphereFrameBundle
  /-- Base element `Ψ ∈ T^*(TS²)`. -/
  Ψ : SphereCotangentTangent
  /-- Fibered-product condition `π_{P_{S²}}(p) = Ψ.n`. -/
  hp : sphereFrameProj p = Ψ.n
  /-- `so(2) ≃ ℝ` component `y`. -/
  y : ℝ
  /-- First `so(2)^* ≃ ℝ` component `c₁`. -/
  c₁ : ℝ
  /-- Second `so(2)^* ≃ ℝ` component `c₂`. -/
  c₂ : ℝ

/-- Trivialized `T^*(T^*P_{S²})` carrier (`main.tex` L851). -/
@[ext]
structure TrivSphereFrameTStarTStarP where
  /-- Frame `p ∈ P_{S²}`. -/
  p : SphereFrameBundle
  /-- Base element `Θ ∈ T^*(T^*S²)`. -/
  Θ : SphereDoubleCotangent
  /-- Fibered-product condition `π_{P_{S²}}(p) = Θ.n`. -/
  hp : sphereFrameProj p = Θ.n
  /-- Primary `so(2)^* ≃ ℝ` (`π_{T^*P}`-fiber) component `coad₁`. -/
  coad₁ : ℝ
  /-- Secondary `so(2)^* ≃ ℝ` component `coad₂`. -/
  coad₂ : ℝ
  /-- Core `so(2) ≃ ℝ` component `alg`. -/
  alg : ℝ

/-- Trivialized Tulczyjew isomorphism `α̃_{P_{S²}}` (`main.tex` L847):
`(p, Φ, a, y, b) ↦ (p, α_{S²}(Φ) ˙+ a (v⃗ × n⃗), y, b, a)`. -/
@[expose] def trivAlphaSphereFrame (q : TrivSphereFrameTTStarP) : TrivSphereFrameTStarTP where
  p := q.p
  Ψ := (sphereAlpha q.Φ).coreAdd (sphereDualCurvatureVec q.Φ.n q.Φ.v q.a)
  hp := q.hp
  y := q.y
  c₁ := q.b
  c₂ := q.a

/-- Inverse `α̃_{P_{S²}}⁻¹`:
`(p, Ψ, y, c₁, c₂) ↦ (p, α_{S²}⁻¹(Ψ) ˙- c₂ (v⃗ × n⃗), c₂, y, c₁)`. -/
@[expose] def trivAlphaSphereFrameInv (r : TrivSphereFrameTStarTP) : TrivSphereFrameTTStarP where
  p := r.p
  Φ := (sphereAlphaInv r.Ψ).coreSub (sphereDualCurvatureVec r.Ψ.n r.Ψ.v r.c₂)
  hp := r.hp
  a := r.c₂
  y := r.y
  b := r.c₁

@[simp]
theorem trivAlphaSphereFrame_left_inv (q : TrivSphereFrameTTStarP) :
    trivAlphaSphereFrameInv (trivAlphaSphereFrame q) = q := by
  rcases q with ⟨p, ⟨n, α, v, β, hv⟩, hp, a, y, b⟩
  exact TrivSphereFrameTTStarP.ext rfl
    (SphereTangentCotangent.ext rfl rfl rfl (add_sub_cancel_right _ _)) rfl rfl rfl

@[simp]
theorem trivAlphaSphereFrame_right_inv (r : TrivSphereFrameTStarTP) :
    trivAlphaSphereFrame (trivAlphaSphereFrameInv r) = r := by
  rcases r with ⟨p, ⟨n, v, γ, δ, hv⟩, hp, y, c₁, c₂⟩
  exact TrivSphereFrameTStarTP.ext rfl
    (SphereCotangentTangent.ext rfl rfl (sub_add_cancel _ _) rfl) rfl rfl rfl

/-- Defining pairing identity `\eqref{eq:tulczyjew_iso_def}` on `P_{S²}`:
`⟨α̃_{P_{S²}}(q), w⟩ = ⟨⟨q, κ̃_{P_{S²}}(w)⟩⟩`. -/
theorem trivAlphaSphereFrame_pairing (q : TrivSphereFrameTTStarP) (w : TrivSphereFrameTTP)
    (hp : q.p = w.p) (hv : q.Φ.v = w.V.v) (_hy : q.y = w.x) :
    let r := trivAlphaSphereFrame q
    let kw := trivKappaSphereFrame w
    (r.Ψ.γ ⬝ᵥ w.V.w + r.Ψ.δ ⬝ᵥ w.V.u) + r.c₁ * w.y + r.c₂ * w.z =
      (q.Φ.β ⬝ᵥ kw.V.v + q.Φ.α ⬝ᵥ kw.V.u) + q.a * kw.z + q.b * kw.x := by
  have hn : q.Φ.n = w.V.n := q.hp.symm.trans ((congrArg sphereFrameProj hp).trans w.hp)
  dsimp only [trivAlphaSphereFrame, trivKappaSphereFrame, sphereAlpha, sphereCanonicalFlip,
    SphereCotangentTangent.coreAdd]
  rw [add_dotProduct, hn, hv, sphereDualCurvatureVec_pairing w.p w.V w.hp q.a,
    sphereCurvatureHor_eq, ← sphereBaseVec_proj, w.hp]
  ring

/-- Trivialized Dufour isomorphism `γ̃_{TP_{S²}}`
(`\eqref{eq:triv_canonical_iso}`, `main.tex` L638):
`(p, Θ, c₁, c₂, y) ↦ (p, γ_{TS²}(Θ), y, -c₂, c₁)`. -/
@[expose] def trivGammaSphereFrame (r : TrivSphereFrameTStarTStarP) : TrivSphereFrameTStarTP where
  p := r.p
  Ψ := sphereDufourGamma r.Θ
  hp := r.hp
  y := r.alg
  c₁ := -r.coad₂
  c₂ := r.coad₁

/-- Inverse `γ̃_{TP_{S²}}⁻¹`:
`(p, Ψ, y, c₁, c₂) ↦ (p, γ_{TS²}⁻¹(Ψ), c₂, -c₁, y)`. -/
@[expose] def trivGammaSphereFrameInv (r : TrivSphereFrameTStarTP) :
    TrivSphereFrameTStarTStarP where
  p := r.p
  Θ := sphereDufourGammaInv r.Ψ
  hp := r.hp
  coad₁ := r.c₂
  coad₂ := -r.c₁
  alg := r.y

/-- Repaired symplectic-based isomorphism `β̃_{P_{S²}}` (`main.tex` L851, Erratum #5):
`(p, Φ, a, y, b) ↦ (p, β_{S²}(Φ) ˙- a (v⃗ × n⃗), a, -b, y)`. -/
@[expose] def trivBetaSphereFrame (q : TrivSphereFrameTTStarP) : TrivSphereFrameTStarTStarP where
  p := q.p
  Θ := (sphereBeta q.Φ).coreSub (sphereDualCurvatureVec q.Φ.n q.Φ.v q.a)
  hp := q.hp
  coad₁ := q.a
  coad₂ := -q.b
  alg := q.y

/-- Inverse `β̃_{P_{S²}}⁻¹`:
`(p, Θ, a, c₂, y) ↦ (p, β_{S²}⁻¹(Θ) ˙- a (η⃗ × n⃗), a, y, -c₂)`. -/
@[expose] def trivBetaSphereFrameInv (r : TrivSphereFrameTStarTStarP) :
    TrivSphereFrameTTStarP where
  p := r.p
  Φ := (sphereBetaInv r.Θ).coreSub (sphereDualCurvatureVec r.Θ.n r.Θ.η r.coad₁)
  hp := r.hp
  a := r.coad₁
  y := r.alg
  b := -r.coad₂

/-- Exact specialization of `β̃_P = γ̃_{TP}⁻¹ ∘ α̃_P` (`\eqref{eq:triv_beta}`, `main.tex` L644–652)
to `P_{S²}`: confirms `(a, -b, y)` in the fiber slots. -/
theorem trivBetaSphereFrame_eq_gammaInv_comp_alpha (q : TrivSphereFrameTTStarP) :
    trivBetaSphereFrame q = trivGammaSphereFrameInv (trivAlphaSphereFrame q) := by
  rcases q with ⟨p, ⟨n, α, v, β, hv⟩, hp, a, y, b⟩
  refine TrivSphereFrameTStarTStarP.ext rfl ?_ rfl rfl rfl
  refine SphereDoubleCotangent.ext rfl rfl ?_ rfl
  ext i
  simp [trivBetaSphereFrame, trivGammaSphereFrameInv, trivAlphaSphereFrame, sphereBeta,
    sphereDufourGammaInv, sphereAlpha, sphereAlphaInv, SphereCotangentTangent.coreAdd,
    SphereDoubleCotangent.coreSub, sub_eq_add_neg]
  ring

@[simp]
theorem trivBetaSphereFrame_left_inv (q : TrivSphereFrameTTStarP) :
    trivBetaSphereFrameInv (trivBetaSphereFrame q) = q := by
  rcases q with ⟨p, ⟨n, α, v, β, hv⟩, hp, a, y, b⟩
  refine TrivSphereFrameTTStarP.ext rfl (SphereTangentCotangent.ext rfl rfl rfl ?_) rfl rfl
    (neg_neg b)
  ext i
  simp [trivBetaSphereFrame, trivBetaSphereFrameInv, sphereBeta, sphereBetaInv,
    SphereDoubleCotangent.coreSub, SphereTangentCotangent.coreSub]

@[simp]
theorem trivBetaSphereFrame_right_inv (r : TrivSphereFrameTStarTStarP) :
    trivBetaSphereFrame (trivBetaSphereFrameInv r) = r := by
  rcases r with ⟨p, ⟨n, α, ξ, η, hη⟩, hp, c₁, c₂, y⟩
  refine TrivSphereFrameTStarTStarP.ext rfl (SphereDoubleCotangent.ext rfl rfl ?_ rfl) rfl
    (neg_neg c₂) rfl
  ext i
  simp [trivBetaSphereFrame, trivBetaSphereFrameInv, sphereBeta, sphereBetaInv,
    SphereDoubleCotangent.coreSub, SphereTangentCotangent.coreSub]

/-- Un-repaired formula for `β̃_{P_{S²}}` printed in `main.tex` L851 (`(-b, a, y)` instead of
`(a, -b, y)`). -/
@[expose] def paperTrivBetaSphereFrame (q : TrivSphereFrameTTStarP) :
    TrivSphereFrameTStarTStarP where
  p := q.p
  Θ := (sphereBeta q.Φ).coreSub (sphereDualCurvatureVec q.Φ.n q.Φ.v q.a)
  hp := q.hp
  coad₁ := -q.b
  coad₂ := q.a
  alg := q.y

/-- **Erratum #5 counterexample** (`main.tex` L851):
At `p = 1`, `a = 1`, `b = 0`, `y = 0`, the paper's `(-b, a, y)` tuple has `π_{T^*P}`-fiber
component `coad₁ = 0 ≠ 1 = a` (violating `π_{T^*P} ∘ β_P = τ_{T^*P}`) and disagrees with
`γ̃_{TP_{S²}}⁻¹ ∘ α̃_{P_{S²}}`, whereas `trivBetaSphereFrame` satisfies both. -/
theorem erratum5_sphere_beta_swap_counterexample :
    let p : SphereFrameBundle := 1
    let n : SphereTwo := sphereFrameProj p
    let q : TrivSphereFrameTTStarP :=
      ⟨p, ⟨n, 0, 0, 0, dotProduct_zero _⟩, rfl, 1, 0, 0⟩
    (paperTrivBetaSphereFrame q).coad₁ ≠ q.a ∧
      paperTrivBetaSphereFrame q ≠ trivGammaSphereFrameInv (trivAlphaSphereFrame q) ∧
      (trivBetaSphereFrame q).coad₁ = q.a ∧
      trivBetaSphereFrame q = trivGammaSphereFrameInv (trivAlphaSphereFrame q) := by
  intro p n q
  refine ⟨by norm_num [paperTrivBetaSphereFrame, q], ?_, rfl,
    trivBetaSphereFrame_eq_gammaInv_comp_alpha q⟩
  intro h
  have hc1 := congrArg TrivSphereFrameTStarTStarP.coad₁ h
  norm_num [paperTrivBetaSphereFrame, trivGammaSphereFrameInv, trivAlphaSphereFrame, q] at hc1

/-! ### Section 3: Rigid-body Lagrangian, differential, and Euler–Lagrange equations (§4.14) -/

/-- Axially symmetric rigid-body Lagrangian on `i_{TP_{S²}}(TP_{S²})` (`main.tex` L858):
`L(p, (n⃗, v⃗), r) := (1/2) I_⊥ ‖n⃗ × v⃗‖² + (1/2) I_{ax} r²`. -/
@[expose] def sphereRigidBodyLagrangian (I_perp I_ax : ℝ) (_ : SphereFrameBundle)
    (n : SphereTwo) (v : Fin 3 → ℝ) (r : ℝ) : ℝ :=
  (1 / 2) * I_perp * ‖WithLp.toLp 2 (sphereBaseVec n ⨯₃ v)‖ ^ 2 + (1 / 2) * I_ax * r ^ 2

theorem sphereRigidBodyLagrangian_eq_vel_dot (I_perp I_ax : ℝ) (p : SphereFrameBundle)
    (n : SphereTwo) {v : Fin 3 → ℝ} (hv : sphereBaseVec n ⬝ᵥ v = 0) (r : ℝ) :
    sphereRigidBodyLagrangian I_perp I_ax p n v r =
      (1 / 2) * I_perp * (v ⬝ᵥ v) + (1 / 2) * I_ax * r ^ 2 := by
  unfold sphereRigidBodyLagrangian
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  have hnorm : (∑ i : Fin 3, ‖(sphereBaseVec n ⨯₃ v) i‖ ^ 2) =
      (sphereBaseVec n ⨯₃ v) ⬝ᵥ (sphereBaseVec n ⨯₃ v) := by
    simp only [dotProduct, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    ring
  rw [hnorm, cross_dot_cross, sphereBaseVec_dot_self, hv, dotProduct_comm v (sphereBaseVec n), hv]
  ring

/-- **Curve-derivative evaluation of `dL` (`main.tex` L862–866)**:
along `(exp(t Y) p, (exp(t Y) n⃗, (1 + y t) exp(t Y) exp(t x N) v⃗), r + t s)`, the derivative of
`sphereRigidBodyLagrangian` at `t = 0` is `I_⊥ ⟨v⃗ | y v⃗⟩ + I_{ax} r s`, matching the pairing of
`dL(p, (n⃗, v⃗), r) = (p, (n⃗, v⃗, c n⃗, I_⊥ v⃗), r, 0, I_{ax} r)` for every `c ∈ ℝ`
(`main.tex` L867). -/
theorem hasDerivAt_sphereRigidBodyLagrangian_curve (I_perp I_ax : ℝ)
    (p : SphereFrameBundle) (V : SphereTangent) (hp : sphereFrameProj p = V.n)
    (y_vec : Fin 3 → ℝ) (x_sc y_sc r k s c : ℝ) :
    let n_t : ℝ → SphereTwo := fun t ↦ sphereFrameProj (so3Exp (t • y_vec) * p)
    let v_t : ℝ → (Fin 3 → ℝ) := fun t ↦
      (1 + y_sc * t) •
        ((so3Exp (t • y_vec) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          ((so3Exp ((t * x_sc) • sphereBaseVec V.n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ V.v))
    let u_tan := y_vec ⨯₃ sphereBaseVec V.n
    let w_tan := y_vec ⨯₃ V.v + x_sc • (sphereBaseVec V.n ⨯₃ V.v) + y_sc • V.v
    HasDerivAt
      (fun t : ℝ ↦ sphereRigidBodyLagrangian I_perp I_ax (so3Exp (t • y_vec) * p)
        (n_t t) (v_t t) (r + t * s))
      (I_perp * (V.v ⬝ᵥ (y_sc • V.v)) + I_ax * r * s) 0 ∧
    ((c • sphereBaseVec V.n) ⬝ᵥ u_tan + (I_perp • V.v) ⬝ᵥ w_tan + 0 * k + (I_ax * r) * s =
      I_perp * (V.v ⬝ᵥ (y_sc • V.v)) + I_ax * r * s) := by
  intro n_t v_t u_tan w_tan
  have hbase_t (t : ℝ) : sphereBaseVec (n_t t) =
      (so3Exp (t • y_vec) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereBaseVec V.n := by
    dsimp only [n_t]
    rw [sphereBaseVec_proj, ← sphereFrameLeftAct_apply, sphereFrameBaseVec_leftAct,
      ← sphereBaseVec_proj, hp]
  have horth_t (t : ℝ) : sphereBaseVec (n_t t) ⬝ᵥ v_t t = 0 := by
    rw [hbase_t]
    dsimp only [v_t]
    have hfix := so3Exp_mulVec_self (t * x_sc) V.n
    have hdot : sphereBaseVec V.n ⬝ᵥ
        ((so3Exp ((t * x_sc) • sphereBaseVec V.n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ V.v) = 0 := by
      calc sphereBaseVec V.n ⬝ᵥ _
        _ = ((so3Exp ((t * x_sc) • sphereBaseVec V.n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              sphereBaseVec V.n) ⬝ᵥ
            ((so3Exp ((t * x_sc) • sphereBaseVec V.n) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ V.v) := by
          rw [hfix]
        _ = sphereBaseVec V.n ⬝ᵥ V.v := so3_mulVec_dot _ _ _
        _ = 0 := V.orth_v
    rw [dotProduct_smul, so3_mulVec_dot, hdot, smul_eq_mul, mul_zero]
  have hv_sq (t : ℝ) : v_t t ⬝ᵥ v_t t = (1 + y_sc * t) ^ 2 * (V.v ⬝ᵥ V.v) := by
    dsimp only [v_t]
    rw [smul_dotProduct, dotProduct_smul, so3_mulVec_dot, so3_mulVec_dot, smul_eq_mul, smul_eq_mul]
    ring
  have hL_eq : (fun t : ℝ ↦ sphereRigidBodyLagrangian I_perp I_ax (so3Exp (t • y_vec) * p)
        (n_t t) (v_t t) (r + t * s)) =
      fun t : ℝ ↦
        (1 / 2) * I_perp * ((1 + y_sc * t) ^ 2 * (V.v ⬝ᵥ V.v)) +
          (1 / 2) * I_ax * (r + t * s) ^ 2 := by
    funext t
    rw [sphereRigidBodyLagrangian_eq_vel_dot I_perp I_ax _ (n_t t) (horth_t t) (r + t * s),
      hv_sq t]
  refine ⟨?_, ?_⟩
  · rw [hL_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + y_sc * t) y_sc 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul y_sc).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ r + t * s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add r
    have hd1 := ((h1.pow 2).mul_const (V.v ⬝ᵥ V.v)).const_mul ((1 / 2) * I_perp)
    have hd2 := (h2.pow 2).const_mul ((1 / 2) * I_ax)
    refine (hd1.add hd2).congr_deriv ?_
    rw [dotProduct_smul, smul_eq_mul]
    ring
  · dsimp only [u_tan, w_tan]
    simp only [dotProduct_add, smul_dotProduct, dotProduct_smul, dot_cross_self, smul_eq_mul]
    ring

/-- Trivialized unreduced dynamics `𝒟̃ ⊆ TrivSphereFrameTTStarP` (`main.tex` L869):
`(p, (n⃗, I_⊥ v⃗, v⃗, c n⃗ - I_{ax} r (v⃗ × n⃗)), I_{ax} r, r, 0)`. -/
@[expose] def sphereFrameDynamics (I_perp I_ax : ℝ) : Set TrivSphereFrameTTStarP :=
  {q | ∃ (p : SphereFrameBundle) (v : Fin 3 → ℝ) (hv : sphereFrameBaseVec p ⬝ᵥ v = 0) (r c : ℝ),
    q = trivAlphaSphereFrameInv
      ⟨p, ⟨sphereFrameProj p, v, c • sphereFrameBaseVec p, I_perp • v,
        by rwa [sphereBaseVec_proj]⟩, rfl, r, 0, I_ax * r⟩}

/-- Explicit coordinate characterization of `sphereFrameDynamics` (`main.tex` L869) and equivalence
with the Euler–Lagrange equations `\eqref{eq:E-L_frame}` (`main.tex` L873–875):
`I_⊥ v̇ = c n⃗ - I_{ax} r (v⃗ × n⃗)` and `I_{ax} ṙ = 0`, with centrifugal multiplier
`c = -I_⊥ ‖v⃗‖²` along any curve on `S²`. -/
theorem mem_sphereFrameDynamics_iff_eulerLagrange (I_perp I_ax : ℝ)
    (p : SphereFrameBundle) {v : Fin 3 → ℝ} (hv : sphereFrameBaseVec p ⬝ᵥ v = 0)
    (dv : Fin 3 → ℝ) (r dr : ℝ) :
    (⟨p, ⟨sphereFrameProj p, I_perp • v, v, I_perp • dv, by rwa [sphereBaseVec_proj]⟩, rfl,
      I_ax * r, r, I_ax * dr⟩ : TrivSphereFrameTTStarP) ∈ sphereFrameDynamics I_perp I_ax ↔
      (∃ c : ℝ, I_perp • dv = c • sphereFrameBaseVec p - (I_ax * r) • (v ⨯₃ sphereFrameBaseVec p)) ∧
        I_ax * dr = 0 := by
  change (∃ (p' : SphereFrameBundle) (v' : Fin 3 → ℝ) (hv' : sphereFrameBaseVec p' ⬝ᵥ v' = 0)
      (r' c : ℝ), _) ↔ _
  constructor
  · rintro ⟨p', v', hv', r', c, hq⟩
    have hp : p = p' := congrArg TrivSphereFrameTTStarP.p hq
    subst p'
    have hv_eq : v = v' := congrArg (fun z : TrivSphereFrameTTStarP ↦ z.Φ.v) hq
    subst v'
    have hr_eq : r = r' := congrArg TrivSphereFrameTTStarP.y hq
    subst r'
    have hβ := congrArg (fun z : TrivSphereFrameTTStarP ↦ z.Φ.β) hq
    dsimp only [trivAlphaSphereFrameInv, sphereAlphaInv, SphereTangentCotangent.coreSub,
      sphereDualCurvatureVec] at hβ
    rw [sphereBaseVec_proj] at hβ
    have hb := congrArg TrivSphereFrameTTStarP.b hq
    exact ⟨⟨c, hβ⟩, hb⟩
  · rintro ⟨⟨c, hdv⟩, hdr⟩
    refine ⟨p, v, hv, r, c, ?_⟩
    refine TrivSphereFrameTTStarP.ext rfl (SphereTangentCotangent.ext rfl rfl rfl ?_) rfl rfl hdr
    dsimp only [trivAlphaSphereFrameInv, sphereAlphaInv, SphereTangentCotangent.coreSub,
      sphereDualCurvatureVec]
    rwa [sphereBaseVec_proj]

/-- Centrifugal force multiplier identity (`main.tex` L874–877): along a curve on `S²` where
`⟨n⃗ | v⃗⟩ = 0` differentiates to `⟨n⃗ | v̇⟩ + ⟨v⃗ | v⃗⟩ = 0`, the Euler–Lagrange equation
`I_⊥ v̇ = c n⃗ - I_{ax} r (v⃗ × n⃗)` uniquely determines `c = -I_⊥ ⟨v⃗ | v⃗⟩`. -/
theorem eulerLagrange_centrifugal_multiplier (I_perp I_ax : ℝ)
    (p : SphereFrameBundle) {v dv : Fin 3 → ℝ}
    (hacc : sphereFrameBaseVec p ⬝ᵥ dv + v ⬝ᵥ v = 0) {r c : ℝ}
    (hel : I_perp • dv = c • sphereFrameBaseVec p - (I_ax * r) • (v ⨯₃ sphereFrameBaseVec p)) :
    c = -I_perp * (v ⬝ᵥ v) := by
  have hdot := congrArg (sphereFrameBaseVec p ⬝ᵥ ·) hel
  rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    sphereFrameBaseVec_dot_self, dot_cross_self, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, sub_zero] at hdot
  rw [← hdot, eq_neg_of_add_eq_zero_left hacc]
  ring

/-! ### Section 4: Reduction of triple and dynamics on `A(P_{S²})` (§§5.10–5.11) -/

/-- Projection `μ_{TA(P_{S²})}((n⃗, f), V, x, y, z) = (V, x, z)` (`main.tex` L1209). -/
@[expose] def muTASphereFrame (q : TrivSphereFrameTTP) : SphereDoubleTangent × ℝ × ℝ :=
  (q.V, q.x, q.z)

/-- Invariance of `muTASphereFrame` under the right `(SO(2) × so(2))`-action
`(p, V, x, y, z) ◁ (λ, w) = (p ◁ λ, V, x, y + w, z)` (`main.tex` L1207–1209). -/
theorem muTASphereFrame_invariant (q : TrivSphereFrameTTP) (lam : SO2) (w : ℝ) :
    muTASphereFrame
      ⟨sphereFrameRightAct q.p lam, q.V, (sphereFrameProj_rightAct q.p lam).trans q.hp,
        q.x, q.y + w, q.z⟩ =
      muTASphereFrame q := rfl

/-- Projection `μ_{TA^*(P_{S²})}(p, Φ, a, y, b) = (Φ, a, b)` onto `T(T^*S²) × so(2)^* × so(2)^*`. -/
@[expose] def muTAStarSphereFrame (q : TrivSphereFrameTTStarP) : SphereTangentCotangent × ℝ × ℝ :=
  (q.Φ, q.a, q.b)

/-- Reduced canonical flip relation `κ̃_{A(P_{S²})}` (`main.tex` L1216–1218). -/
@[expose] def trivKappaASphereFrameRel (u₁ u₂ : SphereDoubleTangent × ℝ × ℝ) : Prop :=
  ∃ q : TrivSphereFrameTTP,
    muTASphereFrame q = u₁ ∧ muTASphereFrame (trivKappaSphereFrame q) = u₂

/-- **Explicit formula for `κ̃_{A(P_{S²})}` (`main.tex` L1216–1218)**:
`(V, x, y) ~ (U, u, z)` iff `U = κ_{S²}(V)` and `z = y + ⟨w⃗ × v⃗ | n⃗⟩`. -/
theorem trivKappaASphereFrameRel_iff (V U : SphereDoubleTangent) (x y u z : ℝ) :
    trivKappaASphereFrameRel (V, x, y) (U, u, z) ↔
      U = sphereCanonicalFlip V ∧ z = y + ((V.w ⨯₃ V.v) ⬝ᵥ sphereBaseVec V.n) := by
  constructor
  · rintro ⟨⟨p, V', hp, x', y', z'⟩, h1, h2⟩
    have hV : V' = V := congrArg Prod.fst h1
    have hx : x' = x := congrArg (fun t ↦ t.2.1) h1
    have hz : z' = y := congrArg (fun t ↦ t.2.2) h1
    subst V'; subst x'; subst z'
    have hU : sphereCanonicalFlip V = U := congrArg Prod.fst h2
    have hz2 : y + (sphereBaseVec V.n ⬝ᵥ (V.w ⨯₃ V.v)) = z := congrArg (fun t ↦ t.2.2) h2
    exact ⟨hU.symm, by rw [← hz2, dotProduct_comm]⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨p, hp⟩ := sphereFrameProj_surjective V.n
    refine ⟨⟨p, V, hp, x, u, y⟩, rfl, ?_⟩
    simp only [muTASphereFrame, trivKappaSphereFrame, dotProduct_comm]

/-- Reduced Tulczyjew map `ε̃_{A(P_{S²})}` (`main.tex` L1222–1223):
`(Ψ, x, c) ↦ (α_{S²}⁻¹(Ψ) ˙- c (v⃗ × n⃗), c, 0)`. -/
@[expose] def trivEpsilonASphereFrame (Ψ : SphereCotangentTangent) (_ : ℝ) (c : ℝ) :
    SphereTangentCotangent × ℝ × ℝ :=
  ((sphereAlphaInv Ψ).coreSub (sphereDualCurvatureVec Ψ.n Ψ.v c), c, 0)

/-- Commutativity of the Tulczyjew reduction square on `P_{S²}` (`main.tex` L1090, L1222–1223;
coisotropic locus `K̃` has `c₁ = -ad^*_x(c) = 0`). -/
theorem muTAStarSphereFrame_trivAlphaInv_eq_epsilon (p : SphereFrameBundle)
    (Ψ : SphereCotangentTangent) (hp : sphereFrameProj p = Ψ.n) (x c : ℝ) :
    muTAStarSphereFrame (trivAlphaSphereFrameInv ⟨p, Ψ, hp, x, 0, c⟩) =
      trivEpsilonASphereFrame Ψ x c := rfl

/-- Repaired reduced symplectic map `η̃_{A(P_{S²})}` (`main.tex` L1227–1228, Erratum #6):
`(Θ, a, z) ↦ (β_{S²}⁻¹(Θ) ˙- a (η⃗ × n⃗), a, 0)` (with core subtraction `˙-`, matching `main.tex`
L1155). -/
@[expose] def trivEtaASphereFrame (Θ : SphereDoubleCotangent) (a _ : ℝ) :
    SphereTangentCotangent × ℝ × ℝ :=
  ((sphereBetaInv Θ).coreSub (sphereDualCurvatureVec Θ.n Θ.η a), a, 0)

/-- Commutativity of the symplectic reduction square on `P_{S²}` (`main.tex` L1147, L1227–1228;
coisotropic locus `L̃` has `coad₂ = ad^*_z(a) = 0`). -/
theorem muTAStarSphereFrame_trivBetaInv_eq_eta (p : SphereFrameBundle)
    (Θ : SphereDoubleCotangent) (hp : sphereFrameProj p = Θ.n) (a z : ℝ) :
    muTAStarSphereFrame (trivBetaSphereFrameInv ⟨p, Θ, hp, a, 0, z⟩) =
      trivEtaASphereFrame Θ a z := by
  simp [muTAStarSphereFrame, trivBetaSphereFrameInv, trivEtaASphereFrame]

/-- Un-repaired formula for `η̃_{A(P_{S²})}` printed in `main.tex` L1228 (with `˙+` instead of
`˙-`). -/
@[expose] def paperTrivEtaASphereFrame (Θ : SphereDoubleCotangent) (a _ : ℝ) :
    SphereTangentCotangent × ℝ × ℝ :=
  ((sphereBetaInv Θ).coreAdd (sphereDualCurvatureVec Θ.n Θ.η a), a, 0)

/-- **Erratum #6 counterexample** (`main.tex` L1228):
At `p = 1` (`n⃗ = e₀`), `η⃗ = e₁ ∈ T_{e₀} S²`, `a = 1`, `z = 0`, the paper's `˙+` formula
`paperTrivEtaASphereFrame` disagrees with the reduction `μ_{TA^*} ∘ β̃_{P_{S²}}⁻¹|_{L̃}` (third
coordinate `-1 ≠ +1`), whereas `trivEtaASphereFrame` (`˙-`) makes the reduction square commute. -/
theorem erratum6_sphere_eta_sign_counterexample :
    let p : SphereFrameBundle := 1
    let n : SphereTwo := sphereFrameProj p
    let horth : sphereBaseVec n ⬝ᵥ (![0, 1, 0] : Fin 3 → ℝ) = 0 := by
      simp [Matrix.col, dotProduct, Fin.sum_univ_three, p, n]
    let Θ : SphereDoubleCotangent := ⟨n, 0, 0, ![0, 1, 0], horth⟩
    paperTrivEtaASphereFrame Θ 1 0 ≠
        muTAStarSphereFrame (trivBetaSphereFrameInv ⟨p, Θ, rfl, 1, 0, 0⟩) ∧
      trivEtaASphereFrame Θ 1 0 =
        muTAStarSphereFrame (trivBetaSphereFrameInv ⟨p, Θ, rfl, 1, 0, 0⟩) := by
  intro p n horth Θ
  refine ⟨?_, (muTAStarSphereFrame_trivBetaInv_eq_eta p Θ rfl 1 0).symm⟩
  intro h
  have hcoord := congrFun (congrArg (fun t : SphereTangentCotangent × ℝ × ℝ ↦ t.1.β) h) 2
  simp [paperTrivEtaASphereFrame, muTAStarSphereFrame, trivBetaSphereFrameInv, sphereBetaInv,
    SphereTangentCotangent.coreAdd, SphereTangentCotangent.coreSub, sphereDualCurvatureVec,
    Matrix.col, cross_apply, Θ, n, p] at hcoord
  norm_num at hcoord

/-- `SO(2)`-invariance of `sphereRigidBodyLagrangian` (`main.tex` L1233). -/
theorem sphereRigidBodyLagrangian_rightAct_invariant (I_perp I_ax : ℝ)
    (p : SphereFrameBundle) (lam : SO2) (v : Fin 3 → ℝ) (r : ℝ) :
    sphereRigidBodyLagrangian I_perp I_ax (sphereFrameRightAct p lam)
        (sphereFrameProj (sphereFrameRightAct p lam)) v r =
      sphereRigidBodyLagrangian I_perp I_ax p (sphereFrameProj p) v r := by
  rw [sphereFrameProj_rightAct]; rfl

/-- Reduced rigid-body Lagrangian `l(n⃗, v⃗, r)` on `TS² × so(2)` (`main.tex` L1235). -/
@[expose] def sphereReducedLagrangian (I_perp I_ax : ℝ) (V : SphereTangent) (r : ℝ) : ℝ :=
  (1 / 2) * I_perp * ‖WithLp.toLp 2 (sphereBaseVec V.n ⨯₃ V.v)‖ ^ 2 + (1 / 2) * I_ax * r ^ 2

theorem sphereReducedLagrangian_eq_unreduced (I_perp I_ax : ℝ)
    (p : SphereFrameBundle) (V : SphereTangent) (_hp : sphereFrameProj p = V.n) (r : ℝ) :
    sphereReducedLagrangian I_perp I_ax V r =
      sphereRigidBodyLagrangian I_perp I_ax p V.n V.v r := rfl

/-- Reduced dynamics `d̃ = ε̃_{A(P_{S²})} ∘ dl(TS² × so(2))` (`main.tex` L1240). -/
@[expose] def sphereReducedDynamics (I_perp I_ax : ℝ) :
    Set (SphereTangentCotangent × ℝ × ℝ) :=
  {d | ∃ (V : SphereTangent) (r c : ℝ),
    d = trivEpsilonASphereFrame ⟨V.n, V.v, c • sphereBaseVec V.n, I_perp • V.v, V.orth_v⟩
      r (I_ax * r)}

/-- **Equivalence of reduced and unreduced dynamics (`main.tex` L1240–1242)**:
`sphereReducedDynamics` equals `μ_{TA^*(P_{S²})}(sphereFrameDynamics)` and produces the identical
Euler–Lagrange equations `\eqref{eq:E-L_frame}`. -/
theorem sphereReducedDynamics_eq_image_sphereFrameDynamics (I_perp I_ax : ℝ) :
    sphereReducedDynamics I_perp I_ax = muTAStarSphereFrame '' sphereFrameDynamics I_perp I_ax := by
  ext d
  change (∃ (V : SphereTangent) (r c : ℝ), _) ↔
    ∃ q, (∃ (p : SphereFrameBundle) (v : Fin 3 → ℝ) (hv : sphereFrameBaseVec p ⬝ᵥ v = 0)
      (r c : ℝ), q = _) ∧ muTAStarSphereFrame q = d
  constructor
  · rintro ⟨V, r, c, rfl⟩
    obtain ⟨p, hproj⟩ := sphereFrameProj_surjective V.n
    have hv : sphereFrameBaseVec p ⬝ᵥ V.v = 0 := by
      rw [← sphereBaseVec_proj, hproj]; exact V.orth_v
    refine ⟨trivAlphaSphereFrameInv
      ⟨p, ⟨sphereFrameProj p, V.v, c • sphereFrameBaseVec p, I_perp • V.v,
        by rwa [sphereBaseVec_proj]⟩, rfl, r, 0, I_ax * r⟩, ⟨p, V.v, hv, r, c, rfl⟩, ?_⟩
    have hΨ : (⟨sphereFrameProj p, V.v, c • sphereFrameBaseVec p, I_perp • V.v,
          by rwa [sphereBaseVec_proj]⟩ : SphereCotangentTangent) =
        ⟨V.n, V.v, c • sphereBaseVec V.n, I_perp • V.v, V.orth_v⟩ :=
      SphereCotangentTangent.ext hproj rfl
        (show c • sphereFrameBaseVec p = c • sphereBaseVec V.n by rw [← sphereBaseVec_proj, hproj])
        rfl
    rw [muTAStarSphereFrame_trivAlphaInv_eq_epsilon, hΨ]
  · rintro ⟨_, ⟨p, v, hv, r, c, rfl⟩, rfl⟩
    refine ⟨⟨sphereFrameProj p, v, by rwa [sphereBaseVec_proj]⟩, r, c, ?_⟩
    rw [muTAStarSphereFrame_trivAlphaInv_eq_epsilon]
    exact congrArg (fun Ψ ↦ trivEpsilonASphereFrame Ψ r (I_ax * r))
      (SphereCotangentTangent.ext rfl rfl
        (show c • sphereFrameBaseVec p = c • sphereBaseVec (sphereFrameProj p) by
          rw [sphereBaseVec_proj]) rfl)

/-! ### Section 5: Public Counterexample Theorems for Errata #1 and #2 -/

/-- **Erratum #1 counterexample** (`\eqref{eq:curv_abuse}`, `main.tex` L312 & L435):
On the genuine smooth `magneticPrincipalConnection` (`ω = x dy + dt`, `Ω = dx ∧ dy`), the
coordinate base vector fields `χ = ∂_x = (1, 0)` and `η = ∂_y = (0, 1)` at `p₀ = ((0, 0), 1)`
satisfy `[χ^H, η^H](p₀) - [χ, η]^H_{p₀} = -σ(Ω_{p₀}(χ, η))_{p₀}` and
`≠ +σ(Ω_{p₀}(χ, η))_{p₀}`, refuting the un-repaired `+` sign in `\eqref{eq:curv_abuse}`. -/
theorem erratum1_curvature_bracket_counterexample :
    let p₀ : ManifoldTotalSpace (Multiplicative ℝ)
        (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) :=
      ManifoldTotalSpace.homeomorph (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ))
        ⟨((0 : ℝ), (0 : ℝ)), (1 : Multiplicative ℝ)⟩
    let χ : ∀ b : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) b := fun _ ↦ ((1 : ℝ), (0 : ℝ))
    let η : ∀ b : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) b := fun _ ↦ ((0 : ℝ), (1 : ℝ))
    VectorField.mlieBracket (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (magneticPrincipalConnection.horizontalLiftField χ)
        (magneticPrincipalConnection.horizontalLiftField η) p₀ -
      magneticPrincipalConnection.horizontalLift p₀
        (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) χ η
          (principalProj (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) p₀)) =
      -rightFundamentalVectorField (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (magneticPrincipalConnection.curvatureHor p₀ ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) p₀ ∧
    VectorField.mlieBracket (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (magneticPrincipalConnection.horizontalLiftField χ)
        (magneticPrincipalConnection.horizontalLiftField η) p₀ -
      magneticPrincipalConnection.horizontalLift p₀
        (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) χ η
          (principalProj (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) p₀)) ≠
      rightFundamentalVectorField (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (magneticPrincipalConnection.curvatureHor p₀ ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) p₀ := by
  intro p₀ χ η
  have hχ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun b : ℝ × ℝ ↦
        (TotalSpace.mk' (ℝ × ℝ) b (χ b) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
    intro b₀
    rw [contMDiffAt_section_iff]
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  have hη : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun b : ℝ × ℝ ↦
        (TotalSpace.mk' (ℝ × ℝ) b (η b) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
    intro b₀
    rw [contMDiffAt_section_iff]
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  have hsub := magneticPrincipalConnection.mlieBracket_horizontalLiftField_sub hχ hη p₀
  refine ⟨hsub, ?_⟩
  rw [hsub]
  intro heq
  have hval := congrArg (magneticPrincipalConnection.evalLinear p₀) heq
  rw [map_neg, magneticPrincipalConnection.evalLinear_fundamental] at hval
  have h1 : (show ℝ from magneticPrincipalConnection.curvatureHor p₀
      ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) = 1 :=
    magneticPrincipalConnection_nonflat.1
  have hneg : -(show ℝ from magneticPrincipalConnection.curvatureHor p₀
      ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) =
      (show ℝ from magneticPrincipalConnection.curvatureHor p₀
        ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) :=
    congrArg (fun x : GroupLieAlgebra 𝓘(ℝ, ℝ) (Multiplicative ℝ) ↦ (show ℝ from x)) hval
  rw [h1] at hneg
  norm_num at hneg

/-- **Erratum #2 counterexample** (`\eqref{eq:dynamics_ham}`, `main.tex` L683):
On `magneticPrincipalConnection` with smooth Hamiltonian `H(α) = t(π(α))` (the fiber group
angle coordinate on `T^*P`), at `𝔄₀ = (p₀, 0, 0)` we have `∂_G H̃_{𝔄₀}(1) = 1`, so the repaired
`-∂_G H̃_{𝔄₀} + ad^*_{∂_{𝔤^*} H̃_{𝔄₀}}(A)` formula belongs to `i_{TT^*P}(𝒟_H)` (`coadDot = -1`),
whereas the paper's un-repaired `+∂_G H̃_{𝔄₀} + ad^*_{∂_{𝔤^*} H̃_{𝔄₀}}(A)` candidate
(`coadDot = +1`) does NOT belong to `i_{TT^*P}(𝒟_H)`. -/
theorem erratum2_hamiltonian_dynamics_counterexample :
    let diffeo := ManifoldTotalSpace.diffeomorphProd ∞ (ℝ × ℝ) (Multiplicative ℝ)
      𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
    let p₀ := diffeo.symm (((0 : ℝ), (0 : ℝ)), (1 : Multiplicative ℝ))
    let H : CotangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (ManifoldTotalSpace (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ))) → ℝ :=
      fun α ↦ Multiplicative.toAdd (diffeo α.proj).2
    let 𝔄₀ : TrivCotangent 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Multiplicative ℝ)
        (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) := ⟨p₀, 0, 0⟩
    let conn := magneticPrincipalConnection
    let hb₀ := conn.partialTStarMH_base_eq H 𝔄₀
    let hu₀ : (xiTM 𝓘(ℝ, ℝ × ℝ) (conn.partialTStarMH H 𝔄₀)).1 = principalProj _ _ 𝔄₀.point :=
      (xiTM_proj 𝓘(ℝ, ℝ × ℝ) (conn.partialTStarMH H 𝔄₀)).trans hb₀
    let hβ₀ : (tulczyjewBetaInv 𝓘(ℝ, ℝ × ℝ) (conn.partialTStarMH H 𝔄₀)).1.1 =
        principalProj _ _ 𝔄₀.point :=
      (congrArg TotalSpace.proj
        (tulczyjewBetaInv_proj 𝓘(ℝ, ℝ × ℝ) (conn.partialTStarMH H 𝔄₀))).trans hb₀
    let η₀ := hβ₀.symm ▸ conn.curvatureCoreCovec 𝔄₀.point
      (hu₀ ▸ (xiTM 𝓘(ℝ, ℝ × ℝ) (conn.partialTStarMH H 𝔄₀)).2) 𝔄₀.coad
    let ttc₀ := tangentCotangentCoreSub 𝓘(ℝ, ℝ × ℝ)
      (tulczyjewBetaInv 𝓘(ℝ, ℝ × ℝ) (conn.partialTStarMH H 𝔄₀)) η₀
    let hbase₀ : ttc₀.1.1 = principalProj _ _ 𝔄₀.point :=
      (congrArg TotalSpace.proj (tangentCotangentCoreSub_proj 𝓘(ℝ, ℝ × ℝ)
        (tulczyjewBetaInv 𝓘(ℝ, ℝ × ℝ) (conn.partialTStarMH H 𝔄₀)) η₀)).trans hβ₀
    let q_repaired : TrivTangentCotangent 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Multiplicative ℝ)
        (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) :=
      { point := 𝔄₀.point
        ttcot := ttc₀
        base_eq := hbase₀
        coad := 𝔄₀.coad
        alg := conn.partialCoadH H 𝔄₀
        coadDot := -conn.partialGH H 𝔄₀ +
          adDual (IG := 𝓘(ℝ, ℝ)) (conn.partialCoadH H 𝔄₀) 𝔄₀.coad }
    let q_paper : TrivTangentCotangent 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Multiplicative ℝ)
        (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) :=
      { point := 𝔄₀.point
        ttcot := ttc₀
        base_eq := hbase₀
        coad := 𝔄₀.coad
        alg := conn.partialCoadH H 𝔄₀
        coadDot := conn.partialGH H 𝔄₀ +
          adDual (IG := 𝓘(ℝ, ℝ)) (conn.partialCoadH H 𝔄₀) 𝔄₀.coad }
    (conn.partialGH H 𝔄₀) (1 : ℝ) = 1 ∧
      q_repaired ∈ conn.trivTTStarP '' hamiltonianDynamics (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) H ∧
      q_paper ∉ conn.trivTTStarP '' hamiltonianDynamics (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) H := by
  intro diffeo p₀ H 𝔄₀ conn hb₀ hu₀ hβ₀ η₀ ttc₀ hbase₀ q_repaired q_paper
  let MagMod := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)
  let MagTot := ManifoldTotalSpace (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ))
  let oneG : GroupLieAlgebra 𝓘(ℝ, ℝ) (Multiplicative ℝ) := (1 : ℝ)
  have hcot_proj (ℬ : TrivCotangent 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Multiplicative ℝ)
      (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ))) :
      (conn.partialTStarMH H ℬ).1 = ⟨principalProj _ _ ℬ.point, ℬ.covec⟩ := by
    change (conn.trivTStarTStarP
        (hamiltonianDifferential MagMod H (conn.trivTStarP.symm ℬ))).cotcot.1 =
      ⟨principalProj _ _ ℬ.point, ℬ.covec⟩
    rw [conn.trivTStarTStarP_cotcot_fst, conn.cotangentHorProj_apply]
    refine TotalSpace.ext ?_ ?_
    · dsimp only
      rw [hamiltonianDifferential_proj, conn.trivTStarP_symm_proj]
    · dsimp only
      have hα : (hamiltonianDifferential MagMod H (conn.trivTStarP.symm ℬ)).1 =
          conn.trivTStarP.symm ℬ := hamiltonianDifferential_proj MagMod H _
      have hpt : (conn.trivTStarP.symm ℬ).proj = ℬ.point := conn.trivTStarP_symm_proj ℬ
      have hgen : ∀ (α₁ α₂ : CotangentBundle MagMod MagTot) (p : MagTot),
          α₁ = α₂ → α₂.proj = p →
          HEq (α₁.2.comp (conn.horizontalLift α₁.proj))
            (α₂.2.comp (conn.horizontalLift p)) := by
        rintro α₁ _ _ rfl rfl; rfl
      exact (hgen _ _ _ hα hpt).trans (heq_of_eq (conn.trivTStarP_symm_comp_horizontalLift ℬ))
  have hpGH : (conn.partialGH H 𝔄₀) (1 : ℝ) = 1 := by
    set z₀ := conn.trivTStarP.symm 𝔄₀
    have hdec := conn.trivTStarTStarP_hamiltonianDifferential H 𝔄₀
    have hsymm := congrArg conn.trivTStarTStarP.symm hdec
    rw [conn.trivTStarTStarP.symm_apply_apply] at hsymm
    have hcot_fst : (conn.partialTStarMH H 𝔄₀).1 = ⟨principalProj _ _ p₀, 0⟩ := hcot_proj 𝔄₀
    let f_cov : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
        (⟨principalProj _ _ p₀, 0⟩ : CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) →L[ℝ] ℝ :=
      hcot_fst ▸ (conn.partialTStarMH H 𝔄₀).2
    have hcot_eq : conn.partialTStarMH H 𝔄₀ = ⟨⟨principalProj _ _ p₀, 0⟩, f_cov⟩ := by
      have hgen : ∀ (x : CotangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
            (CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
          (c₀ : CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (hc : x.1 = c₀),
          x = ⟨c₀, hc ▸ x.2⟩ := by
        rintro ⟨c, fc⟩ _ rfl; rfl
      exact hgen (conn.partialTStarMH H 𝔄₀) _ hcot_fst
    let w_tot := conn.trivTTStarP.symm
      ⟨p₀, ⟨⟨principalProj _ _ p₀, 0⟩, 0⟩, rfl, 0, (1 : ℝ), 0⟩
    have hw_proj : w_tot.1 = z₀ := conn.trivTTStarP_symm_proj _
    let u₀ : TangentSpace (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) z₀ := hw_proj ▸ w_tot.2
    have hp1 := conn.trivTStarTStarP_pairing p₀ 0 f_cov 0 0 (conn.partialGH H 𝔄₀) 0
      (conn.partialCoadH H 𝔄₀) (1 : ℝ)
    simp only [map_zero, zero_apply, zero_add, add_zero] at hp1
    have hθ_eq : hamiltonianDifferential MagMod H z₀ =
        conn.trivTStarTStarP.symm
          { point := p₀
            cotcot := ⟨⟨principalProj _ _ p₀, 0⟩, f_cov⟩
            base_eq := rfl
            coad₁ := 0
            coad₂ := conn.partialGH H 𝔄₀
            alg := conn.partialCoadH H 𝔄₀ } :=
      hsymm.trans (congrArg conn.trivTStarTStarP.symm
        (TrivDoubleCotangent.ext rfl hcot_eq rfl rfl rfl))
    have hu₀_val : (u₀ : ((ℝ × ℝ) × ℝ) × (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) =
        (w_tot.2 : ((ℝ × ℝ) × ℝ) × (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) := by
      dsimp only [u₀]
      have hgen : ∀ (z₁ z₂ : CotangentBundle MagMod MagTot) (hz : z₁ = z₂)
          (u : TangentSpace (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) z₁),
          ((hz ▸ u : TangentSpace (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) z₂) :
            ((ℝ × ℝ) × ℝ) × (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) = u := by
        rintro z₁ _ rfl u; rfl
      exact hgen w_tot.1 z₀ hw_proj w_tot.2
    have hpair_eq : mvfderiv (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) H z₀ u₀ =
        (conn.partialGH H 𝔄₀) (1 : ℝ) := by
      have h1 : mvfderiv (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) H z₀ u₀ =
          (hamiltonianDifferential MagMod H z₀).2 w_tot.2 :=
        congrArg (fun v : ((ℝ × ℝ) × ℝ) × (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) ↦
          (hamiltonianDifferential MagMod H z₀).2 v) hu₀_val
      have h2 : (hamiltonianDifferential MagMod H z₀).2 w_tot.2 =
          (conn.trivTStarTStarP.symm
            { point := p₀
              cotcot := ⟨⟨principalProj _ _ p₀, 0⟩, f_cov⟩
              base_eq := rfl
              coad₁ := 0
              coad₂ := conn.partialGH H 𝔄₀
              alg := conn.partialCoadH H 𝔄₀ }).2 w_tot.2 :=
        congrArg (fun θ : CotangentBundle (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ))
            (CotangentBundle MagMod MagTot) ↦
          (θ.2 : (((ℝ × ℝ) × ℝ) × (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) →L[ℝ] ℝ) w_tot.2) hθ_eq
      exact (h1.trans h2).trans hp1
    let fT : MagTot → ℝ := fun q ↦ Multiplicative.toAdd (diffeo q).2
    have hfT_sm : ContMDiff MagMod 𝓘(ℝ, ℝ) ∞ fT :=
      (contMDiff_id (I := 𝓘(ℝ, ℝ))).comp (contMDiff_snd.comp diffeo.contMDiff)
    have hc1 := mfderiv_comp_apply_of_eq z₀
      ((hfT_sm z₀.1).mdifferentiableAt (by simp))
      (Bundle.mdifferentiableAt_proj (IB := MagMod) (F := ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)
        (E := fun q ↦ TangentSpace MagMod q →L[ℝ] ℝ) (p := z₀))
      rfl u₀
    have hproj_vel : mfderiv (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) MagMod
        Bundle.TotalSpace.proj z₀ u₀ =
        rightFundamentalVectorField MagMod oneG p₀ := by
      have hw_mk : (⟨z₀, u₀⟩ :
          TangentBundle (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ))
            (CotangentBundle MagMod MagTot)) = w_tot := by
        dsimp only [u₀]
        have hgen : ∀ (w : TangentBundle (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ))
              (CotangentBundle MagMod MagTot)) (z : CotangentBundle MagMod MagTot)
            (hw : w.1 = z), (⟨z, hw ▸ w.2⟩ :
              TangentBundle (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ))
                (CotangentBundle MagMod MagTot)) = w := by
          rintro ⟨zw, uw⟩ _ rfl; rfl
        exact hgen w_tot z₀ hw_proj
      have htriv := conn.trivTP_tangentPiM_eq
        ⟨p₀, ⟨⟨principalProj _ _ p₀, 0⟩, 0⟩, rfl, 0, oneG, 0⟩
      change conn.trivTP (tangentMap _ MagMod Bundle.TotalSpace.proj w_tot) =
        ⟨p₀, (tangentMap _ 𝓘(ℝ, ℝ × ℝ) Bundle.TotalSpace.proj
          (⟨⟨principalProj _ _ p₀, 0⟩, 0⟩ :
            TangentBundle _ (CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))).2, oneG⟩ at htriv
      rw [← hw_mk] at htriv
      have h0_vel : (tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ)
          Bundle.TotalSpace.proj
          (⟨⟨principalProj _ _ p₀, 0⟩, 0⟩ :
            TangentBundle _ (CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))).2 = 0 := by
        change mfderiv _ _ Bundle.TotalSpace.proj _ 0 = 0
        exact map_zero _
      rw [h0_vel] at htriv
      have hsymm_tp := congrArg conn.trivTP.symm htriv
      rw [conn.trivTP.symm_apply_apply] at hsymm_tp
      have hsnd : (mfderiv (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) MagMod
          Bundle.TotalSpace.proj z₀ u₀ : (ℝ × ℝ) × ℝ) =
          ((conn.trivTP.symm ⟨p₀, 0, oneG⟩).2 : (ℝ × ℝ) × ℝ) :=
        congrArg (fun t : TangentBundle MagMod MagTot ↦ (t.2 : (ℝ × ℝ) × ℝ)) hsymm_tp
      have htriv_val : ((conn.trivTP.symm ⟨p₀, 0, oneG⟩).2 : (ℝ × ℝ) × ℝ) =
          (rightFundamentalVectorField MagMod oneG p₀ : (ℝ × ℝ) × ℝ) := by
        rw [PrincipalConnection.trivTP_symm_snd]
        simp only [map_zero, zero_add]
        rfl
      exact hsnd.trans htriv_val
    have hfT_val : (show ℝ from mfderiv MagMod 𝓘(ℝ, ℝ) fT p₀
        (rightFundamentalVectorField MagMod oneG p₀)) = 1 := by
      have hc2 := mfderiv_comp_apply_of_eq p₀
        (mdifferentiable_snd (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ))
          (M := ℝ × ℝ) (M' := Multiplicative ℝ) (diffeo p₀))
        (diffeo.contMDiff.mdifferentiable (by simp) p₀) rfl
        (rightFundamentalVectorField MagMod oneG p₀)
      rw [mfderiv_snd] at hc2
      have hfund := TauCeti.PrincipalBundle.mfderiv_diffeomorphProd_rightFundamentalVectorField
        (IB := 𝓘(ℝ, ℝ × ℝ)) (IG := 𝓘(ℝ, ℝ)) (n := ∞) (by simp) p₀ oneG
      have hsnd_fund : (mfderiv MagMod MagMod diffeo p₀
          (rightFundamentalVectorField MagMod oneG p₀)).2 =
          mulInvariantVectorField (I := 𝓘(ℝ, ℝ)) oneG (diffeo p₀).2 :=
        congrArg Prod.snd hfund
      let c₀ : ℝ := Multiplicative.toAdd (diffeo p₀).2
      have hm : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h : ℝ ↦ c₀ + h) (0 : ℝ)
          (ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id (0 : ℝ)).const_add c₀).hasMFDerivAt
      have hinv : (show ℝ from mulInvariantVectorField (I := 𝓘(ℝ, ℝ)) oneG (diffeo p₀).2) =
          1 := by
        change (show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h : ℝ ↦ c₀ + h) (0 : ℝ) (1 : ℝ)) = 1
        exact DFunLike.congr_fun hm.mfderiv (1 : ℝ)
      exact (congrArg (fun x : ℝ ↦ x) hc2).trans
        ((congrArg (fun x : ℝ ↦ x) hsnd_fund).trans hinv)
    have hmvf : mvfderiv (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) H z₀ u₀ =
        (show ℝ from mfderiv (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ, ℝ)
          (fT ∘ Bundle.TotalSpace.proj) z₀ u₀) :=
      mvfderiv_apply_eq_mfderiv_apply H z₀ u₀
    have hc1_eq : (show ℝ from mfderiv (MagMod.prod 𝓘(ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ, ℝ)
          (fT ∘ Bundle.TotalSpace.proj) z₀ u₀) =
        (show ℝ from mfderiv MagMod 𝓘(ℝ, ℝ) fT p₀
          (rightFundamentalVectorField MagMod oneG p₀)) :=
      (congrArg (fun x : ℝ ↦ x) hc1).trans
        (congrArg (fun v : TangentSpace MagMod p₀ ↦
          (show ℝ from mfderiv MagMod 𝓘(ℝ, ℝ) fT p₀ v)) hproj_vel)
    exact hpair_eq.symm.trans (hmvf.trans (hc1_eq.trans hfT_val))
  refine ⟨hpGH, (conn.mem_trivHamiltonianDynamics_iff H q_repaired).2 ⟨𝔄₀, rfl⟩, ?_⟩
  intro hmem
  obtain ⟨𝔄, hq⟩ := (conn.mem_trivHamiltonianDynamics_iff H q_paper).1 hmem
  have hp_eq : p₀ = 𝔄.point := congrArg TrivTangentCotangent.point hq
  have hcoad_eq : (0 : StrongDual ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) (Multiplicative ℝ))) = 𝔄.coad :=
    congrArg TrivTangentCotangent.coad hq
  have hfst_eval (ℬ : TrivCotangent 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Multiplicative ℝ)
      (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)))
      (η_B : TangentSpace 𝓘(ℝ, ℝ × ℝ)
        (tulczyjewBetaInv 𝓘(ℝ, ℝ × ℝ) (conn.partialTStarMH H ℬ)).1.1 →L[ℝ] ℝ) :
      (tangentCotangentCoreSub 𝓘(ℝ, ℝ × ℝ)
        (tulczyjewBetaInv 𝓘(ℝ, ℝ × ℝ) (conn.partialTStarMH H ℬ)) η_B).1 =
      ⟨principalProj _ _ ℬ.point, ℬ.covec⟩ := by
    rw [tangentCotangentCoreSub_proj, tulczyjewBetaInv_proj]
    exact hcot_proj ℬ
  have htt_fst := congrArg (fun z : TrivTangentCotangent _ _ _ _ ↦ z.ttcot.1) hq
  dsimp only [q_paper, ttc₀] at htt_fst
  rw [hfst_eval 𝔄₀ η₀, hfst_eval 𝔄 _] at htt_fst
  rcases 𝔄 with ⟨pA, covA, coadA⟩
  dsimp only [𝔄₀] at hp_eq hcoad_eq htt_fst
  subst pA; subst coadA
  have hcov : (0 : TangentSpace 𝓘(ℝ, ℝ × ℝ) (principalProj _ _ p₀) →L[ℝ] ℝ) = covA := by
    injection htt_fst
  subst covA
  have hdot := DFunLike.congr_fun (congrArg TrivTangentCotangent.coadDot hq) oneG
  have hL : q_paper.coadDot oneG =
      (conn.partialGH H 𝔄₀) oneG +
        (adDual (IG := 𝓘(ℝ, ℝ)) (conn.partialCoadH H 𝔄₀) 0) oneG := rfl
  have hR : ((-conn.partialGH H 𝔄₀ +
        adDual (IG := 𝓘(ℝ, ℝ)) (conn.partialCoadH H 𝔄₀) 0) :
        StrongDual ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) (Multiplicative ℝ))) oneG =
      -(conn.partialGH H 𝔄₀) oneG +
        (adDual (IG := 𝓘(ℝ, ℝ)) (conn.partialCoadH H 𝔄₀) 0) oneG := rfl
  have hdot' : (conn.partialGH H 𝔄₀) oneG +
        (adDual (IG := 𝓘(ℝ, ℝ)) (conn.partialCoadH H 𝔄₀) 0) oneG =
      -(conn.partialGH H 𝔄₀) oneG +
        (adDual (IG := 𝓘(ℝ, ℝ)) (conn.partialCoadH H 𝔄₀) 0) oneG :=
    hL.symm.trans (hdot.trans hR)
  have hpGH' : (conn.partialGH H 𝔄₀) oneG = 1 := hpGH
  linarith

end Papers.arxiv_2401_01700

end
