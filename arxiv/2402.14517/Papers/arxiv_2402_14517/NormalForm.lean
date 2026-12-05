module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaijiu Shang, Yang Xu, "The elliptical
   invariant tori of nearly integrable Hamiltonian system through symplectic algorithms",
   arXiv:2402.14517, https://arxiv.org/abs/2402.14517. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2402_14517.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Normal Form, Symplecticity, Homological Blocks, and Analytic Preliminaries

Formalization of the sound algebraic, symplectic, spectral, recursive, and series-convergence
results in §2, §4, and §5 of Zaijiu Shang and Yang Xu,
*The elliptical invariant tori of nearly integrable Hamiltonian system through symplectic
algorithms* (`arXiv:2402.14517`, 2024), under standard Lean axioms:

- Unperturbed normal-form explicit mapping, implicit generating-function relation (1.1)–(1.2),
  symplecticity $\Omega \in \mathrm{Sp}_{2m}(\mathbb{R})$, and invariance of $\mathbb{T}_\xi$
  (§2, `main.tex:238-264`),
- Elliptic diagonal parameterization $\underline{A_t} = \sec \theta^t$,
  $B_t = C_t = \tan \theta^t$ and eigenvalues $e^{\pm i \theta_j^t}$ (§2, `main.tex:268-285`),
- $2 \times 2$ homological block matrix (eq. (4.7)), determinant identity (Remark 5.3),
  $k = 0$ norm formula, and factorial determinant bound (Remark 4.2),
- Remark 4.3 parameter recursion upper bound, repaired lower bound, and arithmetic slip
  counterexample (`main.tex:733-749`), plus small-$t$ asymptotics (`main.tex:906-915`),
- Small-divisor denominator monotonicity (`main.tex:1055`), Melnikov shell series summability
  (`main.tex:866, 1001`), and geometric sequence sum (`main.tex:868, 1003`).
-/

namespace Papers.arxiv_2402_14517

public section

open scoped RealInnerProductSpace Matrix BigOperators

/-! ## §2 Unperturbed Normal-Form Mapping and Symplecticity -/

/-- Explicit unperturbed normal-form mapping on `LiftPhaseSpace n m`
(§2, `main.tex:248-253`). -/
noncomputable def unperturbedNormalMap {n m : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A_under B_t C_t : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    LiftPhaseSpace n m → LiftPhaseSpace n m :=
  fun p =>
    let u := p.2.1.ofLp
    let y := p.2.2.1
    let v := p.2.2.2.ofLp
    let invAT := (A_underᵀ)⁻¹
    (p.1 + t • ω y,
      WithLp.toLp 2 ((A_under - C_t * invAT * B_t).mulVec u + (C_t * invAT).mulVec v),
      y,
      WithLp.toLp 2 (-((invAT * B_t).mulVec u) + invAT.mulVec v))

lemma unperturbedNormalMap_def {n m : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A_under B_t C_t : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    unperturbedNormalMap ω A_under B_t C_t t = fun p =>
      let u := p.2.1.ofLp
      let y := p.2.2.1
      let v := p.2.2.2.ofLp
      let invAT := (A_underᵀ)⁻¹
      (p.1 + t • ω y,
        WithLp.toLp 2 ((A_under - C_t * invAT * B_t).mulVec u + (C_t * invAT).mulVec v),
        y,
        WithLp.toLp 2 (-((invAT * B_t).mulVec u) + invAT.mulVec v)) := by
  rfl

@[simp]
lemma unperturbedNormalMap_apply {n m : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A_under B_t C_t : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (p : LiftPhaseSpace n m) :
    unperturbedNormalMap ω A_under B_t C_t t p =
      let u := p.2.1.ofLp
      let y := p.2.2.1
      let v := p.2.2.2.ofLp
      let invAT := (A_underᵀ)⁻¹
      (p.1 + t • ω y,
        WithLp.toLp 2 ((A_under - C_t * invAT * B_t).mulVec u + (C_t * invAT).mulVec v),
        y,
        WithLp.toLp 2 (-((invAT * B_t).mulVec u) + invAT.mulVec v)) := by
  rfl

/-- Quotient projection from lifted angles `EuclideanSpace ℝ (Fin n)` to `Torus n`. -/
noncomputable def liftToTorus {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Torus n :=
  fun i => (x i : AddCircle (2 * Real.pi))

lemma liftToTorus_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    liftToTorus x = fun i => (x i : AddCircle (2 * Real.pi)) := by
  rfl

@[simp]
lemma liftToTorus_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    liftToTorus x i = (x i : AddCircle (2 * Real.pi)) := by
  rfl

@[simp]
lemma liftToTorus_zero {n : ℕ} : liftToTorus (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  simp [liftToTorus_apply]

lemma liftToTorus_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    liftToTorus (x + y) = liftToTorus x + liftToTorus y := by
  ext i
  simp [liftToTorus_apply, QuotientAddGroup.mk_add]

/-- Explicit unperturbed normal-form mapping on `TorusPhaseSpace n m`
(§2, `main.tex:248-264`). -/
noncomputable def unperturbedTorusMap {n m : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A_under B_t C_t : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    TorusPhaseSpace n m → TorusPhaseSpace n m :=
  fun p =>
    let u := p.2.1.ofLp
    let y := p.2.2.1
    let v := p.2.2.2.ofLp
    let invAT := (A_underᵀ)⁻¹
    (p.1 + liftToTorus (t • ω y),
      WithLp.toLp 2 ((A_under - C_t * invAT * B_t).mulVec u + (C_t * invAT).mulVec v),
      y,
      WithLp.toLp 2 (-((invAT * B_t).mulVec u) + invAT.mulVec v))

lemma unperturbedTorusMap_def {n m : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A_under B_t C_t : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    unperturbedTorusMap ω A_under B_t C_t t = fun p =>
      let u := p.2.1.ofLp
      let y := p.2.2.1
      let v := p.2.2.2.ofLp
      let invAT := (A_underᵀ)⁻¹
      (p.1 + liftToTorus (t • ω y),
        WithLp.toLp 2 ((A_under - C_t * invAT * B_t).mulVec u + (C_t * invAT).mulVec v),
        y,
        WithLp.toLp 2 (-((invAT * B_t).mulVec u) + invAT.mulVec v)) := by
  rfl

@[simp]
lemma unperturbedTorusMap_apply {n m : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A_under B_t C_t : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (p : TorusPhaseSpace n m) :
    unperturbedTorusMap ω A_under B_t C_t t p =
      let u := p.2.1.ofLp
      let y := p.2.2.1
      let v := p.2.2.2.ofLp
      let invAT := (A_underᵀ)⁻¹
      (p.1 + liftToTorus (t • ω y),
        WithLp.toLp 2 ((A_under - C_t * invAT * B_t).mulVec u + (C_t * invAT).mulVec v),
        y,
        WithLp.toLp 2 (-((invAT * B_t).mulVec u) + invAT.mulVec v)) := by
  rfl

private noncomputable def matrixCLM {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 (M.mulVec w.ofLp)
      map_add' := fun w₁ w₂ => by
        ext i
        simp [Matrix.mulVec_add]
      map_smul' := fun c w => by
        ext i
        simp [Matrix.mulVec_smul] }

private lemma matrixCLM_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    (matrixCLM M w).ofLp = M.mulVec w.ofLp :=
  rfl

private lemma inner_toLp_left {m : ℕ} (a : Fin m → ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (WithLp.toLp 2 a) b = dotProduct a b.ofLp := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma fderiv_symm_quad {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (v η : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin m) =>
      (1 / 2 : ℝ) * dotProduct (M.mulVec w.ofLp) w.ofLp) v η =
      dotProduct (M.mulVec v.ofLp) η.ofLp := by
  let T := matrixCLM M
  have hfun : (fun w : EuclideanSpace ℝ (Fin m) =>
      (1 / 2 : ℝ) * dotProduct (M.mulVec w.ofLp) w.ofLp) =
      fun w => (1 / 2 : ℝ) * inner ℝ (T w) w := by
    ext w
    rw [← inner_toLp_left, show WithLp.toLp 2 (M.mulVec w.ofLp) = T w from rfl]
  have hd : DifferentiableAt ℝ (fun w => inner ℝ (T w) w) v :=
    T.differentiableAt.inner ℝ differentiableAt_id
  have hid : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin m) => w) v := differentiableAt_id
  rw [hfun, fderiv_const_mul hd (1 / 2 : ℝ), smul_apply, smul_eq_mul,
    fderiv_inner_apply ℝ T.differentiableAt hid,
    ContinuousLinearMap.fderiv, fderiv_fun_id, ContinuousLinearMap.id_apply]
  have hcomm : ∀ a b, inner ℝ (T a) b = dotProduct (M.mulVec a.ofLp) b.ofLp := fun a b => by
    rw [← inner_toLp_left]; rfl
  have hsym : dotProduct (M.mulVec v.ofLp) η.ofLp = dotProduct (M.mulVec η.ofLp) v.ofLp := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hM.eq]
  rw [hcomm v η, hcomm η v, ← hsym]
  ring

private lemma fderiv_const_add_dot_symm_quad {m : ℕ} (c : ℝ) (a : Fin m → ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm) (v η : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin m) =>
      c + dotProduct a w.ofLp + (1 / 2 : ℝ) * dotProduct (M.mulVec w.ofLp) w.ofLp) v η =
      dotProduct (a + M.mulVec v.ofLp) η.ofLp := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 a)
  have hL : ∀ w, dotProduct a w.ofLp = L w := fun w => (inner_toLp_left a w).symm
  let g1 : EuclideanSpace ℝ (Fin m) → ℝ := fun w => c + L w
  let g2 : EuclideanSpace ℝ (Fin m) → ℝ := fun w =>
    (1 / 2 : ℝ) * dotProduct (M.mulVec w.ofLp) w.ofLp
  have hg1 : HasFDerivAt g1 L v := by
    have h := (hasFDerivAt_const c v).add (L.hasFDerivAt (x := v))
    rw [zero_add] at h
    exact h
  have hg2d : DifferentiableAt ℝ g2 v := by
    have hfun : g2 = fun w => (1 / 2 : ℝ) * inner ℝ (matrixCLM M w) w := by
      ext w; dsimp only [g2]; rw [← inner_toLp_left]; rfl
    rw [hfun]
    exact (((matrixCLM M).differentiableAt.inner ℝ differentiableAt_id).const_mul (1 / 2 : ℝ))
  have hfun : (fun w : EuclideanSpace ℝ (Fin m) =>
      c + dotProduct a w.ofLp + (1 / 2 : ℝ) * dotProduct (M.mulVec w.ofLp) w.ofLp) =
      g1 + g2 := by
    ext w; simp [g1, g2, hL]
  rw [hfun, fderiv_add hg1.differentiableAt hg2d, add_apply, hg1.fderiv,
    fderiv_symm_quad hM v η, ← hL η]
  exact (add_dotProduct a (M.mulVec v.ofLp) η.ofLp).symm

private lemma fderiv_const_mul_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (t c : ℝ) (y : E) :
    fderiv ℝ (fun y' => t * h y' + c) y = t • fderiv ℝ h y := by
  by_cases ht : t = 0
  · subst ht
    simp
  · by_cases hd : DifferentiableAt ℝ h y
    · exact ((hd.hasFDerivAt.const_mul t).add_const c).fderiv
    · have hnd : ¬ DifferentiableAt ℝ (fun y' => t * h y' + c) y := by
        intro hdiff
        apply hd
        have hsub : (fun y' => t⁻¹ * ((t * h y' + c) - c)) = h := by
          ext y'; field_simp [ht]; ring
        rw [← hsub]
        exact (hdiff.sub_const c).const_mul t⁻¹
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd,
        smul_zero]

/-- When $P = 0$, $B_t, C_t$ are symmetric, $\underline{A_t} = 1 + A_t$ is nonsingular, and
$\nabla h = \omega$, the explicit unperturbed mapping satisfies the implicit generating-function
equation (1.1)–(1.2) (`main.tex:180-188, 238-253`). -/
theorem unperturbedNormalMap_satisfiesImplicitGenEq {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A_t A_under B_t C_t : Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (hA_under : A_under = 1 + A_t)
    (hA_unit : IsUnit A_under.det)
    (hB : B_t.IsSymm)
    (hC : C_t.IsSymm)
    (hgrad : ∀ y ξ, inner ℝ (ω y) ξ = fderiv ℝ h y ξ) :
    SatisfiesImplicitGenEq (normalForm h A_t B_t C_t t)
      (unperturbedNormalMap ω A_under B_t C_t t) := by
  rw [satisfiesImplicitGenEq_def]
  intro x u y v
  have hAT_unit : IsUnit A_underᵀ.det := by rw [Matrix.det_transpose]; exact hA_unit
  have hAT_mul : A_underᵀ * (A_underᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAT_unit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ
    simp only [unperturbedNormalMap_apply, normalForm_def, add_sub_cancel_left]
    have hc : (fun y' => t * h y' + dotProduct (A_t.mulVec u.ofLp)
          (-((A_underᵀ)⁻¹ * B_t).mulVec u.ofLp + (A_underᵀ)⁻¹.mulVec v.ofLp) +
        (1 / 2 : ℝ) * dotProduct (B_t.mulVec u.ofLp) u.ofLp +
        (1 / 2 : ℝ) * dotProduct
          (C_t.mulVec (-((A_underᵀ)⁻¹ * B_t).mulVec u.ofLp + (A_underᵀ)⁻¹.mulVec v.ofLp))
          (-((A_underᵀ)⁻¹ * B_t).mulVec u.ofLp + (A_underᵀ)⁻¹.mulVec v.ofLp)) =
        fun y' => t * h y' +
          (dotProduct (A_t.mulVec u.ofLp)
            (-((A_underᵀ)⁻¹ * B_t).mulVec u.ofLp + (A_underᵀ)⁻¹.mulVec v.ofLp) +
          (1 / 2 : ℝ) * dotProduct (B_t.mulVec u.ofLp) u.ofLp +
          (1 / 2 : ℝ) * dotProduct
            (C_t.mulVec (-((A_underᵀ)⁻¹ * B_t).mulVec u.ofLp + (A_underᵀ)⁻¹.mulVec v.ofLp))
            (-((A_underᵀ)⁻¹ * B_t).mulVec u.ofLp + (A_underᵀ)⁻¹.mulVec v.ofLp)) := by
      ext y'; ring
    rw [hc, fderiv_const_mul_add_const]
    simp only [smul_apply, smul_eq_mul, real_inner_smul_left, hgrad]
  · intro ξ
    simp only [unperturbedNormalMap_apply, normalForm_def, sub_self, inner_zero_left,
      fderiv_const_apply, zero_apply]
  · intro η
    simp only [unperturbedNormalMap_apply, normalForm_def]
    let vHat : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (-((A_underᵀ)⁻¹ * B_t).mulVec u.ofLp + (A_underᵀ)⁻¹.mulVec v.ofLp)
    have hfun : (fun v' : EuclideanSpace ℝ (Fin m) =>
        t * h y + dotProduct (A_t.mulVec u.ofLp) v'.ofLp +
          (1 / 2 : ℝ) * dotProduct (B_t.mulVec u.ofLp) u.ofLp +
          (1 / 2 : ℝ) * dotProduct (C_t.mulVec v'.ofLp) v'.ofLp) =
        fun v' =>
          (t * h y + (1 / 2 : ℝ) * dotProduct (B_t.mulVec u.ofLp) u.ofLp) +
            dotProduct (A_t.mulVec u.ofLp) v'.ofLp +
            (1 / 2 : ℝ) * dotProduct (C_t.mulVec v'.ofLp) v'.ofLp := by
      ext v'; ring
    rw [hfun]
    change inner ℝ (WithLp.toLp 2 ((A_under - C_t * (A_underᵀ)⁻¹ * B_t).mulVec u.ofLp +
        (C_t * (A_underᵀ)⁻¹).mulVec v.ofLp) - u) η =
      fderiv ℝ (fun v' : EuclideanSpace ℝ (Fin m) =>
        (t * h y + (1 / 2 : ℝ) * dotProduct (B_t.mulVec u.ofLp) u.ofLp) +
          dotProduct (A_t.mulVec u.ofLp) v'.ofLp +
          (1 / 2 : ℝ) * dotProduct (C_t.mulVec v'.ofLp) v'.ofLp) vHat η
    rw [fderiv_const_add_dot_symm_quad _ _ hC vHat η]
    have hvec : (A_under - C_t * (A_underᵀ)⁻¹ * B_t).mulVec u.ofLp +
        (C_t * (A_underᵀ)⁻¹).mulVec v.ofLp - u.ofLp =
        A_t.mulVec u.ofLp + C_t.mulVec vHat.ofLp := by
      simp only [vHat, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, hA_under, Matrix.add_mulVec, Matrix.one_mulVec]
      ext i; simp [Matrix.mul_assoc]; ring
    have hsub : (WithLp.toLp 2 ((A_under - C_t * (A_underᵀ)⁻¹ * B_t).mulVec u.ofLp +
        (C_t * (A_underᵀ)⁻¹).mulVec v.ofLp) - u) =
        WithLp.toLp 2 (A_t.mulVec u.ofLp + C_t.mulVec vHat.ofLp) := by
      ext i; simpa using congrFun hvec i
    rw [hsub, inner_toLp_left]
  · intro η
    simp only [unperturbedNormalMap_apply, normalForm_def]
    let vHat : Fin m → ℝ :=
      -((A_underᵀ)⁻¹ * B_t).mulVec u.ofLp + (A_underᵀ)⁻¹.mulVec v.ofLp
    have hdotA : ∀ u' : EuclideanSpace ℝ (Fin m),
        dotProduct (A_t.mulVec u'.ofLp) vHat = dotProduct (A_tᵀ.mulVec vHat) u'.ofLp := by
      intro u'
      rw [dotProduct_comm _ vHat, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hfun : (fun u' : EuclideanSpace ℝ (Fin m) =>
        t * h y + dotProduct (A_t.mulVec u'.ofLp) vHat +
          (1 / 2 : ℝ) * dotProduct (B_t.mulVec u'.ofLp) u'.ofLp +
          (1 / 2 : ℝ) * dotProduct (C_t.mulVec vHat) vHat) =
        fun u' =>
          (t * h y + (1 / 2 : ℝ) * dotProduct (C_t.mulVec vHat) vHat) +
            dotProduct (A_tᵀ.mulVec vHat) u'.ofLp +
            (1 / 2 : ℝ) * dotProduct (B_t.mulVec u'.ofLp) u'.ofLp := by
      ext u'; rw [hdotA u']; ring
    rw [hfun, fderiv_const_add_dot_symm_quad _ _ hB u η]
    have hAT_mulVec : A_underᵀ.mulVec vHat = v.ofLp - B_t.mulVec u.ofLp := by
      dsimp only [vHat]
      rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        hAT_mul, Matrix.one_mul, Matrix.mulVec_mulVec, hAT_mul, Matrix.one_mulVec]
      ext i; simp; ring
    have hvec : v.ofLp - vHat = A_tᵀ.mulVec vHat + B_t.mulVec u.ofLp := by
      have hsub : A_underᵀ.mulVec vHat = vHat + A_tᵀ.mulVec vHat := by
        rw [hA_under, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mulVec,
          Matrix.one_mulVec]
      rw [hsub] at hAT_mulVec
      ext i
      have hi := congrFun hAT_mulVec i
      simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    have hsub : v - WithLp.toLp 2 vHat =
        WithLp.toLp 2 (A_tᵀ.mulVec vHat + B_t.mulVec u.ofLp) := by
      ext i; simpa using congrFun hvec i
    rw [hsub, inner_toLp_left]

/-- Whenever $B_t$ and $C_t$ are symmetric and $\underline{A_t}$ is invertible, the
normal-form monodromy matrix $\Omega$ belongs to $\mathrm{Sp}_{2m}(\mathbb{R})$
(§2, `main.tex:255-263`). -/
theorem normalFormMatrix_mem_symplecticGroup {m : ℕ}
    {A_under B_t C_t : Matrix (Fin m) (Fin m) ℝ}
    (hB : B_t.IsSymm) (hC : C_t.IsSymm) (hA : IsUnit A_under.det) :
    normalFormMatrix A_under B_t C_t ∈ Matrix.symplecticGroup (Fin m) ℝ := by
  rw [normalFormMatrix_def, SymplecticGroup.fromBlocks_mem_iff]
  have hAT : IsUnit A_underᵀ.det := by rw [Matrix.det_transpose]; exact hA
  have hmul1 : A_underᵀ * (A_underᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAT
  have hmul2 : A_under⁻¹ * A_under = 1 := Matrix.nonsing_inv_mul _ hA
  have hinvT : ((A_underᵀ)⁻¹)ᵀ = A_under⁻¹ := by
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_neg,
      hB.eq, hC.eq, hinvT, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A_underᵀ (A_underᵀ)⁻¹ B_t, hmul1, Matrix.one_mul, hmul2,
      Matrix.mul_one]
    abel
  · simp only [Matrix.transpose_mul, hC.eq, hinvT, Matrix.mul_assoc]
  · simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_neg,
      hB.eq, hC.eq, hinvT, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc, hmul1]
    abel

/-- For every $\xi \in \mathbb{R}^n$, the unperturbed normal-form map leaves
$\mathbb{T}_\xi$ invariant and acts on it by angle translation $x \mapsto x + t\omega(\xi)$
(§2, `main.tex:264`). -/
theorem unperturbedNormalMap_preserves_invariantTorus {n m : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A_under B_t C_t : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (unperturbedTorusMap ω A_under B_t C_t t) '' invariantTorus ξ = invariantTorus ξ ∧
      ∀ p ∈ invariantTorus ξ,
        unperturbedTorusMap ω A_under B_t C_t t p =
          (p.1 + liftToTorus (t • ω ξ), 0, ξ, 0) := by
  have hact : ∀ p ∈ invariantTorus (m := m) ξ,
      unperturbedTorusMap ω A_under B_t C_t t p =
        (p.1 + liftToTorus (t • ω ξ), 0, ξ, 0) := by
    intro ⟨x, u, y, v⟩ hp
    rw [mem_invariantTorus_iff] at hp
    obtain ⟨hu, hy, hv⟩ := hp
    dsimp only at hu hy hv
    rw [hu, hy, hv]
    simp [unperturbedTorusMap_apply, Matrix.mulVec_zero]
  refine ⟨?_, hact⟩
  ext ⟨x', u', y', v'⟩
  simp only [Set.mem_image, mem_invariantTorus_iff]
  constructor
  · rintro ⟨⟨x, u, y, v⟩, ⟨hu, hy, hv⟩, hEq⟩
    dsimp only at hu hy hv
    rw [hu, hy, hv] at hEq
    simp only [unperturbedTorusMap_apply, WithLp.ofLp_zero, Matrix.mulVec_zero,
      add_zero, neg_zero, WithLp.toLp_zero, Prod.mk.injEq] at hEq
    rcases hEq with ⟨_, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hu', hy', hv'⟩
    rw [hu', hy', hv']
    refine ⟨(x' - liftToTorus (t • ω ξ), 0, ξ, 0), ⟨rfl, rfl, rfl⟩, ?_⟩
    simp [unperturbedTorusMap_apply, Matrix.mulVec_zero]

/-! ## §2 Elliptic Diagonal Parameterization and Eigenvalues -/

/-- Under $\underline{A_t} = \sec \theta^t$ and $B_t = C_t = \tan \theta^t$, the normal-form
matrix $\Omega$ reduces to the elliptic block rotation matrix (eq. (2.1), `main.tex:270-284`). -/
theorem normalFormMatrix_secDiag_tanDiag {m : ℕ} (θ : Fin m → ℝ)
    (hcos : ∀ j : Fin m, Real.cos (θ j) ≠ 0) :
    normalFormMatrix (secDiag θ) (tanDiag θ) (tanDiag θ) = ellipticRotMatrix θ := by
  rw [normalFormMatrix_def, ellipticRotMatrix_def, secDiag_def, tanDiag_def]
  have hinv : (Matrix.diagonal (fun j => (Real.cos (θ j))⁻¹))ᵀ⁻¹ =
      Matrix.diagonal (fun j => Real.cos (θ j)) := by
    rw [Matrix.diagonal_transpose]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j
    exact inv_mul_cancel₀ (hcos j)
  rw [hinv]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub, Matrix.diagonal_neg]
  congr 1
  · ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      have hc := hcos i
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hc]
      nlinarith [Real.sin_sq_add_cos_sq (θ i)]
    · rfl
  · ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ (hcos i)]
    · rfl
  · ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ (hcos i)]
    · rfl

/-- The elliptic block rotation matrix belongs to $\mathrm{Sp}_{2m}(\mathbb{R})$
(`main.tex:277-284`). -/
theorem ellipticRotMatrix_mem_symplecticGroup {m : ℕ} (θ : Fin m → ℝ) :
    ellipticRotMatrix θ ∈ Matrix.symplecticGroup (Fin m) ℝ := by
  rw [ellipticRotMatrix_def, SymplecticGroup.fromBlocks_mem_iff]
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
  refine ⟨?_, ?_, ?_⟩
  · congr 1; ext j; ring
  · congr 1; ext j; ring
  · rw [← Matrix.diagonal_one]
    congr 1; ext j
    nlinarith [Real.sin_sq_add_cos_sq (θ j)]

/-- For each $j \in \{1, \dots, m\}$, the complexified elliptic rotation matrix has explicit
nonzero eigenvectors with eigenvalues $e^{\pm i \theta_j}$ (`main.tex:285`). -/
theorem ellipticRotMatrix_eigenvalues {m : ℕ} (θ : Fin m → ℝ) (j : Fin m) :
    let M := (ellipticRotMatrix θ).map Complex.ofReal
    let vPlus : Fin m ⊕ Fin m → ℂ := Sum.elim (Pi.single j 1) (Pi.single j Complex.I)
    let vMinus : Fin m ⊕ Fin m → ℂ := Sum.elim (Pi.single j 1) (Pi.single j (-Complex.I))
    vPlus ≠ 0 ∧
      M.mulVec vPlus = Complex.exp (Complex.I * (θ j : ℂ)) • vPlus ∧
    vMinus ≠ 0 ∧
      M.mulVec vMinus = Complex.exp (-Complex.I * (θ j : ℂ)) • vMinus := by
  dsimp only
  have hvp : Sum.elim (Pi.single j (1 : ℂ)) (Pi.single j Complex.I) ≠ 0 := by
    intro h
    have h0 := congrFun h (Sum.inl j)
    simp at h0
  have hvm : Sum.elim (Pi.single j (1 : ℂ)) (Pi.single j (-Complex.I)) ≠ 0 := by
    intro h
    have h0 := congrFun h (Sum.inl j)
    simp at h0
  have hM : (ellipticRotMatrix θ).map Complex.ofReal =
      Matrix.fromBlocks
        (Matrix.diagonal (fun k => (Real.cos (θ k) : ℂ)))
        (Matrix.diagonal (fun k => (Real.sin (θ k) : ℂ)))
        (Matrix.diagonal (fun k => -(Real.sin (θ k) : ℂ)))
        (Matrix.diagonal (fun k => (Real.cos (θ k) : ℂ))) := by
    rw [ellipticRotMatrix_def, Matrix.fromBlocks_map]
    congr 1 <;> ext i k <;> simp [Matrix.diagonal_apply] <;> split_ifs <;> simp
  have hexp_pos : Complex.exp (Complex.I * (θ j : ℂ)) =
      (Real.cos (θ j) : ℂ) + (Real.sin (θ j) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-Complex.I * (θ j : ℂ)) =
      (Real.cos (θ j) : ℂ) - (Real.sin (θ j) : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ j : ℂ) = ((-θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]
  refine ⟨hvp, ?_, hvm, ?_⟩
  · rw [hM]
    ext x
    rcases x with k | k
    · simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with hk
      · subst hk; rw [hexp_pos]; ring
      · simp
    · simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with hk
      · subst hk; rw [hexp_pos]; ring_nf; rw [Complex.I_sq]; ring
      · simp
  · rw [hM]
    ext x
    rcases x with k | k
    · simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with hk
      · subst hk; rw [hexp_neg]; ring
      · simp
    · simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with hk
      · subst hk; rw [hexp_neg]; ring_nf; rw [Complex.I_sq]; ring
      · simp

/-! ## §4–§5 Homological $2 \times 2$ Block Matrix and Determinant Bounds -/

/-- The $2 \times 2$ Fourier-mode coefficient matrix of the homological equation (4.7)
`\label{e042}` (`main.tex:586-591, 630-635, 1057-1064`). -/
noncomputable def homologicalBlockMatrix (α θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * α) * (Real.cos θ)⁻¹ - 1, -(Real.tan θ : ℂ);
    Complex.exp (Complex.I * α) * (Real.tan θ : ℂ),
    Complex.exp (Complex.I * α) - (Real.cos θ)⁻¹]

lemma homologicalBlockMatrix_def (α θ : ℝ) :
    homologicalBlockMatrix α θ =
      !![Complex.exp (Complex.I * α) * (Real.cos θ)⁻¹ - 1, -(Real.tan θ : ℂ);
        Complex.exp (Complex.I * α) * (Real.tan θ : ℂ),
        Complex.exp (Complex.I * α) - (Real.cos θ)⁻¹] := by
  rfl

@[simp]
lemma homologicalBlockMatrix_apply (α θ : ℝ) (i j : Fin 2) :
    homologicalBlockMatrix α θ i j =
      (!![Complex.exp (Complex.I * α) * (Real.cos θ)⁻¹ - 1, -(Real.tan θ : ℂ);
        Complex.exp (Complex.I * α) * (Real.tan θ : ℂ),
        Complex.exp (Complex.I * α) - (Real.cos θ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rfl

/-- Exact determinant formula for the $2 \times 2$ homological block matrix
(Remark 5.3 `\label{re11}`, `main.tex:1061`). -/
theorem det_homologicalBlockMatrix (α θ : ℝ) (hcos : Real.cos θ ≠ 0) :
    (homologicalBlockMatrix α θ).det =
      2 * ((Real.cos θ)⁻¹ : ℂ) * Complex.exp (Complex.I * α) *
        (Complex.cos α - Complex.cos θ) := by
  rw [Matrix.det_fin_two, homologicalBlockMatrix_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcosC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have htan : (Real.tan θ : ℂ) = (Real.sin θ : ℂ) / (Real.cos θ : ℂ) := by
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have htrig : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hexp_pos : Complex.exp (Complex.I * α) =
      Complex.cos α + Complex.sin α * Complex.I := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I]
  have hexp_neg : Complex.exp (-(Complex.I * α)) =
      Complex.cos α - Complex.sin α * Complex.I := by
    rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg]
  have h2cos : 2 * Complex.cos (α : ℂ) =
      Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α)) := by
    rw [hexp_pos, hexp_neg]
    ring
  have hmul_exp : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [htan, Complex.ofReal_inv, ← Complex.ofReal_cos (x := θ)]
  field_simp [hcosC]
  calc
    (Complex.exp (Complex.I * ↑α) - ↑(Real.cos θ)) *
          (Complex.exp (Complex.I * ↑α) * ↑(Real.cos θ) - 1) -
        -(Complex.exp (Complex.I * ↑α) * ↑(Real.sin θ) ^ 2)
        = (Complex.exp (Complex.I * ↑α)) ^ 2 * ↑(Real.cos θ) -
            Complex.exp (Complex.I * ↑α) *
              ((↑(Real.cos θ)) ^ 2 - (↑(Real.sin θ)) ^ 2 + 1) +
            ↑(Real.cos θ) := by ring
    _ = (Complex.exp (Complex.I * ↑α)) ^ 2 * ↑(Real.cos θ) -
          2 * Complex.exp (Complex.I * ↑α) * (↑(Real.cos θ)) ^ 2 + ↑(Real.cos θ) := by
          rw [eq_sub_of_add_eq htrig]; ring
    _ = Complex.exp (Complex.I * ↑α) * ↑(Real.cos θ) *
          (Complex.exp (Complex.I * ↑α) + Complex.exp (-(Complex.I * ↑α)) -
            2 * ↑(Real.cos θ)) := by
          linear_combination -↑(Real.cos θ) * hmul_exp
    _ = Complex.exp (Complex.I * ↑α) * ↑(Real.cos θ) * 2 *
          (Complex.cos ↑α - ↑(Real.cos θ)) := by
          rw [← h2cos]
          ring

/-- At $k = 0$ ($\alpha = 0$), when $\cos \theta > 0$,
$\|\det M_0\| = 2(\sec \theta - 1)$ (Remark 5.3 `\label{re11}`, `main.tex:1063`). -/
theorem norm_det_homologicalBlockMatrix_zero (θ : ℝ) (hcos : 0 < Real.cos θ) :
    ‖(homologicalBlockMatrix 0 θ).det‖ = 2 * ((Real.cos θ)⁻¹ - 1) := by
  rw [det_homologicalBlockMatrix 0 θ hcos.ne']
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.cos_zero]
  have hcosC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos.ne'
  have hreal : (2 * ((Real.cos θ)⁻¹ : ℂ) * (1 - Complex.cos (θ : ℂ))) =
      ((2 * ((Real.cos θ)⁻¹ - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_inv,
      Complex.ofReal_one]
    field_simp [hcosC]
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  have hle : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hinv : 1 ≤ (Real.cos θ)⁻¹ := (one_le_inv₀ hcos).mpr hle
  linarith

/-- Determinant norm bound $|\det A| \le d!\, l^d$ for a $d \times d$ complex matrix
with entries bounded by $l$ (Remark 4.2 `\label{re003}`, `main.tex:633`). -/
theorem norm_det_le_factorial_mul_max_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (l : ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ l) :
    ‖A.det‖ ≤ (Nat.factorial d : ℝ) * l ^ d := by
  rw [Matrix.det_apply]
  calc
    ‖∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, A (σ i) i‖
        ≤ ∑ σ : Equiv.Perm (Fin d),
            ‖(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, ‖A (σ i) i‖ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [zsmul_eq_mul, norm_mul, norm_prod]
          have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul]
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), ∏ _i : Fin d, l := by
          refine Finset.sum_le_sum fun σ _ => Finset.prod_le_prod₀
            (fun i _ => norm_nonneg (A (σ i) i)) (fun i _ => hA (σ i) i)
    _ = (Nat.factorial d : ℝ) * l ^ d := by
          simp [Fintype.card_perm]

/-! ## §4–§5 Parameter Recursion and Small-$t$ Asymptotics -/

/-- Remark 4.3 upper-bound induction (`main.tex:739-744`): if
$c\varepsilon_v \le \frac{1}{2^{v+2} - 1}$ and $B_{v+1} \le \frac{B_v}{1 - c\varepsilon_v}$,
then $B_v \le \left(\sum_{i=0}^v 2^{-i}\right) B_0$ and $B_v \le 2 B_0$ for all
$v \in \mathbb{N}$. -/
theorem kam_B_upper_bound {B cε : ℕ → ℝ} (hB0 : 0 ≤ B 0)
    (hcε : ∀ v : ℕ, cε v ≤ 1 / ((2 : ℝ) ^ (v + 2) - 1))
    (hstep : ∀ v : ℕ, B (v + 1) ≤ B v / (1 - cε v)) (v : ℕ) :
    B v ≤ (∑ i ∈ Finset.range (v + 1), (1 / 2 : ℝ) ^ i) * B 0 ∧ B v ≤ 2 * B 0 := by
  have hsum_id : ∀ k : ℕ,
      ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i = 2 - (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp; norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hmain : ∀ k : ℕ, B k ≤ (∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i) * B 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
        have h : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hdenom_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) - 1 := by linarith
      have hcε_lt1 : cε k < 1 := by
        have hk := hcε k
        have hlt : 1 / ((2 : ℝ) ^ (k + 2) - 1) < 1 := by
          rw [div_lt_one hdenom_pos]
          linarith
        linarith
      have h1mc_pos : 0 < 1 - cε k := sub_pos.mpr hcε_lt1
      have h1mc_ge : ((2 : ℝ) ^ (k + 2) - 2) / ((2 : ℝ) ^ (k + 2) - 1) ≤ 1 - cε k := by
        have hk := hcε k
        have heq : ((2 : ℝ) ^ (k + 2) - 2) / ((2 : ℝ) ^ (k + 2) - 1) =
            1 - 1 / ((2 : ℝ) ^ (k + 2) - 1) := by
          field_simp [hdenom_pos.ne']
          ring
        linarith
      have hratio_pos : (0 : ℝ) < ((2 : ℝ) ^ (k + 2) - 2) / ((2 : ℝ) ^ (k + 2) - 1) :=
        div_pos (by linarith) hdenom_pos
      have hinv_le : (1 - cε k)⁻¹ ≤ ((2 : ℝ) ^ (k + 2) - 1) / ((2 : ℝ) ^ (k + 2) - 2) := by
        have h := inv_anti₀ hratio_pos h1mc_ge
        simpa [inv_div] using h
      have hSk_nonneg : 0 ≤ ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hSk_prod : (∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i) *
          (((2 : ℝ) ^ (k + 2) - 1) / ((2 : ℝ) ^ (k + 2) - 2)) =
          ∑ i ∈ Finset.range (k + 2), (1 / 2 : ℝ) ^ i := by
        rw [hsum_id k, hsum_id (k + 1)]
        set p : ℝ := (2 : ℝ) ^ k
        have hp : p ≠ 0 := by positivity
        have hp1 : (1 : ℝ) ≤ p := one_le_pow₀ (by norm_num)
        have h2p1 : 2 * p - 1 ≠ 0 := by linarith
        have hhalf : (1 / 2 : ℝ) ^ k = p⁻¹ := by simp [p, one_div, inv_pow]
        have hhalf1 : (1 / 2 : ℝ) ^ (k + 1) = (2 * p)⁻¹ := by
          rw [pow_succ, hhalf, mul_inv]; ring
        have hpow2 : (2 : ℝ) ^ (k + 2) = 4 * p := by simp [p]; ring
        rw [hhalf, hhalf1, hpow2]
        have h1 : 2 - p⁻¹ = (2 * p - 1) / p := by field_simp [hp]
        have h2 : (4 * p - 1) / (4 * p - 2) = (4 * p - 1) / (2 * (2 * p - 1)) := by
          congr 1; ring
        have h3 : 2 - (2 * p)⁻¹ = (4 * p - 1) / (2 * p) := by field_simp [hp]; ring
        rw [h1, h2, h3]
        field_simp [hp, h2p1]
      calc
        B (k + 1) ≤ B k / (1 - cε k) := hstep k
        _ ≤ ((∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i) * B 0) / (1 - cε k) :=
          div_le_div_of_nonneg_right ih h1mc_pos.le
        _ = ((∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i) * B 0) * (1 - cε k)⁻¹ :=
          div_eq_mul_inv _ _
        _ ≤ ((∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i) * B 0) *
            (((2 : ℝ) ^ (k + 2) - 1) / ((2 : ℝ) ^ (k + 2) - 2)) :=
          mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hSk_nonneg hB0)
        _ = (∑ i ∈ Finset.range (k + 2), (1 / 2 : ℝ) ^ i) * B 0 := by
          rw [mul_right_comm, hSk_prod]
  have hbv := hmain v
  refine ⟨hbv, ?_⟩
  have hle2 : ∑ i ∈ Finset.range (v + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
    rw [hsum_id v]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v := by positivity
    linarith
  exact le_trans hbv (mul_le_mul_of_nonneg_right hle2 hB0)

/-- Repaired lower bound for Remark 4.3 (`main.tex:745-747`): under the smallness bound
$c\varepsilon_v \le 2^{-(v+2)}$ and $B_{v+1} \ge \frac{B_v}{1 + c\varepsilon_v}$, the invariant
$\left(\frac{1}{2} + 2^{-(v+1)}\right) B_0 \le B_v$ yields $\frac{1}{2} B_0 \le B_v$ for all
$v \in \mathbb{N}$. -/
theorem kam_B_lower_bound_repaired {B cε : ℕ → ℝ} (hB0 : 0 ≤ B 0)
    (hcε0 : ∀ v : ℕ, 0 ≤ cε v)
    (hcε1 : ∀ v : ℕ, cε v ≤ (1 / 2 : ℝ) ^ (v + 2))
    (hstep : ∀ v : ℕ, B v / (1 + cε v) ≤ B (v + 1)) (v : ℕ) :
    (1 / 2 : ℝ) * B 0 ≤ B v := by
  have hmain : ∀ k : ℕ, ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1)) * B 0 ≤ B k := by
    intro k
    induction k with
    | zero =>
      norm_num
    | succ k ih =>
      set x : ℝ := (1 / 2 : ℝ) ^ (k + 2)
      have hx_pos : 0 < x := by positivity
      have hx_le : x ≤ 1 / 4 := by
        have h : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith
      have h1pc_pos : 0 < 1 + cε k := by linarith [hcε0 k]
      have h1pc_le : 1 + cε k ≤ 1 + x := by linarith [hcε1 k]
      have hstep_ineq : ((1 / 2 : ℝ) + x) * (1 + x) ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1) := by
        have hk1 : (1 / 2 : ℝ) ^ (k + 1) = 2 * x := by
          simp only [x, pow_succ]
          ring
        rw [hk1]
        nlinarith
      have hdiv : ((1 / 2 : ℝ) + x) * B 0 ≤
          (((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1)) * B 0) / (1 + cε k) := by
        rw [le_div_iff₀ h1pc_pos]
        calc
          ((1 / 2 : ℝ) + x) * B 0 * (1 + cε k)
              ≤ ((1 / 2 : ℝ) + x) * B 0 * (1 + x) :=
                mul_le_mul_of_nonneg_left h1pc_le (mul_nonneg (by positivity) hB0)
          _ = (((1 / 2 : ℝ) + x) * (1 + x)) * B 0 := by ring
          _ ≤ ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1)) * B 0 :=
                mul_le_mul_of_nonneg_right hstep_ineq hB0
      calc
        ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1 + 1)) * B 0 = ((1 / 2 : ℝ) + x) * B 0 := by
          simp [x]
        _ ≤ (((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1)) * B 0) / (1 + cε k) := hdiv
        _ ≤ B k / (1 + cε k) := div_le_div_of_nonneg_right ih h1pc_pos.le
        _ ≤ B (k + 1) := hstep k
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (v + 1) := by positivity
  calc
    (1 / 2 : ℝ) * B 0 ≤ ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (v + 1)) * B 0 := by nlinarith
    _ ≤ B v := hmain v

/-- Counterexample to the arithmetic claim $2 - \sum_{i=0}^v 2^{-i} \ge \frac{1}{2}$ in
Remark 4.3 (`main.tex:747`): at $v = 2$, $2 - \sum_{i=0}^2 2^{-i} = \frac{1}{4} < \frac{1}{2}$. -/
theorem remark_4_3_lower_step_counterexample :
    (2 : ℝ) - ∑ i ∈ Finset.range 3, (1 / 2 : ℝ) ^ i = 1 / 4 ∧
      (2 : ℝ) - ∑ i ∈ Finset.range 3, (1 / 2 : ℝ) ^ i < 1 / 2 := by
  norm_num [Finset.sum_range_succ]

/-- Small-$t$ asymptotics $\lim_{t \to 0^+} |\arctan(t b)| / t = |b|$
(`main.tex:910`). -/
theorem tendsto_abs_arctan_mul_div (b : ℝ) :
    Filter.Tendsto (fun t : ℝ => |Real.arctan (t * b)| / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds |b|) := by
  have hderiv : HasDerivAt (fun t : ℝ => Real.arctan (t * b)) b 0 := by
    have hmul : HasDerivAt (fun t : ℝ => t * b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
    have hcomp := (Real.hasDerivAt_arctan (0 * b)).comp 0 hmul
    simpa [Function.comp_def] using hcomp
  have hslope := hderiv.tendsto_slope_zero
  simp only [zero_add, zero_mul, Real.arctan_zero, sub_zero, smul_eq_mul] at hslope
  have hIoi : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) {0}ᶜ :=
    nhdsWithin_mono 0 fun x hx => ne_of_gt hx
  have htabs : Filter.Tendsto (fun t : ℝ => |t⁻¹ * Real.arctan (t * b)|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds |b|) :=
    (continuous_abs.tendsto b).comp (hslope.mono_left hIoi)
  refine htabs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  rw [abs_mul, abs_inv, abs_of_pos htpos, inv_mul_eq_div]

/-- Global bound $|\arctan(t b)| \le |t b| \le \frac{3}{2} |b t|$ for all $t, b \in \mathbb{R}$
(`main.tex:912-914`, holding without any small-$t$ restriction). -/
theorem abs_arctan_le_three_halves (t b : ℝ) :
    |Real.arctan (t * b)| ≤ |t * b| ∧ |t * b| ≤ (3 / 2 : ℝ) * |b * t| := by
  refine ⟨Real.abs_arctan_le_abs, ?_⟩
  rw [mul_comm t b]
  have habs : 0 ≤ |b * t| := abs_nonneg _
  linarith

/-! ## §5 Small-Divisor Monotonicity and Series Convergence -/

/-- Comparison between $(1 + |k|)^{-\tau}$ and $|k|^{-\tau}$ for $k \neq 0$
(`main.tex:1055`). -/
theorem smallDivisor_le_of_l1IntNorm {n : ℕ} {k : Fin n → ℤ} (hk : k ≠ 0)
    {t γ τ : ℝ} (ht : 0 ≤ t) (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) :
    t * γ / (1 + (l1IntNorm k : ℝ)) ^ τ ≤ t * γ / (l1IntNorm k : ℝ) ^ τ := by
  have hkpos : 0 < (l1IntNorm k : ℝ) := by
    exact_mod_cast l1IntNorm_pos_of_ne_zero hk
  have hden_le : (l1IntNorm k : ℝ) ^ τ ≤ (1 + (l1IntNorm k : ℝ)) ^ τ :=
    Real.rpow_le_rpow hkpos.le (by linarith) hτ
  have hden_pos : 0 < (l1IntNorm k : ℝ) ^ τ := Real.rpow_pos_of_pos hkpos τ
  exact div_le_div_of_nonneg_left (mul_nonneg ht hγ) hden_pos hden_le

private lemma summable_melnikov_shell {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : (n : ℝ) - 1 + α ≤ -2) :
    Summable (fun r : ℕ =>
      if r = 0 then (0 : ℝ) else 2 * (n : ℝ) * (2 * (r : ℝ) + 1) ^ (n - 1) * (r : ℝ) ^ α) := by
  have hp : Summable (fun r : ℕ => ((r : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hdom : Summable (fun r : ℕ =>
      2 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * ((r : ℝ) ^ (2 : ℝ))⁻¹) :=
    hp.mul_left _
  refine Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) hdom
  · split_ifs
    · exact le_rfl
    · positivity
  · split_ifs with hr
    · positivity
    · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hr)
      have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
      have h2r1 : (2 * (r : ℝ) + 1) ^ (n - 1) ≤ (3 : ℝ) ^ (n - 1) * (r : ℝ) ^ (n - 1) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) (by linarith) (n - 1)
      have hpow_eq : (r : ℝ) ^ (n - 1) * (r : ℝ) ^ α = (r : ℝ) ^ ((n : ℝ) - 1 + α) := by
        rw [← Real.rpow_natCast (r : ℝ) (n - 1), ← Real.rpow_add hr0]
        congr 1
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn, Nat.cast_one]
        rw [this]
      have hexp_le : (r : ℝ) ^ ((n : ℝ) - 1 + α) ≤ ((r : ℝ) ^ (2 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hr0.le]
        exact Real.rpow_le_rpow_of_exponent_le hr1 hα
      calc
        2 * (n : ℝ) * (2 * (r : ℝ) + 1) ^ (n - 1) * (r : ℝ) ^ α
            ≤ 2 * (n : ℝ) * ((3 : ℝ) ^ (n - 1) * (r : ℝ) ^ (n - 1)) * (r : ℝ) ^ α := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le α)
              exact mul_le_mul_of_nonneg_left h2r1 (by positivity)
        _ = 2 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * ((r : ℝ) ^ (n - 1) * (r : ℝ) ^ α) := by ring
        _ = 2 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * (r : ℝ) ^ ((n : ℝ) - 1 + α) := by rw [hpow_eq]
        _ ≤ 2 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * ((r : ℝ) ^ (2 : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- Convergence of the first Melnikov shell sum $\bar{c}$ for $\tau \ge (n + 2)(\bar{n} + 1)$
(`main.tex:866`). -/
theorem summable_firstMelnikov_series {n : ℕ} (hn : 1 ≤ n) (nBar : ℕ) {τ : ℝ}
    (hτ : ((n : ℝ) + 2) * ((nBar : ℝ) + 1) ≤ τ) :
    Summable (fun r : ℕ =>
      if r = 0 then (0 : ℝ) else
        2 * (n : ℝ) * (2 * (r : ℝ) + 1) ^ (n - 1) *
          (r : ℝ) ^ (((nBar : ℝ) + 1 - τ) / ((nBar : ℝ) + 1))) := by
  refine summable_melnikov_shell hn ?_
  have hd : (0 : ℝ) < (nBar : ℝ) + 1 := by positivity
  have hdiv : ((n : ℝ) + 2) ≤ τ / ((nBar : ℝ) + 1) := (le_div_iff₀ hd).mpr hτ
  calc
    (n : ℝ) - 1 + ((nBar : ℝ) + 1 - τ) / ((nBar : ℝ) + 1)
        = (n : ℝ) - τ / ((nBar : ℝ) + 1) := by
          field_simp [hd.ne']
          ring
    _ ≤ -2 := by linarith

/-- Convergence of the second Melnikov shell sum $\bar{\bar{c}}$ for $\tau \ge (n + 2) L + 1$
(`main.tex:1001`). -/
theorem summable_secondMelnikov_series {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {τ : ℝ}
    (hτ : ((n : ℝ) + 2) * (L : ℝ) + 1 ≤ τ) :
    Summable (fun r : ℕ =>
      if r = 0 then (0 : ℝ) else
        2 * (n : ℝ) * (2 * (r : ℝ) + 1) ^ (n - 1) *
          (r : ℝ) ^ (-((τ - (L : ℝ) - 1) / (L : ℝ)))) := by
  refine summable_melnikov_shell hn ?_
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hdiv : (n : ℝ) + 2 ≤ (τ - 1) / (L : ℝ) := (le_div_iff₀ hLpos).mpr (by linarith)
  calc
    (n : ℝ) - 1 + -((τ - (L : ℝ) - 1) / (L : ℝ))
        = (n : ℝ) - (τ - 1) / (L : ℝ) := by
          field_simp [hLpos.ne']
          ring
    _ ≤ -2 := by linarith

/-- Geometric sum evaluation $\sum_{v=0}^\infty (\gamma^p / 2^{pv})^{1/p} = 2\gamma$
(`main.tex:868, 1003`). -/
theorem tsum_gamma_seq_le {γ : ℝ} {p : ℕ} (hγ : 0 ≤ γ) (hp : 1 ≤ p) :
    ∑' v : ℕ, (γ ^ p / (2 : ℝ) ^ (p * v)) ^ (1 / (p : ℝ)) = 2 * γ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hterm : (fun v : ℕ => (γ ^ p / (2 : ℝ) ^ (p * v)) ^ (1 / (p : ℝ))) =
      fun v : ℕ => γ * (1 / 2 : ℝ) ^ v := by
    ext v
    have hbase : γ ^ p / (2 : ℝ) ^ (p * v) = (γ / (2 : ℝ) ^ v) ^ p := by
      rw [div_pow, mul_comm p v, pow_mul]
    rw [hbase, ← Real.rpow_natCast (γ / (2 : ℝ) ^ v) p,
      ← Real.rpow_mul (div_nonneg hγ (by positivity)),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one, div_eq_mul_inv, one_div, inv_pow]
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  ring

/-- Bound $\sum_{v=0}^\infty (\gamma^{p L} / 2^{p L v})^{1/p} \le 2\gamma$ when
$0 \le \gamma \le 1$ and $L \ge 1$ (`main.tex:708, 867-868, 1002-1003`). -/
theorem tsum_gamma_seq_pow_le {γ : ℝ} {p L : ℕ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∑' v : ℕ, (γ ^ (p * L) / (2 : ℝ) ^ (p * L * v)) ^ (1 / (p : ℝ)) ≤ 2 * γ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsum : Summable (fun v : ℕ => (γ ^ p / (2 : ℝ) ^ (p * v)) ^ (1 / (p : ℝ))) := by
    have hterm : (fun v : ℕ => (γ ^ p / (2 : ℝ) ^ (p * v)) ^ (1 / (p : ℝ))) =
        fun v : ℕ => γ * (1 / 2 : ℝ) ^ v := by
      ext v
      have hbase : γ ^ p / (2 : ℝ) ^ (p * v) = (γ / (2 : ℝ) ^ v) ^ p := by
        rw [div_pow, mul_comm p v, pow_mul]
      rw [hbase, ← Real.rpow_natCast (γ / (2 : ℝ) ^ v) p,
        ← Real.rpow_mul (div_nonneg hγ0 (by positivity)),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one, div_eq_mul_inv, one_div, inv_pow]
    rw [hterm]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left γ
  have hsumL : Summable (fun v : ℕ => (γ ^ (p * L) / (2 : ℝ) ^ (p * L * v)) ^ (1 / (p : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun v => ?_) hsum
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact pow_le_pow_of_le_one hγ0 hγ1 (Nat.le_mul_of_pos_right p hL)
    · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right v (Nat.le_mul_of_pos_right p hL))
  calc
    ∑' v : ℕ, (γ ^ (p * L) / (2 : ℝ) ^ (p * L * v)) ^ (1 / (p : ℝ))
        ≤ ∑' v : ℕ, (γ ^ p / (2 : ℝ) ^ (p * v)) ^ (1 / (p : ℝ)) := by
          refine Summable.tsum_le_tsum (fun v => ?_) hsumL hsum
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
          · exact pow_le_pow_of_le_one hγ0 hγ1 (Nat.le_mul_of_pos_right p hL)
          · exact pow_le_pow_right₀ (by norm_num)
              (Nat.mul_le_mul_right v (Nat.le_mul_of_pos_right p hL))
    _ = 2 * γ := tsum_gamma_seq_le hγ0 hp

end

end Papers.arxiv_2402_14517
