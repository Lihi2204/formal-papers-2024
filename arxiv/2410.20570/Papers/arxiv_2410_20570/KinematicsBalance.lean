module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Benzi, Daniele La Pegna, Paolo
   Maria Mariano, "Spectra and pseudospectra in the evaluation of material stability in phase
   field schemes", arXiv:2410.20570 (v1), https://arxiv.org/abs/2410.20570. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2410_20570.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Continuum Kinematics, Observer Invariance, and Microstructural Balance Laws

Continuum kinematics, $\mathrm{SO}(3)$ observer transformations, objectivity of external power,
Cauchy flux representation, sub-ball Gauss–Green localization, and equivalence of external and
internal power under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2410_20570.motionDeformationMatrix_eq_one_add_displacementMatrix`,
  `smallStrain_motionDeformation_remainder_le`: kinematic decomposition and small-strain bound.
- `Papers.arxiv_2410_20570.deriv_observerPlace`, `pullback_deriv_observerPlace`,
  `deriv_observerPhase`, `observer_phase_rate_source_typo_counterexample`,
  `pullback_deriv_observerPhase`: $\mathrm{SO}(3)$ velocity and phase-rate transformations.
- `Papers.arxiv_2410_20570.externalPower_invariant_iff_integral_balances`,
  `existsUnique_mat3_of_additive_homogeneous`, `pointwise_balances_of_ball_balances`,
  `externalPower_eq_internalPower_of_pointwise_balances`, `inertialForce_eq_neg_rho_smul_accel`,
  `exists_unitBall_nonSymmStress_balance_witness`: balance laws and non-symmetric stress witness.

## Source correspondence
- `MB_DLP_PMM.tex` (`arXiv:2410.20570v1`), §§2–3 (`\label{Se2}`, lines 174–336, Eqs. `\label{IBF}`).

## Formalization Notes
- Section 3.1 (`MB_DLP_PMM.tex`, line 236) prints $\dot{\nu}' = \dot{\nu} + \dot{Q}\nu$; see
  `deriv_observerPhase`, `observer_phase_rate_source_typo_counterexample`, and
  `README.md#formalization-notes` (Note 1).
-/

public section
noncomputable section
namespace Papers.arxiv_2410_20570
open Filter Matrix MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

private def mat3EntryCLM (i j : Fin 3) : Mat3 →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1
    fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j
private lemma vec3_eq_sum_single (v : Vec3) : v = ∑ i : Fin 3, v i • EuclideanSpace.single i 1 := by
  ext j; fin_cases j <;> simp [Fin.sum_univ_three]
private lemma contDiff_mat3_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {M : E → Mat3} : ContDiff ℝ n M ↔ ∀ i j : Fin 3, ContDiff ℝ n (fun x ↦ M x i j) := by
  refine ⟨fun h i j ↦ (mat3EntryCLM i j).contDiff.comp h, fun h ↦ ?_⟩
  rw [show M = fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, M x i j • Matrix.single i j (1 : ℝ) by
    ext x k l; fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three, Matrix.single]]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (h i j).smul contDiff_const
private lemma contDiff_vec3_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {v : E → Vec3} : ContDiff ℝ n v ↔ ∀ i : Fin 3, ContDiff ℝ n (fun x ↦ v x i) :=
  ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h,
    fun h ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr h)⟩
private lemma continuousOn_vec3_iff {s : Set Vec3} {v : Vec3 → Vec3} :
    ContinuousOn v s ↔ ∀ i : Fin 3, ContinuousOn (fun x ↦ v x i) s :=
  ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn h, fun h ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr h)⟩
private lemma continuousOn_inner_vec3 {s : Set Vec3} {u v : Vec3 → Vec3}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) : ContinuousOn (fun x ↦ ⟪u x, v x⟫_ℝ) s := by
  rw [show (fun x ↦ ⟪u x, v x⟫_ℝ) = fun x ↦ ∑ i : Fin 3, v x i * u x i by
    ext x; simp [PiLp.inner_apply]]
  exact continuousOn_finsetSum _ fun i _ ↦
    (continuousOn_vec3_iff.mp hv i).mul (continuousOn_vec3_iff.mp hu i)
private lemma hasDerivAt_vec3_iff {v : ℝ → Vec3} {v' : Vec3} {t : ℝ} :
    HasDerivAt v v' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ v s i) (v' i) t := by
  refine ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h, fun h ↦ ?_⟩
  rw [funext fun s ↦ vec3_eq_sum_single (v s), vec3_eq_sum_single v']
  exact HasDerivAt.fun_sum fun i _ ↦ (h i).smul_const (EuclideanSpace.single i 1)
private lemma hasDerivAt_mat3_entry {M : ℝ → Mat3} {M' : Mat3} {t : ℝ}
    (hM : HasDerivAt M M' t) (i j : Fin 3) : HasDerivAt (fun s ↦ M s i j) (M' i j) t :=
  (mat3EntryCLM i j).hasFDerivAt.comp_hasDerivAt t hM
private lemma hasDerivAt_mat3Act {M : ℝ → Mat3} {M' : Mat3} {v : ℝ → Vec3} {v' : Vec3} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ mat3Act (M s) (v s)) (mat3Act M' (v t) + mat3Act (M t) v') t := by
  rw [hasDerivAt_vec3_iff]; intro i
  convert HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_mat3_entry hM i j).fun_mul (hasDerivAt_vec3_iff.mp hv j) using 1
  · ext s; simp [mat3Act_def, mulVec, dotProduct]
  · simp [mat3Act_def, mulVec, dotProduct, Finset.sum_add_distrib]
private lemma deformationMatrix_entry {w : Vec3 → Vec3} {x : Vec3} (hw : DifferentiableAt ℝ w x)
    (i A : Fin 3) : Matrix.deformationMatrix w x i A =
      fderiv ℝ (fun z ↦ w z i) x (EuclideanSpace.single A 1) := by
  let pi : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : HasFDerivAt (fun z ↦ w z i) (pi.comp (fderiv ℝ w x)) x :=
    pi.hasFDerivAt.comp x hw.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ← Matrix.deformationMatrix_mulVec]
  simp [pi, Matrix.toLpLin_apply]
private lemma transpose_mul_self_of_so3 {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.rightCauchyGreen_def Q).symm.trans
    (Matrix.rightCauchyGreen_eq_one_iff_mem_orthogonalGroup.mpr hQ.1)

/-! ### Section 2: Basic Kinematic Identities and Small-Strain Remainder -/

/-- Spatial Jacobian of `motionDisplacement y` equals `Matrix.displacementMatrix`. -/
theorem displacementMatrix_eq_deformationMatrix_motionDisplacement (y : Vec3 → ℝ → Vec3)
    (x : Vec3) (t : ℝ) : Matrix.displacementMatrix (fun z ↦ y z t) x =
      Matrix.deformationMatrix (fun z ↦ motionDisplacement y z t) x := by
  rw [Matrix.displacementMatrix_def, motionDisplacement_def]
/-- Deformation gradient decomposition $F(x, t) = I + \nabla u(x, t)$. -/
theorem motionDeformationMatrix_eq_one_add_displacementMatrix {y : Vec3 → ℝ → Vec3} {x : Vec3}
    {t : ℝ} (hy : DifferentiableAt ℝ (fun z ↦ y z t) x) :
    motionDeformationMatrix y x t = 1 + Matrix.displacementMatrix (fun z ↦ y z t) x := by
  rw [motionDeformationMatrix_def, Matrix.deformationMatrix_eq_add_one hy]
/-- Lagrangian time derivative identity $\dot{u}(x, t) = \dot{y}(x, t)$ via `HasDerivAt`. -/
theorem hasDerivAt_motionDisplacement {y : Vec3 → ℝ → Vec3} {x v : Vec3} {t : ℝ}
    (hy : HasDerivAt (fun s ↦ y x s) v t) : HasDerivAt (fun s ↦ motionDisplacement y x s) v t := by
  simpa only [motionDisplacement_apply] using hy.sub_const x
/-- Lagrangian velocity equality $\dot{u}(x, t) = \dot{y}(x, t)$. -/
theorem deriv_motionDisplacement (y : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    deriv (fun s ↦ motionDisplacement y x s) t = deriv (fun s ↦ y x s) t := by
  simp only [motionDisplacement_apply, deriv_sub_const]
/-- Lagrangian acceleration equality $\ddot{u}(x, t) = \ddot{y}(x, t)$. -/
theorem deriv_deriv_motionDisplacement (y : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    deriv (fun τ ↦ deriv (fun s ↦ motionDisplacement y x s) τ) t =
      deriv (fun τ ↦ deriv (fun s ↦ y x s) τ) t := by simp only [deriv_motionDisplacement]
/-- Coordinate partial-derivative entry formula $N_{i A} = \partial_{x_A} \nu^i$. -/
theorem phaseGradMatrix_apply {ν : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hν : DifferentiableAt ℝ (fun z ↦ ν z t) x) (i A : Fin 3) :
    phaseGradMatrix ν x t i A = fderiv ℝ (fun z ↦ ν z t i) x (EuclideanSpace.single A 1) := by
  rw [phaseGradMatrix_def, deformationMatrix_entry hν]
/-- Small-strain regime bound: when $\|\nabla u\|_F < \varepsilon$, the Frobenius norm of the
Green–St. Venant nonlinear remainder is at most $(\sqrt{3} / 2) \varepsilon^2$. -/
theorem smallStrain_motionDeformation_remainder_le {y : Vec3 → ℝ → Vec3} {x : Vec3} {t ε : ℝ}
    (hy : DifferentiableAt ℝ (fun z ↦ y z t) x)
    (hH : ‖Matrix.displacementMatrix (fun z ↦ y z t) x‖ < ε) :
    Matrix.IsWithinIstThreshold (Matrix.displacementMatrix (fun z ↦ y z t) x) ε ∧
      ‖Matrix.greenStVenant (motionDeformationMatrix y x t) -
          Matrix.infinitesimalStrain (Matrix.displacementMatrix (fun z ↦ y z t) x)‖ ≤
        (Real.sqrt 3 / 2) * ε ^ 2 := by
  have hIst := Matrix.isWithinIstThreshold_of_frobenius_norm_lt hH
  refine ⟨hIst, ?_⟩; rw [motionDeformationMatrix_eq_one_add_displacementMatrix hy]
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    hIst.frobenius_norm_greenStVenant_sub_infinitesimalStrain_le

/-! ### Section 3.1: Observers, Axial Spin, and Phase-Rate Transformations -/

/-- Axial spin vector $(S_{2 1}, S_{0 2}, S_{1 0}) \in \mathbb{R}^3$ of $S \in M_3(\mathbb{R})$. -/
def axialSpinVec (S : Mat3) : Vec3 := WithLp.toLp 2 ![S 2 1, S 0 2, S 1 0]
theorem axialSpinVec_def (S : Mat3) : axialSpinVec S = WithLp.toLp 2 ![S 2 1, S 0 2, S 1 0] := by
  rfl
@[simp, grind =] theorem ofLp_axialSpinVec (S : Mat3) :
    (axialSpinVec S).ofLp = ![S 2 1, S 0 2, S 1 0] := by rfl
/-- For skew-symmetric $S$, `crossProductMatrix` of `axialSpinVec S` equals $S$. -/
theorem crossProductMatrix_axialSpinVec {S : Mat3} (hS : Sᵀ = -S) :
    TauCeti.crossProductMatrix ℝ (axialSpinVec S).ofLp = S := by
  have hent : ∀ i j : Fin 3, S j i = -S i j := fun i j ↦ by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS i) j
  ext i j; rw [TauCeti.crossProductMatrix_apply, ofLp_axialSpinVec]
  fin_cases i <;> fin_cases j <;> simp <;>
    linarith [hent 0 0, hent 1 1, hent 2 2, hent 0 1, hent 0 2, hent 1 2]
/-- Every skew-symmetric $S \in M_3(\mathbb{R})$ has a unique axial vector in $\mathbb{R}^3$. -/
theorem existsUnique_axial_vector_of_skew {S : Mat3} (hS : Sᵀ = -S) :
    ∃! q : Vec3, TauCeti.crossProductMatrix ℝ q.ofLp = S := by
  refine ⟨axialSpinVec S, crossProductMatrix_axialSpinVec hS, fun q hq ↦ ?_⟩
  ext i; fin_cases i <;> [have h := congrFun (congrFun hq 2) 1;
    have h := congrFun (congrFun hq 0) 2; have h := congrFun (congrFun hq 1) 0] <;>
    simpa [axialSpinVec_def, TauCeti.crossProductMatrix_apply] using h
/-- Action of skew-symmetric $S$ equals cross product with `axialSpinVec S`. -/
theorem mat3Act_eq_vec3Cross_axialSpinVec {S : Mat3} (hS : Sᵀ = -S) (v : Vec3) :
    mat3Act S v = vec3Cross (axialSpinVec S) v := by
  conv_lhs => rw [← crossProductMatrix_axialSpinVec hS]
  rw [mat3Act_def, vec3Cross_def, TauCeti.crossProductMatrix_mulVec]
/-- Differentiating $Q(s)^\top Q(s) = I$ along $Q : \mathbb{R} \to \mathrm{SO}(3)$ yields
skew-symmetry of $Q(t)^\top \dot{Q}(t)$. -/
theorem transpose_mul_deriv_skew_of_mem_specialOrthogonalGroup {Q : ℝ → Mat3} {t : ℝ}
    (hQ : ∀ s, Q s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hQd : DifferentiableAt ℝ Q t) :
    ((Q t)ᵀ * deriv Q t)ᵀ = -((Q t)ᵀ * deriv Q t) := by
  ext i j
  have hconst : HasDerivAt (fun s ↦ ((Q s)ᵀ * Q s) i j) 0 t := by
    simpa only [fun s ↦ transpose_mul_self_of_so3 (hQ s)] using
      hasDerivAt_const t ((1 : Mat3) i j)
  have hzero : ∑ k : Fin 3, (deriv Q t k i * Q t k j + Q t k i * deriv Q t k j) = 0 :=
    (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hasDerivAt_mat3_entry hQd.hasDerivAt k i).fun_mul
        (hasDerivAt_mat3_entry hQd.hasDerivAt k j)).unique hconst
  simp only [transpose_apply, Matrix.mul_apply, Matrix.neg_apply]
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← hzero]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (· + _) (mul_comm _ _)
/-- Observer velocity transformation $\dot{y}' = \dot{a} + \dot{Q}(y - y_0) + Q\dot{y}$. -/
theorem deriv_observerPlace {a y : ℝ → Vec3} {Q : ℝ → Mat3} (y₀ : Vec3) {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hQ : DifferentiableAt ℝ Q t) (hy : DifferentiableAt ℝ y t) :
    deriv (fun s ↦ observerPlace (a s) y₀ (Q s) (y s)) t =
      deriv a t + mat3Act (deriv Q t) (y t - y₀) + mat3Act (Q t) (deriv y t) := by
  have hd := (ha.hasDerivAt.fun_add (hasDerivAt_mat3Act hQ.hasDerivAt
    (hy.hasDerivAt.sub_const y₀))).add_const y₀
  simp only [observerPlace_apply]; exact hd.deriv.trans (add_assoc _ _ _).symm
private lemma mat3Act_mul (A B : Mat3) (v : Vec3) :
    mat3Act (A * B) v = mat3Act A (mat3Act B v) := by ext i; simp [mat3Act_def, mulVec_mulVec]
private lemma mat3Act_add_right (A : Mat3) (u v : Vec3) :
    mat3Act A (u + v) = mat3Act A u + mat3Act A v := by ext i; simp [mat3Act_def, mulVec_add]
@[simp] private lemma mat3Act_one (v : Vec3) : mat3Act 1 v = v := by ext i; simp [mat3Act_def]
@[simp] private lemma mat3Act_zero_right (A : Mat3) : mat3Act A 0 = 0 := by
  ext i; simp [mat3Act_def]
/-- Pulled-back observer velocity $\dot{y}^\diamond = Q^\top \dot{y}' =
c + q \times (y - y_0) + \dot{y}$ along a differentiable $\mathrm{SO}(3)$ trajectory. -/
theorem pullback_deriv_observerPlace {a y : ℝ → Vec3} {Q : ℝ → Mat3} (y₀ : Vec3) {t : ℝ}
    (hQso : ∀ s, Q s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (ha : DifferentiableAt ℝ a t) (hQd : DifferentiableAt ℝ Q t) (hy : DifferentiableAt ℝ y t) :
    mat3Act (Q t)ᵀ (deriv (fun s ↦ observerPlace (a s) y₀ (Q s) (y s)) t) =
      pullbackVelocity (mat3Act (Q t)ᵀ (deriv a t)) (axialSpinVec ((Q t)ᵀ * deriv Q t))
        y₀ (y t) (deriv y t) := by
  rw [deriv_observerPlace y₀ ha hQd hy, mat3Act_add_right, mat3Act_add_right, ← mat3Act_mul,
    ← mat3Act_mul, transpose_mul_self_of_so3 (hQso t), mat3Act_one,
    mat3Act_eq_vec3Cross_axialSpinVec (transpose_mul_deriv_skew_of_mem_specialOrthogonalGroup
      hQso hQd), pullbackVelocity_apply]
/-- Leibniz time-rate $\dot{\nu}' = Q\dot{\nu} + \dot{Q}\nu$ for $\nu'(s) = Q(s)\nu(s)$. -/
theorem deriv_observerPhase {Q : ℝ → Mat3} {ν : ℝ → Vec3} {t : ℝ}
    (hQ : DifferentiableAt ℝ Q t) (hν : DifferentiableAt ℝ ν t) :
    deriv (fun s ↦ mat3Act (Q s) (ν s)) t =
      mat3Act (Q t) (deriv ν t) + mat3Act (deriv Q t) (ν t) :=
  (hasDerivAt_mat3Act hQ.hasDerivAt hν.hasDerivAt).deriv.trans (add_comm _ _)
/-- Smooth rotating $Q : \mathbb{R} \to \mathrm{SO}(3)$ with $\dot{Q}(0) \neq 0$ and smooth
$\nu : \mathbb{R} \to \mathbb{R}^3$ for which $\frac{\mathrm{d}}{\mathrm{d}s}(Q(s)\nu(s))\big|_{0}
\neq \dot{\nu}(0) + \dot{Q}(0)\nu(0)$. -/
theorem observer_phase_rate_source_typo_counterexample :
    ∃ (Q : ℝ → Mat3) (ν : ℝ → Vec3),
      ContDiff ℝ ∞ Q ∧ (∀ s : ℝ, Q s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      deriv Q 0 ≠ 0 ∧ ContDiff ℝ ∞ ν ∧
      deriv (fun s ↦ mat3Act (Q s) (ν s)) 0 ≠ deriv ν 0 + mat3Act (deriv Q 0) (ν 0) := by
  let Q : ℝ → Mat3 := fun s ↦ !![-Real.cos s, Real.sin s, 0; -Real.sin s, -Real.cos s, 0; 0, 0, 1]
  let ν : ℝ → Vec3 := fun s ↦ s • EuclideanSpace.single 0 1
  have hQ_smooth : ContDiff ℝ ∞ Q := contDiff_mat3_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Q, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      [exact Real.contDiff_cos.neg; exact Real.contDiff_sin; exact contDiff_const;
       exact Real.contDiff_sin.neg; exact Real.contDiff_cos.neg; exact contDiff_const;
       exact contDiff_const; exact contDiff_const; exact contDiff_const]
  have hQ_so : ∀ s : ℝ, Q s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun s ↦ by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨Matrix.rightCauchyGreen_eq_one_iff_mem_orthogonalGroup.mp ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.rightCauchyGreen_apply, Fin.sum_univ_three, Q] <;>
        nlinarith [Real.cos_sq_add_sin_sq s]
    · simp [Matrix.det_fin_three, Q]; linarith [Real.cos_sq_add_sin_sq s]
  have hQd_ne : deriv Q 0 ≠ 0 := fun h0 ↦ by
    have hent := hasDerivAt_mat3_entry (hQ_smooth.differentiable (by simp) 0).hasDerivAt 0 1
    have h1 : deriv Q 0 0 1 = 1 := hent.unique (by simpa [Q] using Real.hasDerivAt_sin 0)
    rw [h0] at h1; norm_num at h1
  have hν_deriv : HasDerivAt ν (EuclideanSpace.single 0 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) 1)
  refine ⟨Q, ν, hQ_smooth, hQ_so, hQd_ne, contDiff_id.smul contDiff_const, fun heq ↦ ?_⟩
  rw [deriv_observerPhase (hQ_smooth.differentiable (by simp) 0) hν_deriv.differentiableAt,
    hν_deriv.deriv, show ν 0 = 0 by simp [ν], mat3Act_zero_right, add_zero, add_zero] at heq
  have h0 := congrArg (fun v : Vec3 ↦ v 0) heq; simp [mat3Act_def, Q] at h0; norm_num at h0
/-- Transpose of `microSpinMatrix v` acts as $w \mapsto v \times w$. -/
@[simp] theorem transpose_microSpinMatrix_mulVec (v w : Vec3) :
    (microSpinMatrix v)ᵀ *ᵥ w.ofLp = v.ofLp ⨯₃ w.ofLp := by
  rw [microSpinMatrix_def, transpose_neg, TauCeti.transpose_crossProductMatrix, neg_neg,
    TauCeti.crossProductMatrix_mulVec]
/-- Euclidean action of `(microSpinMatrix v)ᵀ` equals `vec3Cross v w`. -/
@[simp] theorem mat3Act_transpose_microSpinMatrix (v w : Vec3) :
    mat3Act (microSpinMatrix v)ᵀ w = vec3Cross v w := by
  rw [mat3Act_def, vec3Cross_def, transpose_microSpinMatrix_mulVec]
/-- Pulled-back phase-rate identities $\dot{\nu}^\diamond = Q^\top \dot{\nu}' =
\dot{\nu} + q \times \nu = \dot{\nu} + \mathcal{A}(\nu) q$ along $Q : \mathbb{R} \to
\mathrm{SO}(3)$. -/
theorem pullback_deriv_observerPhase {Q : ℝ → Mat3} {ν : ℝ → Vec3} {t : ℝ}
    (hQso : ∀ s, Q s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQd : DifferentiableAt ℝ Q t) (hν : DifferentiableAt ℝ ν t) :
    mat3Act (Q t)ᵀ (deriv (fun s ↦ mat3Act (Q s) (ν s)) t) =
        deriv ν t + vec3Cross (axialSpinVec ((Q t)ᵀ * deriv Q t)) (ν t) ∧
      deriv ν t + vec3Cross (axialSpinVec ((Q t)ᵀ * deriv Q t)) (ν t) =
        pullbackPhaseRate (ν t) (deriv ν t) (axialSpinVec ((Q t)ᵀ * deriv Q t)) := by
  refine ⟨?_, by rw [pullbackPhaseRate_apply, vec3Cross_def, mat3Act_def, microSpinMatrix_mulVec]⟩
  rw [deriv_observerPhase hQd hν, mat3Act_add_right, ← mat3Act_mul, ← mat3Act_mul,
    transpose_mul_self_of_so3 (hQso t), mat3Act_one,
    mat3Act_eq_vec3Cross_axialSpinVec (transpose_mul_deriv_skew_of_mem_specialOrthogonalGroup
      hQso hQd)]

/-! ### Section 3.2: Objectivity of External Power, Cauchy Fluxes, and Pointwise Balances -/

@[reducible] private def coupleDensity (y₀ r b ν β : Vec3) : Vec3 :=
  vec3Cross (r - y₀) b + mat3Act (microSpinMatrix ν)ᵀ β
@[reducible] private def gradCouple (F P : Mat3) (ν z : Vec3) (N S : Mat3) : Vec3 :=
  gradMicroSpinContract F P + (mat3Act (microSpinMatrix ν)ᵀ z + gradMicroSpinContract N S)
@[reducible] private def powerDiv (P : Vec3 → Mat3) (w : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ⟪matrixDivergence P x, w x⟫_ℝ + mat3Inner (P x) (Matrix.deformationMatrix w x)
@[simp] private lemma vec3Cross_zero_right (u : Vec3) : vec3Cross u 0 = 0 := by
  ext i; fin_cases i <;> simp [vec3Cross_def, cross_apply]
private lemma inner_vec3Cross_cyclic (b q r : Vec3) :
    ⟪b, vec3Cross q r⟫_ℝ = ⟪q, vec3Cross r b⟫_ℝ := by
  simp [PiLp.inner_apply, ofLp_vec3Cross, cross_apply, Fin.sum_univ_three]; ring
private lemma inner_mat3Act_adjoint (M : Mat3) (β q : Vec3) :
    ⟪β, mat3Act M q⟫_ℝ = ⟪q, mat3Act Mᵀ β⟫_ℝ := by
  simp [PiLp.inner_apply, ofLp_mat3Act, Fin.sum_univ_three, mulVec, dotProduct]; ring
private lemma integral_pullback_power {μ : Measure Vec3} {b β y yd ν νd : Vec3 → Vec3}
    (c q y₀ : Vec3) (hb : Integrable b μ)
    (hCpl : Integrable (fun x ↦ coupleDensity y₀ (y x) (b x) (ν x) (β x)) μ)
    (hPow : Integrable (fun x ↦ ⟪b x, yd x⟫_ℝ + ⟪β x, νd x⟫_ℝ) μ) :
    ∫ x, (⟪b x, pullbackVelocity c q y₀ (y x) (yd x)⟫_ℝ +
        ⟪β x, pullbackPhaseRate (ν x) (νd x) q⟫_ℝ) ∂μ =
      (∫ x, (⟪b x, yd x⟫_ℝ + ⟪β x, νd x⟫_ℝ) ∂μ) + ⟪c, ∫ x, b x ∂μ⟫_ℝ +
        ⟪q, ∫ x, coupleDensity y₀ (y x) (b x) (ν x) (β x) ∂μ⟫_ℝ := by
  have hc : Integrable (fun x ↦ ⟪c, b x⟫_ℝ) μ := (innerSL ℝ c).integrable_comp hb
  have hq : Integrable (fun x ↦ ⟪q, coupleDensity y₀ (y x) (b x) (ν x) (β x)⟫_ℝ) μ :=
    (innerSL ℝ q).integrable_comp hCpl
  have hcq : Integrable (fun x ↦ ⟪c, b x⟫_ℝ +
      ⟪q, coupleDensity y₀ (y x) (b x) (ν x) (β x)⟫_ℝ) μ := hc.add hq
  have hpt : (fun x ↦ ⟪b x, pullbackVelocity c q y₀ (y x) (yd x)⟫_ℝ +
        ⟪β x, pullbackPhaseRate (ν x) (νd x) q⟫_ℝ) =
      fun x ↦ (⟪b x, yd x⟫_ℝ + ⟪β x, νd x⟫_ℝ) +
        (⟪c, b x⟫_ℝ + ⟪q, coupleDensity y₀ (y x) (b x) (ν x) (β x)⟫_ℝ) := funext fun x ↦ by
    dsimp only [coupleDensity]
    rw [pullbackVelocity_apply, pullbackPhaseRate_apply, inner_add_right, inner_add_right,
      inner_add_right, real_inner_comm (b x) c, inner_vec3Cross_cyclic, inner_mat3Act_adjoint,
      inner_add_right]; ring
  rw [hpt, integral_add hPow hcq, integral_add hc hq, integral_inner hb c, integral_inner hCpl q,
    add_assoc]

/-- Objectivity of `externalPower` over `D` holds for all $(c, q) \in \mathbb{R}^3 \times
\mathbb{R}^3$ if and only if the integral force and couple balances hold. -/
theorem externalPower_invariant_iff_integral_balances
    (D : GaussGreenBundle 3) (y₀ : Vec3) {bDag βDag tBdy τBdy y yDot ν νDot : Vec3 → Vec3}
    (hbDag : IntegrableOn bDag D.interiorSet D.interiorMeasure)
    (htBdy : IntegrableOn tBdy D.boundarySet D.boundaryMeasure)
    (hCoupleInt : IntegrableOn (fun x ↦ vec3Cross (y x - y₀) (bDag x) +
      mat3Act (microSpinMatrix (ν x))ᵀ (βDag x)) D.interiorSet D.interiorMeasure)
    (hCoupleBdy : IntegrableOn (fun x ↦ vec3Cross (y x - y₀) (tBdy x) +
      mat3Act (microSpinMatrix (ν x))ᵀ (τBdy x)) D.boundarySet D.boundaryMeasure)
    (hPowInt : IntegrableOn (fun x ↦ ⟪bDag x, yDot x⟫_ℝ + ⟪βDag x, νDot x⟫_ℝ)
      D.interiorSet D.interiorMeasure)
    (hPowBdy : IntegrableOn (fun x ↦ ⟪tBdy x, yDot x⟫_ℝ + ⟪τBdy x, νDot x⟫_ℝ)
      D.boundarySet D.boundaryMeasure) :
    (∀ c q : Vec3, externalPower D bDag βDag tBdy τBdy yDot νDot =
      externalPower D bDag βDag tBdy τBdy (fun x ↦ pullbackVelocity c q y₀ (y x) (yDot x))
        (fun x ↦ pullbackPhaseRate (ν x) (νDot x) q)) ↔
      ((∫ x in D.interiorSet, bDag x ∂D.interiorMeasure) +
          (∫ x in D.boundarySet, tBdy x ∂D.boundaryMeasure) = 0) ∧
      ((∫ x in D.interiorSet, (vec3Cross (y x - y₀) (bDag x) +
            mat3Act (microSpinMatrix (ν x))ᵀ (βDag x)) ∂D.interiorMeasure) +
          (∫ x in D.boundarySet, (vec3Cross (y x - y₀) (tBdy x) +
            mat3Act (microSpinMatrix (ν x))ᵀ (τBdy x)) ∂D.boundaryMeasure) = 0) := by
  let Fnet : Vec3 := (∫ x in D.interiorSet, bDag x ∂D.interiorMeasure) +
    (∫ x in D.boundarySet, tBdy x ∂D.boundaryMeasure)
  let Mnet : Vec3 := (∫ x in D.interiorSet, coupleDensity y₀ (y x) (bDag x) (ν x) (βDag x)
      ∂D.interiorMeasure) + (∫ x in D.boundarySet, coupleDensity y₀ (y x) (tBdy x) (ν x) (τBdy x)
      ∂D.boundaryMeasure)
  have hexpand : ∀ c q : Vec3,
      externalPower D bDag βDag tBdy τBdy (fun x ↦ pullbackVelocity c q y₀ (y x) (yDot x))
          (fun x ↦ pullbackPhaseRate (ν x) (νDot x) q) =
        externalPower D bDag βDag tBdy τBdy yDot νDot + ⟪c, Fnet⟫_ℝ + ⟪q, Mnet⟫_ℝ := fun c q ↦ by
    rw [externalPower_def, externalPower_def, integral_pullback_power c q y₀ hbDag hCoupleInt
      hPowInt, integral_pullback_power c q y₀ htBdy hCoupleBdy hPowBdy]
    simp only [Fnet, Mnet, inner_add_right]; ring
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hF, hM⟩ c q ↦ ?_⟩
  · have h1 := h Fnet 0; rw [hexpand Fnet 0, inner_zero_left, add_zero] at h1
    exact inner_self_eq_zero.mp (add_left_cancel (h1.symm.trans (add_zero _).symm))
  · have h2 := h 0 Mnet; rw [hexpand 0 Mnet, inner_zero_left, add_zero] at h2
    exact inner_self_eq_zero.mp (add_left_cancel (h2.symm.trans (add_zero _).symm))
  · rw [hexpand c q, show Fnet = 0 from hF, show Mnet = 0 from hM,
      inner_zero_right, inner_zero_right, add_zero, add_zero]
/-- Action-reaction, linearity, and microstructural spin action-reaction for Cauchy and
microstructural tractions $P(x)\mathbf{n}$ and $\mathcal{S}(x)\mathbf{n}$. -/
theorem cauchy_and_microstress_traction_properties (P S : Vec3 → Mat3) (ν : Vec3 → Vec3)
    (x n n₁ n₂ : Vec3) (a b : ℝ) : mat3Act (P x) (-n) = -mat3Act (P x) n ∧
      mat3Act (P x) (a • n₁ + b • n₂) = a • mat3Act (P x) n₁ + b • mat3Act (P x) n₂ ∧
      mat3Act (microSpinMatrix (ν x))ᵀ (mat3Act (S x) n + mat3Act (S x) (-n)) = 0 := by
  refine ⟨by ext i; simp [mat3Act_def, mulVec_neg],
    by ext i; simp [mat3Act_def, mulVec_add, mulVec_smul], ?_⟩
  rw [show mat3Act (S x) n + mat3Act (S x) (-n) = 0 by ext i; simp [mat3Act_def, mulVec_neg],
    mat3Act_zero_right]
/-- Cauchy flux representation: a traction map $\mathbb{R}^3 \to \mathbb{R}^3$ is positively
homogeneous and additive if and only if it is uniquely represented by a $3 \times 3$ matrix. -/
theorem existsUnique_mat3_of_additive_homogeneous (tMap : Vec3 → Vec3) :
    ((∀ (c : ℝ) (n : Vec3), tMap (c • n) = c • tMap n) ∧
        (∀ n₁ n₂ : Vec3, tMap (n₁ + n₂) = tMap n₁ + tMap n₂)) ↔
      ∃! M : Mat3, ∀ n : Vec3, tMap n = mat3Act M n := by
  refine ⟨fun ⟨hhom, hadd⟩ ↦ ?_, fun ⟨M, hM, _⟩ ↦ ⟨?_, ?_⟩⟩
  · let M : Mat3 := Matrix.of fun i A ↦ tMap (EuclideanSpace.single A 1) i
    have hM : ∀ n : Vec3, tMap n = mat3Act M n := fun n ↦ by
      conv_lhs => rw [vec3_eq_sum_single n]
      rw [Fin.sum_univ_three, hadd, hadd, hhom, hhom, hhom]
      ext i; simp [M, mat3Act_def, mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    refine ⟨M, hM, fun M' hM' ↦ ?_⟩; ext i A
    simpa [M, mat3Act_def, mulVec, dotProduct, PiLp.single_apply] using congrArg (fun v : Vec3 ↦
      v i) ((hM' (EuclideanSpace.single A 1)).symm.trans (hM (EuclideanSpace.single A 1)))
  · intro c n; rw [hM, hM]; ext i; simp [mat3Act_def, mulVec_smul]
  · intro n₁ n₂; rw [hM, hM, hM]; ext i; simp [mat3Act_def, mulVec_add]
/-- Row-wise tensor Gauss–Green divergence theorem for a $C^1$ tensor field $P$ on any
`IsGaussGreenBoundaryDomain`. -/
theorem integral_boundary_mat3Act_outwardNormal_eq_integral_matrixDivergence
    {Ω : Set Vec3} {D : GaussGreenBundle 3} (hD : IsGaussGreenBoundaryDomain Ω D)
    {P : Vec3 → Mat3} (hP : ContDiff ℝ 1 P) : IntegrableOn (matrixDivergence P) Ω volume ∧
      IntegrableOn (fun x ↦ mat3Act (P x) (D.outwardNormal x)) (frontier Ω) D.boundaryMeasure ∧
      ∫ x in frontier Ω, mat3Act (P x) (D.outwardNormal x) ∂D.boundaryMeasure =
        ∫ x in Ω, matrixDivergence P x := by
  rcases isGaussGreenBoundaryDomain_iff.mp hD with ⟨_, _, _, _, _, _, _, hgg⟩
  let rowField : Fin 3 → Vec3 → Vec3 := fun i z ↦ WithLp.toLp 2 fun A ↦ P z i A
  have hcd : ∀ i, ContDiff ℝ 1 (rowField i) := fun i ↦
    contDiff_vec3_iff.mpr fun A ↦ contDiff_mat3_iff.mp hP i A
  have hdiv : ∀ i, fderivDivergence (rowField i) = fun x ↦ matrixDivergence P x i :=
    fun i ↦ funext fun x ↦ by rw [matrixDivergence_def]
  have hbdy : ∀ i, (fun x ↦ ⟪rowField i x, D.outwardNormal x⟫_ℝ) =
      fun x ↦ mat3Act (P x) (D.outwardNormal x) i := fun i ↦ funext fun x ↦ by
    simp [rowField, mat3Act_def, PiLp.inner_apply, mulVec, dotProduct, mul_comm]
  have hint_div : IntegrableOn (matrixDivergence P) Ω volume :=
    MeasureTheory.integrable_piLp_iff.mpr fun i ↦ hdiv i ▸ (hgg (rowField i) (hcd i)).1
  have hint_bdy : IntegrableOn (fun x ↦ mat3Act (P x) (D.outwardNormal x))
      (frontier Ω) D.boundaryMeasure :=
    MeasureTheory.integrable_piLp_iff.mpr fun i ↦ hbdy i ▸ (hgg (rowField i) (hcd i)).2.1
  refine ⟨hint_div, hint_bdy, ?_⟩; ext i; let pi : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have heq := (hgg (rowField i) (hcd i)).2.2.symm; rw [hdiv i, hbdy i] at heq
  exact ((pi.integral_comp_comm hint_bdy).symm.trans heq).trans (pi.integral_comp_comm hint_div)
private lemma gaussGreen_mat3Act_transpose {Ω : Set Vec3} {D : GaussGreenBundle 3}
    (hD : IsGaussGreenBoundaryDomain Ω D) {P : Vec3 → Mat3} {w : Vec3 → Vec3}
    (hP : ContDiff ℝ 1 P) (hw : ContDiff ℝ 1 w) :
    IntegrableOn (powerDiv P w) Ω volume ∧
      IntegrableOn (fun x ↦ ⟪mat3Act (P x) (D.outwardNormal x), w x⟫_ℝ)
        (frontier Ω) D.boundaryMeasure ∧
      ∫ x in frontier Ω, ⟪mat3Act (P x) (D.outwardNormal x), w x⟫_ℝ ∂D.boundaryMeasure =
        ∫ x in Ω, powerDiv P w x := by
  rcases isGaussGreenBoundaryDomain_iff.mp hD with ⟨_, _, _, _, _, _, _, hgg⟩
  let F : Vec3 → Vec3 := fun z ↦ mat3Act (P z)ᵀ (w z)
  have hF : ContDiff ℝ 1 F := contDiff_vec3_iff.mpr fun A ↦ by
    rw [show (fun z ↦ F z A) = fun z ↦ ∑ i : Fin 3, P z i A * w z i by
      ext z; simp [F, mat3Act_def, mulVec, dotProduct]]
    exact ContDiff.sum fun i _ ↦ (contDiff_mat3_iff.mp hP i A).mul (contDiff_vec3_iff.mp hw i)
  have hdiv : fderivDivergence F = powerDiv P w := by
    ext x
    have hcoord : ∀ A : Fin 3, fderiv ℝ (fun z : Vec3 ↦ F z A) x (EuclideanSpace.single A 1) =
        ∑ i : Fin 3, (fderiv ℝ (fun z ↦ P z i A) x (EuclideanSpace.single A 1) * w x i +
          P x i A * Matrix.deformationMatrix w x i A) := fun A ↦ by
      have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        ((contDiff_mat3_iff.mp hP i A).differentiable one_ne_zero x).hasFDerivAt.fun_mul
          ((contDiff_vec3_iff.mp hw i).differentiable one_ne_zero x).hasFDerivAt
      rw [show (fun z : Vec3 ↦ F z A) = fun z ↦ ∑ i : Fin 3, P z i A * w z i from
        funext fun z ↦ by simp [F, mat3Act_def, mulVec, dotProduct], hsum.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
        deformationMatrix_entry (hw.differentiable one_ne_zero x)]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [fderivDivergence_apply]; simp only [hcoord, Finset.sum_add_distrib]; rw [Finset.sum_comm]
    simp only [powerDiv, ← Finset.sum_mul, ← matrixDivergence_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, mat3Inner_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, transpose_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl
  have hbdy : (fun x ↦ ⟪F x, D.outwardNormal x⟫_ℝ) =
      fun x ↦ ⟪mat3Act (P x) (D.outwardNormal x), w x⟫_ℝ := funext fun x ↦ by
    dsimp only [F]; rw [real_inner_comm, ← inner_mat3Act_adjoint, real_inner_comm]
  obtain ⟨hi1, hi2, heq⟩ := hgg F hF; rw [hdiv] at hi1 heq; rw [hbdy] at hi2 heq
  exact ⟨hi1, hi2, heq.symm⟩
/-- Equivalence of external and internal power on any measurable Gauss–Green domain satisfying
the pointwise force and microstructural balances. -/
theorem externalPower_eq_internalPower_of_pointwise_balances
    {Ω : Set Vec3} {D : GaussGreenBundle 3} (hΩ : MeasurableSet Ω)
    (hD : IsGaussGreenBoundaryDomain Ω D) {P S : Vec3 → Mat3}
    {bDag βDag z yDot νDot : Vec3 → Vec3} (hP : ContDiff ℝ 1 P) (hS : ContDiff ℝ 1 S)
    (hyDot : ContDiff ℝ 1 yDot) (hνDot : ContDiff ℝ 1 νDot)
    (hPowInt : IntegrableOn (fun x ↦ ⟪bDag x, yDot x⟫_ℝ + ⟪βDag x, νDot x⟫_ℝ) Ω volume)
    (hForce : ∀ x ∈ Ω, matrixDivergence P x + bDag x = 0)
    (hMicro : ∀ x ∈ Ω, matrixDivergence S x + βDag x - z x = 0) :
    externalPower D bDag βDag (fun x ↦ mat3Act (P x) (D.outwardNormal x))
        (fun x ↦ mat3Act (S x) (D.outwardNormal x)) yDot νDot =
      internalPower D P S (fun x ↦ Matrix.deformationMatrix yDot x)
        (fun x ↦ Matrix.deformationMatrix νDot x) z νDot := by
  rcases isGaussGreenBoundaryDomain_iff.mp hD with ⟨hintSet, hbdySet, hintMeas, _, _, _, _, _⟩
  obtain ⟨hPi, hPb, hPeq⟩ := gaussGreen_mat3Act_transpose hD hP hyDot
  obtain ⟨hSi, hSb, hSeq⟩ := gaussGreen_mat3Act_transpose hD hS hνDot
  have hPSi : IntegrableOn (fun x ↦ powerDiv P yDot x + powerDiv S νDot x) Ω volume :=
    hPi.add hSi
  rw [externalPower_def, internalPower_def, hintSet, hbdySet, hintMeas,
    integral_add hPb hSb, hPeq, hSeq, ← integral_add hPi hSi, ← integral_add hPowInt hPSi]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  dsimp only [powerDiv]
  rw [eq_neg_of_add_eq_zero_right (hForce x hx), (sub_eq_zero.mp (hMicro x hx)).symm,
    inner_neg_left, inner_add_left]; ring
private lemma integrableOn_ball_of_continuousOn {α : Type*} [NormedAddCommGroup α]
    {B : Set Vec3} {f : Vec3 → α} (hf : ContinuousOn f B) {x₀ : Vec3} {R : ℝ}
    (hcb : closedBall x₀ R ⊆ B) : IntegrableOn f (ball x₀ R) volume :=
  ((hf.mono hcb).integrableOn_compact (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
private lemma eq_zero_of_continuousOn_of_ball_integral_eq_zero {B : Set Vec3} (hB : IsOpen B)
    {g : Vec3 → ℝ} (hg : ContinuousOn g B)
    (hint : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ B → ∫ x in ball x₀ R, g x = 0) :
    ∀ x₀ ∈ B, g x₀ = 0 := by
  intro x₀ hx₀; by_contra hne
  let s : ℝ := if 0 < g x₀ then 1 else -1
  have hpos : 0 < s * g x₀ := by
    dsimp only [s]; split_ifs with h <;> [linarith; linarith [lt_of_le_of_ne (not_lt.mp h) hne]]
  have hs_cont : ContinuousOn (fun z ↦ s * g z) B := continuousOn_const.mul hg
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    ((hs_cont.continuousAt (hB.mem_nhds hx₀)).preimage_mem_nhds
      (Ioi_mem_nhds (half_lt_self hpos))) (hB.mem_nhds hx₀))
  have hcb_ball : closedBall x₀ (ε / 2) ⊆ ball x₀ ε := closedBall_subset_ball (half_lt_self hε)
  have hcb_B : closedBall x₀ (ε / 2) ⊆ B := fun y hy ↦ (hsub (hcb_ball hy)).2
  have hle := setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
    (integrableOn_ball_of_continuousOn hs_cont hcb_B)
    measurableSet_ball fun y hy ↦ (hsub (hcb_ball (ball_subset_closedBall hy))).1.le
  rw [setIntegral_const, smul_eq_mul, integral_const_mul, hint x₀ (ε / 2) (half_pos hε) hcb_B,
    mul_zero] at hle
  have hvol_pos : 0 < volume.real (ball x₀ (ε / 2)) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume x₀ (half_pos hε)).ne' measure_ball_lt_top.ne
  linarith [mul_pos hvol_pos (half_pos hpos)]
private lemma vec3_eq_zero_of_continuousOn_of_ball_integral_eq_zero {B : Set Vec3} (hB : IsOpen B)
    {f : Vec3 → Vec3} (hf : ContinuousOn f B)
    (hint : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ B → ∫ x in ball x₀ R, f x = 0) :
    ∀ x₀ ∈ B, f x₀ = 0 := fun x₀ hx₀ ↦ by
  ext i; let pi : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i
  refine eq_zero_of_continuousOn_of_ball_integral_eq_zero hB
    (g := fun z ↦ f z i) (pi.continuous.comp_continuousOn hf) (fun y R hR hcb ↦ ?_) x₀ hx₀
  exact (pi.integral_comp_comm (integrableOn_ball_of_continuousOn hf hcb)).trans
    (by rw [hint y R hR hcb]; rfl)
private lemma crossProductMatrix_mul_rows (v : Vec3) (M : Mat3) (A : Fin 3) :
    (TauCeti.crossProductMatrix ℝ v.ofLp * M) 0 A = v 1 * M 2 A - v 2 * M 1 A ∧
      (TauCeti.crossProductMatrix ℝ v.ofLp * M) 1 A = v 2 * M 0 A - v 0 * M 2 A ∧
      (TauCeti.crossProductMatrix ℝ v.ofLp * M) 2 A = v 0 * M 1 A - v 1 * M 0 A := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
private lemma contDiff_crossProductMatrix_mul {v : Vec3 → Vec3} {M : Vec3 → Mat3}
    (hv : ContDiff ℝ 1 v) (hM : ContDiff ℝ 1 M) :
    ContDiff ℝ 1 (fun z ↦ TauCeti.crossProductMatrix ℝ (v z).ofLp * M z) := by
  rw [contDiff_mat3_iff]; intro i A
  have hvi := contDiff_vec3_iff.mp hv; have hMi := contDiff_mat3_iff.mp hM
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    [rw [funext fun z ↦ (crossProductMatrix_mul_rows (v z) (M z) A).1];
     rw [funext fun z ↦ (crossProductMatrix_mul_rows (v z) (M z) A).2.1];
     rw [funext fun z ↦ (crossProductMatrix_mul_rows (v z) (M z) A).2.2]] <;>
    exact ((hvi _).mul (hMi _ A)).sub ((hvi _).mul (hMi _ A))
private lemma matrixDivergence_crossProductMatrix_mul {v : Vec3 → Vec3} {M : Vec3 → Mat3}
    (hv : ContDiff ℝ 1 v) (hM : ContDiff ℝ 1 M) (x : Vec3) :
    matrixDivergence (fun z ↦ TauCeti.crossProductMatrix ℝ (v z).ofLp * M z) x =
      vec3Cross (v x) (matrixDivergence M x) +
        gradMicroSpinContract (Matrix.deformationMatrix v x) (M x) := by
  have hvd := fun i ↦ (contDiff_vec3_iff.mp hv i).differentiable one_ne_zero x
  have hMd := fun i A ↦ (contDiff_mat3_iff.mp hM i A).differentiable one_ne_zero x
  have hprod (i j A : Fin 3) := (((hvd i).hasFDerivAt.fun_mul (hMd j A).hasFDerivAt).fun_sub
    ((hvd j).hasFDerivAt.fun_mul (hMd i A).hasFDerivAt)).fderiv
  ext k; rw [matrixDivergence_apply, gradMicroSpinContract_def]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    [simp_rw [fun A ↦ funext fun z ↦ (crossProductMatrix_mul_rows (v z) (M z) A).1, hprod];
     simp_rw [fun A ↦ funext fun z ↦ (crossProductMatrix_mul_rows (v z) (M z) A).2.1, hprod];
     simp_rw [fun A ↦ funext fun z ↦ (crossProductMatrix_mul_rows (v z) (M z) A).2.2, hprod]] <;>
    (simp [vec3Cross_def, cross_apply, Fin.sum_univ_three, mat3Act_def,
      deformationMatrix_entry (hv.differentiable one_ne_zero x)]; ring)
private lemma alternatingSkewMatrix_neg_gradMicroSpinContract (F P : Mat3) :
    (1 / 2 : ℝ) • alternatingSkewMatrix (-gradMicroSpinContract F P) =
      Matrix.infinitesimalRotation (P * Fᵀ) := by
  ext i j; rw [Matrix.smul_apply, smul_eq_mul, alternatingSkewMatrix_def, transpose_apply,
    TauCeti.crossProductMatrix_apply, Matrix.infinitesimalRotation_apply]
  fin_cases i <;> fin_cases j <;> simp [gradMicroSpinContract_def, vec3Cross_def, cross_apply,
    mat3Act_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
private lemma ball_couple_integral_eq (x₀ y₀ : Vec3) {R : ℝ} (hR : 0 < R)
    {P S : Vec3 → Mat3} {y ν bDag βDag : Vec3 → Vec3} (hP : ContDiff ℝ 1 P) (hS : ContDiff ℝ 1 S)
    (hy : ContDiff ℝ 1 y) (hν : ContDiff ℝ 1 ν)
    (hbulk : IntegrableOn (fun x ↦ coupleDensity y₀ (y x) (bDag x) (ν x) (βDag x))
      (ball x₀ R) volume) :
    let D := ballGaussGreenBundle3 x₀ R
    IntegrableOn (fun x ↦ coupleDensity y₀ (y x) (mat3Act (P x) (D.outwardNormal x)) (ν x)
        (mat3Act (S x) (D.outwardNormal x))) D.boundarySet D.boundaryMeasure ∧
    (∫ x in D.interiorSet, coupleDensity y₀ (y x) (bDag x) (ν x) (βDag x) ∂D.interiorMeasure) +
        (∫ x in D.boundarySet, coupleDensity y₀ (y x) (mat3Act (P x) (D.outwardNormal x)) (ν x)
          (mat3Act (S x) (D.outwardNormal x)) ∂D.boundaryMeasure) =
      ∫ x in ball x₀ R, (vec3Cross (y x - y₀) (matrixDivergence P x + bDag x) +
        gradCouple (Matrix.deformationMatrix y x) (P x) (ν x) (matrixDivergence S x + βDag x)
          (Matrix.deformationMatrix ν x) (S x)) := by
  let D := ballGaussGreenBundle3 x₀ R; have hD := isGaussGreenBoundaryDomain_ball3 x₀ hR
  let M₁ : Vec3 → Mat3 := fun w ↦ TauCeti.crossProductMatrix ℝ (y w - y₀).ofLp * P w
  let M₂ : Vec3 → Mat3 := fun w ↦ TauCeti.crossProductMatrix ℝ (ν w).ofLp * S w
  obtain ⟨hd1, hb1, hg1⟩ := integral_boundary_mat3Act_outwardNormal_eq_integral_matrixDivergence
    hD (contDiff_crossProductMatrix_mul (hy.sub contDiff_const) hP)
  obtain ⟨hd2, hb2, hg2⟩ := integral_boundary_mat3Act_outwardNormal_eq_integral_matrixDivergence
    hD (contDiff_crossProductMatrix_mul hν hS)
  have hbdy_eq : (fun x ↦ coupleDensity y₀ (y x) (mat3Act (P x) (D.outwardNormal x)) (ν x)
        (mat3Act (S x) (D.outwardNormal x))) =
      fun x ↦ mat3Act (M₁ x) (D.outwardNormal x) + mat3Act (M₂ x) (D.outwardNormal x) :=
    funext fun x ↦ by
      dsimp only [coupleDensity]
      rw [mat3Act_transpose_microSpinMatrix, vec3Cross_def, vec3Cross_def]
      simp only [M₁, M₂, mat3Act_def, WithLp.ofLp_toLp, ← mulVec_mulVec,
        TauCeti.crossProductMatrix_mulVec]
  have hb12 : IntegrableOn (fun x ↦ mat3Act (M₁ x) (D.outwardNormal x) +
      mat3Act (M₂ x) (D.outwardNormal x)) (frontier (ball x₀ R)) D.boundaryMeasure := hb1.add hb2
  have hd12 : IntegrableOn (fun x ↦ matrixDivergence M₁ x + matrixDivergence M₂ x)
      (ball x₀ R) volume := hd1.add hd2
  refine ⟨by rw [hbdy_eq]; simpa only [D, ballGaussGreenBundle3_boundarySet] using hb12, ?_⟩
  rw [hbdy_eq]
  simp only [D, ballGaussGreenBundle3_interiorSet, ballGaussGreenBundle3_boundarySet,
    ballGaussGreenBundle3_interiorMeasure]
  rw [integral_add hb1 hb2, hg1, hg2, ← integral_add hd1 hd2, ← integral_add hbulk hd12]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [M₁, M₂, coupleDensity, gradCouple]
  have hdef : Matrix.deformationMatrix (fun w ↦ y w - y₀) x = Matrix.deformationMatrix y x := by
    ext i A; rw [deformationMatrix_entry ((hy.sub contDiff_const).differentiable one_ne_zero x),
      deformationMatrix_entry (hy.differentiable one_ne_zero x)]
    simp only [PiLp.sub_apply, fderiv_sub_const]
  rw [matrixDivergence_crossProductMatrix_mul (hy.sub contDiff_const) hP x, hdef,
    matrixDivergence_crossProductMatrix_mul hν hS x, mat3Act_transpose_microSpinMatrix,
    mat3Act_transpose_microSpinMatrix]
  ext i; fin_cases i <;> simp [vec3Cross_def, cross_apply] <;> ring
/-- Pointwise balance localization: integral force and couple balances on arbitrary closed balls in
an open set $B$ yield $\mathrm{Div}\,P + b^\ddagger = 0$, $\mathrm{Div}\,\mathcal{S} +
\beta^\ddagger - \mathbf{z} = 0$, and the skew-symmetric stress identity on $B$. -/
theorem pointwise_balances_of_ball_balances
    {B : Set Vec3} (hB : IsOpen B) (y₀ : Vec3) {P S : Vec3 → Mat3} {y ν bDag βDag : Vec3 → Vec3}
    (hP : ContDiff ℝ 1 P) (hS : ContDiff ℝ 1 S) (hy : ContDiff ℝ 1 y) (hν : ContDiff ℝ 1 ν)
    (hb : ContinuousOn bDag B) (hβ : ContinuousOn βDag B)
    (hIBF : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ B → let D := ballGaussGreenBundle3 x₀ R
      (∫ x in D.interiorSet, bDag x ∂D.interiorMeasure) +
        (∫ x in D.boundarySet, mat3Act (P x) (D.outwardNormal x) ∂D.boundaryMeasure) = 0)
    (hIBC : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ B → let D := ballGaussGreenBundle3 x₀ R
      (∫ x in D.interiorSet, (vec3Cross (y x - y₀) (bDag x) +
          mat3Act (microSpinMatrix (ν x))ᵀ (βDag x)) ∂D.interiorMeasure) +
        (∫ x in D.boundarySet, (vec3Cross (y x - y₀) (mat3Act (P x) (D.outwardNormal x)) +
          mat3Act (microSpinMatrix (ν x))ᵀ (mat3Act (S x) (D.outwardNormal x)))
          ∂D.boundaryMeasure) = 0) :
    (∀ x ∈ B, matrixDivergence P x + bDag x = 0) ∧
      let z : Vec3 → Vec3 := fun x ↦ matrixDivergence S x + βDag x
      (∀ x ∈ B, matrixDivergence S x + βDag x - z x = 0) ∧
      (∀ x ∈ B, Matrix.infinitesimalRotation (P x * (Matrix.deformationMatrix y x)ᵀ) =
        (1 / 2 : ℝ) • alternatingSkewMatrix (mat3Act (microSpinMatrix (ν x))ᵀ (z x) +
          gradMicroSpinContract (Matrix.deformationMatrix ν x) (S x))) := by
  have hDivCont : ∀ {M : Vec3 → Mat3}, ContDiff ℝ 1 M → ContinuousOn (matrixDivergence M) B :=
    fun hM ↦ continuousOn_vec3_iff.mpr fun i ↦ by
      rw [funext fun x ↦ matrixDivergence_apply _ x i]
      exact continuousOn_finsetSum _ fun A _ ↦
        (((contDiff_mat3_iff.mp hM i A).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).continuousOn
  have hForce : ∀ x ∈ B, matrixDivergence P x + bDag x = 0 :=
    vec3_eq_zero_of_continuousOn_of_ball_integral_eq_zero hB ((hDivCont hP).add hb)
      fun x₀ R hR hcb ↦ by
      obtain ⟨hdivP_int, _, hggP⟩ :=
        integral_boundary_mat3Act_outwardNormal_eq_integral_matrixDivergence
          (isGaussGreenBoundaryDomain_ball3 x₀ hR) hP
      have hibf := hIBF x₀ R hR hcb
      simp only [ballGaussGreenBundle3_interiorSet, ballGaussGreenBundle3_boundarySet,
        ballGaussGreenBundle3_interiorMeasure] at hibf
      rwa [hggP, add_comm, ← integral_add hdivP_int (integrableOn_ball_of_continuousOn hb hcb)]
        at hibf
  refine ⟨hForce, fun x _ ↦ sub_self _, ?_⟩
  let z : Vec3 → Vec3 := fun x ↦ matrixDivergence S x + βDag x
  have hcross_cont : ∀ {u w : Vec3 → Vec3}, ContinuousOn u B → ContinuousOn w B →
      ContinuousOn (fun x ↦ vec3Cross (u x) (w x)) B := fun hu hw ↦
    continuousOn_vec3_iff.mpr fun i ↦ by
      have hui := continuousOn_vec3_iff.mp hu; have hwi := continuousOn_vec3_iff.mp hw
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        vec3Cross_def, cross_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] <;> exact ((hui _).mul (hwi _)).sub ((hui _).mul (hwi _))
  have hgrad_cont : ∀ {v : Vec3 → Vec3} {M : Vec3 → Mat3}, ContDiff ℝ 1 v → ContDiff ℝ 1 M →
      ContinuousOn (fun x ↦ gradMicroSpinContract (Matrix.deformationMatrix v x) (M x)) B :=
    fun {v} {M} hv hM ↦ by
      rw [show (fun x ↦ gradMicroSpinContract (Matrix.deformationMatrix v x) (M x)) =
        fun x ↦ matrixDivergence (fun w ↦ TauCeti.crossProductMatrix ℝ (v w).ofLp * M w) x -
          vec3Cross (v x) (matrixDivergence M x) from funext fun x ↦
            eq_sub_of_add_eq' (matrixDivergence_crossProductMatrix_mul hv hM x).symm]
      exact (hDivCont (contDiff_crossProductMatrix_mul hv hM)).sub
        (hcross_cont hv.continuous.continuousOn (hDivCont hM))
  have hbulk_cont : ContinuousOn (fun x ↦ coupleDensity y₀ (y x) (bDag x) (ν x) (βDag x)) B := by
    simp only [coupleDensity, mat3Act_transpose_microSpinMatrix]
    exact (hcross_cont (hy.continuous.continuousOn.sub continuousOn_const) hb).add
      (hcross_cont hν.continuous.continuousOn hβ)
  let gCpl : Vec3 → Vec3 := fun x ↦ gradCouple (Matrix.deformationMatrix y x) (P x) (ν x) (z x)
    (Matrix.deformationMatrix ν x) (S x)
  have hgCpl_cont : ContinuousOn gCpl B := by
    simp only [gCpl, gradCouple, mat3Act_transpose_microSpinMatrix]
    exact (hgrad_cont hy hP).add
      ((hcross_cont hν.continuous.continuousOn ((hDivCont hS).add hβ)).add (hgrad_cont hν hS))
  have hgZero : ∀ x ∈ B, gCpl x = 0 :=
    vec3_eq_zero_of_continuousOn_of_ball_integral_eq_zero hB hgCpl_cont fun x₀ R hR hcb ↦ by
      have h0 := (hIBC x₀ R hR hcb).symm.trans (ball_couple_integral_eq x₀ y₀ hR hP hS hy hν
        (integrableOn_ball_of_continuousOn hbulk_cont hcb)).2
      refine (setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_).symm.trans h0.symm
      dsimp only [gCpl, gradCouple, z]
      rw [hForce x (hcb (ball_subset_closedBall hx)), vec3Cross_zero_right, zero_add]
  intro x hx
  have hneg : mat3Act (microSpinMatrix (ν x))ᵀ (z x) +
      gradMicroSpinContract (Matrix.deformationMatrix ν x) (S x) =
        -gradMicroSpinContract (Matrix.deformationMatrix y x) (P x) :=
    eq_neg_of_add_eq_zero_right (hgZero x hx)
  dsimp only [z] at hneg ⊢; rw [hneg, alternatingSkewMatrix_neg_gradMicroSpinContract]
/-- Inertial force identification: if the integral of $\langle b^{\mathrm{in}}, v \rangle$ equals
$-\int \langle \rho \ddot{u}, v \rangle$ for every continuous test velocity $v$ on every sub-ball
in an open set $B$, then $b^{\mathrm{in}} = -\rho \ddot{u}$ pointwise on $B$. -/
theorem inertialForce_eq_neg_rho_smul_accel {B : Set Vec3} (hB : IsOpen B) (rho : ℝ)
    {bIn uDDot : Vec3 → Vec3} (hbIn : ContinuousOn bIn B) (huDDot : ContinuousOn uDDot B)
    (hKin : ∀ (v : Vec3 → Vec3), Continuous v → ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ B →
      ∫ x in ball x₀ R, ⟪bIn x, v x⟫_ℝ = -∫ x in ball x₀ R, ⟪rho • uDDot x, v x⟫_ℝ) :
    ∀ x ∈ B, bIn x = -(rho • uDDot x) := by
  have hzero : ∀ (c : Vec3), ∀ x ∈ B, ⟪bIn x + rho • uDDot x, c⟫_ℝ = 0 := fun c ↦ by
    refine eq_zero_of_continuousOn_of_ball_integral_eq_zero hB
      (continuousOn_inner_vec3 (hbIn.add (huDDot.const_smul rho)) continuousOn_const)
      fun x₀ R hR hcb ↦ ?_
    have hi1 : IntegrableOn (fun x ↦ ⟪bIn x, c⟫_ℝ) (ball x₀ R) volume :=
      integrableOn_ball_of_continuousOn (continuousOn_inner_vec3 hbIn continuousOn_const) hcb
    have hi2 : IntegrableOn (fun x ↦ ⟪rho • uDDot x, c⟫_ℝ) (ball x₀ R) volume :=
      integrableOn_ball_of_continuousOn
        (continuousOn_inner_vec3 (huDDot.const_smul rho) continuousOn_const) hcb
    rw [show (fun x ↦ ⟪bIn x + rho • uDDot x, c⟫_ℝ) =
          fun x ↦ ⟪bIn x, c⟫_ℝ + ⟪rho • uDDot x, c⟫_ℝ from funext fun _ ↦ inner_add_left _ _ _,
      integral_add hi1 hi2, hKin (fun _ ↦ c) continuous_const x₀ R hR hcb, neg_add_cancel]
  exact fun x hx ↦ eq_neg_of_add_eq_zero_left
    (inner_self_eq_zero.mp (hzero (bIn x + rho • uDDot x) x hx))

/-! ### Non-Degenerate Unit-Ball Balance and Non-Symmetric Stress Witness -/

/-- Non-degenerate unit-ball witness on `ballGaussGreenBundle3 0 1` exhibiting strictly
non-symmetric Cauchy stress ($\mathrm{skw}(P F^\top) \neq 0$), strictly positive external power,
observer invariance, pointwise force/microstructural/skew-stress balances, and equality of
external and internal power. -/
theorem exists_unitBall_nonSymmStress_balance_witness :
    let D := ballGaussGreenBundle3 0 1
    ∃ (P S : Vec3 → Mat3) (bDag βDag z y yDot ν νDot : Vec3 → Vec3),
      let tBdy := fun x ↦ mat3Act (P x) (D.outwardNormal x)
      let τBdy := fun x ↦ mat3Act (S x) (D.outwardNormal x)
      IsGaussGreenBoundaryDomain (ball 0 1) D ∧
      0 < externalPower D bDag βDag tBdy τBdy yDot νDot ∧
      (∀ c q : Vec3, externalPower D bDag βDag tBdy τBdy yDot νDot =
        externalPower D bDag βDag tBdy τBdy (fun x ↦ pullbackVelocity c q 0 (y x) (yDot x))
          (fun x ↦ pullbackPhaseRate (ν x) (νDot x) q)) ∧
      (∀ x ∈ ball (0 : Vec3) 1,
        Matrix.infinitesimalRotation (P x * (Matrix.deformationMatrix y x)ᵀ) ≠ 0 ∧
        matrixDivergence P x + bDag x = 0 ∧ matrixDivergence S x + βDag x - z x = 0 ∧
        Matrix.infinitesimalRotation (P x * (Matrix.deformationMatrix y x)ᵀ) =
          (1 / 2 : ℝ) • alternatingSkewMatrix (mat3Act (microSpinMatrix (ν x))ᵀ (z x) +
            gradMicroSpinContract (Matrix.deformationMatrix ν x) (S x))) ∧
      externalPower D bDag βDag tBdy τBdy yDot νDot =
        internalPower D P S (fun x ↦ Matrix.deformationMatrix yDot x)
          (fun x ↦ Matrix.deformationMatrix νDot x) z νDot := by
  let D := ballGaussGreenBundle3 0 1; let P₀ : Mat3 := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  let e₀ : Vec3 := EuclideanSpace.single 0 1; let e₁ : Vec3 := EuclideanSpace.single 1 1
  have hD : IsGaussGreenBoundaryDomain (ball 0 1) D := isGaussGreenBoundaryDomain_ball3 0 one_pos
  have hdiv0 : ∀ c : Mat3, ∀ x, matrixDivergence (fun _ ↦ c) x = 0 := fun c x ↦ by
    ext i; simp [matrixDivergence_apply]
  have hdef0 : ∀ c : Vec3, ∀ x, Matrix.deformationMatrix (fun _ ↦ c) x = 0 := fun c x ↦ by
    ext i A; rw [deformationMatrix_entry (differentiableAt_const c)]; simp
  have hgrad0 : ∀ x : Vec3, gradCouple (Matrix.deformationMatrix id x) P₀ e₀ e₁
      (Matrix.deformationMatrix (fun _ ↦ e₀) x) 0 = 0 := fun x ↦ by
    dsimp only [gradCouple]; rw [Matrix.deformationMatrix_id x, hdef0 e₀ x,
      mat3Act_transpose_microSpinMatrix]
    ext i; fin_cases i <;> simp [P₀, e₀, e₁, gradMicroSpinContract_def, vec3Cross_def,
      cross_apply, mat3Act_def, Fin.sum_univ_three]
  have hskw : ∀ x : Vec3, Matrix.infinitesimalRotation (P₀ * (Matrix.deformationMatrix id x)ᵀ) =
      (1 / 2 : ℝ) • alternatingSkewMatrix (mat3Act (microSpinMatrix e₀)ᵀ e₁ +
        gradMicroSpinContract (Matrix.deformationMatrix (fun _ ↦ e₀) x) 0) := fun x ↦ by
    rw [eq_neg_of_add_eq_zero_right (hgrad0 x), alternatingSkewMatrix_neg_gradMicroSpinContract]
  have hskw_ne : ∀ x : Vec3,
      Matrix.infinitesimalRotation (P₀ * (Matrix.deformationMatrix id x)ᵀ) ≠ 0 := fun x h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1; rw [Matrix.deformationMatrix_id x] at h01
    simp [P₀, Matrix.infinitesimalRotation_apply] at h01
  obtain ⟨_, hPtBdy, hggP⟩ := integral_boundary_mat3Act_outwardNormal_eq_integral_matrixDivergence
    hD (P := fun _ ↦ P₀) contDiff_const
  have hCouple_ball : IntegrableOn (fun x : Vec3 ↦ coupleDensity 0 (id x) 0 e₀ e₁) (ball 0 1)
      volume := by
    rw [show (fun x : Vec3 ↦ coupleDensity 0 (id x) 0 e₀ e₁) = fun _ ↦ vec3Cross e₀ e₁ from
      funext fun _ ↦ by simp [coupleDensity]]
    exact integrableOn_const (hs := measure_ball_lt_top.ne)
  obtain ⟨hCoupleBdy, hIBC_eq⟩ := ball_couple_integral_eq 0 0 one_pos (P := fun _ ↦ P₀)
    (S := fun _ ↦ 0) (y := id) (ν := fun _ ↦ e₀) (bDag := fun _ ↦ 0) (βDag := fun _ ↦ e₁)
    contDiff_const contDiff_const contDiff_id contDiff_const hCouple_ball
  have hIBC_wit : (∫ x in D.interiorSet, coupleDensity 0 (id x) 0 e₀ e₁ ∂D.interiorMeasure) +
      (∫ x in D.boundarySet, coupleDensity 0 (id x) (mat3Act P₀ (D.outwardNormal x)) e₀
        (mat3Act 0 (D.outwardNormal x)) ∂D.boundaryMeasure) = 0 :=
    hIBC_eq.trans (integral_eq_zero_of_ae (ae_of_all _ fun x ↦ by
      dsimp only [gradCouple]; rw [hdiv0 P₀ x, hdiv0 0 x, add_zero, zero_add, vec3Cross_zero_right,
        zero_add]; exact hgrad0 x))
  have hPow_ball : IntegrableOn (fun _ : Vec3 ↦ ⟪(0 : Vec3), (0 : Vec3)⟫_ℝ + ⟪e₁, e₁⟫_ℝ) (ball 0 1)
      volume := integrableOn_const (hs := measure_ball_lt_top.ne)
  have hIBF_wit : (∫ _ in D.interiorSet, (0 : Vec3) ∂D.interiorMeasure) +
      (∫ x in D.boundarySet, mat3Act P₀ (D.outwardNormal x) ∂D.boundaryMeasure) = 0 := by
    simp only [D, ballGaussGreenBundle3_interiorSet, ballGaussGreenBundle3_boundarySet,
      ballGaussGreenBundle3_interiorMeasure, hggP, hdiv0 P₀, integral_zero, add_zero]
  have hInner := externalPower_eq_internalPower_of_pointwise_balances measurableSet_ball hD
    (P := fun _ ↦ P₀) (S := fun _ ↦ 0) (bDag := fun _ ↦ 0) (βDag := fun _ ↦ e₁)
    (z := fun _ ↦ e₁) (yDot := fun _ ↦ 0) (νDot := fun _ ↦ e₁) contDiff_const contDiff_const
    contDiff_const contDiff_const hPow_ball (fun x _ ↦ by simp [hdiv0]) (fun x _ ↦ by simp [hdiv0])
  have hPos : 0 < externalPower D (fun _ ↦ 0) (fun _ ↦ e₁)
      (fun x ↦ mat3Act P₀ (D.outwardNormal x)) (fun x ↦ mat3Act 0 (D.outwardNormal x))
      (fun _ ↦ 0) (fun _ ↦ e₁) := by
    rw [hInner, internalPower_def]; simp only [D, ballGaussGreenBundle3_interiorSet,
      ballGaussGreenBundle3_interiorMeasure, hdef0 0, hdef0 e₁, mat3Inner_apply, mul_zero,
      trace_zero, zero_add, add_zero]
    rw [show (fun _ : Vec3 ↦ ⟪e₁, e₁⟫_ℝ) = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp [e₁],
      setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hObj := (externalPower_invariant_iff_integral_balances D 0 (by simp [D])
    (by simpa only [D, ballGaussGreenBundle3_boundarySet] using hPtBdy)
    (by simpa only [D, ballGaussGreenBundle3_interiorSet,
      ballGaussGreenBundle3_interiorMeasure] using hCouple_ball) hCoupleBdy
    (by simpa only [D, ballGaussGreenBundle3_interiorSet,
      ballGaussGreenBundle3_interiorMeasure] using hPow_ball) (by simp [D, mat3Act_def])).mpr
    ⟨hIBF_wit, hIBC_wit⟩
  exact ⟨fun _ ↦ P₀, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ e₁, fun _ ↦ e₁, id, fun _ ↦ 0, fun _ ↦ e₀,
    fun _ ↦ e₁, hD, hPos, hObj, fun x _ ↦ ⟨hskw_ne x, by simp [hdiv0], by simp [hdiv0], hskw x⟩,
    hInner⟩

end Papers.arxiv_2410_20570
end
