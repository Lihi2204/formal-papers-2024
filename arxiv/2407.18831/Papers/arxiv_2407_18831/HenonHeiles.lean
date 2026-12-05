module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Jiménez López and Víctor José García Garrido, "Learning the Chaotic and Regular Nature of
Trajectories in Hamiltonian Systems with Lagrangian descriptors", arXiv:2407.18831 (2024),
https://arxiv.org/abs/2407.18831. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Dynamics.Flow.PoincareSection
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Geometry.Symplectic.Hamiltonian.Stability
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The Hénon–Heiles Hamiltonian System (`arXiv:2407.18831`)

Formalization of the two-degree-of-freedom Hénon–Heiles system on phase space
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` ($q = (x, y)$, $p = (p_x, p_y)$) with
standard symplectic form `TauCeti.stdSymplecticForm`:

1. **Hamiltonian, equations, conservation, and symmetries**:
   $V(x, y) = \frac{1}{2}(x^2 + y^2) + x^2 y - \frac{1}{3}y^3$,
   $\mathcal{H}(q, p) = \frac{1}{2}(p_x^2 + p_y^2) + V(q)$, $C^\infty$ regularity, exact Hamilton's
   equations, energy conservation, $x$-reflection, time reversal, and $C_3$ rotational invariance.
2. **Equilibria, Lyapunov stability, and index-1 saddles**:
   exact gradient, complete `iff` classification of all four equilibria $(0, 0)$, $(0, 1)$,
   $(\pm\sqrt{3}/2, -1/2)$, strict local minimum and Lyapunov stability at $(0, 0)$ via
   `TauCeti.SymplecticForm.eventually_forall_mem_of_strictLocalMin`, and $\det(\mathrm{Hess}\,V) =
   -3$, indefiniteness, and Morse index $1$ at the three energy-$1/6$ saddles.
3. **Triangle factorization, global completeness ($E < 1/6$), and Poincaré section**:
   $1/6 - V(x, y) = \frac{1}{6}(2y + 1)(1 - y - \sqrt{3}x)(1 - y + \sqrt{3}x)$, compact inner
   triangle inside $[-\sqrt{3}, \sqrt{3}] \times [-1/2, 1]$ with $V = 1/6$ on its boundary, compact
   sublevels $K_E \subseteq \mathrm{OpenTriangle} \times \mathbb{R}^2$ ($E < 1/6$), global forward
   completeness via `ODE.existsUnique_globalForward_of_lyapunov_compactSublevel`, experimental
   energies $\{1/20, 1/15, 1/12, 1/10, 1/8\}$, and Poincaré section $x = 0, p_x \ge 0$ via
   `Dynamics.poincareSection` and `Dynamics.IsPosTransverseTo`.

## Main declarations

* `henonHeilesPotential`, `henonHeilesHamiltonian`, `henonHeilesGrad`,
  `henonHeilesVectorField`,
  `stdSymplecticForm_hamiltonianVectorField_henonHeilesHamiltonian`,
  `henonHeilesHamiltonian_eq_of_hasDerivWithinAt`.
* `henonHeilesReflectX`, `henonHeilesRot120`,
  `hasDerivAt_timeReversal_of_hasDerivAt`.
* `gradient_henonHeilesPotential_eq_zero_iff`,
  `fderiv_henonHeilesPotential_eq_zero_iff`, `henonHeilesVectorField_eq_zero_iff`,
  `strictLocalMin_henonHeilesHamiltonian_zero`,
  `lyapunov_stability_henonHeiles_zero`,
  `det_hessianOperator_henonHeilesPotential_saddle`,
  `indefinite_hessianQuadraticForm_saddle`,
  `morseIndex_henonHeilesPotential_saddle`.
* `one_sixth_sub_henonHeilesPotential_eq`, `henonHeilesOpenTriangle`,
  `henonHeilesClosedTriangle`, `isCompact_henonHeilesClosedTriangle`,
  `henonHeilesSublevel`, `isCompact_henonHeilesSublevel`,
  `existsUnique_globalForward_henonHeiles`, `henonHeilesExperimentalEnergies`,
  `henonHeilesPoincareSection`,
  `isPosTransverseTo_henonHeilesPoincareSection_iff`,
  `exists_mem_henonHeilesPoincareSection_energy`.

## Source correspondence

* `manuscript.tex` (`arXiv:2407.18831`), Appendix A
  (`\label{Ham_HH}`, lines 541–569), Section 2.1.1,
  and Section 3 (Table `\label{svm_vs_sali_results_HH}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2407_18831
open Dynamics

/-! ### 1. Potential, Hamiltonian, Vector Field, and Hamilton's Equations -/

/-- The Hénon–Heiles potential $V(x, y) = \frac{1}{2}(x^2 + y^2) + x^2 y - \frac{1}{3}y^3$. -/
noncomputable def henonHeilesPotential (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2) + q 0 ^ 2 * q 1 - (1 / 3 : ℝ) * q 1 ^ 3

theorem henonHeilesPotential_def (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesPotential q =
      (1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2) + q 0 ^ 2 * q 1 - (1 / 3 : ℝ) * q 1 ^ 3 := rfl
@[simp, grind =] theorem henonHeilesPotential_toLp (x y : ℝ) :
    henonHeilesPotential (WithLp.toLp 2 ![x, y]) =
      (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) + x ^ 2 * y - (1 / 3 : ℝ) * y ^ 3 := by
  simp [henonHeilesPotential_def]
@[simp, grind =] theorem henonHeilesPotential_zero : henonHeilesPotential 0 = 0 := by
  simp [henonHeilesPotential_def]

/-- The Hénon–Heiles Hamiltonian $\mathcal{H}(q, p) = \frac{1}{2}(p_x^2 + p_y^2) + V(q)$. -/
noncomputable def henonHeilesHamiltonian
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (z.2 0 ^ 2 + z.2 1 ^ 2) + henonHeilesPotential z.1

theorem henonHeilesHamiltonian_def (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHamiltonian z =
      (1 / 2 : ℝ) * (z.2 0 ^ 2 + z.2 1 ^ 2) + henonHeilesPotential z.1 := rfl
@[simp, grind =] theorem henonHeilesHamiltonian_mk (q p : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHamiltonian (q, p) = (1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2) + henonHeilesPotential q :=
  rfl

/-- The Hénon–Heiles Hamiltonian written via the squared Euclidean momentum norm. -/
theorem henonHeilesHamiltonian_eq_half_norm_sq_add
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHamiltonian z = (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + henonHeilesPotential z.1 := by
  rw [henonHeilesHamiltonian_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The potential never exceeds the total Hamiltonian energy. -/
theorem henonHeilesPotential_le_henonHeilesHamiltonian
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    henonHeilesPotential z.1 ≤ henonHeilesHamiltonian z := by
  rw [henonHeilesHamiltonian_def]
  linarith [show 0 ≤ (1 / 2 : ℝ) * (z.2 0 ^ 2 + z.2 1 ^ 2) by positivity]

/-- The gradient $\nabla V(x, y) = (x + 2xy, y + x^2 - y^2)$ of `henonHeilesPotential`. -/
noncomputable def henonHeilesGrad (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![q 0 + 2 * q 0 * q 1, q 1 + q 0 ^ 2 - q 1 ^ 2]

theorem henonHeilesGrad_def (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesGrad q = WithLp.toLp 2 ![q 0 + 2 * q 0 * q 1, q 1 + q 0 ^ 2 - q 1 ^ 2] := rfl
@[simp, grind =] theorem henonHeilesGrad_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesGrad q 0 = q 0 + 2 * q 0 * q 1 := rfl
@[simp, grind =] theorem henonHeilesGrad_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesGrad q 1 = q 1 + q 0 ^ 2 - q 1 ^ 2 := rfl

/-- The Hénon–Heiles vector field $(p_x, p_y, -x - 2xy, -y - x^2 + y^2)$. -/
noncomputable def henonHeilesVectorField
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (z.2, WithLp.toLp 2 ![-z.1 0 - 2 * z.1 0 * z.1 1, -z.1 1 - z.1 0 ^ 2 + z.1 1 ^ 2])

theorem henonHeilesVectorField_def (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    henonHeilesVectorField z =
      (z.2, WithLp.toLp 2 ![-z.1 0 - 2 * z.1 0 * z.1 1, -z.1 1 - z.1 0 ^ 2 + z.1 1 ^ 2]) := rfl
@[simp, grind =] theorem henonHeilesVectorField_fst
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (henonHeilesVectorField z).1 = z.2 := rfl
@[simp, grind =] theorem henonHeilesVectorField_snd_zero
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (henonHeilesVectorField z).2 0 = -z.1 0 - 2 * z.1 0 * z.1 1 := rfl
@[simp, grind =] theorem henonHeilesVectorField_snd_one
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (henonHeilesVectorField z).2 1 = -z.1 1 - z.1 0 ^ 2 + z.1 1 ^ 2 := rfl

/-- The momentum component of `henonHeilesVectorField` equals `-henonHeilesGrad z.1`. -/
theorem henonHeilesVectorField_snd_eq_neg_grad
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (henonHeilesVectorField z).2 = -henonHeilesGrad z.1 := by
  ext i; fin_cases i <;> simp [henonHeilesGrad_def] <;> ring

/-- The Hénon–Heiles potential is $C^\infty$. -/
theorem contDiff_henonHeilesPotential : ContDiff ℝ ⊤ henonHeilesPotential := by
  have h0 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) := contDiff_piLp_apply 2
  unfold henonHeilesPotential; fun_prop

/-- The Hénon–Heiles Hamiltonian is $C^\infty$. -/
theorem contDiff_henonHeilesHamiltonian : ContDiff ℝ ⊤ henonHeilesHamiltonian := by
  have hp0 : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.2 0) :=
    (contDiff_piLp_apply 2).comp contDiff_snd
  have hp1 : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.2 1) :=
    (contDiff_piLp_apply 2).comp contDiff_snd
  have hV : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      henonHeilesPotential z.1) := contDiff_henonHeilesPotential.comp contDiff_fst
  unfold henonHeilesHamiltonian; fun_prop

@[fun_prop] theorem continuous_henonHeilesHamiltonian : Continuous henonHeilesHamiltonian :=
  contDiff_henonHeilesHamiltonian.continuous

/-- The Hénon–Heiles vector field is $C^\infty$. -/
theorem contDiff_henonHeilesVectorField : ContDiff ℝ ⊤ henonHeilesVectorField := by
  unfold henonHeilesVectorField
  refine contDiff_snd.prodMk (contDiff_piLp' 2 fun i ↦ ?_)
  have hq0 : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 0) :=
    (contDiff_piLp_apply 2).comp contDiff_fst
  have hq1 : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 1) :=
    (contDiff_piLp_apply 2).comp contDiff_fst
  fin_cases i
  · simpa using hq0.neg.sub ((contDiff_const.mul hq0).mul hq1)
  · simpa using (hq1.neg.sub (hq0.pow 2)).add (hq1.pow 2)

private lemma hasFDerivAt_coord (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) (EuclideanSpace.proj (𝕜 := ℝ) i) q :=
  PiLp.hasFDerivAt_apply 2 q i

/-- Exact Fréchet derivative of `henonHeilesPotential` represented by `henonHeilesGrad`. -/
theorem hasFDerivAt_henonHeilesPotential (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt henonHeilesPotential (innerSL ℝ (henonHeilesGrad q)) q := by
  have h0sq := (hasDerivAt_pow 2 (q 0)).comp_hasFDerivAt q (hasFDerivAt_coord q 0)
  have h1sq := (hasDerivAt_pow 2 (q 1)).comp_hasFDerivAt q (hasFDerivAt_coord q 1)
  have h1cb := (hasDerivAt_pow 3 (q 1)).comp_hasFDerivAt q (hasFDerivAt_coord q 1)
  refine ((((h0sq.add h1sq).const_mul (1 / 2 : ℝ)).add
    (h0sq.mul (hasFDerivAt_coord q 1))).sub (h1cb.const_mul (1 / 3 : ℝ))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Function.comp_apply, PiLp.proj_apply,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    henonHeilesGrad_apply_zero, henonHeilesGrad_apply_one]
  ring

/-- Exact `HasGradientAt` for `henonHeilesPotential`. -/
theorem hasGradientAt_henonHeilesPotential (q : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt henonHeilesPotential (henonHeilesGrad q) q := by
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (henonHeilesGrad q) =
      innerSL ℝ (henonHeilesGrad q) := by ext v; rfl
  rw [hasGradientAt_iff_hasFDerivAt, heq]; exact hasFDerivAt_henonHeilesPotential q

@[simp] theorem gradient_henonHeilesPotential (q : EuclideanSpace ℝ (Fin 2)) :
    gradient henonHeilesPotential q =
      WithLp.toLp 2 ![q 0 + 2 * q 0 * q 1, q 1 + q 0 ^ 2 - q 1 ^ 2] :=
  (hasGradientAt_henonHeilesPotential q).gradient

/-- Exact partial gradients of `henonHeilesHamiltonian` at `z = (q, p)`. -/
theorem hasFDerivAt_henonHeilesHamiltonian
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt henonHeilesHamiltonian
      ((innerSL ℝ (henonHeilesGrad z.1)).coprod (innerSL ℝ z.2)) z := by
  have hsnd := (ContinuousLinearMap.snd ℝ
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).hasFDerivAt (x := z)
  have hfst := (ContinuousLinearMap.fst ℝ
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).hasFDerivAt (x := z)
  have hkin := (((hasDerivAt_pow 2 (z.2 0)).comp_hasFDerivAt z
    ((hasFDerivAt_coord z.2 0).comp z hsnd)).add ((hasDerivAt_pow 2 (z.2 1)).comp_hasFDerivAt z
      ((hasFDerivAt_coord z.2 1).comp z hsnd))).const_mul (1 / 2 : ℝ)
  refine (hkin.add ((hasFDerivAt_henonHeilesPotential z.1).comp z hfst)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coprod_apply,
    PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial]
  ring

/-- **Hamilton's equations**: `(TauCeti.stdSymplecticForm).hamiltonianVectorField
henonHeilesHamiltonian z = henonHeilesVectorField z`. -/
theorem stdSymplecticForm_hamiltonianVectorField_henonHeilesHamiltonian
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        henonHeilesHamiltonian z = henonHeilesVectorField z := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_henonHeilesHamiltonian z)]
  exact Prod.ext rfl (henonHeilesVectorField_snd_eq_neg_grad z).symm

/-- The directional derivative of `henonHeilesHamiltonian` along `henonHeilesVectorField` vanishes.
-/
@[simp] theorem fderiv_henonHeilesHamiltonian_apply_vectorField
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ henonHeilesHamiltonian z (henonHeilesVectorField z) = 0 := by
  rw [← stdSymplecticForm_hamiltonianVectorField_henonHeilesHamiltonian z]
  exact (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2)))
    |>.fderiv_apply_hamiltonianVectorField henonHeilesHamiltonian z

/-- **Conservation of energy**: `henonHeilesHamiltonian` is constant along integral curves. -/
theorem henonHeilesHamiltonian_eq_of_hasDerivWithinAt
    {γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hs : IsPreconnected s) (hγ : ∀ t ∈ s, HasDerivWithinAt γ (henonHeilesVectorField (γ t)) s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    henonHeilesHamiltonian (γ t) = henonHeilesHamiltonian (γ t₀) :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2)))
    |>.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField hs (fun r hr ↦ by
      rw [stdSymplecticForm_hamiltonianVectorField_henonHeilesHamiltonian]; exact hγ r hr)
    (fun r _ ↦ (hasFDerivAt_henonHeilesHamiltonian (γ r)).differentiableAt) ht₀ ht

/-! ### 2. Symmetries: Reflection, Time Reversal, and $120^\circ$ ($C_3$) Rotation -/

/-- The configuration-space reflection $(x, y) \mapsto (-x, y)$ as a linear isometry equivalence. -/
noncomputable def henonHeilesReflectX :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun q := WithLp.toLp 2 ![-q 0, q 1]
  invFun q := WithLp.toLp 2 ![-q 0, q 1]
  left_inv q := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp
  map_add' q r := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c q := by ext i; fin_cases i <;> simp
  norm_map' q := by
    change ‖WithLp.toLp 2 ![-q 0, q 1]‖ = ‖q‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp

@[simp, grind =] theorem henonHeilesReflectX_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesReflectX q 0 = -q 0 := rfl
@[simp, grind =] theorem henonHeilesReflectX_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesReflectX q 1 = q 1 := rfl
@[simp] theorem henonHeilesReflectX_involutive (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesReflectX (henonHeilesReflectX q) = q := henonHeilesReflectX.left_inv q
@[simp] theorem henonHeilesPotential_reflectX (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesPotential (henonHeilesReflectX q) = henonHeilesPotential q := by
  simp [henonHeilesPotential_def]
theorem henonHeilesHamiltonian_reflectX (q p : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHamiltonian (henonHeilesReflectX q, henonHeilesReflectX p) =
      henonHeilesHamiltonian (q, p) := by simp [henonHeilesHamiltonian_def]

/-- Equivariance of `henonHeilesVectorField` under $x$-reflection. -/
theorem henonHeilesVectorField_reflectX (q p : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesVectorField (henonHeilesReflectX q, henonHeilesReflectX p) =
      (henonHeilesReflectX (henonHeilesVectorField (q, p)).1,
        henonHeilesReflectX (henonHeilesVectorField (q, p)).2) := by
  refine Prod.ext (by simp) (PiLp.ext fun i ↦ ?_); fin_cases i <;> simp; ring

/-- Integral curves are preserved by $x$-reflection $(q, p) \mapsto (R_x q, R_x p)$. -/
theorem hasDerivWithinAt_reflectX_of_hasDerivWithinAt
    {γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (henonHeilesVectorField (γ t)) s t) :
    ∀ t ∈ s, HasDerivWithinAt
      (fun r ↦ (henonHeilesReflectX (γ r).1, henonHeilesReflectX (γ r).2))
      (henonHeilesVectorField (henonHeilesReflectX (γ t).1, henonHeilesReflectX (γ t).2))
      s t := by
  intro t ht
  let R := henonHeilesReflectX.toContinuousLinearEquiv.toContinuousLinearMap
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine ((R.prodMap R).hasFDerivAt.comp_hasFDerivWithinAt t
    (hγ t ht).hasFDerivWithinAt).congr_fderiv (ContinuousLinearMap.ext fun c ↦ ?_)
  simp [R, Prod.map, Prod.smul_mk, henonHeilesVectorField_reflectX]

/-- Time-reversal invariance $p \mapsto -p$ of `henonHeilesHamiltonian`. -/
theorem henonHeilesHamiltonian_neg_snd (q p : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHamiltonian (q, -p) = henonHeilesHamiltonian (q, p) := by
  simp [henonHeilesHamiltonian_def]

private lemma henonHeilesVectorField_neg_snd
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (-(henonHeilesVectorField z).1, (henonHeilesVectorField z).2) =
      henonHeilesVectorField (z.1, -z.2) := by
  refine Prod.ext rfl (PiLp.ext fun i ↦ ?_); fin_cases i <;> simp

/-- **Time-reversal symmetry**: if $\gamma(t) = (q(t), p(t))$ solves
$\dot{\gamma} = X_{\mathcal{H}}(\gamma)$, then $(q(-t), -p(-t))$ solves the same ODE. -/
theorem hasDerivAt_timeReversal_of_hasDerivAt
    {γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t, HasDerivAt γ (henonHeilesVectorField (γ t)) t) :
    ∀ t, HasDerivAt (fun r ↦ ((γ (-r)).1, -(γ (-r)).2))
      (henonHeilesVectorField ((γ (-t)).1, -(γ (-t)).2)) t := by
  intro t
  let T : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (-(ContinuousLinearMap.snd ℝ _ _))
  rw [hasDerivAt_iff_hasFDerivAt]
  refine (T.hasFDerivAt.comp t
    ((hγ (-t)).hasFDerivAt.comp t (hasDerivAt_neg t).hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun c ↦ ?_)
  simp [T, ← henonHeilesVectorField_neg_snd, smul_neg]

/-- Counterclockwise $120^\circ$ ($2\pi/3$) rotation on $\mathbb{R}^2$. -/
noncomputable def henonHeilesRot120 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun q := WithLp.toLp 2
    ![-(1 / 2 : ℝ) * q 0 - (Real.sqrt 3 / 2) * q 1,
      (Real.sqrt 3 / 2) * q 0 - (1 / 2 : ℝ) * q 1]
  invFun q := WithLp.toLp 2
    ![-(1 / 2 : ℝ) * q 0 + (Real.sqrt 3 / 2) * q 1,
      -(Real.sqrt 3 / 2) * q 0 - (1 / 2 : ℝ) * q 1]
  left_inv q := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i <;> dsimp <;> ring_nf <;> rw [hsq] <;> ring
  right_inv q := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i <;> dsimp <;> ring_nf <;> rw [hsq] <;> ring
  map_add' q r := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c q := by ext i; fin_cases i <;> dsimp <;> ring
  norm_map' q := by
    change ‖WithLp.toLp 2 ![-(1 / 2 : ℝ) * q 0 - (Real.sqrt 3 / 2) * q 1,
      (Real.sqrt 3 / 2) * q 0 - (1 / 2 : ℝ) * q 1]‖ = ‖q‖
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp; ring_nf; rw [hsq]; ring

@[simp, grind =] theorem henonHeilesRot120_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesRot120 q 0 = -(1 / 2 : ℝ) * q 0 - (Real.sqrt 3 / 2) * q 1 := rfl
@[simp, grind =] theorem henonHeilesRot120_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesRot120 q 1 = (Real.sqrt 3 / 2) * q 0 - (1 / 2 : ℝ) * q 1 := rfl

/-- `henonHeilesRot120` has order 3 ($R^3 = \mathrm{id}$). -/
theorem henonHeilesRot120_cubed (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesRot120 (henonHeilesRot120 (henonHeilesRot120 q)) = q := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcb : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq]
  ext i; fin_cases i <;> simp [henonHeilesRot120_apply_zero, henonHeilesRot120_apply_one] <;>
    ring_nf <;> rw [hsq, hcb] <;> ring

/-- **$120^\circ$ ($C_3$) rotational invariance** of `henonHeilesPotential`. -/
@[simp] theorem henonHeilesPotential_rot120 (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesPotential (henonHeilesRot120 q) = henonHeilesPotential q := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcb : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq]
  simp only [henonHeilesPotential_def, henonHeilesRot120_apply_zero, henonHeilesRot120_apply_one]
  ring_nf; rw [hsq, hcb]; ring

/-- **$120^\circ$ ($C_3$) rotational invariance** of `henonHeilesHamiltonian`. -/
theorem henonHeilesHamiltonian_rot120 (q p : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHamiltonian (henonHeilesRot120 q, henonHeilesRot120 p) =
      henonHeilesHamiltonian (q, p) := by
  rw [henonHeilesHamiltonian_eq_half_norm_sq_add, henonHeilesHamiltonian_eq_half_norm_sq_add,
    henonHeilesRot120.norm_map p, henonHeilesPotential_rot120]

/-- Equivariance of `henonHeilesVectorField` under $120^\circ$ rotation $(R q, R p)$. -/
theorem henonHeilesVectorField_rot120 (q p : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesVectorField (henonHeilesRot120 q, henonHeilesRot120 p) =
      (henonHeilesRot120 (henonHeilesVectorField (q, p)).1,
        henonHeilesRot120 (henonHeilesVectorField (q, p)).2) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine Prod.ext rfl (PiLp.ext fun i ↦ ?_)
  fin_cases i <;> simp [henonHeilesVectorField_snd_zero, henonHeilesVectorField_snd_one,
    henonHeilesRot120_apply_zero, henonHeilesRot120_apply_one] <;> ring_nf <;> rw [hsq] <;> ring

/-! ### 3. Critical-Point Classification, Lyapunov Stability, and Index-1 Saddles -/

/-- The upper saddle point $(0, 1)$. -/
noncomputable def henonHeilesSaddleTop : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
/-- The lower-right saddle point $(\sqrt{3}/2, -1/2)$. -/
noncomputable def henonHeilesSaddleRight : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2]
/-- The lower-left saddle point $(-\sqrt{3}/2, -1/2)$. -/
noncomputable def henonHeilesSaddleLeft : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sqrt 3 / 2, -1 / 2]

@[simp, grind =] theorem henonHeilesSaddleTop_zero : henonHeilesSaddleTop 0 = 0 := rfl
@[simp, grind =] theorem henonHeilesSaddleTop_one : henonHeilesSaddleTop 1 = 1 := rfl
@[simp, grind =] theorem henonHeilesSaddleRight_zero :
    henonHeilesSaddleRight 0 = Real.sqrt 3 / 2 := rfl
@[simp, grind =] theorem henonHeilesSaddleRight_one :
    henonHeilesSaddleRight 1 = -1 / 2 := rfl
@[simp, grind =] theorem henonHeilesSaddleLeft_zero :
    henonHeilesSaddleLeft 0 = -Real.sqrt 3 / 2 := rfl
@[simp, grind =] theorem henonHeilesSaddleLeft_one :
    henonHeilesSaddleLeft 1 = -1 / 2 := rfl

/-- All three saddle points have potential energy $1/6$. -/
theorem henonHeilesPotential_saddles :
    henonHeilesPotential henonHeilesSaddleTop = 1 / 6 ∧
      henonHeilesPotential henonHeilesSaddleRight = 1 / 6 ∧
      henonHeilesPotential henonHeilesSaddleLeft = 1 / 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [henonHeilesPotential_def, henonHeilesSaddleTop_zero,
    henonHeilesSaddleTop_one, henonHeilesSaddleRight_zero, henonHeilesSaddleRight_one,
    henonHeilesSaddleLeft_zero, henonHeilesSaddleLeft_one] <;> ring

/-- **Complete classification of critical points of `henonHeilesPotential`** via its gradient. -/
theorem gradient_henonHeilesPotential_eq_zero_iff (q : EuclideanSpace ℝ (Fin 2)) :
    gradient henonHeilesPotential q = 0 ↔
      (q 0, q 1) = (0, 0) ∨ (q 0, q 1) = (0, 1) ∨
        (q 0, q 1) = (Real.sqrt 3 / 2, -1 / 2) ∨ (q 0, q 1) = (-Real.sqrt 3 / 2, -1 / 2) := by
  rw [gradient_henonHeilesPotential, PiLp.ext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
  constructor
  · rintro ⟨hx, hy⟩
    rcases mul_eq_zero.mp (show q 0 * (1 + 2 * q 1) = 0 by linarith) with hx0 | hy1
    · rcases mul_eq_zero.mp (show q 1 * (1 - q 1) = 0 by rw [hx0] at hy; linarith) with hy0 | hy1
      · exact Or.inl (Prod.ext hx0 hy0)
      · exact Or.inr (Or.inl (Prod.ext hx0 (by linarith)))
    · have hyval : q 1 = -1 / 2 := by linarith
      have hxsq : q 0 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
        rw [hyval] at hy; have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hpos | hneg
      · exact Or.inr (Or.inr (Or.inl (Prod.ext hpos hyval)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext (by linarith) hyval)))
  · have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rintro (h | h | h | h) <;> obtain ⟨hx, hy⟩ := Prod.mk.inj h <;> rw [hx, hy]
    · norm_num
    · norm_num
    · ring_nf; rw [hsq]; norm_num
    · ring_nf; rw [hsq]; norm_num

/-- **Complete classification of critical points** via `fderiv`. -/
theorem fderiv_henonHeilesPotential_eq_zero_iff (q : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ henonHeilesPotential q = 0 ↔
      (q 0, q 1) = (0, 0) ∨ (q 0, q 1) = (0, 1) ∨
        (q 0, q 1) = (Real.sqrt 3 / 2, -1 / 2) ∨ (q 0, q 1) = (-Real.sqrt 3 / 2, -1 / 2) := by
  rw [← gradient_henonHeilesPotential_eq_zero_iff]
  exact ⟨fun h ↦ by rw [← inner_self_eq_zero (𝕜 := ℝ), inner_gradient_left, h, zero_apply],
    fun h ↦ by ext v; rw [← inner_gradient_left, h, inner_zero_left, zero_apply]⟩

/-- **Complete classification of all phase-space equilibria** of `henonHeilesVectorField`. -/
theorem henonHeilesVectorField_eq_zero_iff
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    henonHeilesVectorField z = 0 ↔
      z.2 = 0 ∧ ((z.1 0, z.1 1) = (0, 0) ∨ (z.1 0, z.1 1) = (0, 1) ∨
        (z.1 0, z.1 1) = (Real.sqrt 3 / 2, -1 / 2) ∨
        (z.1 0, z.1 1) = (-Real.sqrt 3 / 2, -1 / 2)) := by
  rw [← gradient_henonHeilesPotential_eq_zero_iff, gradient_henonHeilesPotential,
    ← henonHeilesGrad_def]
  refine ⟨fun h ↦ ⟨(congrArg Prod.fst h).trans Prod.fst_zero, neg_eq_zero.mp (by
    rw [← henonHeilesVectorField_snd_eq_neg_grad]
    exact (congrArg Prod.snd h).trans Prod.snd_zero)⟩,
    fun ⟨hp, hq⟩ ↦ Prod.ext hp (by simp [henonHeilesVectorField_snd_eq_neg_grad, hq])⟩

/-- Near the origin ($\|q\| \le 1/4$), $V(q) \ge \frac{1}{4}\|q\|^2$. -/
theorem quarter_mul_norm_sq_le_henonHeilesPotential_of_norm_le
    {q : EuclideanSpace ℝ (Fin 2)} (hq : ‖q‖ ≤ 1 / 4) :
    (1 / 4 : ℝ) * ‖q‖ ^ 2 ≤ henonHeilesPotential q := by
  have hy_bounds := abs_le.mp ((PiLp.norm_apply_le q 1).trans hq)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, henonHeilesPotential_def]
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), hy_bounds.1, hy_bounds.2]

/-- The origin $(0, 0)$ is a **strict local minimum** of `henonHeilesPotential`. -/
theorem strictLocalMin_henonHeilesPotential_zero :
    ∀ᶠ q in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
      henonHeilesPotential 0 < henonHeilesPotential q := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
      (by norm_num : (0 : ℝ) < 1 / 4)] with q hq hne
  have hlb := quarter_mul_norm_sq_le_henonHeilesPotential_of_norm_le (mem_ball_zero_iff.mp hq).le
  have hpos : 0 < (1 / 4 : ℝ) * ‖q‖ ^ 2 := by
    have : 0 < ‖q‖ := norm_pos_iff.mpr hne; positivity
  simpa using hpos.trans_le hlb

/-- The origin $(0, 0)$ is a **strict local minimum** of `henonHeilesHamiltonian`. -/
theorem strictLocalMin_henonHeilesHamiltonian_zero :
    ∀ᶠ z in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      henonHeilesHamiltonian 0 < henonHeilesHamiltonian z := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds
      (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) < 1 / 4)]
    with z hz hne
  have hlb := quarter_mul_norm_sq_le_henonHeilesPotential_of_norm_le
    ((norm_fst_le z).trans (mem_ball_zero_iff.mp hz).le)
  have hpos_q : 0 ≤ (1 / 4 : ℝ) * ‖z.1‖ ^ 2 := by positivity
  have hpos_p : 0 ≤ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 := by positivity
  rw [henonHeilesHamiltonian_eq_half_norm_sq_add z]
  have h0 : henonHeilesHamiltonian 0 = 0 := by simp [henonHeilesHamiltonian_def]
  rw [h0]
  by_cases hq0 : z.1 = 0
  · have : 0 < ‖z.2‖ := norm_pos_iff.mpr fun hp ↦ hne (Prod.ext hq0 hp); nlinarith
  · have : 0 < ‖z.1‖ := norm_pos_iff.mpr hq0; nlinarith

/-- **Lyapunov stability of the equilibrium at the origin**: integral curves starting sufficiently
close to $(0, 0)$ stay in any prescribed neighbourhood $U$ of $(0, 0)$. -/
theorem lyapunov_stability_henonHeiles_zero
    {U : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} (hU : U ∈ 𝓝 0) :
    ∀ᶠ z₀ in 𝓝 (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (T : Set ℝ),
        IsOpen T → IsPreconnected T →
        (∀ t ∈ T, HasDerivAt γ (henonHeilesVectorField (γ t)) t) →
        ∀ t₀ ∈ T, γ t₀ = z₀ → ∀ t ∈ T, γ t ∈ U := by
  have hstab := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2)))
    |>.eventually_forall_mem_of_strictLocalMin (H := henonHeilesHamiltonian) (x := 0) (s := univ)
      univ_mem continuous_henonHeilesHamiltonian.continuousOn
      strictLocalMin_henonHeilesHamiltonian_zero hU
  filter_upwards [hstab] with z₀ hz₀ γ T hT hT' hγ t₀ ht₀ hγt₀ t ht
  refine hz₀ γ T hT hT' (fun r hr ↦ ?_)
    (fun r _ ↦ (hasFDerivAt_henonHeilesHamiltonian (γ r)).differentiableAt) t₀ ht₀ hγt₀ t ht
  rw [stdSymplecticForm_hamiltonianVectorField_henonHeilesHamiltonian]; exact hγ r hr

/-- The $2 \times 2$ Hessian matrix of `henonHeilesPotential` at $q$. -/
def henonHeilesHessianMatrix (q : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 + 2 * q 1 | 0, 1 => 2 * q 0 | 1, 0 => 2 * q 0 | 1, 1 => 1 - 2 * q 1

theorem henonHeilesHessianMatrix_def (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHessianMatrix q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 + 2 * q 1 | 0, 1 => 2 * q 0 | 1, 0 => 2 * q 0 | 1, 1 => 1 - 2 * q 1 := rfl

/-- Exact determinant formula $\det(\mathrm{Hess}\,V(q)) = 1 - 4(q_0^2 + q_1^2)$. -/
theorem det_henonHeilesHessianMatrix (q : EuclideanSpace ℝ (Fin 2)) :
    (henonHeilesHessianMatrix q).det = 1 - 4 * (q 0 ^ 2 + q 1 ^ 2) := by
  rw [henonHeilesHessianMatrix_def, Matrix.det_fin_two]; simp only [Matrix.of_apply]; ring

private noncomputable def henonHeilesHessianCLM (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ match i with
      | 0 => (1 + 2 * q 1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (2 * q 0) • EuclideanSpace.proj (𝕜 := ℝ) 1
      | 1 => (2 * q 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (1 - 2 * q 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)

private lemma hasFDerivAt_henonHeilesGrad (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt henonHeilesGrad (henonHeilesHessianCLM q) q := by
  have hc0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + 2 * x 0 * x 1)
      ((1 + 2 * q 1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * q 0) • EuclideanSpace.proj (𝕜 := ℝ) 1) q := by
    refine ((hasFDerivAt_coord q 0).add
      (((hasFDerivAt_coord q 0).const_mul 2).mul (hasFDerivAt_coord q 1))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]; ring
  have hc1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 + x 0 ^ 2 - x 1 ^ 2)
      ((2 * q 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (1 - 2 * q 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) q := by
    refine (((hasFDerivAt_coord q 1).add ((hasDerivAt_pow 2 (q 0)).comp_hasFDerivAt q
      (hasFDerivAt_coord q 0))).sub ((hasDerivAt_pow 2 (q 1)).comp_hasFDerivAt q
      (hasFDerivAt_coord q 1))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]; ring
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ![x 0 + 2 * x 0 * x 1, x 1 + x 0 ^ 2 - x 1 ^ 2])
      (ContinuousLinearMap.pi fun i ↦ match i with
        | 0 => (1 + 2 * q 1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
            (2 * q 0) • EuclideanSpace.proj (𝕜 := ℝ) 1
        | 1 => (2 * q 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
            (1 - 2 * q 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) q := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  exact (PiLp.hasFDerivAt_toLp 2 _).comp q hpi

/-- Coordinate evaluation of `TauCeti.hessianOperator henonHeilesPotential q`. -/
theorem hessianOperator_henonHeilesPotential_apply (q u : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianOperator henonHeilesPotential q u =
      WithLp.toLp 2 ![(1 + 2 * q 1) * u 0 + 2 * q 0 * u 1,
        2 * q 0 * u 0 + (1 - 2 * q 1) * u 1] := by
  have hgrad_eq : gradient henonHeilesPotential = henonHeilesGrad :=
    funext fun x ↦ (hasGradientAt_henonHeilesPotential x).gradient
  rw [← TauCeti.fderiv_gradient, hgrad_eq, (hasFDerivAt_henonHeilesGrad q).fderiv]
  ext i; fin_cases i <;> simp [henonHeilesHessianCLM]

/-- The matrix of `TauCeti.hessianOperator henonHeilesPotential q` in `EuclideanSpace.basisFun`. -/
theorem toMatrix_hessianOperator_henonHeilesPotential (q : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (TauCeti.hessianOperator henonHeilesPotential q).toLinearMap =
      henonHeilesHessianMatrix q := by
  ext i j
  rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis,
    ContinuousLinearMap.coe_coe, hessianOperator_henonHeilesPotential_apply]
  fin_cases i <;> fin_cases j <;> simp [henonHeilesHessianMatrix_def]

/-- Exact determinant of `TauCeti.hessianOperator henonHeilesPotential q`:
$\det(\mathrm{Hess}\,V(q)) = 1 - 4(q_0^2 + q_1^2)$. -/
theorem det_hessianOperator_henonHeilesPotential (q : EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.hessianOperator henonHeilesPotential q).det = 1 - 4 * (q 0 ^ 2 + q 1 ^ 2) := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    toMatrix_hessianOperator_henonHeilesPotential, det_henonHeilesHessianMatrix]

/-- Explicit coordinate formula for `TauCeti.hessianQuadraticForm henonHeilesPotential q v`. -/
theorem hessianQuadraticForm_henonHeilesPotential_apply (q v : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianQuadraticForm henonHeilesPotential q v =
      (1 + 2 * q 1) * v 0 ^ 2 + 4 * q 0 * v 0 * v 1 + (1 - 2 * q 1) * v 1 ^ 2 := by
  rw [TauCeti.hessianQuadraticForm_apply, ← TauCeti.inner_hessianOperator_left,
    hessianOperator_henonHeilesPotential_apply]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma isNondegenerateCriticalPoint_of_det_ne_zero {q : EuclideanSpace ℝ (Fin 2)}
    (hcrit : fderiv ℝ henonHeilesPotential q = 0) (hdet : 1 - 4 * (q 0 ^ 2 + q 1 ^ 2) ≠ 0) :
    TauCeti.IsNondegenerateCriticalPoint henonHeilesPotential q := by
  rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
  refine ⟨(contDiff_henonHeilesPotential.of_le (by simp)).contDiffAt, hcrit, fun u hu ↦ ?_⟩
  have hHu : TauCeti.hessianOperator henonHeilesPotential q u = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), TauCeti.inner_hessianOperator_left]; exact hu _
  rw [hessianOperator_henonHeilesPotential_apply, PiLp.ext_iff, Fin.forall_fin_two] at hHu
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at hHu
  have h0 : (1 - 4 * (q 0 ^ 2 + q 1 ^ 2)) * u 0 = 0 := by
    linear_combination (1 - 2 * q 1) * hHu.1 - (2 * q 0) * hHu.2
  have h1 : (1 - 4 * (q 0 ^ 2 + q 1 ^ 2)) * u 1 = 0 := by
    linear_combination -(2 * q 0) * hHu.1 + (1 + 2 * q 1) * hHu.2
  exact PiLp.ext fun i ↦ by
    fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_left hdet
    · exact (mul_eq_zero.mp h1).resolve_left hdet

/-- At $(0, 0)$, $\det(\mathrm{Hess}\,V(0)) = 1$, the critical point is nondegenerate, and its
Morse index is $0$. -/
theorem origin_morse_data :
    (TauCeti.hessianOperator henonHeilesPotential 0).det = 1 ∧
      TauCeti.IsNondegenerateCriticalPoint henonHeilesPotential 0 ∧
      TauCeti.morseIndex henonHeilesPotential 0 = 0 := by
  have hpos : (TauCeti.hessianQuadraticForm henonHeilesPotential 0).PosDef := fun v hv ↦ by
    rw [hessianQuadraticForm_henonHeilesPotential_apply]
    simp only [PiLp.zero_apply, mul_zero, add_zero, zero_mul, sub_zero, one_mul]
    by_contra! hle
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (PiLp.ext fun i ↦ by fin_cases i <;> assumption)
  exact ⟨by simp [det_hessianOperator_henonHeilesPotential],
    isNondegenerateCriticalPoint_of_det_ne_zero
      ((fderiv_henonHeilesPotential_eq_zero_iff 0).mpr (Or.inl rfl)) (by simp),
    TauCeti.morseIndex_eq_zero_of_posDef hpos⟩

private lemma saddle_morse_data_of_hess {q : EuclideanSpace ℝ (Fin 2)}
    (hcrit : (q 0, q 1) = (0, 1) ∨ (q 0, q 1) = (Real.sqrt 3 / 2, -1 / 2) ∨
      (q 0, q 1) = (-Real.sqrt 3 / 2, -1 / 2))
    {v_pos v_neg : EuclideanSpace ℝ (Fin 2)}
    (hv_pos : 0 < TauCeti.hessianQuadraticForm henonHeilesPotential q v_pos)
    (hv_neg : TauCeti.hessianQuadraticForm henonHeilesPotential q v_neg < 0) :
    TauCeti.IsNondegenerateCriticalPoint henonHeilesPotential q ∧
      TauCeti.morseIndex henonHeilesPotential q = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq_sum : q 0 ^ 2 + q 1 ^ 2 = 1 := by
    rcases hcrit with h | h | h <;> obtain ⟨hx, hy⟩ := Prod.mk.inj h <;> rw [hx, hy]
    · norm_num
    · ring_nf; rw [hsq]; norm_num
    · ring_nf; rw [hsq]; norm_num
  have hnd := isNondegenerateCriticalPoint_of_det_ne_zero
    ((fderiv_henonHeilesPotential_eq_zero_iff q).mpr (Or.inr hcrit)) (by rw [hsq_sum]; norm_num)
  have hpos_ne : sigPos (TauCeti.hessianQuadraticForm henonHeilesPotential q) ≠ 0 :=
    fun h0 ↦ by linarith [(QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mpr h0 v_pos]
  have hneg_ne : TauCeti.morseIndex henonHeilesPotential q ≠ 0 := fun h0 ↦ by
    rw [TauCeti.morseIndex_def] at h0
    linarith [(QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mpr h0 v_neg]
  have hsum := hnd.sigPos_hessianQuadraticForm_add_morseIndex_eq_finrank
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hdim] at hsum; exact ⟨hnd, by omega⟩

/-- At each of the three saddle points, $\det(\mathrm{Hess}\,V(q)) = -3 < 0$. -/
theorem det_hessianOperator_henonHeilesPotential_saddle :
    (TauCeti.hessianOperator henonHeilesPotential henonHeilesSaddleTop).det = -3 ∧
      (TauCeti.hessianOperator henonHeilesPotential henonHeilesSaddleRight).det = -3 ∧
      (TauCeti.hessianOperator henonHeilesPotential henonHeilesSaddleLeft).det = -3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> rw [det_hessianOperator_henonHeilesPotential]
  · simp; norm_num
  · simp only [henonHeilesSaddleRight_zero, henonHeilesSaddleRight_one]; rw [div_pow, hsq]; norm_num
  · simp only [henonHeilesSaddleLeft_zero, henonHeilesSaddleLeft_one]
    rw [neg_div, neg_sq, div_pow, hsq]; norm_num

/-- Indefiniteness of the Hessian quadratic form at each of the three saddle points. -/
theorem indefinite_hessianQuadraticForm_saddle :
    ((∃ v, 0 < TauCeti.hessianQuadraticForm henonHeilesPotential henonHeilesSaddleTop v) ∧
      (∃ v, TauCeti.hessianQuadraticForm henonHeilesPotential henonHeilesSaddleTop v < 0)) ∧
    ((∃ v, 0 < TauCeti.hessianQuadraticForm henonHeilesPotential henonHeilesSaddleRight v) ∧
      (∃ v, TauCeti.hessianQuadraticForm henonHeilesPotential henonHeilesSaddleRight v < 0)) ∧
    ((∃ v, 0 < TauCeti.hessianQuadraticForm henonHeilesPotential henonHeilesSaddleLeft v) ∧
      (∃ v, TauCeti.hessianQuadraticForm henonHeilesPotential henonHeilesSaddleLeft v < 0)) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨⟨WithLp.toLp 2 ![1, 0], ?_⟩, ⟨WithLp.toLp 2 ![0, 1], ?_⟩⟩,
    ⟨⟨WithLp.toLp 2 ![Real.sqrt 3, 1], ?_⟩, ⟨WithLp.toLp 2 ![-Real.sqrt 3, 1], ?_⟩⟩,
    ⟨⟨WithLp.toLp 2 ![-Real.sqrt 3, 1], ?_⟩, ⟨WithLp.toLp 2 ![Real.sqrt 3, 1], ?_⟩⟩⟩ <;>
    rw [hessianQuadraticForm_henonHeilesPotential_apply] <;>
    simp <;> ring_nf <;> (try rw [hsq]) <;> norm_num

/-- All three saddle points are nondegenerate critical points of Morse index $1$. -/
theorem morseIndex_henonHeilesPotential_saddle :
    (TauCeti.IsNondegenerateCriticalPoint henonHeilesPotential henonHeilesSaddleTop ∧
      TauCeti.morseIndex henonHeilesPotential henonHeilesSaddleTop = 1) ∧
    (TauCeti.IsNondegenerateCriticalPoint henonHeilesPotential henonHeilesSaddleRight ∧
      TauCeti.morseIndex henonHeilesPotential henonHeilesSaddleRight = 1) ∧
    (TauCeti.IsNondegenerateCriticalPoint henonHeilesPotential henonHeilesSaddleLeft ∧
      TauCeti.morseIndex henonHeilesPotential henonHeilesSaddleLeft = 1) := by
  obtain ⟨⟨⟨v1p, hv1p⟩, ⟨v1n, hv1n⟩⟩, ⟨⟨v2p, hv2p⟩, ⟨v2n, hv2n⟩⟩, ⟨⟨v3p, hv3p⟩, ⟨v3n, hv3n⟩⟩⟩ :=
    indefinite_hessianQuadraticForm_saddle
  exact ⟨saddle_morse_data_of_hess (Or.inl rfl) hv1p hv1n,
    saddle_morse_data_of_hess (Or.inr (Or.inl rfl)) hv2p hv2n,
    saddle_morse_data_of_hess (Or.inr (Or.inr rfl)) hv3p hv3n⟩

/-! ### 4. Triangle Factorization, Compact Sublevels, and Global Completeness for $E < 1/6$ -/

/-- **Exact triangle factorization**:
$\frac{1}{6} - V(x, y) = \frac{1}{6}(2y + 1)(1 - y - \sqrt{3}x)(1 - y + \sqrt{3}x)$. -/
theorem one_sixth_sub_henonHeilesPotential_eq (q : EuclideanSpace ℝ (Fin 2)) :
    (1 / 6 : ℝ) - henonHeilesPotential q =
      (1 / 6 : ℝ) * (2 * q 1 + 1) * (1 - q 1 - Real.sqrt 3 * q 0) *
        (1 - q 1 + Real.sqrt 3 * q 0) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [henonHeilesPotential_def]; ring_nf; rw [hsq]; ring

/-- The open inner equilateral triangle $\{q \mid 2q_1 + 1 > 0,\; 1 - q_1 \pm \sqrt{3}q_0 > 0\}$. -/
def henonHeilesOpenTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | 0 < 2 * q 1 + 1 ∧ 0 < 1 - q 1 - Real.sqrt 3 * q 0 ∧ 0 < 1 - q 1 + Real.sqrt 3 * q 0}

theorem henonHeilesOpenTriangle_def :
    henonHeilesOpenTriangle = {q : EuclideanSpace ℝ (Fin 2) |
      0 < 2 * q 1 + 1 ∧ 0 < 1 - q 1 - Real.sqrt 3 * q 0 ∧ 0 < 1 - q 1 + Real.sqrt 3 * q 0} :=
  rfl
@[simp, grind =] theorem mem_henonHeilesOpenTriangle_iff {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ henonHeilesOpenTriangle ↔
      0 < 2 * q 1 + 1 ∧ 0 < 1 - q 1 - Real.sqrt 3 * q 0 ∧ 0 < 1 - q 1 + Real.sqrt 3 * q 0 :=
  Iff.rfl

/-- The closed inner equilateral triangle
$\{q \mid 2q_1 + 1 \ge 0,\; 1 - q_1 \pm \sqrt{3}q_0 \ge 0\}$. -/
def henonHeilesClosedTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | 0 ≤ 2 * q 1 + 1 ∧ 0 ≤ 1 - q 1 - Real.sqrt 3 * q 0 ∧ 0 ≤ 1 - q 1 + Real.sqrt 3 * q 0}

theorem henonHeilesClosedTriangle_def :
    henonHeilesClosedTriangle = {q : EuclideanSpace ℝ (Fin 2) |
      0 ≤ 2 * q 1 + 1 ∧ 0 ≤ 1 - q 1 - Real.sqrt 3 * q 0 ∧ 0 ≤ 1 - q 1 + Real.sqrt 3 * q 0} :=
  rfl
@[simp, grind =] theorem mem_henonHeilesClosedTriangle_iff {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ henonHeilesClosedTriangle ↔
      0 ≤ 2 * q 1 + 1 ∧ 0 ≤ 1 - q 1 - Real.sqrt 3 * q 0 ∧ 0 ≤ 1 - q 1 + Real.sqrt 3 * q 0 :=
  Iff.rfl
theorem zero_mem_henonHeilesOpenTriangle :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ henonHeilesOpenTriangle := by
  simp [henonHeilesOpenTriangle_def]

theorem henonHeilesOpenTriangle_subset_closed :
    henonHeilesOpenTriangle ⊆ henonHeilesClosedTriangle := fun _ hq ↦
  ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩

/-- `henonHeilesOpenTriangle` is open in $\mathbb{R}^2$. -/
theorem isOpen_henonHeilesOpenTriangle : IsOpen henonHeilesOpenTriangle :=
  let c0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  let c1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  (isOpen_lt continuous_const ((continuous_const.mul c1).add continuous_const)).inter
    ((isOpen_lt continuous_const ((continuous_const.sub c1).sub (continuous_const.mul c0))).inter
      (isOpen_lt continuous_const ((continuous_const.sub c1).add (continuous_const.mul c0))))

/-- `henonHeilesClosedTriangle` is closed in $\mathbb{R}^2$. -/
theorem isClosed_henonHeilesClosedTriangle : IsClosed henonHeilesClosedTriangle :=
  let c0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  let c1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  (isClosed_le continuous_const ((continuous_const.mul c1).add continuous_const)).inter
    ((isClosed_le continuous_const ((continuous_const.sub c1).sub (continuous_const.mul c0))).inter
      (isClosed_le continuous_const ((continuous_const.sub c1).add (continuous_const.mul c0))))

/-- Any point in `henonHeilesClosedTriangle` lies in $[-\sqrt{3}, \sqrt{3}] \times [-1/2, 1]$. -/
theorem coords_mem_box_of_mem_henonHeilesClosedTriangle {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ henonHeilesClosedTriangle) :
    q 0 ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) ∧ q 1 ∈ Icc (-1 / 2 : ℝ) 1 := by
  rcases mem_henonHeilesClosedTriangle_iff.mp hq with ⟨h1, h2, h3⟩
  have hsqrt_pos : 0 < Real.sqrt 3 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every point of `henonHeilesClosedTriangle` satisfies $\|q\| \le 2$. -/
theorem norm_le_two_of_mem_henonHeilesClosedTriangle {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ henonHeilesClosedTriangle) : ‖q‖ ≤ 2 := by
  obtain ⟨⟨hx_dn, hx_up⟩, ⟨_, hy_high⟩⟩ := coords_mem_box_of_mem_henonHeilesClosedTriangle hq
  have hx_sq : q 0 ^ 2 ≤ 3 := by
    have := abs_le.mpr ⟨hx_dn, hx_up⟩
    nlinarith [sq_abs (q 0), Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), abs_nonneg (q 0)]
  have hy_sq : q 1 ^ 2 ≤ 1 := by
    have := abs_le.mpr ⟨by linarith, hy_high⟩; nlinarith [sq_abs (q 1), abs_nonneg (q 1)]
  rw [← sq_le_sq₀ (norm_nonneg q) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  linarith

/-- `henonHeilesClosedTriangle` is compact. -/
theorem isCompact_henonHeilesClosedTriangle : IsCompact henonHeilesClosedTriangle :=
  isCompact_of_isClosed_isBounded isClosed_henonHeilesClosedTriangle <|
    (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, fun _ hq ↦ by
      simpa [dist_zero_right] using norm_le_two_of_mem_henonHeilesClosedTriangle hq⟩

/-- `henonHeilesPotential` is nonnegative on `henonHeilesClosedTriangle`. -/
theorem nonneg_henonHeilesPotential_of_mem_closedTriangle {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ henonHeilesClosedTriangle) : 0 ≤ henonHeilesPotential q := by
  rcases mem_henonHeilesClosedTriangle_iff.mp hq with ⟨h1, h2, h3⟩
  have hsplit : henonHeilesPotential q =
      (1 / 2 : ℝ) * q 0 ^ 2 * (2 * q 1 + 1) + (1 / 6 : ℝ) * q 1 ^ 2 * (3 - 2 * q 1) := by
    rw [henonHeilesPotential_def]; ring
  rw [hsplit]
  have h32 : 0 ≤ 3 - 2 * q 1 := by linarith
  positivity

/-- Strictly inside `henonHeilesOpenTriangle`, $V(q) < 1/6$. -/
theorem henonHeilesPotential_lt_one_sixth_of_mem_openTriangle {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ henonHeilesOpenTriangle) : henonHeilesPotential q < 1 / 6 := by
  rcases mem_henonHeilesOpenTriangle_iff.mp hq with ⟨h1, h2, h3⟩
  have hprod : 0 < (1 / 6 : ℝ) * (2 * q 1 + 1) * (1 - q 1 - Real.sqrt 3 * q 0) *
      (1 - q 1 + Real.sqrt 3 * q 0) := by positivity
  linarith [one_sixth_sub_henonHeilesPotential_eq q]

/-- On `henonHeilesClosedTriangle \ henonHeilesOpenTriangle`, $V(q) = 1/6$. -/
theorem henonHeilesPotential_eq_one_sixth_of_mem_closed_diff_open {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ henonHeilesClosedTriangle \ henonHeilesOpenTriangle) :
    henonHeilesPotential q = 1 / 6 := by
  rcases hq with ⟨⟨h1, h2, h3⟩, ho⟩
  have hzero : 2 * q 1 + 1 = 0 ∨ 1 - q 1 - Real.sqrt 3 * q 0 = 0 ∨
      1 - q 1 + Real.sqrt 3 * q 0 = 0 := by
    by_contra! hne
    exact ho ⟨lt_of_le_of_ne h1 hne.1.symm, lt_of_le_of_ne h2 hne.2.1.symm,
      lt_of_le_of_ne h3 hne.2.2.symm⟩
  have hfac := one_sixth_sub_henonHeilesPotential_eq q
  rcases hzero with hz | hz | hz <;> simp [hz] at hfac <;> linarith

private lemma mem_ball_add_smul_single {q : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (i : Fin 2) (c : ℝ) (hc : |c| < r) : q + c • EuclideanSpace.single i 1 ∈ ball q r := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, PiLp.norm_single,
    norm_one, mul_one]; exact hc

/-- The interior of `henonHeilesClosedTriangle` is `henonHeilesOpenTriangle`. -/
theorem interior_henonHeilesClosedTriangle :
    interior henonHeilesClosedTriangle = henonHeilesOpenTriangle := by
  refine subset_antisymm ?_
    (interior_maximal henonHeilesOpenTriangle_subset_closed isOpen_henonHeilesOpenTriangle)
  intro q hq
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  rcases mem_henonHeilesClosedTriangle_iff.mp (hball (mem_ball_self hr)) with ⟨h1, h2, h3⟩
  have hhr : |-(r / 2)| < r ∧ |r / 2| < r := by
    rw [abs_neg, abs_of_pos (half_pos hr)]; exact ⟨by linarith, by linarith⟩
  have hsqrt_pos : 0 < Real.sqrt 3 := by positivity
  refine ⟨lt_of_le_of_ne h1 fun heq ↦ ?_, lt_of_le_of_ne h2 fun heq ↦ ?_,
    lt_of_le_of_ne h3 fun heq ↦ ?_⟩
  · have hb := (mem_henonHeilesClosedTriangle_iff.mp
      (hball (mem_ball_add_smul_single 1 (-(r / 2)) hhr.1))).1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, mul_one] at hb; linarith
  · have hb := (mem_henonHeilesClosedTriangle_iff.mp
      (hball (mem_ball_add_smul_single 0 (r / 2) hhr.2))).2.1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero] at hb; nlinarith
  · have hb := (mem_henonHeilesClosedTriangle_iff.mp
      (hball (mem_ball_add_smul_single 0 (-(r / 2)) hhr.1))).2.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero] at hb; nlinarith

/-- The frontier of `henonHeilesClosedTriangle` is `Closed \ Open`. -/
theorem frontier_henonHeilesClosedTriangle :
    frontier henonHeilesClosedTriangle = henonHeilesClosedTriangle \ henonHeilesOpenTriangle := by
  rw [frontier, isClosed_henonHeilesClosedTriangle.closure_eq, interior_henonHeilesClosedTriangle]

/-- On the boundary of `henonHeilesClosedTriangle`, $V(q) = 1/6$. -/
theorem henonHeilesPotential_eq_one_sixth_of_mem_frontier {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ frontier henonHeilesClosedTriangle) : henonHeilesPotential q = 1 / 6 :=
  henonHeilesPotential_eq_one_sixth_of_mem_closed_diff_open
    (frontier_henonHeilesClosedTriangle ▸ hq)

/-- The bounded energy sublevel
$K_E = \{z \mid z_1 \in \text{ClosedTriangle} \wedge \mathcal{H}(z) \le E\}$. -/
def henonHeilesSublevel (E : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  {z | z.1 ∈ henonHeilesClosedTriangle ∧ henonHeilesHamiltonian z ≤ E}

theorem henonHeilesSublevel_def (E : ℝ) :
    henonHeilesSublevel E = {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      z.1 ∈ henonHeilesClosedTriangle ∧ henonHeilesHamiltonian z ≤ E} := rfl
@[simp, grind =] theorem mem_henonHeilesSublevel_iff {E : ℝ}
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    z ∈ henonHeilesSublevel E ↔ z.1 ∈ henonHeilesClosedTriangle ∧ henonHeilesHamiltonian z ≤ E :=
  Iff.rfl

/-- For any $E < 1/6$, $K_E \subseteq \mathrm{OpenTriangle} \times \mathbb{R}^2$. -/
theorem henonHeilesSublevel_subset_openTriangle_prod {E : ℝ} (hE : E < 1 / 6) :
    henonHeilesSublevel E ⊆ henonHeilesOpenTriangle ×ˢ Set.univ := by
  intro z hz; refine ⟨?_, mem_univ _⟩
  by_contra hnot
  have hV := henonHeilesPotential_eq_one_sixth_of_mem_closed_diff_open ⟨hz.1, hnot⟩
  linarith [henonHeilesPotential_le_henonHeilesHamiltonian z, hz.2]

/-- On `henonHeilesSublevel E`, the kinetic energy satisfies $\|z_2\|^2 \le 2 E$. -/
theorem norm_snd_sq_le_of_mem_henonHeilesSublevel {E : ℝ}
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hz : z ∈ henonHeilesSublevel E) :
    ‖z.2‖ ^ 2 ≤ 2 * E := by
  have hV := nonneg_henonHeilesPotential_of_mem_closedTriangle hz.1
  have hzE := hz.2; rw [henonHeilesHamiltonian_eq_half_norm_sq_add] at hzE; linarith

/-- For every $E : \mathbb{R}$, the bounded energy sublevel `henonHeilesSublevel E` is compact. -/
theorem isCompact_henonHeilesSublevel (E : ℝ) : IsCompact (henonHeilesSublevel E) := by
  refine isCompact_of_isClosed_isBounded
    ((isClosed_henonHeilesClosedTriangle.preimage continuous_fst).inter
      (isClosed_Iic.preimage continuous_henonHeilesHamiltonian)) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max 2 (Real.sqrt (2 * max E 0)), fun z hz ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  exact max_le ((norm_le_two_of_mem_henonHeilesClosedTriangle hz.1).trans (le_max_left _ _))
    ((Real.le_sqrt_of_sq_le ((norm_snd_sq_le_of_mem_henonHeilesSublevel hz).trans
      (mul_le_mul_of_nonneg_left (le_max_left E 0) (by norm_num)))).trans (le_max_right _ _))

/-- **Global forward existence, uniqueness, and bounded confinement for $E < 1/6$** via
`ODE.existsUnique_globalForward_of_lyapunov_compactSublevel`. -/
theorem existsUnique_globalForward_henonHeiles
    {z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀.1 ∈ henonHeilesOpenTriangle) (hE : henonHeilesHamiltonian z₀ < 1 / 6) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      γ 0 = z₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        γ t ∈ henonHeilesSublevel (henonHeilesHamiltonian z₀) ∧
        γ t ∈ henonHeilesOpenTriangle ×ˢ Set.univ ∧
        henonHeilesHamiltonian (γ t) = henonHeilesHamiltonian z₀ ∧
        HasDerivAt γ (henonHeilesVectorField (γ t)) t) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), δ 0 = z₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (henonHeilesVectorField (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  let U := henonHeilesOpenTriangle ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
  let φ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ := 0
  have hsub_eq : {z ∈ U | φ z = φ z₀ ∧ henonHeilesHamiltonian z ≤ henonHeilesHamiltonian z₀} =
      henonHeilesSublevel (henonHeilesHamiltonian z₀) := by
    ext z; simp only [mem_ofPred_eq, φ, zero_apply, true_and, U]
    exact ⟨fun ⟨⟨hz1, _⟩, hzH⟩ ↦ ⟨henonHeilesOpenTriangle_subset_closed hz1, hzH⟩,
      fun hzK ↦ ⟨henonHeilesSublevel_subset_openTriangle_prod hE hzK, hzK.2⟩⟩
  have hK : IsCompact
      {z ∈ U | φ z = φ z₀ ∧ henonHeilesHamiltonian z ≤ henonHeilesHamiltonian z₀} := by
    rw [hsub_eq]; exact isCompact_henonHeilesSublevel (henonHeilesHamiltonian z₀)
  obtain ⟨γ, hγ0, hγ, -⟩ :=
    ODE.existsUnique_globalForward_of_lyapunov_compactSublevel (U := U)
      (isOpen_henonHeilesOpenTriangle.prod isOpen_univ)
      (contDiff_henonHeilesVectorField.contDiffOn.of_le le_top)
      (fun z _ ↦ hasFDerivAt_henonHeilesHamiltonian z)
      (fun z _ ↦ by
        rw [← (hasFDerivAt_henonHeilesHamiltonian z).fderiv]
        exact (fderiv_henonHeilesHamiltonian_apply_vectorField z).le)
      φ (fun _ _ ↦ rfl) ⟨hz₀, mem_univ z₀.2⟩ hK
  refine ⟨γ, hγ0, fun t ht ↦ ?_, fun δ hδ0 hδ ↦ ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ
    (contDiff_henonHeilesVectorField.contDiffOn.of_le le_top)
    (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩)
    (fun t ht ↦ ⟨mem_univ _, (hγ t ht).2.2.2.hasDerivWithinAt⟩) (hδ0.trans hγ0.symm)⟩
  have hH_eq : henonHeilesHamiltonian (γ t) = henonHeilesHamiltonian z₀ := by
    rw [← hγ0]
    exact henonHeilesHamiltonian_eq_of_hasDerivWithinAt isPreconnected_Ici
      (fun s hs ↦ (hγ s hs).2.2.2.hasDerivWithinAt) le_rfl ht
  exact ⟨⟨henonHeilesOpenTriangle_subset_closed (hγ t ht).1.1, hH_eq.le⟩, (hγ t ht).1, hH_eq,
    (hγ t ht).2.2.2⟩

/-! ### 5. Five Experimental Energies and Poincaré Surface of Section $x = 0, p_x \ge 0$ -/

/-- The five experimental energy levels $\{1/20, 1/15, 1/12, 1/10, 1/8\}$ from the paper. -/
noncomputable def henonHeilesExperimentalEnergies : Set ℝ := {1 / 20, 1 / 15, 1 / 12, 1 / 10, 1 / 8}

theorem henonHeilesExperimentalEnergies_def :
    henonHeilesExperimentalEnergies = ({1 / 20, 1 / 15, 1 / 12, 1 / 10, 1 / 8} : Set ℝ) := rfl

/-- All five experimental energies lie strictly below the saddle-escape threshold $1/6$. -/
theorem henonHeilesExperimentalEnergies_lt :
    ∀ E ∈ henonHeilesExperimentalEnergies, E < 1 / 6 := by
  intro E hE; rcases hE with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Each experimental energy yields a compact sublevel inside `henonHeilesOpenTriangle ×ˢ univ`
and admits global forward existence, uniqueness, and bounded confinement. -/
theorem existsUnique_globalForward_henonHeiles_experimental {E : ℝ}
    (hE : E ∈ henonHeilesExperimentalEnergies)
    {z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ henonHeilesSublevel E) :
    IsCompact (henonHeilesSublevel E) ∧
      henonHeilesSublevel E ⊆ henonHeilesOpenTriangle ×ˢ Set.univ ∧
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        γ 0 = z₀ ∧
        (∀ t ∈ Ici (0 : ℝ),
          γ t ∈ henonHeilesSublevel E ∧
          henonHeilesHamiltonian (γ t) = henonHeilesHamiltonian z₀ ∧
          HasDerivAt γ (henonHeilesVectorField (γ t)) t) ∧
        ∀ δ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), δ 0 = z₀ →
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (henonHeilesVectorField (δ t)) (Ici 0) t) →
          EqOn δ γ (Ici 0) := by
  have hElt := henonHeilesExperimentalEnergies_lt E hE
  obtain ⟨γ, hγ0, hγ, huniq⟩ := existsUnique_globalForward_henonHeiles
    (henonHeilesSublevel_subset_openTriangle_prod hElt hz₀).1 (hz₀.2.trans_lt hElt)
  refine ⟨isCompact_henonHeilesSublevel E, henonHeilesSublevel_subset_openTriangle_prod hElt,
    γ, hγ0, fun t ht ↦ ⟨⟨(hγ t ht).1.1, (hγ t ht).1.2.trans hz₀.2⟩, (hγ t ht).2.2.1,
      (hγ t ht).2.2.2⟩, huniq⟩

/-- The configuration coordinate functional $\ell_x(q, p) = x$ on phase space. -/
noncomputable def henonHeilesCoordX :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).comp (ContinuousLinearMap.fst ℝ _ _)

@[simp, grind =] theorem henonHeilesCoordX_apply
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    henonHeilesCoordX z = z.1 0 := rfl

/-- The Poincaré surface of section $\Sigma = \{(q, p) \mid x = 0 \;\wedge\; p_x \ge 0\}$ in
Hénon–Heiles phase space, realized via `Dynamics.poincareSection`. -/
noncomputable def henonHeilesPoincareSection :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  poincareSection henonHeilesCoordX.toLinearMap 0 ∩ {z | 0 ≤ z.2 0}

theorem henonHeilesPoincareSection_def :
    henonHeilesPoincareSection =
      poincareSection henonHeilesCoordX.toLinearMap 0 ∩ {z | 0 ≤ z.2 0} := rfl
@[simp, grind =] theorem mem_henonHeilesPoincareSection_iff
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    z ∈ henonHeilesPoincareSection ↔ z.1 0 = 0 ∧ 0 ≤ z.2 0 := Iff.rfl

/-- `henonHeilesPoincareSection` is closed and convex. -/
theorem isClosed_and_convex_henonHeilesPoincareSection :
    IsClosed henonHeilesPoincareSection ∧ Convex ℝ henonHeilesPoincareSection := by
  refine ⟨(isClosed_poincareSection henonHeilesCoordX 0).inter ?_,
    (convex_poincareSection henonHeilesCoordX.toLinearMap 0).inter ?_⟩
  · exact isClosed_le continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd)
  · intro x hx y hy a b ha hb _
    simp only [mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    positivity

/-- Positive transversality of `henonHeilesVectorField` to $x = 0$ holds precisely on
$\{z \mid z_1(0) = 0 \;\wedge\; p_x > 0\}$. -/
theorem isPosTransverseTo_henonHeilesPoincareSection_iff
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    IsPosTransverseTo henonHeilesCoordX.toLinearMap 0 henonHeilesVectorField z ↔
      z.1 0 = 0 ∧ 0 < z.2 0 := by simp [isPosTransverseTo_iff]

/-- Along any integral curve crossing `henonHeilesPoincareSection` with $p_x > 0$ at $t_0$, the
$x$-coordinate strictly changes sign and the crossing time $t_0$ is isolated. -/
theorem eventually_lt_and_gt_of_henonHeilesPoincareSection
    {γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ : HasDerivAt γ (henonHeilesVectorField (γ t₀)) t₀)
    (hmem : γ t₀ ∈ henonHeilesPoincareSection) (hpx : 0 < (γ t₀).2 0) :
    ((∀ᶠ t in 𝓝[<] t₀, (γ t).1 0 < 0) ∧ (∀ᶠ t in 𝓝[>] t₀, 0 < (γ t).1 0)) ∧
      (∀ᶠ t in 𝓝[≠] t₀, γ t ∉ henonHeilesPoincareSection) := by
  have hpos : IsPosTransverseTo henonHeilesCoordX.toLinearMap 0 henonHeilesVectorField (γ t₀) :=
    (isPosTransverseTo_henonHeilesPoincareSection_iff (γ t₀)).mpr
      ⟨(mem_henonHeilesPoincareSection_iff.mp hmem).1, hpx⟩
  refine ⟨eventually_lt_and_gt_of_isPosTransverseTo hγ hpos, ?_⟩
  filter_upwards [eventually_notMem_poincareSection_nhdsNE_of_isTransverseTo hγ hpos.isTransverseTo]
    with t ht hsec
  exact ht (mem_henonHeilesPoincareSection_iff.mp hsec).1

/-- Non-vacuity witness on the Poincaré section: for every $0 < E < 1/6$ (including all five
experimental energies), there exists a positively transverse point in
`henonHeilesPoincareSection ∩ henonHeilesSublevel E`. -/
theorem exists_mem_henonHeilesPoincareSection_energy {E : ℝ} (hE0 : 0 < E) (hE6 : E < 1 / 6) :
    ∃ z ∈ henonHeilesPoincareSection,
      z ∈ henonHeilesSublevel E ∧
      henonHeilesSublevel E ⊆ henonHeilesOpenTriangle ×ˢ Set.univ ∧
      0 < z.2 0 ∧
      henonHeilesHamiltonian z = E ∧
      IsPosTransverseTo henonHeilesCoordX.toLinearMap 0 henonHeilesVectorField z := by
  refine ⟨(0, WithLp.toLp 2 ![Real.sqrt (2 * E), 0]), ?_, ?_,
    henonHeilesSublevel_subset_openTriangle_prod hE6, ?_, ?_, ?_⟩
  · simp [Real.sqrt_nonneg]
  · refine ⟨henonHeilesOpenTriangle_subset_closed zero_mem_henonHeilesOpenTriangle, ?_⟩
    simp only [henonHeilesHamiltonian_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      henonHeilesPotential_zero, add_zero]
    rw [Real.sq_sqrt (by linarith)]; linarith
  · simp [Real.sqrt_pos.mpr (by linarith)]
  · simp only [henonHeilesHamiltonian_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      henonHeilesPotential_zero, add_zero]
    rw [Real.sq_sqrt (by linarith)]; ring
  · rw [isPosTransverseTo_henonHeilesPoincareSection_iff]
    simp [Real.sqrt_pos.mpr (by linarith)]

end Papers.arxiv_2407_18831
