module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, M. Paul Laiu, Martin
   Frank, Cory D. Hauck, "Structure-preserving neural networks for the regularized entropy-based
   closure of the Boltzmann moment system", arXiv:2404.14312 (v3),
   https://arxiv.org/abs/2404.14312v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14312.HessianRescaling
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Entropy Dissipation, Collision Invariants, and Symmetrizable Hyperbolicity

This module establishes the kinetic collision operator properties, dual flux potentials and
entropy/entropy-flux compatibility, PDE entropy dissipation law, Friedrichs symmetrizable
hyperbolicity, and real diagonalizability of directional flux Jacobians for entropy-driven moment
closures under standard Lean axioms:

- Linear collision operator `collisionOp`, collision invariance of constants, general Fubini
  symmetrization identity, and the kinetic Maxwell–Boltzmann entropy dissipation law
  `⟨log(f) Q(f)⟩ ≤ 0`.
- Exponential closure ansatz `expAnsatz`, dual flux potentials `dualFluxPotential`, closure fluxes
  `fluxOfGrad`, symmetric dual flux Hessians `dualFluxHessian`, entropy fluxes `entropyFluxOfGrad`,
  exact Legendre-duality identity `j_i(g) = ⟪g, F_i(g)⟫ - j_{i,*}(g)`, and differentiation under
  the integral sign establishing `∇_g j_{i,*}(g) = F_i(g)`, `D_g F_i(g) = J_i(g)`, and
  `D_g j_i(g) = ⟪g, J_i(g) ·⟫`.
- Matrix hyperbolicity lemmas: symmetry of `K J_i K` and similarity of `(∑ a_i J_i) K` to a real
  symmetric matrix via `K^{1/2}` (yielding real diagonalizability, complete real splitting of the
  characteristic polynomial, and a full real eigenbasis).
- General entropy-driven closure theorems applicable both to the partially regularized entropy
  `partRegEntropy` (`h^γ`) and to any `C²` strictly convex perspective extension
  `perspectiveEntropy m₀ hHat` (`h^p`).
- Specializations to `partRegEntropy` on a general bounded velocity space `(V, μ)` and concretely
  on the unit sphere `(unitSphere3, sphereMeasure3)`.

## Source correspondence

Corresponds to Section 2.1 (`eq_collision_invariant`, `eq_kinetic_entropy_dissipation`), Section
3.3.2 (`theo_entropy_dissipation`, `eq_hyper_moment_sys`), Appendix B.8
(`sec_theo_entropy_dissipation_pf`, `eq_entropy_entropyflux_pair`), and Section 4.1
(`eq_extend_approximation`) of `arXiv:2404.14312v3`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14312

open MeasureTheory Set Filter
open scoped Matrix RealInnerProductSpace Topology

section Helpers

private theorem exists_nonneg_norm_bound_on {X E : Type*} [SeminormedAddCommGroup E]
    {f : X → E} (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hf_bdd
  exact ⟨max R 0, le_max_right _ _, fun x ↦ (hR (f x) ⟨x, rfl⟩).trans (le_max_left _ _)⟩

private theorem norm_le_add_one_of_mem_ball' {E : Type*} [SeminormedAddCommGroup E]
    {x₀ x : E} (hx : x ∈ Metric.ball x₀ 1) : ‖x‖ ≤ ‖x₀‖ + 1 := by
  have hd : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have htri := norm_add_le (x - x₀) x₀
  simp only [sub_add_cancel] at htri
  linarith

private theorem hasFDerivAt_inner_right' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c x : E) :
    HasFDerivAt (fun y ↦ ⟪y, c⟫) (InnerProductSpace.toDual ℝ E c) x := by
  convert (InnerProductSpace.toDual ℝ E c).hasFDerivAt (x := x) using 1
  ext y; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]

private theorem log_sub_mul_sub_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (Real.log a - Real.log b) * (a - b) := by
  rcases le_total a b with hab | hba
  · have hlog : Real.log a ≤ Real.log b := Real.log_le_log ha hab
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlog) (sub_nonpos.mpr hab)
  · have hlog : Real.log b ≤ Real.log a := Real.log_le_log hb hba
    exact mul_nonneg (sub_nonneg.mpr hlog) (sub_nonneg.mpr hba)

private theorem isBounded_range_unitSphere3_val :
    Bornology.IsBounded (Set.range fun v : unitSphere3 ↦ (v : EuclideanSpace ℝ (Fin 3))) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact le_of_eq (mem_sphere_zero_iff_norm.mp v.2)

end Helpers

variable {V : Type*} {n : ℕ}

/-! ### Linear Collision Operator, Collision Invariants, and Kinetic Entropy Dissipation -/

section CollisionOperator

variable [MeasurableSpace V]

/-- Linear collision operator `Q(f)(v) = ∫ k(v, v') (f(v') - f(v)) dμ(v')` on a velocity space
`(V, μ)`. -/
noncomputable def collisionOp (μ : Measure V) (k : V → V → ℝ) (f : V → ℝ) (v : V) : ℝ :=
  ∫ v', k v v' * (f v' - f v) ∂μ

theorem collisionOp_def (μ : Measure V) (k : V → V → ℝ) (f : V → ℝ) (v : V) :
    collisionOp μ k f v = ∫ v', k v v' * (f v' - f v) ∂μ := rfl

/-- Specialization of `collisionOp` to an isotropic constant collision kernel `k(v, v') = σ`. -/
theorem collisionOp_const_kernel {μ : Measure V} [IsFiniteMeasure μ] (σ : ℝ) {f : V → ℝ}
    (hf : Integrable f μ) (v : V) :
    collisionOp μ (fun _ _ ↦ σ) f v = σ * ((∫ v', f v' ∂μ) - μ.real Set.univ * f v) := by
  rw [collisionOp_def, integral_const_mul, integral_sub hf (integrable_const (f v)),
    integral_const, smul_eq_mul]

/-- Measurability of `collisionOp μ k f` for measurable kernel `k` and measurable density `f`. -/
theorem measurable_collisionOp {μ : Measure V} [IsFiniteMeasure μ]
    {k : V → V → ℝ} {f : V → ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hf_meas : Measurable f) :
    Measurable (collisionOp μ k f) := by
  have hprod : Measurable (fun p : V × V ↦ k p.1 p.2 * (f p.2 - f p.1)) :=
    hk_meas.mul ((hf_meas.comp measurable_snd).sub (hf_meas.comp measurable_fst))
  exact hprod.stronglyMeasurable.integral_prod_right'.measurable

/-- Uniform boundedness of `collisionOp μ k f` when `k` and `f` are uniformly bounded. -/
theorem isBounded_range_collisionOp {μ : Measure V} [IsFiniteMeasure μ]
    {k : V → V → ℝ} {f : V → ℝ}
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    Bornology.IsBounded (Set.range (collisionOp μ k f)) := by
  obtain ⟨Ck, hCk0, hCk⟩ := exists_nonneg_norm_bound_on hk_bdd
  obtain ⟨Cf, hCf0, hCf⟩ := exists_nonneg_norm_bound_on hf_bdd
  refine isBounded_iff_forall_norm_le.mpr ⟨Ck * (2 * Cf) * μ.real Set.univ, ?_⟩
  rintro _ ⟨v, rfl⟩
  rw [collisionOp_def]
  have hbound : ∀ v' : V, ‖k v v' * (f v' - f v)‖ ≤ Ck * (2 * Cf) := fun v' ↦ by
    rw [norm_mul]
    have hk' : ‖k v v'‖ ≤ Ck := hCk (v, v')
    have hf' : ‖f v' - f v‖ ≤ 2 * Cf := by
      calc ‖f v' - f v‖ ≤ ‖f v'‖ + ‖f v‖ := norm_sub_le _ _
        _ ≤ Cf + Cf := add_le_add (hCf v') (hCf v)
        _ = 2 * Cf := by ring
    exact mul_le_mul hk' hf' (norm_nonneg _) hCk0
  calc ‖∫ v', k v v' * (f v' - f v) ∂μ‖
      ≤ ∫ v', ‖k v v' * (f v' - f v)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _v', Ck * (2 * Cf) ∂μ := by
        by_cases hint : Integrable (fun v' ↦ ‖k v v' * (f v' - f v)‖) μ
        · exact integral_mono hint (integrable_const _) hbound
        · rw [integral_undef hint]
          exact integral_nonneg fun _ ↦ by positivity
    _ = Ck * (2 * Cf) * μ.real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

/-- Integrability of the moment-weighted collision term `v ↦ Q(f)(v) • m(v)`. -/
theorem integrable_collisionOp_smul {μ : Measure V} [IsFiniteMeasure μ]
    {k : V → V → ℝ} {f : V → ℝ} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hf_meas : Measurable f) (hf_bdd : Bornology.IsBounded (Set.range f))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m)) :
    Integrable (fun v ↦ collisionOp μ k f v • m v) μ := by
  obtain ⟨Cq, hCq0, hCq⟩ := exists_nonneg_norm_bound_on
    (isBounded_range_collisionOp (μ := μ) hk_bdd hf_bdd)
  obtain ⟨Cm, _, hCm⟩ := exists_nonneg_norm_bound_on hm_bdd
  have hmeas : Measurable (fun v ↦ collisionOp μ k f v • m v) :=
    (measurable_collisionOp (μ := μ) hk_meas hf_meas).smul hm_meas
  refine (integrable_const (Cq * Cm)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul (hCq v) (hCm v) (norm_nonneg _) hCq0

/-- Symmetrization identity for the collision operator paired against any bounded measurable test
function `φ` under a symmetric bounded measurable kernel `k`. -/
theorem integral_mul_collisionOp_eq {μ : Measure V} [IsFiniteMeasure μ]
    {k : V → V → ℝ} {f φ : V → ℝ}
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hk_symm : ∀ v v', k v v' = k v' v)
    (hf_meas : Measurable f) (hf_bdd : Bornology.IsBounded (Set.range f))
    (hφ_meas : Measurable φ) (hφ_bdd : Bornology.IsBounded (Set.range φ)) :
    ∫ v, φ v * collisionOp μ k f v ∂μ =
      -(1 / 2) * ∫ p : V × V, k p.1 p.2 * (φ p.1 - φ p.2) * (f p.1 - f p.2) ∂(μ.prod μ) := by
  obtain ⟨Ck, hCk0, hCk⟩ := exists_nonneg_norm_bound_on hk_bdd
  obtain ⟨Cf, hCf0, hCf⟩ := exists_nonneg_norm_bound_on hf_bdd
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_nonneg_norm_bound_on hφ_bdd
  let F : V × V → ℝ := fun p ↦ φ p.1 * (k p.1 p.2 * (f p.2 - f p.1))
  let G : V × V → ℝ := fun p ↦ -(φ p.2 * (k p.1 p.2 * (f p.2 - f p.1)))
  have hF_meas : Measurable F :=
    (hφ_meas.comp measurable_fst).mul
      (hk_meas.mul ((hf_meas.comp measurable_snd).sub (hf_meas.comp measurable_fst)))
  have hG_meas : Measurable G :=
    ((hφ_meas.comp measurable_snd).mul
      (hk_meas.mul ((hf_meas.comp measurable_snd).sub (hf_meas.comp measurable_fst)))).neg
  have hF_int : Integrable F (μ.prod μ) := by
    refine (integrable_const (Cφ * (Ck * (2 * Cf)))).mono' hF_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    simp only [F, norm_mul]
    have hdiff : ‖f p.2 - f p.1‖ ≤ 2 * Cf := by
      calc ‖f p.2 - f p.1‖ ≤ ‖f p.2‖ + ‖f p.1‖ := norm_sub_le _ _
        _ ≤ Cf + Cf := add_le_add (hCf p.2) (hCf p.1)
        _ = 2 * Cf := by ring
    exact mul_le_mul (hCφ p.1) (mul_le_mul (hCk p) hdiff (norm_nonneg _) hCk0)
      (by positivity) hCφ0
  have hG_int : Integrable G (μ.prod μ) := by
    refine (integrable_const (Cφ * (Ck * (2 * Cf)))).mono' hG_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    simp only [G, norm_neg, norm_mul]
    have hdiff : ‖f p.2 - f p.1‖ ≤ 2 * Cf := by
      calc ‖f p.2 - f p.1‖ ≤ ‖f p.2‖ + ‖f p.1‖ := norm_sub_le _ _
        _ ≤ Cf + Cf := add_le_add (hCf p.2) (hCf p.1)
        _ = 2 * Cf := by ring
    exact mul_le_mul (hCφ p.2) (mul_le_mul (hCk p) hdiff (norm_nonneg _) hCk0)
      (by positivity) hCφ0
  have h1 : ∫ v, φ v * collisionOp μ k f v ∂μ = ∫ p : V × V, F p ∂(μ.prod μ) := by
    have hpush : (fun v ↦ φ v * collisionOp μ k f v) = fun v ↦ ∫ v', F (v, v') ∂μ := by
      ext v; rw [collisionOp_def, ← integral_const_mul]
    rw [hpush, integral_prod F hF_int]
  have h2 : ∫ v, φ v * collisionOp μ k f v ∂μ = ∫ p : V × V, G p ∂(μ.prod μ) := by
    rw [h1, integral_prod F hF_int, integral_integral_swap (f := fun v v' ↦ F (v, v')) hF_int]
    have hsymm : (fun v' ↦ ∫ v, F (v, v') ∂μ) = fun v' ↦ ∫ v, G (v', v) ∂μ := by
      ext v'
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp only [F, G, hk_symm v v']
      ring
    rw [hsymm, ← integral_prod G hG_int]
  have hsum : (∫ p : V × V, F p ∂(μ.prod μ)) + (∫ p : V × V, G p ∂(μ.prod μ)) =
      -(∫ p : V × V, k p.1 p.2 * (φ p.1 - φ p.2) * (f p.1 - f p.2) ∂(μ.prod μ)) := by
    rw [← integral_add hF_int hG_int, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [F, G]
    ring
  linarith

/-- Constant functions are collision invariants under any symmetric bounded measurable kernel. -/
theorem integral_const_mul_collisionOp_eq_zero {μ : Measure V} [IsFiniteMeasure μ]
    {k : V → V → ℝ} {f : V → ℝ}
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hk_symm : ∀ v v', k v v' = k v' v)
    (hf_meas : Measurable f) (hf_bdd : Bornology.IsBounded (Set.range f)) (c : ℝ) :
    ∫ v, c * collisionOp μ k f v ∂μ = 0 := by
  have hbdd : Bornology.IsBounded (Set.range fun _ : V ↦ c) :=
    isBounded_iff_forall_norm_le.mpr ⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  rw [integral_mul_collisionOp_eq (μ := μ) hk_meas hk_bdd hk_symm hf_meas hf_bdd
    measurable_const hbdd]
  simp

/-- Integral conservation of the collision operator: `∫ Q(f)(v) dμ(v) = 0`. -/
theorem integral_collisionOp_eq_zero {μ : Measure V} [IsFiniteMeasure μ]
    {k : V → V → ℝ} {f : V → ℝ}
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hk_symm : ∀ v v', k v v' = k v' v)
    (hf_meas : Measurable f) (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∫ v, collisionOp μ k f v ∂μ = 0 := by
  simpa using integral_const_mul_collisionOp_eq_zero (μ := μ) hk_meas hk_bdd hk_symm
    hf_meas hf_bdd 1

/-- Symmetrized kinetic entropy production identity for `η'(f) = log f`. -/
theorem integral_log_mul_collisionOp_eq {μ : Measure V} [IsFiniteMeasure μ]
    {k : V → V → ℝ} {f : V → ℝ}
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hk_symm : ∀ v v', k v v' = k v' v)
    (hf_meas : Measurable f) (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_pos : ∃ c : ℝ, 0 < c ∧ ∀ v, c ≤ f v) :
    ∫ v, Real.log (f v) * collisionOp μ k f v ∂μ =
      -(1 / 2) * ∫ p : V × V,
        k p.1 p.2 * (Real.log (f p.1) - Real.log (f p.2)) * (f p.1 - f p.2) ∂(μ.prod μ) := by
  obtain ⟨c, hc, hcf⟩ := hf_pos
  obtain ⟨Cf, _, hCf⟩ := exists_nonneg_norm_bound_on hf_bdd
  have hlog_meas : Measurable (fun v ↦ Real.log (f v)) := Real.measurable_log.comp hf_meas
  have hlog_bdd : Bornology.IsBounded (Set.range fun v ↦ Real.log (f v)) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨max |Real.log c| |Real.log (max Cf c)|, ?_⟩
    rintro _ ⟨v, rfl⟩
    have hfv_pos : 0 < f v := lt_of_lt_of_le hc (hcf v)
    have hfv_le : f v ≤ max Cf c :=
      ((le_abs_self (f v)).trans (hCf v)).trans (le_max_left _ _)
    have hlo : Real.log c ≤ Real.log (f v) := Real.log_le_log hc (hcf v)
    have hhi : Real.log (f v) ≤ Real.log (max Cf c) := Real.log_le_log hfv_pos hfv_le
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log (max Cf c)|],
      by linarith [le_abs_self (Real.log (max Cf c)),
        le_max_right |Real.log c| |Real.log (max Cf c)|]⟩
  exact integral_mul_collisionOp_eq (μ := μ) hk_meas hk_bdd hk_symm hf_meas hf_bdd
    hlog_meas hlog_bdd

/-- Kinetic entropy dissipation law: `∫ log(f(v)) Q(f)(v) dμ(v) ≤ 0` for a nonnegative symmetric
bounded measurable collision kernel and uniformly positive bounded measurable density `f`. -/
theorem integral_log_mul_collisionOp_nonpos {μ : Measure V} [IsFiniteMeasure μ]
    {k : V → V → ℝ} {f : V → ℝ}
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hk_nonneg : ∀ v v', 0 ≤ k v v')
    (hk_symm : ∀ v v', k v v' = k v' v)
    (hf_meas : Measurable f) (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_pos : ∃ c : ℝ, 0 < c ∧ ∀ v, c ≤ f v) :
    ∫ v, Real.log (f v) * collisionOp μ k f v ∂μ ≤ 0 := by
  rw [integral_log_mul_collisionOp_eq (μ := μ) hk_meas hk_bdd hk_symm hf_meas hf_bdd hf_pos]
  obtain ⟨c, hc, hcf⟩ := hf_pos
  have hint_nn : 0 ≤ ∫ p : V × V,
      k p.1 p.2 * (Real.log (f p.1) - Real.log (f p.2)) * (f p.1 - f p.2) ∂(μ.prod μ) := by
    refine integral_nonneg fun p ↦ ?_
    rw [mul_assoc]
    exact mul_nonneg (hk_nonneg p.1 p.2)
      (log_sub_mul_sub_nonneg (lt_of_lt_of_le hc (hcf p.1)) (lt_of_lt_of_le hc (hcf p.2)))
  linarith

end CollisionOperator

/-! ### Exponential Ansatz, Dual Flux Potentials, Fluxes, and Entropy Fluxes -/

section DualFluxPotentials

/-- Exponential kinetic closure ansatz `f_g(v) = exp ⟪g, m(v)⟫`. -/
noncomputable def expAnsatz (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (g : EuclideanSpace ℝ (Fin (n + 1))) (v : V) : ℝ :=
  Real.exp ⟪g, m v⟫

theorem expAnsatz_def (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (g : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    expAnsatz m g v = Real.exp ⟪g, m v⟫ := rfl

theorem expAnsatz_pos (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (g : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    0 < expAnsatz m g v :=
  Real.exp_pos _

@[simp]
theorem log_expAnsatz (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (g : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    Real.log (expAnsatz m g v) = ⟪g, m v⟫ :=
  Real.log_exp _

theorem mbEntropy_expAnsatz (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (g : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    mbEntropy (expAnsatz m g v) = Real.exp ⟪g, m v⟫ * ⟪g, m v⟫ - Real.exp ⟪g, m v⟫ := by
  rw [mbEntropy_def, log_expAnsatz, expAnsatz_def]

theorem isBounded_range_expAnsatz {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_bdd : Bornology.IsBounded (Set.range m)) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    Bornology.IsBounded (Set.range (expAnsatz m g)) := by
  obtain ⟨C, _, hC⟩ := exists_nonneg_norm_bound_on hm_bdd
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.exp (‖g‖ * C), ?_⟩
  rintro _ ⟨v, rfl⟩
  rw [expAnsatz_def, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm g (m v)).trans
    (mul_le_mul_of_nonneg_left (hC v) (norm_nonneg g))))

theorem exists_pos_le_expAnsatz {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_bdd : Bornology.IsBounded (Set.range m)) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c ≤ expAnsatz m g v := by
  obtain ⟨C, _, hC⟩ := exists_nonneg_norm_bound_on hm_bdd
  refine ⟨Real.exp (-(‖g‖ * C)), Real.exp_pos _, fun v ↦ ?_⟩
  rw [expAnsatz_def]
  refine Real.exp_le_exp.mpr ?_
  have habs : |⟪g, m v⟫| ≤ ‖g‖ * C :=
    (abs_real_inner_le_norm g (m v)).trans (mul_le_mul_of_nonneg_left (hC v) (norm_nonneg g))
  linarith [neg_abs_le ⟪g, m v⟫]

variable [MeasurableSpace V]

theorem measurable_expAnsatz {m : V → EuclideanSpace ℝ (Fin (n + 1))} (hm_meas : Measurable m)
    (g : EuclideanSpace ℝ (Fin (n + 1))) :
    Measurable (expAnsatz m g) :=
  Real.continuous_exp.measurable.comp ((innerSL ℝ g).continuous.measurable.comp hm_meas)

/-- Dual flux potential `j_{i,*}(g) = ∫ v_i exp ⟪g, m(v)⟫ dμ(v)` in spatial direction `i`. -/
noncomputable def dualFluxPotential (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ v, vel v i * Real.exp ⟪g, m v⟫ ∂μ

theorem dualFluxPotential_def (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    dualFluxPotential μ vel m i g = ∫ v, vel v i * Real.exp ⟪g, m v⟫ ∂μ := rfl

/-- Closure flux `F_i(g) = ∫ v_i exp ⟪g, m(v)⟫ m(v) dμ(v)` as a function of the dual variable `g`.
-/
noncomputable def fluxOfGrad (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ∫ v, (vel v i * Real.exp ⟪g, m v⟫) • m v ∂μ

theorem fluxOfGrad_def (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    fluxOfGrad μ vel m i g = ∫ v, (vel v i * Real.exp ⟪g, m v⟫) • m v ∂μ := rfl

theorem fluxOfGrad_eq_momentVec (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    fluxOfGrad μ vel m i g = momentVec μ m (fun v ↦ vel v i * expAnsatz m g v) := rfl

/-- Hessian matrix `J_i(g) = ∇²_g j_{i,*}(g)` of the dual flux potential in direction `i`. -/
noncomputable def dualFluxHessian (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r s ↦ ∫ v, vel v i * Real.exp ⟪g, m v⟫ * (m v r * m v s) ∂μ

theorem dualFluxHessian_def (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    dualFluxHessian μ vel m i g =
      Matrix.of fun r s ↦ ∫ v, vel v i * Real.exp ⟪g, m v⟫ * (m v r * m v s) ∂μ := rfl

/-- Entropy flux `j_i(g) = ∫ v_i η(exp ⟪g, m(v)⟫) dμ(v)` as a function of the dual variable `g`. -/
noncomputable def entropyFluxOfGrad (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ v, vel v i * mbEntropy (expAnsatz m g v) ∂μ

theorem entropyFluxOfGrad_def (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    entropyFluxOfGrad μ vel m i g = ∫ v, vel v i * mbEntropy (expAnsatz m g v) ∂μ := rfl

/-- The dual flux Hessian matrix `J_i(g)` is real symmetric (`IsHermitian`). -/
theorem dualFluxHessian_isHermitian (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    (dualFluxHessian μ vel m i g).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, star_trivial, dualFluxHessian_def, Matrix.of_apply]
  congr 1; ext v; ring

private theorem integrable_vel_mul_exp {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun v ↦ vel v i * Real.exp ⟪g, m v⟫) μ := by
  obtain ⟨Cv, hCv0, hCv⟩ := exists_nonneg_norm_bound_on hvel_bdd
  obtain ⟨Cm, _, hCm⟩ := exists_nonneg_norm_bound_on hm_bdd
  have hmeas : Measurable (fun v ↦ vel v i * Real.exp ⟪g, m v⟫) :=
    ((EuclideanSpace.proj i).continuous.measurable.comp hvel_meas).mul
      (measurable_expAnsatz hm_meas g)
  refine (integrable_const (Cv * Real.exp (‖g‖ * Cm))).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul ((PiLp.norm_apply_le _ i).trans (hCv v))
    (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm g (m v)).trans
      (mul_le_mul_of_nonneg_left (hCm v) (norm_nonneg g)))))
    (Real.exp_pos _).le hCv0

private theorem integrable_vel_mul_exp_smul {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun v ↦ (vel v i * Real.exp ⟪g, m v⟫) • m v) μ := by
  obtain ⟨Cv, hCv0, hCv⟩ := exists_nonneg_norm_bound_on hvel_bdd
  obtain ⟨Cm, _, hCm⟩ := exists_nonneg_norm_bound_on hm_bdd
  have hmeas : Measurable (fun v ↦ (vel v i * Real.exp ⟪g, m v⟫) • m v) :=
    (((EuclideanSpace.proj i).continuous.measurable.comp hvel_meas).mul
      (measurable_expAnsatz hm_meas g)).smul hm_meas
  refine (integrable_const (Cv * Real.exp (‖g‖ * Cm) * Cm)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul (mul_le_mul ((PiLp.norm_apply_le _ i).trans (hCv v))
    (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm g (m v)).trans
      (mul_le_mul_of_nonneg_left (hCm v) (norm_nonneg g)))))
    (Real.exp_pos _).le hCv0) (hCm v) (norm_nonneg _) (by positivity)

private theorem integrable_vel_mul_exp_mul_coord {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) (r s : Fin (n + 1)) :
    Integrable (fun v ↦ vel v i * Real.exp ⟪g, m v⟫ * (m v r * m v s)) μ := by
  obtain ⟨Cv, hCv0, hCv⟩ := exists_nonneg_norm_bound_on hvel_bdd
  obtain ⟨Cm, hCm0, hCm⟩ := exists_nonneg_norm_bound_on hm_bdd
  have hmeas : Measurable (fun v ↦ vel v i * Real.exp ⟪g, m v⟫ * (m v r * m v s)) :=
    (((EuclideanSpace.proj i).continuous.measurable.comp hvel_meas).mul
      (measurable_expAnsatz hm_meas g)).mul
      (((EuclideanSpace.proj r).continuous.measurable.comp hm_meas).mul
        ((EuclideanSpace.proj s).continuous.measurable.comp hm_meas))
  refine (integrable_const (Cv * Real.exp (‖g‖ * Cm) * (Cm * Cm))).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul (mul_le_mul ((PiLp.norm_apply_le _ i).trans (hCv v))
    (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm g (m v)).trans
      (mul_le_mul_of_nonneg_left (hCm v) (norm_nonneg g)))))
    (Real.exp_pos _).le hCv0)
    (mul_le_mul ((PiLp.norm_apply_le _ r).trans (hCm v)) ((PiLp.norm_apply_le _ s).trans (hCm v))
      (norm_nonneg _) hCm0) (by positivity) (by positivity)

private theorem integrable_vel_exp_smulRight {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun v ↦ ((vel v i * Real.exp ⟪g, m v⟫) •
      InnerProductSpace.toDual ℝ _ (m v)).smulRight (m v)) μ := by
  obtain ⟨Cv, hCv0, hCv⟩ := exists_nonneg_norm_bound_on hvel_bdd
  obtain ⟨Cm, hCm0, hCm⟩ := exists_nonneg_norm_bound_on hm_bdd
  have hcont : Continuous (fun p : StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) ×
      EuclideanSpace ℝ (Fin (n + 1)) ↦ p.1.smulRight p.2) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1)))).continuous₂
  have h1 : Measurable (fun v ↦ (vel v i * Real.exp ⟪g, m v⟫) •
      InnerProductSpace.toDual ℝ _ (m v)) :=
    (((EuclideanSpace.proj i).continuous.measurable.comp hvel_meas).mul
      (measurable_expAnsatz hm_meas g)).smul
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).continuous.measurable.comp
        hm_meas)
  refine (integrable_const (Cv * Real.exp (‖g‖ * Cm) * (Cm * Cm))).mono'
    (hcont.measurable.comp (h1.prodMk hm_meas)).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  simp only [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le, LinearIsometryEquiv.norm_map]
  rw [mul_assoc (‖vel v i‖ * Real.exp ⟪g, m v⟫)]
  refine mul_le_mul (mul_le_mul ((PiLp.norm_apply_le _ i).trans (hCv v))
    (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm g (m v)).trans
      (mul_le_mul_of_nonneg_left (hCm v) (norm_nonneg g)))))
    (Real.exp_pos _).le hCv0)
    (mul_le_mul (hCm v) (hCm v) (norm_nonneg _) hCm0) (by positivity) (by positivity)

/-- Gradient of the dual flux potential: `∇_g j_{i,*}(g) = F_i(g)`. -/
theorem hasGradientAt_dualFluxPotential {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    HasGradientAt (dualFluxPotential μ vel m i) (fluxOfGrad μ vel m i g) g := by
  obtain ⟨Cv, hCv0, hCv⟩ := exists_nonneg_norm_bound_on hvel_bdd
  obtain ⟨Cm, _, hCm⟩ := exists_nonneg_norm_bound_on hm_bdd
  let F' : EuclideanSpace ℝ (Fin (n + 1)) → V →
      StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun x v ↦ (vel v i * Real.exp ⟪x, m v⟫) • InnerProductSpace.toDual ℝ _ (m v)
  have hmeas_F' : AEStronglyMeasurable (F' g) μ := by
    have hcomp :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).continuous.measurable.comp
        ((((EuclideanSpace.proj i).continuous.measurable.comp hvel_meas).mul
          (measurable_expAnsatz hm_meas g)).smul hm_meas)
    convert hcomp.aestronglyMeasurable using 1
    ext v; simp [F', expAnsatz_def, map_smul]
  have hbound : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball g 1,
      ‖F' x v‖ ≤ Cv * Real.exp ((‖g‖ + 1) * Cm) * Cm :=
    Eventually.of_forall fun v x hx ↦ by
      simp only [F', norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        LinearIsometryEquiv.norm_map]
      refine mul_le_mul (mul_le_mul ((PiLp.norm_apply_le _ i).trans (hCv v))
        (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm x (m v)).trans
          (mul_le_mul (norm_le_add_one_of_mem_ball' hx) (hCm v) (norm_nonneg _)
            (by positivity)))))
        (Real.exp_pos _).le hCv0) (hCm v) (norm_nonneg _) (by positivity)
  have hdiff : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball g 1,
      HasFDerivAt (fun y ↦ vel v i * Real.exp ⟪y, m v⟫) (F' x v) x :=
    Eventually.of_forall fun v x _ ↦ by
      have hexp := ((Real.hasDerivAt_exp ⟪x, m v⟫).comp_hasFDerivAt x
        (hasFDerivAt_inner_right' (m v) x)).const_mul (vel v i)
      refine hexp.congr_fderiv ?_
      ext d
      simp [F', mul_assoc]
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds g zero_lt_one)
    (Eventually.of_forall fun x ↦
      (integrable_vel_mul_exp (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i x).aestronglyMeasurable)
    (integrable_vel_mul_exp (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i g)
    hmeas_F' hbound (integrable_const _) hdiff
  rw [hasGradientAt_iff_hasFDerivAt]
  have hint_eq : (∫ v, F' g v ∂μ) =
      InnerProductSpace.toDual ℝ _ (fluxOfGrad μ vel m i g) := by
    have hcomm := ContinuousLinearMap.integral_comp_comm
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).toContinuousLinearMap
      (integrable_vel_mul_exp_smul (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i g)
    simpa [F', fluxOfGrad_def, map_smul] using hcomm
  rwa [hint_eq] at hfd

/-- Fréchet derivative of the closure flux `F_i(g)` equals the symmetric matrix `J_i(g)`. -/
theorem hasFDerivAt_fluxOfGrad {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (fluxOfGrad μ vel m i)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (dualFluxHessian μ vel m i g)) g := by
  obtain ⟨Cv, hCv0, hCv⟩ := exists_nonneg_norm_bound_on hvel_bdd
  obtain ⟨Cm, hCm0, hCm⟩ := exists_nonneg_norm_bound_on hm_bdd
  let F' : EuclideanSpace ℝ (Fin (n + 1)) → V →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
    fun x v ↦ ((vel v i * Real.exp ⟪x, m v⟫) •
      InnerProductSpace.toDual ℝ _ (m v)).smulRight (m v)
  have hbound : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball g 1,
      ‖F' x v‖ ≤ Cv * Real.exp ((‖g‖ + 1) * Cm) * (Cm * Cm) :=
    Eventually.of_forall fun v x hx ↦ by
      simp only [F', ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, LinearIsometryEquiv.norm_map]
      rw [mul_assoc (‖vel v i‖ * Real.exp ⟪x, m v⟫)]
      refine mul_le_mul (mul_le_mul ((PiLp.norm_apply_le _ i).trans (hCv v))
        (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm x (m v)).trans
          (mul_le_mul (norm_le_add_one_of_mem_ball' hx) (hCm v) (norm_nonneg _)
            (by positivity)))))
        (Real.exp_pos _).le hCv0)
        (mul_le_mul (hCm v) (hCm v) (norm_nonneg _) hCm0) (by positivity) (by positivity)
  have hdiff : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball g 1,
      HasFDerivAt (fun y ↦ (vel v i * Real.exp ⟪y, m v⟫) • m v) (F' x v) x :=
    Eventually.of_forall fun v x _ ↦ by
      have hexp := ((Real.hasDerivAt_exp ⟪x, m v⟫).comp_hasFDerivAt x
        (hasFDerivAt_inner_right' (m v) x)).const_mul (vel v i)
      refine (hexp.smul_const (m v)).congr_fderiv ?_
      ext d r
      simp [F', mul_assoc]
  have hOp_int := integrable_vel_exp_smulRight (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i g
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds g zero_lt_one)
    (Eventually.of_forall fun x ↦
      (integrable_vel_mul_exp_smul (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i x)
        |>.aestronglyMeasurable)
    (integrable_vel_mul_exp_smul (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i g)
    hOp_int.aestronglyMeasurable hbound (integrable_const _) hdiff
  refine hfd.congr_fderiv ?_
  ext d r
  let ev : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ :=
    (EuclideanSpace.proj r).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) d)
  have hcomm := ContinuousLinearMap.integral_comp_comm ev hOp_int
  change ev (∫ v, F' g v ∂μ) = (Matrix.toEuclideanCLM (𝕜 := ℝ) (dualFluxHessian μ vel m i g) d) r
  rw [← hcomm]
  have hpt : (fun v ↦ ev (F' g v)) = fun v ↦ ∑ s : Fin (n + 1),
      (vel v i * Real.exp ⟪g, m v⟫ * (m v r * m v s)) * d s := by
    ext v
    simp only [ev, F', ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      EuclideanSpace.proj, PiLp.proj_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun s _ ↦
    (integrable_vel_mul_exp_mul_coord (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i g r s).mul_const
      (d s)]
  rw [Matrix.ofLp_toEuclideanCLM, dualFluxHessian_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.of_apply, integral_mul_const]

/-- Legendre-duality representation of the entropy flux:
`j_i(g) = ⟪g, F_i(g)⟫ - j_{i,*}(g)`. -/
theorem entropyFluxOfGrad_eq_inner_sub_dualFluxPotential {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    entropyFluxOfGrad μ vel m i g =
      ⟪g, fluxOfGrad μ vel m i g⟫ - dualFluxPotential μ vel m i g := by
  have hint_vec := integrable_vel_mul_exp_smul (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i g
  have hint_exp := integrable_vel_mul_exp (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i g
  have hint_inner : Integrable (fun v ↦ (vel v i * Real.exp ⟪g, m v⟫) * ⟪g, m v⟫) μ := by
    simpa [inner_smul_right] using (innerSL ℝ g).integrable_comp hint_vec
  have hcomm : ∫ v, (vel v i * Real.exp ⟪g, m v⟫) * ⟪g, m v⟫ ∂μ =
      ⟪g, fluxOfGrad μ vel m i g⟫ := by
    simpa [fluxOfGrad_def, inner_smul_right] using
      ContinuousLinearMap.integral_comp_comm (innerSL ℝ g) hint_vec
  rw [entropyFluxOfGrad_def, dualFluxPotential_def, ← hcomm, ← integral_sub hint_inner hint_exp]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [mbEntropy_expAnsatz]
  ring

/-- Entropy/entropy-flux compatibility in the dual variable `g`:
`D_g j_i(g) (dg) = ⟪g, J_i(g) dg⟫`. -/
theorem hasFDerivAt_entropyFluxOfGrad {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (entropyFluxOfGrad μ vel m i)
      ((innerSL ℝ g).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (dualFluxHessian μ vel m i g))) g := by
  have hfun : entropyFluxOfGrad μ vel m i =
      fun x ↦ ⟪x, fluxOfGrad μ vel m i x⟫ - dualFluxPotential μ vel m i x := by
    ext x
    exact entropyFluxOfGrad_eq_inner_sub_dualFluxPotential (μ := μ)
      hvel_meas hvel_bdd hm_meas hm_bdd i x
  rw [hfun]
  have h1 := (hasFDerivAt_id g).inner ℝ
    (hasFDerivAt_fluxOfGrad (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i g)
  have h2 := (hasGradientAt_dualFluxPotential (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i g)
    |>.hasFDerivAt
  refine (h1.sub h2).congr_fderiv ?_
  ext dg
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, id_eq]
  rw [real_inner_comm dg (fluxOfGrad μ vel m i g)]
  ring

/-- Pairing the dual variable `g` with the collision moment integral equals the kinetic entropy
production integral `⟨log(f_g) Q(f_g)⟩`. -/
theorem inner_momentVec_collisionOp_expAnsatz {μ : Measure V} [IsFiniteMeasure μ]
    {k : V → V → ℝ} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (g : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪g, momentVec μ m (collisionOp μ k (expAnsatz m g))⟫ =
      ∫ v, Real.log (expAnsatz m g v) * collisionOp μ k (expAnsatz m g) v ∂μ := by
  have hint := integrable_collisionOp_smul (μ := μ) hk_meas hk_bdd
    (measurable_expAnsatz hm_meas g) (isBounded_range_expAnsatz hm_bdd g) hm_meas hm_bdd
  have hcoord_int : ∀ i : Fin (n + 1),
      Integrable (fun v ↦ g i * (collisionOp μ k (expAnsatz m g) v * m v i)) μ := fun i ↦ by
    have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint
    simpa [EuclideanSpace.proj, PiLp.proj_apply] using hi.const_mul (g i)
  rw [PiLp.inner_apply]
  have hsum : ∑ i : Fin (n + 1),
        ⟪g i, momentVec μ m (collisionOp μ k (expAnsatz m g)) i⟫ =
      ∑ i : Fin (n + 1), ∫ v, g i * (collisionOp μ k (expAnsatz m g) v * m v i) ∂μ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, momentVec_apply hint i, mul_comm, ← integral_const_mul]
  rw [hsum, ← integral_finsetSum _ fun i _ ↦ hcoord_int i]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [log_expAnsatz, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Non-positivity of the moment collision entropy production `⟪g, ⟨m Q(exp ⟪g, m⟫)⟩⟫ ≤ 0`. -/
theorem inner_momentVec_collisionOp_expAnsatz_nonpos {μ : Measure V} [IsFiniteMeasure μ]
    {k : V → V → ℝ} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hk_nonneg : ∀ v v', 0 ≤ k v v')
    (hk_symm : ∀ v v', k v v' = k v' v)
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (g : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪g, momentVec μ m (collisionOp μ k (expAnsatz m g))⟫ ≤ 0 := by
  rw [inner_momentVec_collisionOp_expAnsatz (μ := μ) hk_meas hk_bdd hm_meas hm_bdd g]
  exact integral_log_mul_collisionOp_nonpos (μ := μ) hk_meas hk_bdd hk_nonneg hk_symm
    (measurable_expAnsatz hm_meas g) (isBounded_range_expAnsatz hm_bdd g)
    (exists_pos_le_expAnsatz hm_bdd g)

end DualFluxPotentials

/-! ### Friedrichs Symmetrization and Real Diagonalizability of `J K` -/

section LinearAlgebraHyperbolicity

/-- Congruence `K J K` of two real symmetric matrices is real symmetric. -/
theorem isHermitian_mul_mul_of_isHermitian {m : ℕ}
    {J K : Matrix (Fin m) (Fin m) ℝ} (hJ : J.IsHermitian) (hK : K.IsHermitian) :
    (K * (J * K)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hK.eq, hJ.eq, mul_assoc]

/-- Real linear combinations of real symmetric matrices are real symmetric. -/
theorem isHermitian_finsetSum_smul {ι : Type*} {m : ℕ} (s : Finset ι) (a : ι → ℝ)
    {J : ι → Matrix (Fin m) (Fin m) ℝ} (hJ : ∀ i ∈ s, (J i).IsHermitian) :
    (∑ i ∈ s, a i • J i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.IsHermitian]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have hiH : (a i • J i).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        (hJ i (Finset.mem_insert_self i t)).eq]
    have htH : (∑ j ∈ t, a j • J j).IsHermitian :=
      ih fun j hj ↦ hJ j (Finset.mem_insert_of_mem hj)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hiH.eq, htH.eq]

/-- Similarity of `J * K` to a real symmetric matrix `S = K^{1/2} J K^{1/2}` via the positive
definite square root `K^{1/2}` of `K`. -/
theorem exists_similar_isHermitian_of_isHermitian_posDef {m : ℕ}
    {J K : Matrix (Fin m) (Fin m) ℝ} (hJ : J.IsHermitian) (hK : K.PosDef) :
    ∃ (R Rinv S : Matrix (Fin m) (Fin m) ℝ),
      R.IsHermitian ∧ Rinv.IsHermitian ∧ S.IsHermitian ∧
      R * Rinv = 1 ∧ Rinv * R = 1 ∧ R * R = K ∧ J * K = Rinv * S * R := by
  set hKh := hK.isHermitian
  set U := hKh.eigenvectorUnitary
  set ev : Fin m → ℝ := hKh.eigenvalues
  have hev_pos : ∀ j, 0 < ev j := fun j ↦ hK.eigenvalues_pos j
  set R : Matrix (Fin m) (Fin m) ℝ :=
    Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ) U
      (Matrix.diagonal fun j ↦ Real.sqrt (ev j))
  set Rinv : Matrix (Fin m) (Fin m) ℝ :=
    Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ) U
      (Matrix.diagonal fun j ↦ (Real.sqrt (ev j))⁻¹)
  set S : Matrix (Fin m) (Fin m) ℝ := R * J * R
  have hR_herm : R.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star]
    congr 1
    simp [Matrix.star_eq_conjTranspose]
  have hRinv_herm : Rinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star]
    congr 1
    simp [Matrix.star_eq_conjTranspose]
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hR_herm.eq, hJ.eq, ← mul_assoc]
  have hRRinv : R * Rinv = 1 := by
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have h1 : (fun j ↦ Real.sqrt (ev j) * (Real.sqrt (ev j))⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext j; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hev_pos j)).ne'
    rw [h1, Matrix.diagonal_one, map_one]
  have hRinvR : Rinv * R = 1 := by
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have h1 : (fun j ↦ (Real.sqrt (ev j))⁻¹ * Real.sqrt (ev j)) = fun _ ↦ (1 : ℝ) := by
      ext j; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hev_pos j)).ne'
    rw [h1, Matrix.diagonal_one, map_one]
  have hRR : R * R = K := by
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have hsq : (fun j ↦ Real.sqrt (ev j) * Real.sqrt (ev j)) = ev := by
      ext j; exact Real.mul_self_sqrt (hev_pos j).le
    rw [hsq]
    exact hKh.spectral_theorem.symm
  have hsim : J * K = Rinv * S * R := by
    dsimp only [S]
    calc J * K = 1 * J * (R * R) := by rw [one_mul, hRR]
      _ = (Rinv * R) * J * (R * R) := by rw [hRinvR]
      _ = Rinv * (R * J * R) * R := by simp only [mul_assoc]
  exact ⟨R, Rinv, S, hR_herm, hRinv_herm, hS_herm, hRRinv, hRinvR, hRR, hsim⟩

/-- Real diagonalizability and complete real characteristic polynomial splitting of `J * K` for
symmetric `J` and positive definite `K`. -/
theorem exists_real_diagonalization_of_isHermitian_posDef {m : ℕ}
    {J K : Matrix (Fin m) (Fin m) ℝ} (hJ : J.IsHermitian) (hK : K.PosDef) :
    ∃ (P Pinv : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ),
      P * Pinv = 1 ∧ Pinv * P = 1 ∧ J * K = P * Matrix.diagonal d * Pinv ∧
      (J * K).charpoly = ∏ j : Fin m, (Polynomial.X - Polynomial.C (d j)) := by
  obtain ⟨R, Rinv, S, _, _, hS, hRRinv, hRinvR, _, hsim⟩ :=
    exists_similar_isHermitian_of_isHermitian_posDef hJ hK
  set V := hS.eigenvectorUnitary
  set d : Fin m → ℝ := hS.eigenvalues
  set P : Matrix (Fin m) (Fin m) ℝ := Rinv * (V : Matrix (Fin m) (Fin m) ℝ)
  set Pinv : Matrix (Fin m) (Fin m) ℝ := (star V : Matrix (Fin m) (Fin m) ℝ) * R
  have hVV : (V : Matrix (Fin m) (Fin m) ℝ) * (star V : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Unitary.coe_mul_star_self V
  have hV'V : (star V : Matrix (Fin m) (Fin m) ℝ) * (V : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Unitary.coe_star_mul_self V
  have hPPinv : P * Pinv = 1 := by
    calc P * Pinv = Rinv * ((V : Matrix (Fin m) (Fin m) ℝ) *
          (star V : Matrix (Fin m) (Fin m) ℝ)) * R := by simp only [P, Pinv, mul_assoc]
      _ = Rinv * 1 * R := by rw [hVV]
      _ = 1 := by rw [mul_one, hRinvR]
  have hPinvP : Pinv * P = 1 := by
    calc Pinv * P = (star V : Matrix (Fin m) (Fin m) ℝ) * (R * Rinv) *
          (V : Matrix (Fin m) (Fin m) ℝ) := by simp only [P, Pinv, mul_assoc]
      _ = (star V : Matrix (Fin m) (Fin m) ℝ) * 1 * (V : Matrix (Fin m) (Fin m) ℝ) := by
            rw [hRRinv]
      _ = 1 := by rw [mul_one, hV'V]
  have hdiag : J * K = P * Matrix.diagonal d * Pinv := by
    have hSspec : S = (V : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d *
        (star V : Matrix (Fin m) (Fin m) ℝ) := by
      simpa [V, d, Unitary.conjStarAlgAut_apply] using hS.spectral_theorem
    rw [hsim, hSspec]
    simp only [P, Pinv, mul_assoc]
  have hchar : (J * K).charpoly = ∏ j : Fin m, (Polynomial.X - Polynomial.C (d j)) := by
    rw [hdiag, Matrix.charpoly_mul_comm, ← mul_assoc, hPinvP, one_mul, Matrix.charpoly_diagonal]
  exact ⟨P, Pinv, d, hPPinv, hPinvP, hdiag, hchar⟩

/-- Existence of a full basis of real eigenvectors for `J * K` in `EuclideanSpace ℝ (Fin m)` when
`J` is real symmetric and `K` is positive definite. -/
theorem exists_real_eigenbasis_of_isHermitian_posDef {m : ℕ}
    {J K : Matrix (Fin m) (Fin m) ℝ} (hJ : J.IsHermitian) (hK : K.PosDef) :
    ∃ (B : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (d : Fin m → ℝ),
      ∀ j : Fin m, Matrix.toEuclideanCLM (𝕜 := ℝ) (J * K) (B j) = d j • B j := by
  obtain ⟨P, Pinv, d, hPPinv, hPinvP, hdiag, _⟩ :=
    exists_real_diagonalization_of_isHermitian_posDef hJ hK
  let eP : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toLinearMap := (Matrix.toEuclideanCLM (𝕜 := ℝ) P).toLinearMap
      invFun := Matrix.toEuclideanCLM (𝕜 := ℝ) Pinv
      left_inv := fun x ↦ by
        change (Matrix.toEuclideanCLM (𝕜 := ℝ) Pinv * Matrix.toEuclideanCLM (𝕜 := ℝ) P) x = x
        rw [← map_mul, hPinvP, map_one]; rfl
      right_inv := fun x ↦ by
        change (Matrix.toEuclideanCLM (𝕜 := ℝ) P * Matrix.toEuclideanCLM (𝕜 := ℝ) Pinv) x = x
        rw [← map_mul, hPPinv, map_one]; rfl }
  refine ⟨(EuclideanSpace.basisFun (Fin m) ℝ).toBasis.map eP, d, fun j ↦ ?_⟩
  have hBj : ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.map eP) j =
      Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1) := by
    simp [eP]
  rw [hBj]
  have hmul : (J * K) * P = P * Matrix.diagonal d := by
    rw [hdiag, mul_assoc, mul_assoc, hPinvP, mul_one]
  have hstep : Matrix.toEuclideanCLM (𝕜 := ℝ) (J * K)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) P
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) (EuclideanSpace.single j 1)) := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (J * K) * Matrix.toEuclideanCLM (𝕜 := ℝ) P) _ =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P * Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) _
    rw [← map_mul, ← map_mul, hmul]
  have hdiag_single : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)
        (EuclideanSpace.single j 1) = d j • EuclideanSpace.single j 1 := by
    ext r
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    by_cases hrj : r = j
    · subst hrj; simp
    · simp [hrj]
  rw [hstep, hdiag_single, map_smul]

end LinearAlgebraHyperbolicity

/-! ### General Entropy-Driven Closure Theorem -/

section GeneralEntropyClosure

variable [MeasurableSpace V]

/-- Chain rule for the composed closure flux `u ↦ F_i(gMap(u))`. -/
theorem hasFDerivAt_fluxOfGrad_comp {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {gMap : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hg : HasFDerivAt gMap (Matrix.toEuclideanCLM (𝕜 := ℝ) K) u) (i : Fin 3) :
    HasFDerivAt (fun u' ↦ fluxOfGrad μ vel m i (gMap u'))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (dualFluxHessian μ vel m i (gMap u) * K)) u := by
  have hcomp := (hasFDerivAt_fluxOfGrad (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i (gMap u))
    |>.comp u hg
  refine hcomp.congr_fderiv ?_
  rw [map_mul]; rfl

/-- Chain rule for the composed entropy flux `u ↦ j_i(gMap(u))`:
`D_u [j_i ∘ gMap](du) = ⟪gMap(u), (J_i(gMap(u)) K) du⟫`. -/
theorem hasFDerivAt_entropyFluxOfGrad_comp {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {gMap : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hg : HasFDerivAt gMap (Matrix.toEuclideanCLM (𝕜 := ℝ) K) u) (i : Fin 3) :
    HasFDerivAt (fun u' ↦ entropyFluxOfGrad μ vel m i (gMap u'))
      ((innerSL ℝ (gMap u)).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (dualFluxHessian μ vel m i (gMap u) * K))) u := by
  have hcomp :=
    (hasFDerivAt_entropyFluxOfGrad (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd i (gMap u)).comp u hg
  refine hcomp.congr_fderiv ?_
  ext du
  simp only [ContinuousLinearMap.comp_apply, map_mul]
  rfl

/-- Gradient compatibility condition `∇_u j_i(u) = (D_u F_i(u))† ∇_u h(u)` for any entropy
function `h` with gradient `gMap` and Hessian `K` at `u`. -/
theorem gradient_entropyFluxOfGrad_comp {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {gMap : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hh : HasGradientAt h (gMap u) u)
    (hg : HasFDerivAt gMap (Matrix.toEuclideanCLM (𝕜 := ℝ) K) u) (i : Fin 3) :
    gradient (fun u' ↦ entropyFluxOfGrad μ vel m i (gMap u')) u =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (dualFluxHessian μ vel m i (gMap u) * K)).adjoint
        (gradient h u) := by
  have hgrad : HasGradientAt (fun u' ↦ entropyFluxOfGrad μ vel m i (gMap u'))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (dualFluxHessian μ vel m i (gMap u) * K)).adjoint
        (gMap u)) u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_entropyFluxOfGrad_comp (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd hg i)
      |>.congr_fderiv ?_
    ext du
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]
    exact (ContinuousLinearMap.adjoint_inner_left
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (dualFluxHessian μ vel m i (gMap u) * K)) du (gMap u)).symm
  rw [hgrad.gradient, hh.gradient]

/-- General PDE entropy dissipation law for any smooth entropy-driven closure `(h, gMap, K)`
solving the closed moment system at `(t, x)`. -/
theorem general_entropy_dissipation_law {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    {k : V → V → ℝ}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hk_nonneg : ∀ v v', 0 ≤ k v v') (hk_symm : ∀ v v', k v v' = k v' v)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {gMap : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {uField : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin (n + 1))}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    {ut : EuclideanSpace ℝ (Fin (n + 1))} {ux : Fin 3 → EuclideanSpace ℝ (Fin (n + 1))}
    (hut : HasDerivAt (fun τ ↦ uField τ x) ut t)
    (hux : ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ ↦ uField t (x + s • EuclideanSpace.single i (1 : ℝ))) (ux i) (0 : ℝ))
    (hh : HasGradientAt h (gMap (uField t x)) (uField t x))
    (hg : HasFDerivAt gMap (Matrix.toEuclideanCLM (𝕜 := ℝ) K) (uField t x))
    (hpde : ut + ∑ i : Fin 3,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (dualFluxHessian μ vel m i (gMap (uField t x)) * K) (ux i) =
      momentVec μ m (collisionOp μ k (expAnsatz m (gMap (uField t x))))) :
    HasDerivAt (fun τ ↦ h (uField τ x)) ⟪gMap (uField t x), ut⟫ t ∧
    (∀ i : Fin 3,
      HasDerivAt
        (fun s : ℝ ↦
          fluxOfGrad μ vel m i (gMap (uField t (x + s • EuclideanSpace.single i (1 : ℝ)))))
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (gMap (uField t x)) * K) (ux i)) (0 : ℝ)) ∧
    (∀ i : Fin 3,
      HasDerivAt
        (fun s : ℝ ↦
          entropyFluxOfGrad μ vel m i (gMap (uField t (x + s • EuclideanSpace.single i (1 : ℝ)))))
        ⟪gMap (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (gMap (uField t x)) * K) (ux i)⟫ (0 : ℝ)) ∧
    (⟪gMap (uField t x), ut⟫ + ∑ i : Fin 3,
        ⟪gMap (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (gMap (uField t x)) * K) (ux i)⟫ =
      ∫ v, Real.log (expAnsatz m (gMap (uField t x)) v) *
        collisionOp μ k (expAnsatz m (gMap (uField t x))) v ∂μ) ∧
    (⟪gMap (uField t x), ut⟫ + ∑ i : Fin 3,
        ⟪gMap (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (gMap (uField t x)) * K) (ux i)⟫ ≤ 0) := by
  have hdt : HasDerivAt (fun τ ↦ h (uField τ x)) ⟪gMap (uField t x), ut⟫ t :=
    (hh.hasFDerivAt.comp_hasDerivAt t hut).congr_deriv (by simp)
  have hdF : ∀ i : Fin 3,
      HasDerivAt
        (fun s : ℝ ↦
          fluxOfGrad μ vel m i (gMap (uField t (x + s • EuclideanSpace.single i (1 : ℝ)))))
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (gMap (uField t x)) * K) (ux i)) (0 : ℝ) := fun i ↦ by
    have h0 : uField t (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = uField t x := by simp
    have hcomp :=
      hasFDerivAt_fluxOfGrad_comp (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd hg i
    rw [← h0] at hcomp
    exact (hcomp.comp_hasDerivAt (0 : ℝ) (hux i)).congr_deriv (by rw [h0])
  have hdj : ∀ i : Fin 3,
      HasDerivAt
        (fun s : ℝ ↦
          entropyFluxOfGrad μ vel m i (gMap (uField t (x + s • EuclideanSpace.single i (1 : ℝ)))))
        ⟪gMap (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (gMap (uField t x)) * K) (ux i)⟫ (0 : ℝ) := fun i ↦ by
    have h0 : uField t (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = uField t x := by simp
    have hcomp :=
      hasFDerivAt_entropyFluxOfGrad_comp (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd hg i
    rw [← h0] at hcomp
    refine (hcomp.comp_hasDerivAt (0 : ℝ) (hux i)).congr_deriv ?_
    simp only [h0, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hbal : ⟪gMap (uField t x), ut⟫ + ∑ i : Fin 3,
        ⟪gMap (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (gMap (uField t x)) * K) (ux i)⟫ =
      ∫ v, Real.log (expAnsatz m (gMap (uField t x)) v) *
        collisionOp μ k (expAnsatz m (gMap (uField t x))) v ∂μ := by
    rw [← inner_sum, ← inner_add_right, hpde]
    exact inner_momentVec_collisionOp_expAnsatz (μ := μ) hk_meas hk_bdd hm_meas hm_bdd
      (gMap (uField t x))
  have hdiss : ⟪gMap (uField t x), ut⟫ + ∑ i : Fin 3,
        ⟪gMap (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (gMap (uField t x)) * K) (ux i)⟫ ≤ 0 := by
    rw [hbal]
    exact integral_log_mul_collisionOp_nonpos (μ := μ) hk_meas hk_bdd hk_nonneg hk_symm
      (measurable_expAnsatz hm_meas _) (isBounded_range_expAnsatz hm_bdd _)
      (exists_pos_le_expAnsatz hm_bdd _)
  exact ⟨hdt, hdF, hdj, hbal, hdiss⟩

/-- Friedrichs symmetrization and real diagonalizability of every directional flux Jacobian for any
entropy-driven closure with positive definite entropy Hessian `K`. -/
theorem general_symmetrizable_hyperbolic (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (g : EuclideanSpace ℝ (Fin (n + 1)))
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hK : K.PosDef) :
    K.PosDef ∧
    (∀ i : Fin 3, (K * (dualFluxHessian μ vel m i g * K)).IsHermitian) ∧
    (∀ (ut rhs : EuclideanSpace ℝ (Fin (n + 1))) (ux : Fin 3 → EuclideanSpace ℝ (Fin (n + 1))),
      ut + ∑ i : Fin 3,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (dualFluxHessian μ vel m i g * K) (ux i) = rhs →
      K *ᵥ ut.ofLp + ∑ i : Fin 3,
          (K * dualFluxHessian μ vel m i g * K) *ᵥ (ux i).ofLp = K *ᵥ rhs.ofLp) ∧
    (∀ a : Fin 3 → ℝ,
      let A := (∑ i : Fin 3, a i • dualFluxHessian μ vel m i g) * K
      (∃ (P Pinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (d : Fin (n + 1) → ℝ),
        P * Pinv = 1 ∧ Pinv * P = 1 ∧ A = P * Matrix.diagonal d * Pinv ∧
        A.charpoly = ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (d j))) ∧
      (∃ (B : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
        (d : Fin (n + 1) → ℝ),
        ∀ j : Fin (n + 1), Matrix.toEuclideanCLM (𝕜 := ℝ) A (B j) = d j • B j)) := by
  refine ⟨hK, fun i ↦ isHermitian_mul_mul_of_isHermitian
      (dualFluxHessian_isHermitian μ vel m i g) hK.isHermitian,
    fun ut rhs ux hpde ↦ ?_, fun a ↦ ?_⟩
  · have hclm := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) K) hpde
    rw [map_add, map_sum] at hclm
    ext r
    have hr := congrArg (EuclideanSpace.proj r) hclm
    rw [map_add, map_sum] at hr
    simp only [EuclideanSpace.proj, PiLp.proj_apply, Matrix.ofLp_toEuclideanCLM] at hr
    rw [← hr]
    simp only [Pi.add_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((K * dualFluxHessian μ vel m i g * K) *ᵥ (ux i).ofLp) r =
      (K *ᵥ ((dualFluxHessian μ vel m i g * K) *ᵥ (ux i).ofLp)) r
    rw [Matrix.mulVec_mulVec, mul_assoc]
  · have hJa : (∑ i : Fin 3, a i • dualFluxHessian μ vel m i g).IsHermitian :=
      isHermitian_finsetSum_smul Finset.univ a fun i _ ↦ dualFluxHessian_isHermitian μ vel m i g
    exact ⟨exists_real_diagonalization_of_isHermitian_posDef hJa hK,
      exists_real_eigenbasis_of_isHermitian_posDef hJa hK⟩

end GeneralEntropyClosure

/-! ### Partially Regularized, Unit-Sphere, and Perspective Entropy Closures -/

section PartRegAndPerspectiveClosures

variable [MeasurableSpace V]

/-- Closure flux `F_i^γ(u) = ∫ v_i exp ⟪g_u^γ, m(v)⟫ m(v) dμ(v)` of the partially regularized
moment system. -/
noncomputable def partRegFlux (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (γ : ℝ) (i : Fin 3) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  fluxOfGrad μ vel m i (entropyGrad μ m γ u)

theorem partRegFlux_def (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (γ : ℝ) (i : Fin 3) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    partRegFlux μ vel m γ i u = fluxOfGrad μ vel m i (entropyGrad μ m γ u) := rfl

/-- Entropy flux `j_i^γ(u) = ∫ v_i η(exp ⟪g_u^γ, m(v)⟫) dμ(v)` associated with the partially
regularized entropy `h^γ`. -/
noncomputable def partRegEntropyFlux (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (γ : ℝ) (i : Fin 3) (u : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  entropyFluxOfGrad μ vel m i (entropyGrad μ m γ u)

theorem partRegEntropyFlux_def (μ : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin 3)) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (γ : ℝ) (i : Fin 3) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    partRegEntropyFlux μ vel m γ i u = entropyFluxOfGrad μ vel m i (entropyGrad μ m γ u) := rfl

/-- Entropy/entropy-flux compatibility for the partially regularized closure on a bounded velocity
space `(V, μ)`: `∇_u j_i^γ(u) = (D_u F_i^γ(u))† ∇_u h^γ(u)`. -/
theorem partReg_entropy_entropyFlux_compat {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) (i : Fin 3) :
    HasFDerivAt (partRegFlux μ vel m γ i)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (dualFluxHessian μ vel m i (entropyGrad μ m γ u) * entropyHessian μ m m₀ γ u)) u ∧
    HasFDerivAt (partRegEntropyFlux μ vel m γ i)
      ((innerSL ℝ (entropyGrad μ m γ u)).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (entropyGrad μ m γ u) * entropyHessian μ m m₀ γ u))) u ∧
    gradient (partRegEntropyFlux μ vel m γ i) u =
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (dualFluxHessian μ vel m i (entropyGrad μ m γ u) * entropyHessian μ m m₀ γ u)).adjoint
        (gradient (partRegEntropy μ m γ) u) := by
  have hh : HasGradientAt (partRegEntropy μ m γ) (entropyGrad μ m γ u) u :=
    hasGradientAt_partRegEntropy (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu
  have hg : HasFDerivAt (entropyGrad μ m γ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (entropyHessian μ m m₀ γ u)) u :=
    hasFDerivAt_entropyGrad (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu
  exact ⟨hasFDerivAt_fluxOfGrad_comp (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd hg i,
    hasFDerivAt_entropyFluxOfGrad_comp (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd hg i,
    gradient_entropyFluxOfGrad_comp (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd hh hg i⟩

/-- Entropy dissipation law `∂_t h^γ(u) + ∇_x · j^γ(u) ≤ 0` for the partially regularized closed
moment system. -/
theorem partReg_entropy_dissipation_law {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    {k : V → V → ℝ}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hk_nonneg : ∀ v v', 0 ≤ k v v') (hk_symm : ∀ v v', k v v' = k v' v)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ)
    {uField : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin (n + 1))}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    {ut : EuclideanSpace ℝ (Fin (n + 1))} {ux : Fin 3 → EuclideanSpace ℝ (Fin (n + 1))}
    (hu : 0 < uField t x 0)
    (hut : HasDerivAt (fun τ ↦ uField τ x) ut t)
    (hux : ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ ↦ uField t (x + s • EuclideanSpace.single i (1 : ℝ))) (ux i) (0 : ℝ))
    (hpde : ut + ∑ i : Fin 3,
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (dualFluxHessian μ vel m i (entropyGrad μ m γ (uField t x)) *
          entropyHessian μ m m₀ γ (uField t x)) (ux i) =
      momentVec μ m (collisionOp μ k (expAnsatz m (entropyGrad μ m γ (uField t x))))) :
    HasDerivAt (fun τ ↦ partRegEntropy μ m γ (uField τ x))
      ⟪entropyGrad μ m γ (uField t x), ut⟫ t ∧
    (∀ i : Fin 3,
      HasDerivAt
        (fun s : ℝ ↦ partRegFlux μ vel m γ i (uField t (x + s • EuclideanSpace.single i (1 : ℝ))))
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (entropyGrad μ m γ (uField t x)) *
            entropyHessian μ m m₀ γ (uField t x)) (ux i)) (0 : ℝ)) ∧
    (∀ i : Fin 3,
      HasDerivAt
        (fun s : ℝ ↦
          partRegEntropyFlux μ vel m γ i (uField t (x + s • EuclideanSpace.single i (1 : ℝ))))
        ⟪entropyGrad μ m γ (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (entropyGrad μ m γ (uField t x)) *
            entropyHessian μ m m₀ γ (uField t x)) (ux i)⟫ (0 : ℝ)) ∧
    (⟪entropyGrad μ m γ (uField t x), ut⟫ + ∑ i : Fin 3,
        ⟪entropyGrad μ m γ (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (entropyGrad μ m γ (uField t x)) *
            entropyHessian μ m m₀ γ (uField t x)) (ux i)⟫ =
      ∫ v, Real.log (expAnsatz m (entropyGrad μ m γ (uField t x)) v) *
        collisionOp μ k (expAnsatz m (entropyGrad μ m γ (uField t x))) v ∂μ) ∧
    (⟪entropyGrad μ m γ (uField t x), ut⟫ + ∑ i : Fin 3,
        ⟪entropyGrad μ m γ (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (entropyGrad μ m γ (uField t x)) *
            entropyHessian μ m m₀ γ (uField t x)) (ux i)⟫ ≤ 0) :=
  general_entropy_dissipation_law (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd
    hk_meas hk_bdd hk_nonneg hk_symm hut hux
    (hasGradientAt_partRegEntropy (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu)
    (hasFDerivAt_entropyGrad (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu) hpde

/-- Symmetrizable hyperbolicity and real diagonalizability of the partially regularized closed
moment system at any `u` with `u₀ > 0` and `γ > 0`. -/
theorem partReg_symmetrizable_hyperbolic {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    (vel : V → EuclideanSpace ℝ (Fin 3)) {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) {γ : ℝ} (hγ : 0 < γ)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    (entropyHessian μ m m₀ γ u).PosDef ∧
    (∀ i : Fin 3,
      (entropyHessian μ m m₀ γ u *
        (dualFluxHessian μ vel m i (entropyGrad μ m γ u) *
          entropyHessian μ m m₀ γ u)).IsHermitian) ∧
    (∀ (ut rhs : EuclideanSpace ℝ (Fin (n + 1))) (ux : Fin 3 → EuclideanSpace ℝ (Fin (n + 1))),
      ut + ∑ i : Fin 3,
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            (dualFluxHessian μ vel m i (entropyGrad μ m γ u) *
              entropyHessian μ m m₀ γ u) (ux i) = rhs →
      (entropyHessian μ m m₀ γ u) *ᵥ ut.ofLp + ∑ i : Fin 3,
          (entropyHessian μ m m₀ γ u * dualFluxHessian μ vel m i (entropyGrad μ m γ u) *
            entropyHessian μ m m₀ γ u) *ᵥ (ux i).ofLp =
        (entropyHessian μ m m₀ γ u) *ᵥ rhs.ofLp) ∧
    (∀ a : Fin 3 → ℝ,
      let A := (∑ i : Fin 3, a i • dualFluxHessian μ vel m i (entropyGrad μ m γ u)) *
        entropyHessian μ m m₀ γ u
      (∃ (P Pinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (d : Fin (n + 1) → ℝ),
        P * Pinv = 1 ∧ Pinv * P = 1 ∧ A = P * Matrix.diagonal d * Pinv ∧
        A.charpoly = ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (d j))) ∧
      (∃ (B : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
        (d : Fin (n + 1) → ℝ),
        ∀ j : Fin (n + 1), Matrix.toEuclideanCLM (𝕜 := ℝ) A (B j) = d j • B j)) :=
  general_symmetrizable_hyperbolic μ vel m (entropyGrad μ m γ u)
    (entropyHessian_posDef (μ := μ) hm_meas hm_bdd hm₀ hγ hu)

/-- Concrete specialization of entropy compatibility, PDE entropy dissipation, Friedrichs
symmetrization, and real diagonalizability to the 3D unit-sphere velocity space
`(unitSphere3, sphereMeasure3)` with velocity `v ↦ (v : ℝ³)`. -/
theorem partReg_sphere3_entropy_dissipation_and_hyperbolic
    {m : unitSphere3 → EuclideanSpace ℝ (Fin (n + 1))}
    {k : unitSphere3 → unitSphere3 → ℝ}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hk_nonneg : ∀ v v', 0 ≤ k v v') (hk_symm : ∀ v v', k v v' = k v' v)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ)
    {uField : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin (n + 1))}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    {ut : EuclideanSpace ℝ (Fin (n + 1))} {ux : Fin 3 → EuclideanSpace ℝ (Fin (n + 1))}
    (hu : 0 < uField t x 0)
    (hut : HasDerivAt (fun τ ↦ uField τ x) ut t)
    (hux : ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ ↦ uField t (x + s • EuclideanSpace.single i (1 : ℝ))) (ux i) (0 : ℝ))
    (hpde : ut + ∑ i : Fin 3,
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (dualFluxHessian sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3))) m i
          (entropyGrad sphereMeasure3 m γ (uField t x)) *
          entropyHessian sphereMeasure3 m m₀ γ (uField t x)) (ux i) =
      momentVec sphereMeasure3 m
        (collisionOp sphereMeasure3 k
          (expAnsatz m (entropyGrad sphereMeasure3 m γ (uField t x))))) :
    (∀ i : Fin 3,
      gradient (partRegEntropyFlux sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3))) m γ i)
          (uField t x) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3))) m i
            (entropyGrad sphereMeasure3 m γ (uField t x)) *
            entropyHessian sphereMeasure3 m m₀ γ (uField t x))).adjoint
          (gradient (partRegEntropy sphereMeasure3 m γ) (uField t x))) ∧
    HasDerivAt (fun τ ↦ partRegEntropy sphereMeasure3 m γ (uField τ x))
      ⟪entropyGrad sphereMeasure3 m γ (uField t x), ut⟫ t ∧
    (∀ i : Fin 3,
      HasDerivAt
        (fun s : ℝ ↦
          partRegEntropyFlux sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3))) m γ i
            (uField t (x + s • EuclideanSpace.single i (1 : ℝ))))
        ⟪entropyGrad sphereMeasure3 m γ (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3))) m i
            (entropyGrad sphereMeasure3 m γ (uField t x)) *
            entropyHessian sphereMeasure3 m m₀ γ (uField t x)) (ux i)⟫ (0 : ℝ)) ∧
    (⟪entropyGrad sphereMeasure3 m γ (uField t x), ut⟫ + ∑ i : Fin 3,
        ⟪entropyGrad sphereMeasure3 m γ (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3))) m i
            (entropyGrad sphereMeasure3 m γ (uField t x)) *
            entropyHessian sphereMeasure3 m m₀ γ (uField t x)) (ux i)⟫ ≤ 0) ∧
    (entropyHessian sphereMeasure3 m m₀ γ (uField t x)).PosDef ∧
    (∀ i : Fin 3,
      (entropyHessian sphereMeasure3 m m₀ γ (uField t x) *
        (dualFluxHessian sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3))) m i
          (entropyGrad sphereMeasure3 m γ (uField t x)) *
          entropyHessian sphereMeasure3 m m₀ γ (uField t x))).IsHermitian) ∧
    (∀ a : Fin 3 → ℝ,
      let A := (∑ i : Fin 3, a i •
        dualFluxHessian sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3))) m i
          (entropyGrad sphereMeasure3 m γ (uField t x))) *
        entropyHessian sphereMeasure3 m m₀ γ (uField t x)
      ∃ (B : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
        (d : Fin (n + 1) → ℝ),
        ∀ j : Fin (n + 1), Matrix.toEuclideanCLM (𝕜 := ℝ) A (B j) = d j • B j) := by
  have : IsFiniteMeasure sphereMeasure3 := isFiniteMeasure_sphereMeasure3
  have : NeZero sphereMeasure3 := neZero_sphereMeasure3
  have hvel_meas : Measurable (fun v : unitSphere3 ↦ (v : EuclideanSpace ℝ (Fin 3))) :=
    continuous_subtype_val.measurable
  have hvel_bdd := isBounded_range_unitSphere3_val
  have hdiss := partReg_entropy_dissipation_law (μ := sphereMeasure3)
    hvel_meas hvel_bdd hm_meas hm_bdd hk_meas hk_bdd hk_nonneg hk_symm hm₀ hm₀_eq hγ
    hu hut hux hpde
  have hhyp := partReg_symmetrizable_hyperbolic (μ := sphereMeasure3)
    (fun v : unitSphere3 ↦ (v : EuclideanSpace ℝ (Fin 3))) hm_meas hm_bdd hm₀ hγ hu
  refine ⟨fun i ↦ (partReg_entropy_entropyFlux_compat (μ := sphereMeasure3)
      hvel_meas hvel_bdd hm_meas hm_bdd hm₀ hm₀_eq hγ hu i).2.2,
    hdiss.1, hdiss.2.2.1, hdiss.2.2.2.2, hhyp.1, hhyp.2.1, fun a ↦ (hhyp.2.2.2 a).2⟩

/-- Entropy compatibility, PDE entropy dissipation, Friedrichs symmetrization, and real
diagonalizability for the perspective extension `h^p = perspectiveEntropy m₀ hHat` of any `C²`
strictly convex reduced entropy approximation `hHat` with positive definite Hessian `Hhat`. -/
theorem perspective_entropy_dissipation_and_hyperbolic {μ : Measure V} [IsFiniteMeasure μ]
    {vel : V → EuclideanSpace ℝ (Fin 3)} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    {k : V → V → ℝ}
    (hvel_meas : Measurable vel) (hvel_bdd : Bornology.IsBounded (Set.range vel))
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)))
    (hk_nonneg : ∀ v v', 0 ≤ k v v') (hk_symm : ∀ v v', k v v' = k v' v)
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    {hHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {gHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Hhat : Matrix (Fin n) (Fin n) ℝ}
    {uField : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin (n + 1))}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    {ut : EuclideanSpace ℝ (Fin (n + 1))} {ux : Fin 3 → EuclideanSpace ℝ (Fin (n + 1))}
    (hu : 0 < uField t x 0)
    (hhHat : ∀ᶠ y in 𝓝 (frunc (normalizeVec (uField t x))), HasGradientAt hHat (gHat y) y)
    (hgHat : HasFDerivAt gHat (Matrix.toEuclideanCLM (𝕜 := ℝ) Hhat)
      (frunc (normalizeVec (uField t x))))
    (hHhat : Hhat.PosDef)
    (hut : HasDerivAt (fun τ ↦ uField τ x) ut t)
    (hux : ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ ↦ uField t (x + s • EuclideanSpace.single i (1 : ℝ))) (ux i) (0 : ℝ))
    (hpde : ut + ∑ i : Fin 3,
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (dualFluxHessian μ vel m i (gradient (perspectiveEntropy m₀ hHat) (uField t x)) *
          perspectiveHessian m₀ (uField t x) Hhat) (ux i) =
      momentVec μ m (collisionOp μ k
        (expAnsatz m (gradient (perspectiveEntropy m₀ hHat) (uField t x))))) :
    (∀ i : Fin 3,
      gradient (fun u' ↦ entropyFluxOfGrad μ vel m i (gradient (perspectiveEntropy m₀ hHat) u'))
          (uField t x) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (gradient (perspectiveEntropy m₀ hHat) (uField t x)) *
            perspectiveHessian m₀ (uField t x) Hhat)).adjoint
          (gradient (perspectiveEntropy m₀ hHat) (uField t x))) ∧
    HasDerivAt (fun τ ↦ perspectiveEntropy m₀ hHat (uField τ x))
      ⟪gradient (perspectiveEntropy m₀ hHat) (uField t x), ut⟫ t ∧
    (∀ i : Fin 3,
      HasDerivAt
        (fun s : ℝ ↦ entropyFluxOfGrad μ vel m i
          (gradient (perspectiveEntropy m₀ hHat)
            (uField t (x + s • EuclideanSpace.single i (1 : ℝ)))))
        ⟪gradient (perspectiveEntropy m₀ hHat) (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (gradient (perspectiveEntropy m₀ hHat) (uField t x)) *
            perspectiveHessian m₀ (uField t x) Hhat) (ux i)⟫ (0 : ℝ)) ∧
    (⟪gradient (perspectiveEntropy m₀ hHat) (uField t x), ut⟫ + ∑ i : Fin 3,
        ⟪gradient (perspectiveEntropy m₀ hHat) (uField t x), Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian μ vel m i (gradient (perspectiveEntropy m₀ hHat) (uField t x)) *
            perspectiveHessian m₀ (uField t x) Hhat) (ux i)⟫ ≤ 0) ∧
    (perspectiveHessian m₀ (uField t x) Hhat).PosDef ∧
    (∀ i : Fin 3,
      (perspectiveHessian m₀ (uField t x) Hhat *
        (dualFluxHessian μ vel m i (gradient (perspectiveEntropy m₀ hHat) (uField t x)) *
          perspectiveHessian m₀ (uField t x) Hhat)).IsHermitian) ∧
    (∀ a : Fin 3 → ℝ,
      let A := (∑ i : Fin 3, a i •
        dualFluxHessian μ vel m i (gradient (perspectiveEntropy m₀ hHat) (uField t x))) *
        perspectiveHessian m₀ (uField t x) Hhat
      (∃ (P Pinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (d : Fin (n + 1) → ℝ),
        P * Pinv = 1 ∧ Pinv * P = 1 ∧ A = P * Matrix.diagonal d * Pinv ∧
        A.charpoly = ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (d j))) ∧
      (∃ (B : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
        (d : Fin (n + 1) → ℝ),
        ∀ j : Fin (n + 1), Matrix.toEuclideanCLM (𝕜 := ℝ) A (B j) = d j • B j)) := by
  have hgp_raw := hasGradientAt_perspectiveEntropy m₀ hu hhHat.self_of_nhds
  have hgp : HasGradientAt (perspectiveEntropy m₀ hHat)
      (gradient (perspectiveEntropy m₀ hHat) (uField t x)) (uField t x) := by
    rwa [hgp_raw.gradient]
  have hfd := hasFDerivAt_gradient_perspectiveEntropy m₀ hu hhHat hgHat hHhat.isHermitian
  have hK : (perspectiveHessian m₀ (uField t x) Hhat).PosDef :=
    perspectiveHessian_posDef hm₀ hu hHhat
  have hdiss := general_entropy_dissipation_law (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd
    hk_meas hk_bdd hk_nonneg hk_symm hut hux hgp hfd hpde
  have hhyp := general_symmetrizable_hyperbolic μ vel m
    (gradient (perspectiveEntropy m₀ hHat) (uField t x)) hK
  exact ⟨fun i ↦ gradient_entropyFluxOfGrad_comp (μ := μ) hvel_meas hvel_bdd hm_meas hm_bdd
      hgp hfd i,
    hdiss.1, hdiss.2.2.1, hdiss.2.2.2.2, hhyp.1, hhyp.2.1, hhyp.2.2.2⟩

end PartRegAndPerspectiveClosures

end Papers.arxiv_2404_14312
