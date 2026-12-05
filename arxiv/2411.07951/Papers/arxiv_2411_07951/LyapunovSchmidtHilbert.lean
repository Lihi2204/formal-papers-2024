module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Abstract Real Hilbert Lyapunov–Schmidt Fixed-Point and `C¹` Implicit Function Theory

General Banach fixed-point and `C¹` implicit-function theorems for projected Lyapunov–Schmidt
systems on real Hilbert spaces `H`, supporting Propositions `\ref{P.nonlinear}` and
`\ref{P.nonlinear3}` for Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical
systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.opNorm_le_of_hasFDerivAt_of_lipschitz_nhds`,
  `isInvertible_sub_of_opNorm_lt_one`, `inner_starProjection_left_hilbert`:
  Fréchet derivative bound from local Lipschitz continuity, Neumann-series perturbation of linear
  equivalences, and symmetry of orthogonal projections.
* `hilbertSubspaceSymmEquiv`, `hilbertSubspaceSymmEquiv_props`, `hilbertAmbientBlockEquiv_exists`:
  extension of coercive symmetric subspace operators to ambient equivalences `H ≃L[ℝ] H` and
  invertibility of augmented Lyapunov–Schmidt block operators on `H × H × ℝ`.
* `hilbert_lyapunov_schmidt_fixedPoint`, `hilbert_lyapunov_schmidt_implicit_c1`:
  contracting fixed-point solver and `C¹` implicit-function regularity for parameter-dependent
  projected Lyapunov–Schmidt systems.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Abstract Hilbert reduction engine for Propositions `\ref{P.nonlinear}` (L1143–1155) and
    `\ref{P.nonlinear3}` (L1626–1638).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Metric Real Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Fréchet Norm Bound, Neumann Perturbation, and Hilbert Invertibility -/

/-- Symmetry of orthogonal projection `K.starProjection : H →L[ℝ] H`. -/
theorem inner_starProjection_left_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Submodule ℝ H) [K.HasOrthogonalProjection] (u v : H) :
    ⟪K.starProjection u, v⟫_ℝ = ⟪u, K.starProjection v⟫_ℝ := by
  have h1 := Submodule.starProjection_inner_eq_zero u (K.starProjection v)
    (Submodule.starProjection_apply_mem K v)
  have h2 := Submodule.starProjection_inner_eq_zero v (K.starProjection u)
    (Submodule.starProjection_apply_mem K u)
  rw [inner_sub_left] at h1 h2
  rw [real_inner_comm (K.starProjection u) v,
    real_inner_comm (K.starProjection u) (K.starProjection v)] at h2
  linarith

/-- If `g : E → F` has Fréchet derivative `g'` at `x₀` and satisfies `‖g y - g x₀‖ ≤ K ‖y - x₀‖`
on `ball x₀ r` (`r > 0`, `K ≥ 0`), then `‖g'‖ ≤ K`. -/
theorem opNorm_le_of_hasFDerivAt_of_lipschitz_nhds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {g' : E →L[ℝ] F} {x₀ : E} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hg : HasFDerivAt g g' x₀) (hlip : ∀ y ∈ ball x₀ r, ‖g y - g x₀‖ ≤ K * ‖y - x₀‖) :
    ‖g'‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound g' hK fun v ↦ ?_
  by_cases hv : ‖v‖ = 0
  · rw [norm_eq_zero.mp hv, map_zero, norm_zero, norm_zero, mul_zero]
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have hd_ray : HasDerivAt (fun t : ℝ ↦ g (x₀ + t • v)) (g' v) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x₀
    have hg0 : HasFDerivAt g g' (x₀ + (0 : ℝ) • v) := by simpa only [zero_smul, add_zero] using hg
    exact hg0.comp_hasDerivAt 0 hlin
  let s : ℕ → ℝ := fun n ↦ (r / (2 * ‖v‖)) * ((n : ℝ) + 1)⁻¹
  have hs_pos (n : ℕ) : 0 < s n := by dsimp only [s]; positivity
  have hs_lim : Tendsto s atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ (hs_pos n).ne'⟩
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r / (2 * ‖v‖))
    simpa only [s, one_div, mul_zero] using h0
  have hslope_lim : Tendsto (fun n ↦ ‖slope (fun t : ℝ ↦ g (x₀ + t • v)) 0 (s n)‖)
      atTop (𝓝 ‖g' v‖) :=
    (hd_ray.tendsto_slope.comp hs_lim).norm
  refine le_of_tendsto' hslope_lim fun n ↦ ?_
  have h_mem : x₀ + s n • v ∈ ball x₀ r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hs_pos n).le]
    dsimp only [s]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
    calc r / (2 * ‖v‖) * ((n : ℝ) + 1)⁻¹ * ‖v‖
        ≤ r / (2 * ‖v‖) * 1 * ‖v‖ := by gcongr
      _ = r / 2 := by field_simp [hv_pos.ne']
      _ < r := by linarith
  have h_est := hlip (x₀ + s n • v) h_mem
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hs_pos n).le] at h_est
  rw [slope_def_module, zero_smul, add_zero, sub_zero, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos n).le)]
  calc (s n)⁻¹ * ‖g (x₀ + s n • v) - g x₀‖
      ≤ (s n)⁻¹ * (K * (s n * ‖v‖)) :=
        mul_le_mul_of_nonneg_left h_est (inv_nonneg.mpr (hs_pos n).le)
    _ = K * ‖v‖ := by field_simp [(hs_pos n).ne']

/-- Neumann perturbation: if `e : E ≃L[ℝ] F` and `R : E →L[ℝ] F` satisfy
`‖(e.symm : F →L[ℝ] E)‖ * ‖R‖ < 1`, then `(e : E →L[ℝ] F) - R` is invertible. -/
theorem isInvertible_sub_of_opNorm_lt_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (R : E →L[ℝ] F)
    (h : ‖(e.symm : F →L[ℝ] E)‖ * ‖R‖ < 1) :
    ((e : E →L[ℝ] F) - R).IsInvertible := by
  let A : E →L[ℝ] E := (e.symm : F →L[ℝ] E).comp R
  have hA : ‖A‖ < 1 := (opNorm_comp_le _ _).trans_lt h
  let u : (E →L[ℝ] E)ˣ := Units.oneSub A hA
  have h_left : ∀ x : E, u.inv (u.val x) = x := fun x ↦ by
    change (u.inv * u.val) x = x
    rw [u.inv_val, ContinuousLinearMap.one_def, id_apply]
  have h_right : ∀ x : E, u.val (u.inv x) = x := fun x ↦ by
    change (u.val * u.inv) x = x
    rw [u.val_inv, ContinuousLinearMap.one_def, id_apply]
  let u_equiv : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.equivOfInverse u.val u.inv h_left h_right
  refine ⟨u_equiv.trans e, ?_⟩
  ext x
  change e (u.val x) = e x - R x
  have hu_x : u.val x = x - e.symm (R x) := by
    change ((1 : E →L[ℝ] E) - A) x = x - e.symm (R x)
    rw [sub_apply, ContinuousLinearMap.one_def, id_apply, ContinuousLinearMap.comp_apply]
    rfl
  rw [hu_x, map_sub, e.apply_symm_apply]

private def hilbertEquivOfSymmBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {C : ℝ} (_hC : 0 < C)
    (hbd : ∀ x : H, ‖x‖ ≤ C * ‖T x‖) : H ≃L[ℝ] H :=
  have hinj : T.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change (T : H →ₗ[ℝ] H) x = 0 at hx
    have h0 : ‖x‖ ≤ 0 := by
      calc ‖x‖ ≤ C * ‖T x‖ := hbd x
        _ = C * ‖(0 : H)‖ := by rw [show T x = (T : H →ₗ[ℝ] H) x from rfl, hx]
        _ = 0 := by simp
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg x))
  have hanti : AntilipschitzWith C.toNNReal T :=
    T.antilipschitz_of_bound fun x ↦
      (hbd x).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  have hclosed : IsClosed (T.range : Set H) := by
    have hrange : (T.range : Set H) = Set.range ⇑T :=
      Set.ext fun y ↦ by simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_range]; rfl
    rw [hrange]
    exact hanti.isClosed_range T.uniformContinuous
  have horth : T.rangeᗮ = ⊥ := by rw [T.orthogonal_range, hT.clm_adjoint_eq]; exact hinj
  have hsurj : T.range = ⊤ := by
    have hclo : T.range.topologicalClosure = ⊤ :=
      Submodule.topologicalClosure_eq_top_iff.mpr horth
    rwa [hclosed.submodule_topologicalClosure_eq] at hclo
  ContinuousLinearEquiv.ofBijective T hinj hsurj

private lemma hilbertEquivOfSymmBound_symm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {C : ℝ} (hC : 0 < C)
    (hbd : ∀ x : H, ‖x‖ ≤ C * ‖T x‖) (y : H) :
    ‖(hilbertEquivOfSymmBound T hT hC hbd).symm y‖ ≤ C * ‖y‖ := by
  let e := hilbertEquivOfSymmBound T hT hC hbd
  have hcoe : ⇑e = T := rfl
  calc ‖e.symm y‖ ≤ C * ‖T (e.symm y)‖ := hbd (e.symm y)
    _ = C * ‖e (e.symm y)‖ := by rw [hcoe]
    _ = C * ‖y‖ := by rw [e.apply_symm_apply]

/-! ### 2. Subspace Operator Extension and Augmented Block Equivalence on `H × H × ℝ` -/

section AbstractHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma proj_orth_inner {P : H →L[ℝ] H}
    (hP_sym : ∀ u v : H, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    (hP_idem : ∀ u : H, P (P u) = P u) (x y : H) :
    ⟪P x, y - P y⟫_ℝ = 0 := by
  rw [hP_sym, map_sub, hP_idem, sub_self, inner_zero_right]

private lemma proj_pythagoras {P : H →L[ℝ] H}
    (hP_sym : ∀ u v : H, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    (hP_idem : ∀ u : H, P (P u) = P u) (u : H) :
    ‖u‖ ^ 2 = ‖P u‖ ^ 2 + ‖u - P u‖ ^ 2 := by
  have hsplit : u = P u + (u - P u) := by abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, proj_orth_inner hP_sym hP_idem, mul_zero, add_zero]

private lemma norm_proj_le {P : H →L[ℝ] H}
    (hP_sym : ∀ u v : H, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    (hP_idem : ∀ u : H, P (P u) = P u) (u : H) :
    ‖P u‖ ≤ ‖u‖ := by
  have h := proj_pythagoras hP_sym hP_idem u
  have hsq : ‖P u‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith [sq_nonneg ‖u - P u‖]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (norm_nonneg u))

private lemma norm_sub_proj_le {P : H →L[ℝ] H}
    (hP_sym : ∀ u v : H, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    (hP_idem : ∀ u : H, P (P u) = P u) (u : H) :
    ‖u - P u‖ ≤ ‖u‖ := by
  have h := proj_pythagoras hP_sym hP_idem u
  have hsq : ‖u - P u‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith [sq_nonneg ‖P u‖]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (norm_nonneg u))

/-- Ambient extension `P ∘ T ∘ P + (id - P)` of a symmetric operator `T` wrt projection `P`. -/
def hilbertSubspaceSymmOp (P T : H →L[ℝ] H) : H →L[ℝ] H :=
  P.comp (T.comp P) + (ContinuousLinearMap.id ℝ H - P)

@[simp]
private lemma hilbertSubspaceSymmOp_apply (P T : H →L[ℝ] H) (u : H) :
    hilbertSubspaceSymmOp P T u = P (T (P u)) + (u - P u) := rfl

private lemma hilbertSubspaceSymmOp_isSymmetric {P T : H →L[ℝ] H}
    (hP_sym : ∀ u v : H, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    (hT_sym : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) :
    (hilbertSubspaceSymmOp P T : H →ₗ[ℝ] H).IsSymmetric := fun u v ↦ by
  change ⟪P (T (P u)) + (u - P u), v⟫_ℝ = ⟪u, P (T (P v)) + (v - P v)⟫_ℝ
  have h1 : ⟪P (T (P u)), v⟫_ℝ = ⟪u, P (T (P v))⟫_ℝ := by
    rw [hP_sym, hT_sym (P u) (P v), ← hP_sym]
  have h2 : ⟪u - P u, v⟫_ℝ = ⟪u, v - P v⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, hP_sym]
  rw [inner_add_left, inner_add_right, h1, h2]

private lemma hilbertSubspaceSymmOp_bound {P T : H →L[ℝ] H}
    (hP_sym : ∀ u v : H, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    (hP_idem : ∀ u : H, P (P u) = P u)
    {C : ℝ} (hC : 0 < C) (hbd : ∀ u : H, P u = u → ‖u‖ ≤ C * ‖P (T u)‖) (u : H) :
    ‖u‖ ≤ max C 1 * ‖hilbertSubspaceSymmOp P T u‖ := by
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_max_of_lt_left hC
  have hC_le : C ≤ C' := le_max_left C 1
  have h1_le : 1 ≤ C' := le_max_right C 1
  have horth : ⟪P (T (P u)), u - P u⟫_ℝ = 0 := proj_orth_inner hP_sym hP_idem _ _
  have hnorm_Tu : ‖hilbertSubspaceSymmOp P T u‖ ^ 2 = ‖P (T (P u))‖ ^ 2 + ‖u - P u‖ ^ 2 := by
    rw [hilbertSubspaceSymmOp_apply, norm_add_sq_real, horth, mul_zero, add_zero]
  have hPu_bd : ‖P u‖ ≤ C' * ‖P (T (P u))‖ :=
    (hbd (P u) (hP_idem u)).trans (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
  have hPu_sq : ‖P u‖ ^ 2 ≤ C' ^ 2 * ‖P (T (P u))‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hPu_bd 2).trans_eq (by ring)
  have hperp_sq : ‖u - P u‖ ^ 2 ≤ C' ^ 2 * ‖u - P u‖ ^ 2 := by
    have h1_sq : 1 ≤ C' ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖u - P u‖]
  have hu_sq : ‖u‖ ^ 2 ≤ (C' * ‖hilbertSubspaceSymmOp P T u‖) ^ 2 := by
    rw [proj_pythagoras hP_sym hP_idem u, mul_pow, hnorm_Tu]; linarith
  exact (Real.le_sqrt_of_sq_le hu_sq).trans_eq
    (Real.sqrt_sq (mul_nonneg hC'.le (norm_nonneg _)))

/-- Continuous linear equivalence `H ≃L[ℝ] H` extending a coercive symmetric subspace operator. -/
def hilbertSubspaceSymmEquiv [CompleteSpace H] {P T : H →L[ℝ] H}
    (hP_sym : ∀ u v : H, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    (hP_idem : ∀ u : H, P (P u) = P u)
    (hT_sym : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    {C : ℝ} (hC : 0 < C) (hbd : ∀ u : H, P u = u → ‖u‖ ≤ C * ‖P (T u)‖) :
    H ≃L[ℝ] H :=
  hilbertEquivOfSymmBound (hilbertSubspaceSymmOp P T)
    (hilbertSubspaceSymmOp_isSymmetric hP_sym hT_sym) (lt_max_of_lt_left hC)
    (hilbertSubspaceSymmOp_bound hP_sym hP_idem hC hbd)

/-- Forward formula and subspace-preserving inverse bounds for `hilbertSubspaceSymmEquiv`. -/
theorem hilbertSubspaceSymmEquiv_props [CompleteSpace H] {P T : H →L[ℝ] H}
    (hP_sym : ∀ u v : H, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    (hP_idem : ∀ u : H, P (P u) = P u)
    (hT_sym : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    {C : ℝ} (hC : 0 < C) (hbd : ∀ u : H, P u = u → ‖u‖ ≤ C * ‖P (T u)‖) :
    let e := hilbertSubspaceSymmEquiv hP_sym hP_idem hT_sym hC hbd
    (∀ u : H, e u = P (T (P u)) + (u - P u)) ∧
    (∀ y : H, ‖e.symm y‖ ≤ max C 1 * ‖y‖) ∧
    (∀ y : H, P y = y →
      P (e.symm y) = e.symm y ∧ P (T (e.symm y)) = y ∧ ‖e.symm y‖ ≤ C * ‖y‖) := by
  let e := hilbertSubspaceSymmEquiv hP_sym hP_idem hT_sym hC hbd
  have hcoe : ∀ u : H, e u = P (T (P u)) + (u - P u) := fun _ ↦ rfl
  have hsymm_all : ∀ y : H, ‖e.symm y‖ ≤ max C 1 * ‖y‖ :=
    hilbertEquivOfSymmBound_symm_le (hilbertSubspaceSymmOp P T)
      (hilbertSubspaceSymmOp_isSymmetric hP_sym hT_sym) (lt_max_of_lt_left hC)
      (hilbertSubspaceSymmOp_bound hP_sym hP_idem hC hbd)
  refine ⟨hcoe, hsymm_all, fun y hy ↦ ?_⟩
  let u := e.symm y
  have heu : P (T (P u)) + (u - P u) = y := (hcoe u).symm.trans (e.apply_symm_apply y)
  have hPu_eq : P u = u := by
    have hP_heu := congrArg P heu
    rw [map_add, hP_idem, map_sub, hP_idem, sub_self, add_zero, hy] at hP_heu
    have hdiff : u - P u = 0 := by
      have h1 : u - P u = y - P (T (P u)) := by
        have h2 := congrArg (· - P (T (P u))) heu
        simpa only [add_sub_cancel_left] using h2
      rw [h1, hP_heu, sub_self]
    exact (sub_eq_zero.mp hdiff).symm
  have hPTu : P (T u) = y := by rw [hPu_eq, sub_self, add_zero] at heu; exact heu
  have hbd_u : ‖u‖ ≤ C * ‖y‖ := by have h0 := hbd u hPu_eq; rwa [hPTu] at h0
  exact ⟨hPu_eq, hPTu, hbd_u⟩

/-- Augmented linear Lyapunov–Schmidt block operator on `H × H × ℝ`. -/
def hilbertAmbientBlockOp (P_X L₂ A₁ : H →L[ℝ] H) (z₀ : H) :
    (H × H × ℝ) →L[ℝ] (H × H × ℝ) :=
  let pφ := ContinuousLinearMap.fst ℝ H (H × ℝ)
  let pψ := (ContinuousLinearMap.fst ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ H (H × ℝ))
  let pc := (ContinuousLinearMap.snd ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ H (H × ℝ))
  let L2X := hilbertSubspaceSymmOp P_X L₂
  (A₁.comp pφ).prod
    ((L2X.comp pψ - pc.smulRight z₀).prod ((innerSL ℝ z₀).comp (P_X.comp pψ)))

@[simp]
private lemma hilbertAmbientBlockOp_apply (P_X L₂ A₁ : H →L[ℝ] H) (z₀ : H)
    (w : H × H × ℝ) :
    hilbertAmbientBlockOp P_X L₂ A₁ z₀ w =
      (A₁ w.1, (P_X (L₂ (P_X w.2.1)) + (w.2.1 - P_X w.2.1)) - w.2.2 • z₀,
        ⟪z₀, P_X w.2.1⟫_ℝ) := rfl

private def hilbertAmbientBlockQOp (P_K L₂ : H →L[ℝ] H) (z₀ : H) :
    (H × H × ℝ) →L[ℝ] H :=
  let pψ := (ContinuousLinearMap.fst ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ H (H × ℝ))
  let pc := (ContinuousLinearMap.snd ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ H (H × ℝ))
  P_K.comp (pψ - ((‖z₀‖ ^ 2)⁻¹ • pc).smulRight (L₂ z₀))

@[simp]
private lemma hilbertAmbientBlockQOp_apply (P_K L₂ : H →L[ℝ] H) (z₀ : H) (y : H × H × ℝ) :
    hilbertAmbientBlockQOp P_K L₂ z₀ y =
      P_K (y.2.1 - ((‖z₀‖ ^ 2)⁻¹ * y.2.2) • L₂ z₀) := rfl

private def hilbertAmbientBlockDpsiOp (P_X P_K L₂ B₂ : H →L[ℝ] H) (z₀ : H) :
    (H × H × ℝ) →L[ℝ] H :=
  let pψ := (ContinuousLinearMap.fst ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ H (H × ℝ))
  let pc := (ContinuousLinearMap.snd ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ H (H × ℝ))
  B₂.comp (hilbertAmbientBlockQOp P_K L₂ z₀) + ((‖z₀‖ ^ 2)⁻¹ • pc).smulRight z₀ +
    (ContinuousLinearMap.id ℝ H - P_X).comp pψ

@[simp]
private lemma hilbertAmbientBlockDpsiOp_apply (P_X P_K L₂ B₂ : H →L[ℝ] H) (z₀ : H)
    (y : H × H × ℝ) :
    hilbertAmbientBlockDpsiOp P_X P_K L₂ B₂ z₀ y =
      B₂ (hilbertAmbientBlockQOp P_K L₂ z₀ y) + ((‖z₀‖ ^ 2)⁻¹ * y.2.2) • z₀ +
        (y.2.1 - P_X y.2.1) := rfl

private def hilbertAmbientBlockInvOp (P_X P_K L₂ B₁ B₂ : H →L[ℝ] H) (z₀ : H) :
    (H × H × ℝ) →L[ℝ] (H × H × ℝ) :=
  let pφ := ContinuousLinearMap.fst ℝ H (H × ℝ)
  let pψ := (ContinuousLinearMap.fst ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ H (H × ℝ))
  let dψ := hilbertAmbientBlockDpsiOp P_X P_K L₂ B₂ z₀
  let dc := (‖z₀‖ ^ 2)⁻¹ • (innerSL ℝ z₀).comp (P_X.comp (L₂.comp (P_X.comp dψ) - pψ))
  (B₁.comp pφ).prod (dψ.prod dc)

@[simp]
private lemma hilbertAmbientBlockInvOp_apply (P_X P_K L₂ B₁ B₂ : H →L[ℝ] H) (z₀ : H)
    (y : H × H × ℝ) :
    hilbertAmbientBlockInvOp P_X P_K L₂ B₁ B₂ z₀ y =
      (B₁ y.1, hilbertAmbientBlockDpsiOp P_X P_K L₂ B₂ z₀ y,
        (‖z₀‖ ^ 2)⁻¹ *
          ⟪z₀, P_X (L₂ (P_X (hilbertAmbientBlockDpsiOp P_X P_K L₂ B₂ z₀ y)) - y.2.1)⟫_ℝ) := rfl

/-- Explicit continuous linear equivalence and inverse operator-norm bound for
`hilbertAmbientBlockOp`. -/
theorem hilbertAmbientBlockEquiv_exists
    {P_X P_K L₂ : H →L[ℝ] H}
    (hPX_sym : ∀ u v : H, ⟪P_X u, v⟫_ℝ = ⟪u, P_X v⟫_ℝ)
    (hPX_idem : ∀ u : H, P_X (P_X u) = P_X u)
    (hPK_sym : ∀ u v : H, ⟪P_K u, v⟫_ℝ = ⟪u, P_K v⟫_ℝ)
    (hPK_idem : ∀ u : H, P_K (P_K u) = P_K u)
    (hPK_le_PX : ∀ u : H, P_K u = u → P_X u = u)
    (hPK_comp_PX : ∀ u : H, P_K (P_X u) = P_K u)
    {z₀ : H} (hz₀_X : P_X z₀ = z₀) (hPK_z₀ : P_K z₀ = 0)
    (hK_orth_z₀ : ∀ u : H, P_K u = u → ⟪z₀, u⟫_ℝ = 0)
    (h_orth_iff : ∀ u : H, P_X u = u → ⟪z₀, u⟫_ℝ = 0 → P_K u = u)
    (h_span_z₀ : ∀ v : H, P_X v = v → P_K v = 0 → v = ((‖z₀‖ ^ 2)⁻¹ * ⟪z₀, v⟫_ℝ) • z₀)
    {LM : ℝ} (hLM_pos : 0 < LM) (hL₂_norm : ∀ u : H, ‖L₂ u‖ ≤ LM * ‖u‖)
    (e₁ : H ≃L[ℝ] H) {C₁' : ℝ} (hC₁' : 0 < C₁') (he₁ : ∀ y : H, ‖e₁.symm y‖ ≤ C₁' * ‖y‖)
    (e₂ : H ≃L[ℝ] H) (he₂_mem : ∀ u : H, P_K u = u → e₂ u = P_K (L₂ u))
    {C₂ : ℝ} (_hC₂ : 0 < C₂)
    (he₂_symm : ∀ q : H, P_K q = q →
      P_K (e₂.symm q) = e₂.symm q ∧ P_K (L₂ (e₂.symm q)) = q ∧ ‖e₂.symm q‖ ≤ C₂ * ‖q‖)
    {c_Z M_Z : ℝ} (hcZ_pos : 0 < c_Z) (hMZ_pos : 0 < M_Z)
    (hcZ : c_Z ≤ ‖z₀‖ ^ 2) (hMZ : ‖z₀‖ ≤ M_Z) :
    let Kψ : ℝ := C₂ * (1 + c_Z⁻¹ * LM * M_Z) + c_Z⁻¹ * M_Z + 1
    let C_T : ℝ := C₁' + Kψ + c_Z⁻¹ * M_Z * (LM * Kψ + 1)
    ∃ e : (H × H × ℝ) ≃L[ℝ] (H × H × ℝ),
      (e : (H × H × ℝ) →L[ℝ] (H × H × ℝ)) =
        hilbertAmbientBlockOp P_X L₂ (e₁ : H →L[ℝ] H) z₀ ∧
      ‖(e.symm : (H × H × ℝ) →L[ℝ] (H × H × ℝ))‖ ≤ C_T := by
  have hnz_pos : 0 < ‖z₀‖ ^ 2 := hcZ_pos.trans_le hcZ
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, zero_pow two_ne_zero] at hnz_pos; linarith
  let Kψ : ℝ := C₂ * (1 + c_Z⁻¹ * LM * M_Z) + c_Z⁻¹ * M_Z + 1
  let C_T : ℝ := C₁' + Kψ + c_Z⁻¹ * M_Z * (LM * Kψ + 1)
  let T₀ := hilbertAmbientBlockOp P_X L₂ (e₁ : H →L[ℝ] H) z₀
  let S₀ := hilbertAmbientBlockInvOp P_X P_K L₂
    (e₁.symm : H →L[ℝ] H) (e₂.symm : H →L[ℝ] H) z₀
  have h_right : ∀ y : H × H × ℝ, T₀ (S₀ y) = y := fun y ↦ by
    dsimp only [T₀, S₀]
    rw [hilbertAmbientBlockInvOp_apply, hilbertAmbientBlockOp_apply]
    have h1 : e₁ (e₁.symm y.1) = y.1 := e₁.apply_symm_apply y.1
    let qy := hilbertAmbientBlockQOp P_K L₂ z₀ y
    have hqy_K : P_K qy = qy := hPK_idem _
    obtain ⟨hu_K, hu_proj, _⟩ := he₂_symm qy hqy_K
    let u_X := e₂.symm qy + ((‖z₀‖ ^ 2)⁻¹ * y.2.2) • z₀
    have huX_eq : P_X u_X = u_X := by
      dsimp only [u_X]; rw [map_add, hPK_le_PX _ hu_K, map_smul, hz₀_X]
    let dψ_y := hilbertAmbientBlockDpsiOp P_X P_K L₂ (e₂.symm : H →L[ℝ] H) z₀ y
    have hPX_dψ : P_X dψ_y = u_X := by
      change P_X (u_X + (y.2.1 - P_X y.2.1)) = u_X
      rw [map_add, huX_eq, map_sub, hPX_idem, sub_self, add_zero]
    have horth_dψ : dψ_y - P_X dψ_y = y.2.1 - P_X y.2.1 := by
      rw [hPX_dψ]; exact add_sub_cancel_left u_X (y.2.1 - P_X y.2.1)
    have h3 : ⟪z₀, P_X dψ_y⟫_ℝ = y.2.2 := by
      rw [hPX_dψ]; dsimp only [u_X]
      rw [inner_add_right, hK_orth_z₀ _ hu_K, zero_add, real_inner_smul_right,
        real_inner_self_eq_norm_sq, inv_mul_eq_div, div_mul_eq_mul_div,
        mul_div_cancel_right₀ _ hnz_pos.ne']
    have h2 : (P_X (L₂ (P_X dψ_y)) + (dψ_y - P_X dψ_y)) -
        ((‖z₀‖ ^ 2)⁻¹ * ⟪z₀, P_X (L₂ (P_X dψ_y) - y.2.1)⟫_ℝ) • z₀ = y.2.1 := by
      let v := P_X (L₂ u_X - y.2.1)
      have hv_PK : P_K v = 0 := by
        dsimp only [v]
        rw [hPK_comp_PX]
        dsimp only [u_X]
        have hlin_sub : L₂ (e₂.symm qy) + ((‖z₀‖ ^ 2)⁻¹ * y.2.2) • L₂ z₀ - y.2.1 =
            L₂ (e₂.symm qy) - (y.2.1 - ((‖z₀‖ ^ 2)⁻¹ * y.2.2) • L₂ z₀) := by abel
        rw [L₂.map_add, L₂.map_smul, hlin_sub, P_K.map_sub, hu_proj,
          ← hilbertAmbientBlockQOp_apply P_K L₂ z₀ y, sub_self]
      have hv_smul := h_span_z₀ v (hPX_idem _) hv_PK
      have hsub_X : P_X (L₂ u_X) - ((‖z₀‖ ^ 2)⁻¹ * ⟪z₀, v⟫_ℝ) • z₀ = P_X y.2.1 := by
        have hv_def : v = P_X (L₂ u_X) - P_X y.2.1 := P_X.map_sub _ _
        rw [← hv_smul, hv_def]; abel
      change (P_X (L₂ (P_X dψ_y)) + (dψ_y - P_X dψ_y)) -
        ((‖z₀‖ ^ 2)⁻¹ * ⟪z₀, P_X (L₂ (P_X dψ_y) - y.2.1)⟫_ℝ) • z₀ = y.2.1
      rw [horth_dψ, hPX_dψ]
      change (P_X (L₂ u_X) + (y.2.1 - P_X y.2.1)) - ((‖z₀‖ ^ 2)⁻¹ * ⟪z₀, v⟫_ℝ) • z₀ = y.2.1
      have h_rearr : (P_X (L₂ u_X) + (y.2.1 - P_X y.2.1)) -
          ((‖z₀‖ ^ 2)⁻¹ * ⟪z₀, v⟫_ℝ) • z₀ =
          (P_X (L₂ u_X) - ((‖z₀‖ ^ 2)⁻¹ * ⟪z₀, v⟫_ℝ) • z₀) + (y.2.1 - P_X y.2.1) := by abel
      rw [h_rearr, hsub_X]; abel
    exact Prod.ext h1 (Prod.ext h2 h3)
  have h_inj : ∀ w : H × H × ℝ, T₀ w = 0 → w = 0 := fun w hw ↦ by
    dsimp only [T₀] at hw; rw [hilbertAmbientBlockOp_apply] at hw
    have hw1 : e₁ w.1 = 0 := congrArg Prod.fst hw
    have hw2 : (P_X (L₂ (P_X w.2.1)) + (w.2.1 - P_X w.2.1)) - w.2.2 • z₀ = 0 :=
      congrArg (Prod.fst ∘ Prod.snd) hw
    have hw3 : ⟪z₀, P_X w.2.1⟫_ℝ = 0 := congrArg (Prod.snd ∘ Prod.snd) hw
    have hdφ : w.1 = 0 := e₁.injective (hw1.trans (map_zero e₁).symm)
    have hPX_w : P_X w.2.1 = w.2.1 := by
      have hP_hw2 := congrArg P_X hw2
      rw [map_sub, map_add, hPX_idem, map_sub, hPX_idem, sub_self, add_zero, map_smul,
        hz₀_X, map_zero] at hP_hw2
      have horth0 : w.2.1 - P_X w.2.1 = 0 := by
        have hrew : (P_X (L₂ (P_X w.2.1)) - w.2.2 • z₀) + (w.2.1 - P_X w.2.1) = 0 := by
          simpa only [sub_add_eq_add_sub] using hw2
        rwa [hP_hw2, zero_add] at hrew
      exact (sub_eq_zero.mp horth0).symm
    have hw_K : P_K w.2.1 = w.2.1 := by
      rw [hPX_w] at hw3; exact h_orth_iff w.2.1 hPX_w hw3
    rw [hPX_w, sub_self, add_zero, sub_eq_zero] at hw2
    have he2w : e₂ w.2.1 = 0 := by
      rw [he₂_mem w.2.1 hw_K, ← hPK_comp_PX (L₂ w.2.1), hw2, map_smul, hPK_z₀, smul_zero]
    have hdψ : w.2.1 = 0 := e₂.injective (he2w.trans (map_zero e₂).symm)
    rw [hdψ, map_zero, map_zero, eq_comm, smul_eq_zero] at hw2
    have hdc : w.2.2 = 0 := hw2.resolve_right hz₀_ne
    exact Prod.ext hdφ (Prod.ext hdψ hdc)
  have h_left : ∀ w : H × H × ℝ, S₀ (T₀ w) = w := fun w ↦
    sub_eq_zero.mp (h_inj (S₀ (T₀ w) - w) (by rw [map_sub, h_right, sub_self]))
  let e : (H × H × ℝ) ≃L[ℝ] (H × H × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse T₀ S₀ h_left h_right
  refine ⟨e, rfl, ContinuousLinearMap.opNorm_le_bound S₀ (by positivity) fun y ↦ ?_⟩
  have hy1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have hy2 : ‖y.2.1‖ ≤ ‖y‖ := (norm_fst_le y.2).trans (norm_snd_le y)
  have hy3 : |y.2.2| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le y.2).trans (norm_snd_le y)
  have hinv_le : (‖z₀‖ ^ 2)⁻¹ ≤ c_Z⁻¹ := inv_anti₀ hcZ_pos hcZ
  have hL2z : ‖L₂ z₀‖ ≤ LM * M_Z :=
    (hL₂_norm z₀).trans (mul_le_mul_of_nonneg_left hMZ hLM_pos.le)
  let qy := hilbertAmbientBlockQOp P_K L₂ z₀ y
  have hqy_le : ‖qy‖ ≤ (1 + c_Z⁻¹ * LM * M_Z) * ‖y‖ := by
    dsimp only [qy]; rw [hilbertAmbientBlockQOp_apply]
    refine (norm_proj_le hPK_sym hPK_idem _).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hnz_pos)]
    calc ‖y.2.1‖ + (‖z₀‖ ^ 2)⁻¹ * |y.2.2| * ‖L₂ z₀‖
        ≤ ‖y‖ + c_Z⁻¹ * ‖y‖ * (LM * M_Z) := by gcongr
      _ = (1 + c_Z⁻¹ * LM * M_Z) * ‖y‖ := by ring
  let dψ_y := hilbertAmbientBlockDpsiOp P_X P_K L₂ (e₂.symm : H →L[ℝ] H) z₀ y
  have hdψ_le : ‖dψ_y‖ ≤ Kψ * ‖y‖ := by
    dsimp only [dψ_y]; rw [hilbertAmbientBlockDpsiOp_apply]
    have he2_q : ‖e₂.symm qy‖ ≤ C₂ * ‖qy‖ := (he₂_symm qy (hPK_idem _)).2.2
    have horth_le : ‖y.2.1 - P_X y.2.1‖ ≤ ‖y‖ :=
      (norm_sub_proj_le hPX_sym hPX_idem y.2.1).trans hy2
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hnz_pos)]
    calc ‖(e₂.symm : H →L[ℝ] H) qy‖ + (‖z₀‖ ^ 2)⁻¹ * |y.2.2| * ‖z₀‖ + ‖y.2.1 - P_X y.2.1‖
        ≤ C₂ * ‖qy‖ + c_Z⁻¹ * ‖y‖ * M_Z + ‖y‖ :=
          add_le_add (add_le_add he2_q (by gcongr)) horth_le
      _ ≤ C₂ * ((1 + c_Z⁻¹ * LM * M_Z) * ‖y‖) + c_Z⁻¹ * ‖y‖ * M_Z + ‖y‖ := by gcongr
      _ = Kψ * ‖y‖ := by dsimp only [Kψ]; ring
  have hdc_le :
      ‖(‖z₀‖ ^ 2)⁻¹ * ⟪z₀, P_X (L₂ (P_X dψ_y) - y.2.1)⟫_ℝ‖ ≤
        c_Z⁻¹ * M_Z * (LM * Kψ + 1) * ‖y‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hnz_pos)]
    have hPX_dψ_le : ‖P_X dψ_y‖ ≤ Kψ * ‖y‖ := (norm_proj_le hPX_sym hPX_idem _).trans hdψ_le
    have hL2_dψ : ‖L₂ (P_X dψ_y)‖ ≤ LM * (Kψ * ‖y‖) :=
      (hL₂_norm _).trans (mul_le_mul_of_nonneg_left hPX_dψ_le hLM_pos.le)
    have hsub_le : ‖P_X (L₂ (P_X dψ_y) - y.2.1)‖ ≤ (LM * Kψ + 1) * ‖y‖ := by
      refine (norm_proj_le hPX_sym hPX_idem _).trans ((norm_sub_le _ _).trans ?_)
      calc ‖L₂ (P_X dψ_y)‖ + ‖y.2.1‖ ≤ LM * (Kψ * ‖y‖) + ‖y‖ := add_le_add hL2_dψ hy2
        _ = (LM * Kψ + 1) * ‖y‖ := by ring
    have hcs : |⟪z₀, P_X (L₂ (P_X dψ_y) - y.2.1)⟫_ℝ| ≤ M_Z * (LM * Kψ + 1) * ‖y‖ := by
      calc |⟪z₀, P_X (L₂ (P_X dψ_y) - y.2.1)⟫_ℝ|
          ≤ ‖z₀‖ * ‖P_X (L₂ (P_X dψ_y) - y.2.1)‖ := abs_real_inner_le_norm _ _
        _ ≤ M_Z * ((LM * Kψ + 1) * ‖y‖) := mul_le_mul hMZ hsub_le (norm_nonneg _) hMZ_pos.le
        _ = M_Z * (LM * Kψ + 1) * ‖y‖ := by ring
    calc (‖z₀‖ ^ 2)⁻¹ * |⟪z₀, P_X (L₂ (P_X dψ_y) - y.2.1)⟫_ℝ|
        ≤ c_Z⁻¹ * (M_Z * (LM * Kψ + 1) * ‖y‖) := by gcongr
      _ = c_Z⁻¹ * M_Z * (LM * Kψ + 1) * ‖y‖ := by ring
  have hdφ_le : ‖e₁.symm y.1‖ ≤ C₁' * ‖y‖ :=
    (he₁ y.1).trans (mul_le_mul_of_nonneg_left hy1 hC₁'.le)
  have hKψ_nn : 0 ≤ Kψ := by dsimp only [Kψ]; positivity
  have hdc_nn : 0 ≤ c_Z⁻¹ * M_Z * (LM * Kψ + 1) := by positivity
  have hCT1 : C₁' ≤ C_T := by dsimp only [C_T]; linarith
  have hCT2 : Kψ ≤ C_T := by dsimp only [C_T]; linarith
  have hCT3 : c_Z⁻¹ * M_Z * (LM * Kψ + 1) ≤ C_T := by dsimp only [C_T]; linarith
  dsimp only [S₀]; rw [hilbertAmbientBlockInvOp_apply]
  exact norm_prod_le_iff.mpr
    ⟨hdφ_le.trans (mul_le_mul_of_nonneg_right hCT1 (norm_nonneg y)),
      norm_prod_le_iff.mpr
        ⟨hdψ_le.trans (mul_le_mul_of_nonneg_right hCT2 (norm_nonneg y)),
          hdc_le.trans (mul_le_mul_of_nonneg_right hCT3 (norm_nonneg y))⟩⟩

/-! ### 3. Abstract Contracting Fixed Point and `C¹` Implicit Function Theorem -/

/-- Contracting Banach fixed-point solver for projected Lyapunov–Schmidt systems on `H × H`. -/
theorem hilbert_lyapunov_schmidt_fixedPoint [CompleteSpace H]
    {P_Y P_X P_K L₁ L₂ : H →L[ℝ] H}
    (hPK_idem : ∀ u : H, P_K (P_K u) = P_K u)
    (hPK_sym : ∀ u v : H, ⟪P_K u, v⟫_ℝ = ⟪u, P_K v⟫_ℝ)
    (hPK_le_PX : ∀ u : H, P_K u = u → P_X u = u)
    (e₁ : H ≃L[ℝ] H) (he₁_mem : ∀ u : H, P_Y u = u → e₁ u = L₁ u)
    {C_L : ℝ} (hCL : 0 < C_L)
    (he₁_symm : ∀ y : H, P_Y y = y → P_Y (e₁.symm y) = e₁.symm y ∧ ‖e₁.symm y‖ ≤ C_L * ‖y‖)
    (e₂ : H ≃L[ℝ] H) (he₂_mem : ∀ u : H, P_K u = u → e₂ u = P_K (L₂ u))
    (he₂_symm : ∀ q : H, P_K q = q → P_K (e₂.symm q) = e₂.symm q ∧ ‖e₂.symm q‖ ≤ C_L * ‖q‖)
    {E₁ E₂ : H} (hE₁_mem : P_Y E₁ = E₁)
    {R_scale : ℝ} (hR_pos : 0 < R_scale)
    {C_E : ℝ} (hCE : 0 < C_E) (hE_bd : ‖E₁‖ + ‖E₂‖ ≤ C_E * R_scale)
    {N₁ N₂ : H → H → H} (hN₁_zero : N₁ 0 0 = 0) (hN₂_zero : N₂ 0 0 = 0)
    (hN₁_mem : ∀ {φ ψ : H}, P_Y φ = φ → P_X ψ = ψ → P_Y (N₁ φ ψ) = N₁ φ ψ)
    {lipN : ℝ} (_hlip_pos : 0 ≤ lipN) (hc1 : 2 * C_L * lipN ≤ 1 / 2)
    (hN_bd : ∀ {φ₁ ψ₁ φ₂ ψ₂ : H},
      ‖φ₁‖ + ‖ψ₁‖ ≤ 2 * (4 * C_L * C_E) * R_scale →
      ‖φ₂‖ + ‖ψ₂‖ ≤ 2 * (4 * C_L * C_E) * R_scale →
      ‖N₁ φ₁ ψ₁ - N₁ φ₂ ψ₂‖ + ‖N₂ φ₁ ψ₁ - N₂ φ₂ ψ₂‖ ≤
        lipN * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖)) :
    let C := 4 * C_L * C_E
    ∃ p : H × H,
      P_Y p.1 = p.1 ∧ P_K p.2 = p.2 ∧
      ‖p.1‖ + ‖p.2‖ ≤ C * R_scale ∧
      L₁ p.1 = E₁ + N₁ p.1 p.2 ∧
      P_K (L₂ p.2) = P_K (E₂ + N₂ p.1 p.2) ∧
      ∀ q : H × H,
        P_Y q.1 = q.1 → P_K q.2 = q.2 →
        ‖q.1‖ + ‖q.2‖ ≤ 2 * C * R_scale →
        L₁ q.1 = E₁ + N₁ q.1 q.2 →
        P_K (L₂ q.2) = P_K (E₂ + N₂ q.1 q.2) →
        q = p := by
  let C : ℝ := 4 * C_L * C_E
  let R₁ : ℝ := C * R_scale
  let R₂ : ℝ := 2 * C * R_scale
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁, C]; positivity
  let f : H × H → H × H := fun p ↦
    (e₁.symm (E₁ + N₁ p.1 p.2), e₂.symm (P_K (E₂ + N₂ p.1 p.2)))
  have hf_lip : ∀ p₁ p₂ : H × H,
      P_Y p₁.1 = p₁.1 → P_K p₁.2 = p₁.2 → ‖p₁.1‖ + ‖p₁.2‖ ≤ R₂ →
      P_Y p₂.1 = p₂.1 → P_K p₂.2 = p₂.2 → ‖p₂.1‖ + ‖p₂.2‖ ≤ R₂ →
      ‖f p₁ - f p₂‖ ≤ (1 / 2 : ℝ) * ‖p₁ - p₂‖ ∧
      ‖(f p₁).1 - (f p₂).1‖ + ‖(f p₁).2 - (f p₂).2‖ ≤
        (1 / 4 : ℝ) * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖) :=
    fun p₁ p₂ hp1_Y hp1_K hp₁ hp2_Y hp2_K hp₂ ↦ by
    have hN := hN_bd hp₁ hp₂
    have hy_sub : P_Y ((E₁ + N₁ p₁.1 p₁.2) - (E₁ + N₁ p₂.1 p₂.2)) =
        (E₁ + N₁ p₁.1 p₁.2) - (E₁ + N₁ p₂.1 p₂.2) := by
      rw [map_sub, map_add, map_add, hE₁_mem, hN₁_mem hp1_Y (hPK_le_PX _ hp1_K),
        hN₁_mem hp2_Y (hPK_le_PX _ hp2_K)]
    have h1 : ‖(f p₁).1 - (f p₂).1‖ ≤ C_L * ‖N₁ p₁.1 p₁.2 - N₁ p₂.1 p₂.2‖ := by
      dsimp only [f]; rw [← e₁.symm.map_sub]
      refine (he₁_symm _ hy_sub).2.trans ?_
      rw [add_sub_add_left_eq_sub]
    have h2 : ‖(f p₁).2 - (f p₂).2‖ ≤ C_L * ‖N₂ p₁.1 p₁.2 - N₂ p₂.1 p₂.2‖ := by
      dsimp only [f]; rw [← e₂.symm.map_sub, ← P_K.map_sub]
      refine (he₂_symm _ (hPK_idem _)).2.trans ?_
      rw [add_sub_add_left_eq_sub]
      exact mul_le_mul_of_nonneg_left (norm_proj_le hPK_sym hPK_idem _) hCL.le
    have hsum : ‖(f p₁).1 - (f p₂).1‖ + ‖(f p₁).2 - (f p₂).2‖ ≤
        (C_L * lipN) * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖) :=
      (add_le_add h1 h2).trans ((mul_add _ _ _).symm.trans_le
        ((mul_le_mul_of_nonneg_left hN hCL.le).trans_eq (by ring)))
    have h_quarter : ‖(f p₁).1 - (f p₂).1‖ + ‖(f p₁).2 - (f p₂).2‖ ≤
        (1 / 4 : ℝ) * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖) :=
      hsum.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hd_prod : ‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖ ≤ 2 * ‖p₁ - p₂‖ := by
      have ha1 : ‖(p₁ - p₂).1‖ ≤ ‖p₁ - p₂‖ := norm_fst_le _
      have ha2 : ‖(p₁ - p₂).2‖ ≤ ‖p₁ - p₂‖ := norm_snd_le _
      rw [Prod.fst_sub] at ha1; rw [Prod.snd_sub] at ha2; linarith
    have h_half : ‖f p₁ - f p₂‖ ≤ (1 / 2 : ℝ) * ‖p₁ - p₂‖ :=
      norm_prod_le_iff.mpr
        ⟨(le_add_of_nonneg_right (norm_nonneg ((f p₁).2 - (f p₂).2))).trans
          (h_quarter.trans (by linarith)),
          (le_add_of_nonneg_left (norm_nonneg ((f p₁).1 - (f p₂).1))).trans
            (h_quarter.trans (by linarith))⟩
    exact ⟨h_half, h_quarter⟩
  let S₁ : Set (H × H) := {p | P_Y p.1 = p.1 ∧ P_K p.2 = p.2 ∧ ‖p.1‖ + ‖p.2‖ ≤ R₁}
  have hS₁_closed : IsClosed S₁ :=
    (isClosed_eq (P_Y.continuous.comp continuous_fst) continuous_fst).inter
      ((isClosed_eq (P_K.continuous.comp continuous_snd) continuous_snd).inter
        (isClosed_le (continuous_fst.norm.add continuous_snd.norm) continuous_const))
  have hf0 : ‖(f 0).1‖ + ‖(f 0).2‖ ≤ (1 / 4 : ℝ) * R₁ := by
    have h1 : ‖(f 0).1‖ ≤ C_L * ‖E₁‖ := by
      dsimp only [f, Prod.fst_zero, Prod.snd_zero]; rw [hN₁_zero, add_zero]
      exact (he₁_symm E₁ hE₁_mem).2
    have h2 : ‖(f 0).2‖ ≤ C_L * ‖E₂‖ := by
      dsimp only [f, Prod.fst_zero, Prod.snd_zero]; rw [hN₂_zero, add_zero]
      exact (he₂_symm (P_K E₂) (hPK_idem _)).2.trans
        (mul_le_mul_of_nonneg_left (norm_proj_le hPK_sym hPK_idem E₂) hCL.le)
    calc ‖(f 0).1‖ + ‖(f 0).2‖ ≤ C_L * (‖E₁‖ + ‖E₂‖) := by linarith
      _ ≤ C_L * (C_E * R_scale) := mul_le_mul_of_nonneg_left hE_bd hCL.le
      _ = (1 / 4 : ℝ) * R₁ := by dsimp only [R₁, C]; ring
  have hS₁_maps : MapsTo f S₁ S₁ := fun p hp ↦ by
    obtain ⟨hp1_eq, hp2_eq, hp_norm⟩ := hp
    have hf1_Y : P_Y (f p).1 = (f p).1 := by
      refine (he₁_symm _ ?_).1
      rw [map_add, hE₁_mem, hN₁_mem hp1_eq (hPK_le_PX _ hp2_eq)]
    have hf2_K : P_K (f p).2 = (f p).2 := (he₂_symm _ (hPK_idem _)).1
    have hp2_bd : ‖p.1‖ + ‖p.2‖ ≤ R₂ := by dsimp only [R₂, R₁] at hp_norm ⊢; linarith
    have h02_bd : ‖(0 : H × H).1‖ + ‖(0 : H × H).2‖ ≤ R₂ := by simp; linarith
    have hdiff := (hf_lip p 0 hp1_eq hp2_eq hp2_bd (map_zero P_Y) (map_zero P_K) h02_bd).2
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hdiff
    have htri1 := norm_le_insert' (f p).1 (f 0).1
    have htri2 := norm_le_insert' (f p).2 (f 0).2
    exact ⟨hf1_Y, hf2_K, by linarith⟩
  have h_contr : ContractingWith (1 / 2 : ℝ≥0) (hS₁_maps.restrict f S₁ S₁) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
    change dist (f p₁.1) (f p₂.1) ≤ (1 / 2 : ℝ) * dist p₁.1 p₂.1
    rw [dist_eq_norm, dist_eq_norm]
    obtain ⟨h1Y, h1K, h1N⟩ := p₁.2
    obtain ⟨h2Y, h2K, h2N⟩ := p₂.2
    exact (hf_lip p₁.1 p₂.1 h1Y h1K (by dsimp only [R₂, R₁] at h1N ⊢; linarith)
      h2Y h2K (by dsimp only [R₂, R₁] at h2N ⊢; linarith)).1
  have h0_mem : (0 : H × H) ∈ S₁ := by simp [S₁, hR₁_pos.le]
  obtain ⟨p, hp_mem, hp_fix, _, _⟩ :=
    h_contr.exists_fixedPoint' hS₁_closed.isComplete hS₁_maps h0_mem (edist_ne_top _ _)
  obtain ⟨hp1_Y, hp2_K, hp_bd⟩ := hp_mem
  have hfp_iff : ∀ q : H × H, P_Y q.1 = q.1 → P_K q.2 = q.2 →
      (f q = q ↔ L₁ q.1 = E₁ + N₁ q.1 q.2 ∧ P_K (L₂ q.2) = P_K (E₂ + N₂ q.1 q.2)) :=
    fun q hq1_Y hq2_K ↦ by
    rw [Prod.ext_iff]
    constructor
    · rintro ⟨hq1, hq2⟩
      have h1 := congrArg e₁ hq1; rw [e₁.apply_symm_apply, he₁_mem q.1 hq1_Y] at h1
      have h2 := congrArg e₂ hq2; rw [e₂.apply_symm_apply, he₂_mem q.2 hq2_K] at h2
      exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨h1, h2⟩
      refine ⟨e₁.injective ?_, e₂.injective ?_⟩
      · rw [e₁.apply_symm_apply, he₁_mem q.1 hq1_Y, h1]
      · rw [e₂.apply_symm_apply, he₂_mem q.2 hq2_K, h2]
  obtain ⟨hp_eq1, hp_eq2⟩ := (hfp_iff p hp1_Y hp2_K).mp hp_fix
  refine ⟨p, hp1_Y, hp2_K, hp_bd, hp_eq1, hp_eq2, fun q hq1_Y hq2_K hq_R₂ hq1 hq2 ↦ ?_⟩
  have hfq : f q = q := (hfp_iff q hq1_Y hq2_K).mpr ⟨hq1, hq2⟩
  have hp_R₂ : ‖p.1‖ + ‖p.2‖ ≤ R₂ := by dsimp only [R₂, R₁] at hp_bd ⊢; linarith
  have hdist : ‖q - p‖ ≤ (1 / 2 : ℝ) * ‖q - p‖ := by
    calc ‖q - p‖ = ‖f q - f p‖ := by rw [hfq, hp_fix]
      _ ≤ (1 / 2 : ℝ) * ‖q - p‖ := (hf_lip q p hq1_Y hq2_K hq_R₂ hp1_Y hp2_K hp_R₂).1
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (q - p)])
    (norm_nonneg _)))

private def hilbertLsNonlinearMap (P_Y P_X : H →L[ℝ] H) (Z : ℝ → H)
    (F : ℝ × (H × H) → H × H) (tw : ℝ × (H × H × ℝ)) : H × H × ℝ :=
  let fval := F (tw.1, (P_Y tw.2.1, P_X tw.2.2.1))
  let z := P_X (Z tw.1)
  (P_Y fval.1 + (tw.2.1 - P_Y tw.2.1),
    (P_X fval.2 + (tw.2.2.1 - P_X tw.2.2.1)) - tw.2.2.2 • z,
    ⟪z, P_X tw.2.2.1⟫_ℝ)

private lemma hilbertLsNonlinearMap_contDiffAt (P_Y P_X : H →L[ℝ] H) {Z : ℝ → H}
    {t₀ T_dom : ℝ} (ht₀ : 0 < t₀) (ht₀_dom : t₀ < T_dom)
    (hZ_smooth : ContDiffOn ℝ 1 Z (Ioo 0 T_dom))
    {F : ℝ × (H × H) → H × H}
    (hF_smooth : ContDiffOn ℝ 1 F (Ioo 0 T_dom ×ˢ Set.univ))
    (w₀ : H × H × ℝ) :
    ContDiffAt ℝ 1 (hilbertLsNonlinearMap P_Y P_X Z F) (t₀, w₀) := by
  let W := H × H × ℝ
  have hφ_proj : ContDiffAt ℝ 1 (fun tw : ℝ × W ↦ tw.2.1) (t₀, w₀) :=
    ((ContinuousLinearMap.fst ℝ H (H × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ W)).contDiff.contDiffAt
  have hψ_proj : ContDiffAt ℝ 1 (fun tw : ℝ × W ↦ tw.2.2.1) (t₀, w₀) :=
    ((ContinuousLinearMap.fst ℝ H ℝ).comp
      ((ContinuousLinearMap.snd ℝ H (H × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ W))).contDiff.contDiffAt
  have hc_proj : ContDiffAt ℝ 1 (fun tw : ℝ × W ↦ tw.2.2.2) (t₀, w₀) :=
    ((ContinuousLinearMap.snd ℝ H ℝ).comp
      ((ContinuousLinearMap.snd ℝ H (H × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ W))).contDiff.contDiffAt
  have hPY_φ : ContDiffAt ℝ 1 (fun tw : ℝ × W ↦ P_Y tw.2.1) (t₀, w₀) :=
    P_Y.contDiff.contDiffAt.comp (t₀, w₀) hφ_proj
  have hPX_ψ : ContDiffAt ℝ 1 (fun tw : ℝ × W ↦ P_X tw.2.2.1) (t₀, w₀) :=
    P_X.contDiff.contDiffAt.comp (t₀, w₀) hψ_proj
  have hz_base : ContDiffAt ℝ 1 (fun tw : ℝ × W ↦ Z tw.1) (t₀, w₀) :=
    (hZ_smooth.contDiffAt (isOpen_Ioo.mem_nhds ⟨ht₀, ht₀_dom⟩)).comp (t₀, w₀) contDiffAt_fst
  have hz_smooth : ContDiffAt ℝ 1 (fun tw : ℝ × W ↦ P_X (Z tw.1)) (t₀, w₀) :=
    P_X.contDiff.contDiffAt.comp (t₀, w₀) hz_base
  have hf_at : ContDiffAt ℝ 1
      (fun tw : ℝ × W ↦ F (tw.1, (P_Y tw.2.1, P_X tw.2.2.1))) (t₀, w₀) := by
    have harg : ContDiffAt ℝ 1 (fun tw : ℝ × W ↦ (tw.1, (P_Y tw.2.1, P_X tw.2.2.1))) (t₀, w₀) :=
      contDiffAt_fst.prodMk (hPY_φ.prodMk hPX_ψ)
    have hF_pt : ContDiffAt ℝ 1 F (t₀, (P_Y w₀.1, P_X w₀.2.1)) :=
      hF_smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨ht₀, ht₀_dom⟩, trivial⟩)
    exact hF_pt.comp (t₀, w₀) harg
  have hc1 : ContDiffAt ℝ 1
      (fun tw : ℝ × W ↦ P_Y (F (tw.1, (P_Y tw.2.1, P_X tw.2.2.1))).1 +
        (tw.2.1 - P_Y tw.2.1)) (t₀, w₀) :=
    (P_Y.contDiff.contDiffAt.comp _ (contDiffAt_fst.comp _ hf_at)).add (hφ_proj.sub hPY_φ)
  have hc2 : ContDiffAt ℝ 1
      (fun tw : ℝ × W ↦
        (P_X (F (tw.1, (P_Y tw.2.1, P_X tw.2.2.1))).2 +
          (tw.2.2.1 - P_X tw.2.2.1)) - tw.2.2.2 • P_X (Z tw.1)) (t₀, w₀) :=
    ((P_X.contDiff.contDiffAt.comp _ (contDiffAt_snd.comp _ hf_at)).add
      (hψ_proj.sub hPX_ψ)).sub (hc_proj.smul hz_smooth)
  have hc3 : ContDiffAt ℝ 1
      (fun tw : ℝ × W ↦ ⟪P_X (Z tw.1), P_X tw.2.2.1⟫_ℝ) (t₀, w₀) :=
    (innerSL ℝ (E := H)).isBoundedBilinearMap.contDiff.contDiffAt.comp (t₀, w₀)
      (hz_smooth.prodMk hPX_ψ)
  exact hc1.prodMk (hc2.prodMk hc3)

/-- `C¹` implicit-function regularity at `t₀ ∈ Ioo a_ext b_ext` for parameter-dependent
projected Lyapunov–Schmidt solutions. -/
theorem hilbert_lyapunov_schmidt_implicit_c1 [CompleteSpace H]
    {P_Y P_X L₁ : H →L[ℝ] H}
    (hPY_sym : ∀ u v : H, ⟪P_Y u, v⟫_ℝ = ⟪u, P_Y v⟫_ℝ)
    (hPY_idem : ∀ u : H, P_Y (P_Y u) = P_Y u)
    (hPX_sym : ∀ u v : H, ⟪P_X u, v⟫_ℝ = ⟪u, P_X v⟫_ℝ)
    (hPX_idem : ∀ u : H, P_X (P_X u) = P_X u)
    {a_ext b_ext t₀ T_dom : ℝ} (ha_pos : 0 < a_ext) (hb_dom : b_ext < T_dom)
    (ht₀_Ioo : t₀ ∈ Ioo a_ext b_ext)
    (hL1Y_mem : ∀ φ : H, P_Y φ = φ → P_Y (L₁ φ) = L₁ φ)
    (L₂ P_K : ℝ → H →L[ℝ] H) (Z : ℝ → H)
    (hZ_smooth : ContDiffOn ℝ 1 Z (Ioo 0 T_dom))
    (hL₂_sym : ∀ s ∈ Icc a_ext b_ext, ∀ u v : H, ⟪L₂ s u, v⟫_ℝ = ⟪u, L₂ s v⟫_ℝ)
    (hL₂_X : ∀ s ∈ Icc a_ext b_ext, ∀ u : H, P_X u = u → P_X (L₂ s u) = L₂ s u)
    {LM : ℝ} (hLM_pos : 0 < LM)
    (hL₂_norm : ∀ s ∈ Icc a_ext b_ext, ∀ u : H, ‖L₂ s u‖ ≤ LM * ‖u‖)
    (hPK_sym : ∀ s ∈ Icc a_ext b_ext, ∀ u v : H, ⟪P_K s u, v⟫_ℝ = ⟪u, P_K s v⟫_ℝ)
    (hPK_idem : ∀ s ∈ Icc a_ext b_ext, ∀ u : H, P_K s (P_K s u) = P_K s u)
    (hPK_le_PX : ∀ s ∈ Icc a_ext b_ext, ∀ u : H, P_K s u = u → P_X u = u)
    (hPK_comp_PX : ∀ s ∈ Icc a_ext b_ext, ∀ u : H, P_K s (P_X u) = P_K s u)
    (hPK_z : ∀ s ∈ Icc a_ext b_ext, P_K s (P_X (Z s)) = 0)
    (hK_orth_z : ∀ s ∈ Icc a_ext b_ext, ∀ u : H, P_K s u = u → ⟪P_X (Z s), u⟫_ℝ = 0)
    (h_orth_iff : ∀ s ∈ Icc a_ext b_ext, ∀ u : H,
      P_X u = u → ⟪P_X (Z s), u⟫_ℝ = 0 → P_K s u = u)
    (h_span_z : ∀ s ∈ Icc a_ext b_ext, ∀ v : H, P_X v = v → P_K s v = 0 →
      v = ((‖P_X (Z s)‖ ^ 2)⁻¹ * ⟪P_X (Z s), v⟫_ℝ) • P_X (Z s))
    (e₁ : H ≃L[ℝ] H) (he₁_all : ∀ u : H, e₁ u = P_Y (L₁ (P_Y u)) + (u - P_Y u))
    {C₁' : ℝ} (hC₁' : 0 < C₁') (he₁_symm : ∀ y : H, ‖e₁.symm y‖ ≤ C₁' * ‖y‖)
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hbd₂ : ∀ s ∈ Icc a_ext b_ext, ∀ u : H, P_K s u = u → ‖u‖ ≤ C₂ * ‖P_K s (L₂ s u)‖)
    {c_Z M_Z R₁ lipN : ℝ} (hcZ_pos : 0 < c_Z) (hMZ_pos : 0 < M_Z) (hR₁_pos : 0 < R₁)
    (hlip_nn : 0 ≤ lipN)
    (hZ_ge : ∀ s ∈ Icc a_ext b_ext, c_Z ≤ ‖P_X (Z s)‖ ^ 2)
    (hZ_le : ∀ s ∈ Icc a_ext b_ext, ‖P_X (Z s)‖ ≤ M_Z)
    (hc2 : (C₁' + (C₂ * (1 + c_Z⁻¹ * LM * M_Z) + c_Z⁻¹ * M_Z + 1) +
        c_Z⁻¹ * M_Z * (LM * (C₂ * (1 + c_Z⁻¹ * LM * M_Z) + c_Z⁻¹ * M_Z + 1) + 1)) *
        (2 * lipN) < 1 / 2)
    (E₁ E₂ : ℝ → H)
    (hE₁_mem : ∀ s ∈ Icc a_ext b_ext, P_Y (E₁ s) = E₁ s)
    (hE₂_mem : ∀ s ∈ Icc a_ext b_ext, P_X (E₂ s) = E₂ s)
    (N₁ N₂ : ℝ → H → H → H)
    (hN₁_mem : ∀ s ∈ Icc a_ext b_ext, ∀ {φ ψ : H},
      P_Y φ = φ → P_X ψ = ψ → P_Y (N₁ s φ ψ) = N₁ s φ ψ)
    (hN₂_mem : ∀ s ∈ Icc a_ext b_ext, ∀ {φ ψ : H},
      P_Y φ = φ → P_X ψ = ψ → P_X (N₂ s φ ψ) = N₂ s φ ψ)
    (hN_bd : ∀ s ∈ Icc a_ext b_ext, ∀ {φ₁ ψ₁ φ₂ ψ₂ : H},
      ‖φ₁‖ + ‖ψ₁‖ ≤ 2 * R₁ → ‖φ₂‖ + ‖ψ₂‖ ≤ 2 * R₁ →
      ‖N₁ s φ₁ ψ₁ - N₁ s φ₂ ψ₂‖ + ‖N₂ s φ₁ ψ₁ - N₂ s φ₂ ψ₂‖ ≤
        lipN * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖))
    (F : ℝ × (H × H) → H × H)
    (hF_smooth : ContDiffOn ℝ 1 F (Ioo 0 T_dom ×ˢ Set.univ))
    (hF_eq : ∀ s ∈ Icc a_ext b_ext, ∀ φ ψ : H, F (s, (φ, ψ)) =
      (L₁ φ - E₁ s - N₁ s φ ψ, L₂ s ψ - E₂ s - N₂ s φ ψ))
    (φSol ψSol : ℝ → H) (cSol : ℝ → ℝ)
    (h_sol_ext : ∀ s ∈ Icc a_ext b_ext,
      P_Y (φSol s) = φSol s ∧ P_K s (ψSol s) = ψSol s ∧
      ‖φSol s‖ + ‖ψSol s‖ ≤ R₁ ∧
      L₁ (φSol s) = E₁ s + N₁ s (φSol s) (ψSol s) ∧
      L₂ s (ψSol s) - E₂ s - N₂ s (φSol s) (ψSol s) = cSol s • P_X (Z s) ∧
      ∀ φ' ψ' : H,
        P_Y φ' = φ' → P_K s ψ' = ψ' → ‖φ'‖ + ‖ψ'‖ ≤ 2 * R₁ →
        L₁ φ' = E₁ s + N₁ s φ' ψ' →
        P_K s (L₂ s ψ') = P_K s (E₂ s + N₂ s φ' ψ') →
        φ' = φSol s ∧ ψ' = ψSol s) :
    ContDiffAt ℝ 1 (fun s ↦ (φSol s, ψSol s)) t₀ ∧ ContDiffAt ℝ 1 cSol t₀ := by
  have ht₀_Icc : t₀ ∈ Icc a_ext b_ext := ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩
  have ht₀_pos : 0 < t₀ := ha_pos.trans ht₀_Ioo.1
  have ht₀_lt_dom : t₀ < T_dom := ht₀_Ioo.2.trans hb_dom
  let W := H × H × ℝ
  obtain ⟨hφ0_Y, hψ0_K, hbd0, heq1_0, hmult_0, _⟩ := h_sol_ext t₀ ht₀_Icc
  let w₀ : W := (φSol t₀, ψSol t₀, cSol t₀)
  have hΦ_smooth : ContDiffAt ℝ 1 (hilbertLsNonlinearMap P_Y P_X Z F) (t₀, w₀) :=
    hilbertLsNonlinearMap_contDiffAt P_Y P_X ht₀_pos ht₀_lt_dom hZ_smooth hF_smooth w₀
  have hΦ_eval : ∀ {s : ℝ} (hs_mem : s ∈ Icc a_ext b_ext) (w : W),
      (hilbertLsNonlinearMap P_Y P_X Z F (s, w)).1 =
        (P_Y (L₁ (P_Y w.1)) + (w.1 - P_Y w.1)) - (E₁ s + N₁ s (P_Y w.1) (P_X w.2.1)) ∧
      (hilbertLsNonlinearMap P_Y P_X Z F (s, w)).2.1 =
        (P_X (L₂ s (P_X w.2.1) - E₂ s - N₂ s (P_Y w.1) (P_X w.2.1)) +
          (w.2.1 - P_X w.2.1)) - w.2.2 • P_X (Z s) ∧
      P_X (L₂ s (P_X w.2.1) - E₂ s - N₂ s (P_Y w.1) (P_X w.2.1)) =
        P_X (L₂ s (P_X w.2.1)) - E₂ s - N₂ s (P_Y w.1) (P_X w.2.1) ∧
      (hilbertLsNonlinearMap P_Y P_X Z F (s, w)).2.2 = ⟪P_X (Z s), P_X w.2.1⟫_ℝ :=
    fun {s} hs_mem w ↦ by
    have hfeq := hF_eq s hs_mem (P_Y w.1) (P_X w.2.1)
    have h1 : (hilbertLsNonlinearMap P_Y P_X Z F (s, w)).1 =
        P_Y (L₁ (P_Y w.1) - E₁ s - N₁ s (P_Y w.1) (P_X w.2.1)) + (w.1 - P_Y w.1) := by
      dsimp only [hilbertLsNonlinearMap]; rw [hfeq]
    have h2 : (hilbertLsNonlinearMap P_Y P_X Z F (s, w)).2.1 =
        (P_X (L₂ s (P_X w.2.1) - E₂ s - N₂ s (P_Y w.1) (P_X w.2.1)) +
          (w.2.1 - P_X w.2.1)) - w.2.2 • P_X (Z s) := by
      dsimp only [hilbertLsNonlinearMap]; rw [hfeq]
    refine ⟨?_, h2, ?_, rfl⟩
    · rw [h1, map_sub, map_sub, hE₁_mem s hs_mem,
        hN₁_mem s hs_mem (hPY_idem _) (hPX_idem _)]; abel
    · rw [map_sub, map_sub, hE₂_mem s hs_mem, hN₂_mem s hs_mem (hPY_idem _) (hPX_idem _)]
  have hΦ_zero : hilbertLsNonlinearMap P_Y P_X Z F (t₀, w₀) = 0 := by
    obtain ⟨hc1, hc2', _, hc3⟩ := hΦ_eval ht₀_Icc w₀
    have hPX0 : P_X (ψSol t₀) = ψSol t₀ := hPK_le_PX t₀ ht₀_Icc _ hψ0_K
    change hilbertLsNonlinearMap P_Y P_X Z F (t₀, w₀) = ((0 : H), (0 : H), (0 : ℝ))
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [hc1]; dsimp only [w₀]
      rw [hφ0_Y, hPX0, sub_self, add_zero, hL1Y_mem _ hφ0_Y, heq1_0, sub_self]
    · rw [hc2']; dsimp only [w₀]
      rw [hφ0_Y, hPX0, sub_self, add_zero, hmult_0, map_smul, hPX_idem, sub_self]
    · rw [hc3]; dsimp only [w₀]; rw [hPX0]; exact hK_orth_z t₀ ht₀_Icc _ hψ0_K
  let Kψ : ℝ := C₂ * (1 + c_Z⁻¹ * LM * M_Z) + c_Z⁻¹ * M_Z + 1
  let C_T : ℝ := C₁' + Kψ + c_Z⁻¹ * M_Z * (LM * Kψ + 1)
  have hCT_pos : 0 < C_T := by dsimp only [C_T, Kψ]; positivity
  have h_inv :
      (fderiv ℝ (hilbertLsNonlinearMap P_Y P_X Z F) (t₀, w₀) ∘L .inr ℝ ℝ W).IsInvertible := by
    let e₂ := hilbertSubspaceSymmEquiv (hPK_sym t₀ ht₀_Icc) (hPK_idem t₀ ht₀_Icc)
      (hL₂_sym t₀ ht₀_Icc) hC₂ (hbd₂ t₀ ht₀_Icc)
    obtain ⟨he₂_all, _, he₂_sub⟩ :=
      hilbertSubspaceSymmEquiv_props (hPK_sym t₀ ht₀_Icc) (hPK_idem t₀ ht₀_Icc)
        (hL₂_sym t₀ ht₀_Icc) hC₂ (hbd₂ t₀ ht₀_Icc)
    have he₂_mem : ∀ u : H, P_K t₀ u = u → e₂ u = P_K t₀ (L₂ t₀ u) := fun u hu ↦ by
      rw [he₂_all u, hu, sub_self, add_zero]
    let z₀ := P_X (Z t₀)
    obtain ⟨e_blk, he_blk_coe, he_blk_symm⟩ :=
      hilbertAmbientBlockEquiv_exists hPX_sym hPX_idem (hPK_sym t₀ ht₀_Icc) (hPK_idem t₀ ht₀_Icc)
        (hPK_le_PX t₀ ht₀_Icc) (hPK_comp_PX t₀ ht₀_Icc) (hPX_idem (Z t₀)) (hPK_z t₀ ht₀_Icc)
        (hK_orth_z t₀ ht₀_Icc) (h_orth_iff t₀ ht₀_Icc) (h_span_z t₀ ht₀_Icc) hLM_pos
        (hL₂_norm t₀ ht₀_Icc) e₁ hC₁' he₁_symm e₂ he₂_mem hC₂ he₂_sub hcZ_pos hMZ_pos
        (hZ_ge t₀ ht₀_Icc) (hZ_le t₀ ht₀_Icc)
    let R₀ : W → W := fun w ↦ (e_blk : W →L[ℝ] W) w - hilbertLsNonlinearMap P_Y P_X Z F (t₀, w)
    have hR₀_eq : ∀ w : W,
        (R₀ w).1 = E₁ t₀ + N₁ t₀ (P_Y w.1) (P_X w.2.1) ∧
        (R₀ w).2.1 = E₂ t₀ + N₂ t₀ (P_Y w.1) (P_X w.2.1) ∧
        (R₀ w).2.2 = 0 := fun w ↦ by
      obtain ⟨hc1, hc2', hc2_lin, hc3⟩ := hΦ_eval ht₀_Icc w
      have hT : (e_blk : W →L[ℝ] W) w =
          (e₁ w.1, (P_X (L₂ t₀ (P_X w.2.1)) + (w.2.1 - P_X w.2.1)) - w.2.2 • z₀,
            ⟪z₀, P_X w.2.1⟫_ℝ) := by
        rw [he_blk_coe, hilbertAmbientBlockOp_apply]; rfl
      refine ⟨?_, ?_, ?_⟩
      · change ((e_blk : W →L[ℝ] W) w).1 - (hilbertLsNonlinearMap P_Y P_X Z F (t₀, w)).1 = _
        rw [hT]; dsimp only; rw [he₁_all w.1, hc1]; abel
      · change ((e_blk : W →L[ℝ] W) w).2.1 - (hilbertLsNonlinearMap P_Y P_X Z F (t₀, w)).2.1 = _
        rw [hT]; dsimp only [z₀] at hc2' hc2_lin ⊢; rw [hc2', hc2_lin]; abel
      · change ((e_blk : W →L[ℝ] W) w).2.2 - (hilbertLsNonlinearMap P_Y P_X Z F (t₀, w)).2.2 = 0
        rw [hT, hc3]; exact sub_self _
    have hinr : HasFDerivAt (fun w : W ↦ (t₀, w)) (.inr ℝ ℝ W) w₀ := by
      have h0 := (hasFDerivAt_const (𝕜 := ℝ) t₀ w₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) w₀)
      exact h0.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hΦ_w : HasFDerivAt (fun w : W ↦ hilbertLsNonlinearMap P_Y P_X Z F (t₀, w))
        (fderiv ℝ (hilbertLsNonlinearMap P_Y P_X Z F) (t₀, w₀) ∘L .inr ℝ ℝ W) w₀ :=
      (hΦ_smooth.differentiableAt one_ne_zero).hasFDerivAt.comp w₀ hinr
    let D_part := fderiv ℝ (hilbertLsNonlinearMap P_Y P_X Z F) (t₀, w₀) ∘L .inr ℝ ℝ W
    let R₀' := (e_blk : W →L[ℝ] W) - D_part
    have hR₀_fderiv : HasFDerivAt R₀ R₀' w₀ := (e_blk : W →L[ℝ] W).hasFDerivAt.sub hΦ_w
    have hR₀'_norm : ‖R₀'‖ ≤ 2 * lipN := by
      refine opNorm_le_of_hasFDerivAt_of_lipschitz_nhds (r := R₁ / 2)
        (by positivity) (by positivity) hR₀_fderiv fun w hw ↦ ?_
      rw [mem_ball_iff_norm] at hw
      have hw1_le : ‖w.1 - w₀.1‖ ≤ ‖w - w₀‖ := by
        have h := norm_fst_le (w - w₀)
        rwa [Prod.fst_sub] at h
      have hw2_le : ‖w.2.1 - w₀.2.1‖ ≤ ‖w - w₀‖ := by
        have h12 := (norm_fst_le (w - w₀).2).trans (norm_snd_le (w - w₀))
        rwa [Prod.snd_sub, Prod.fst_sub] at h12
      have hPw_sum : ‖P_Y w.1‖ + ‖P_X w.2.1‖ ≤ 2 * R₁ := by
        have hp1 := norm_proj_le hPY_sym hPY_idem w.1
        have hp2 := norm_proj_le hPX_sym hPX_idem w.2.1
        have ht1 := norm_le_insert' w.1 w₀.1
        have ht2 := norm_le_insert' w.2.1 w₀.2.1
        dsimp only [w₀] at ht1 ht2 hw1_le hw2_le ⊢; linarith
      have hPw0_sum : ‖P_Y w₀.1‖ + ‖P_X w₀.2.1‖ ≤ 2 * R₁ := by
        have hp1 := norm_proj_le hPY_sym hPY_idem w₀.1
        have hp2 := norm_proj_le hPX_sym hPX_idem w₀.2.1
        dsimp only [w₀] at hp1 hp2 ⊢; linarith
      have hN := hN_bd t₀ ht₀_Icc hPw_sum hPw0_sum
      obtain ⟨hw_c1, hw_c2, hw_c3⟩ := hR₀_eq w
      obtain ⟨hw0_c1, hw0_c2, hw0_c3⟩ := hR₀_eq w₀
      have hc1_le : ‖(R₀ w - R₀ w₀).1‖ ≤
          ‖N₁ t₀ (P_Y w.1) (P_X w.2.1) - N₁ t₀ (P_Y w₀.1) (P_X w₀.2.1)‖ := by
        rw [Prod.fst_sub, hw_c1, hw0_c1, add_sub_add_left_eq_sub]
      have hc2_le : ‖(R₀ w - R₀ w₀).2.1‖ ≤
          ‖N₂ t₀ (P_Y w.1) (P_X w.2.1) - N₂ t₀ (P_Y w₀.1) (P_X w₀.2.1)‖ := by
        rw [Prod.snd_sub, Prod.fst_sub, hw_c2, hw0_c2, add_sub_add_left_eq_sub]
      have hd_le : ‖P_Y w.1 - P_Y w₀.1‖ + ‖P_X w.2.1 - P_X w₀.2.1‖ ≤ 2 * ‖w - w₀‖ := by
        rw [← P_Y.map_sub, ← P_X.map_sub]
        have hd1 := (norm_proj_le hPY_sym hPY_idem (w.1 - w₀.1)).trans hw1_le
        have hd2 := (norm_proj_le hPX_sym hPX_idem (w.2.1 - w₀.2.1)).trans hw2_le
        linarith
      have hsum_R : ‖(R₀ w - R₀ w₀).1‖ + ‖(R₀ w - R₀ w₀).2.1‖ ≤ (2 * lipN) * ‖w - w₀‖ :=
        (add_le_add hc1_le hc2_le).trans
          (hN.trans ((mul_le_mul_of_nonneg_left hd_le hlip_nn).trans_eq (by ring)))
      refine norm_prod_le_iff.mpr ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hsum_R,
        norm_prod_le_iff.mpr ⟨(le_add_of_nonneg_left (norm_nonneg _)).trans hsum_R, ?_⟩⟩
      rw [Prod.snd_sub, Prod.snd_sub, hw_c3, hw0_c3, sub_self, norm_zero]; positivity
    have h_prod_lt : ‖(e_blk.symm : W →L[ℝ] W)‖ * ‖R₀'‖ < 1 := by
      calc ‖(e_blk.symm : W →L[ℝ] W)‖ * ‖R₀'‖
          ≤ C_T * (2 * lipN) := mul_le_mul he_blk_symm hR₀'_norm (norm_nonneg _) hCT_pos.le
        _ < 1 / 2 := hc2
        _ < 1 := by norm_num
    have hD_eq : D_part = (e_blk : W →L[ℝ] W) - R₀' := by dsimp only [R₀']; abel
    change D_part.IsInvertible
    rw [hD_eq]
    exact isInvertible_sub_of_opNorm_lt_one e_blk R₀' h_prod_lt
  let w_imp : ℝ → W := hΦ_smooth.implicitFunction (𝕜 := ℝ) (n := 1) one_ne_zero h_inv
  have hw_self : w_imp t₀ = w₀ :=
    hΦ_smooth.implicitFunction_apply_self (𝕜 := ℝ) (n := 1) one_ne_zero h_inv
  have hw_c1 : ContDiffAt ℝ 1 w_imp t₀ :=
    hΦ_smooth.contDiffAt_implicitFunction (𝕜 := ℝ) (n := 1) one_ne_zero h_inv
  have hw_eq0 : ∀ᶠ s in 𝓝 t₀, hilbertLsNonlinearMap P_Y P_X Z F (s, w_imp s) = 0 := by
    filter_upwards [hΦ_smooth.eventually_apply_implicitFunction (𝕜 := ℝ) (n := 1)
      one_ne_zero h_inv] with s hs
    rwa [hΦ_zero] at hs
  have hnorm_cont : ContinuousAt (fun s : ℝ ↦ ‖(w_imp s).1‖ + ‖(w_imp s).2.1‖) t₀ := by
    have hw_cont : ContinuousAt w_imp t₀ := hw_c1.continuousAt
    exact (continuous_fst.continuousAt.comp hw_cont).norm.add
      ((continuous_fst.comp continuous_snd).continuousAt.comp hw_cont).norm
  have hnorm_ev : ∀ᶠ s in 𝓝 t₀, ‖(w_imp s).1‖ + ‖(w_imp s).2.1‖ < 2 * R₁ := by
    have h_at_t0 : ‖(w_imp t₀).1‖ + ‖(w_imp t₀).2.1‖ < 2 * R₁ := by
      rw [hw_self]; dsimp only [w₀] at hbd0 ⊢; linarith
    exact hnorm_cont.eventually (isOpen_Iio.mem_nhds h_at_t0)
  have hw_agree : ∀ᶠ s in 𝓝 t₀,
      (w_imp s).1 = φSol s ∧ (w_imp s).2.1 = ψSol s ∧ (w_imp s).2.2 = cSol s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀_Ioo, hw_eq0, hnorm_ev] with s hs_Ioo hs_eq0 hs_bd
    have hs_Icc : s ∈ Icc a_ext b_ext := ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
    obtain ⟨hc1, hc2', hc2_lin, hc3⟩ := hΦ_eval hs_Icc (w_imp s)
    have hs1_raw : (P_Y (L₁ (P_Y (w_imp s).1)) + ((w_imp s).1 - P_Y (w_imp s).1)) -
        (E₁ s + N₁ s (P_Y (w_imp s).1) (P_X (w_imp s).2.1)) = 0 := by
      rw [← hc1, hs_eq0]; rfl
    have hs2_raw :
        (P_X (L₂ s (P_X (w_imp s).2.1) - E₂ s -
          N₂ s (P_Y (w_imp s).1) (P_X (w_imp s).2.1)) + ((w_imp s).2.1 - P_X (w_imp s).2.1)) -
        (w_imp s).2.2 • P_X (Z s) = 0 := by
      rw [← hc2', hs_eq0]; rfl
    have hs3_raw : ⟪P_X (Z s), P_X (w_imp s).2.1⟫_ℝ = 0 := by
      rw [← hc3, hs_eq0]; rfl
    have hPY_s : P_Y (w_imp s).1 = (w_imp s).1 := by
      have hP_s1 := congrArg P_Y hs1_raw
      rw [map_sub, map_add, hPY_idem, map_sub, hPY_idem, sub_self, add_zero,
        map_add, hE₁_mem s hs_Icc, hN₁_mem s hs_Icc (hPY_idem _) (hPX_idem _), map_zero] at hP_s1
      have horth0 : (w_imp s).1 - P_Y (w_imp s).1 = 0 := by
        have hrew : (P_Y (L₁ (P_Y (w_imp s).1)) -
            (E₁ s + N₁ s (P_Y (w_imp s).1) (P_X (w_imp s).2.1))) +
            ((w_imp s).1 - P_Y (w_imp s).1) = 0 := by
          simpa only [sub_add_eq_add_sub] using hs1_raw
        rwa [hP_s1, zero_add] at hrew
      exact (sub_eq_zero.mp horth0).symm
    have hPX_s : P_X (w_imp s).2.1 = (w_imp s).2.1 := by
      have hP_s2 := congrArg P_X hs2_raw
      rw [P_X.map_sub, P_X.map_add, hPX_idem, P_X.map_sub (w_imp s).2.1, hPX_idem, sub_self,
        add_zero, P_X.map_smul, hPX_idem, map_zero] at hP_s2
      have horth0 : (w_imp s).2.1 - P_X (w_imp s).2.1 = 0 := by
        have hrew : (P_X (L₂ s (P_X (w_imp s).2.1) - E₂ s -
            N₂ s (P_Y (w_imp s).1) (P_X (w_imp s).2.1)) -
            (w_imp s).2.2 • P_X (Z s)) + ((w_imp s).2.1 - P_X (w_imp s).2.1) = 0 := by
          simpa only [sub_add_eq_add_sub] using hs2_raw
        rwa [hP_s2, zero_add] at hrew
      exact (sub_eq_zero.mp horth0).symm
    have hPK_s : P_K s (w_imp s).2.1 = (w_imp s).2.1 := by
      rw [hPX_s] at hs3_raw; exact h_orth_iff s hs_Icc _ hPX_s hs3_raw
    have hs1_eq : L₁ (w_imp s).1 = E₁ s + N₁ s (w_imp s).1 (w_imp s).2.1 := by
      rw [hPY_s, hPX_s, sub_self, add_zero, hL1Y_mem _ hPY_s, sub_eq_zero] at hs1_raw
      exact hs1_raw
    have hs2_sub : L₂ s (w_imp s).2.1 - E₂ s - N₂ s (w_imp s).1 (w_imp s).2.1 -
        (w_imp s).2.2 • P_X (Z s) = 0 := by
      rw [hc2_lin, hPY_s, hPX_s, sub_self, add_zero, hL₂_X s hs_Icc _ hPX_s] at hs2_raw
      exact hs2_raw
    have hs2_proj : P_K s (L₂ s (w_imp s).2.1) =
        P_K s (E₂ s + N₂ s (w_imp s).1 (w_imp s).2.1) := by
      have h_eq : L₂ s (w_imp s).2.1 =
          (E₂ s + N₂ s (w_imp s).1 (w_imp s).2.1) + (w_imp s).2.2 • P_X (Z s) := by
        have h1 : L₂ s (w_imp s).2.1 = (L₂ s (w_imp s).2.1 - E₂ s -
            N₂ s (w_imp s).1 (w_imp s).2.1 - (w_imp s).2.2 • P_X (Z s)) +
            ((E₂ s + N₂ s (w_imp s).1 (w_imp s).2.1) + (w_imp s).2.2 • P_X (Z s)) := by abel
        rw [hs2_sub, zero_add] at h1; exact h1
      rw [h_eq, map_add, map_smul, hPK_z s hs_Icc, smul_zero, add_zero]
    obtain ⟨_, _, _, _, hmult_s, huniq_s⟩ := h_sol_ext s hs_Icc
    obtain ⟨hφ_eq_s, hψ_eq_s⟩ :=
      huniq_s (w_imp s).1 (w_imp s).2.1 hPY_s hPK_s hs_bd.le hs1_eq hs2_proj
    have hc_eq_s : (w_imp s).2.2 = cSol s := by
      rw [hφ_eq_s, hψ_eq_s, hmult_s, ← sub_smul] at hs2_sub
      have hnz_s : 0 < ‖P_X (Z s)‖ ^ 2 := hcZ_pos.trans_le (hZ_ge s hs_Icc)
      have hz_ne : P_X (Z s) ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hnz_s; linarith
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hs2_sub).resolve_right hz_ne)).symm
    exact ⟨hφ_eq_s, hψ_eq_s, hc_eq_s⟩
  have h_pair_op : ContDiffAt ℝ 1 (fun s ↦ ((w_imp s).1, (w_imp s).2.1)) t₀ := by
    let p12 : W →L[ℝ] H × H :=
      (ContinuousLinearMap.fst ℝ H (H × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ H (H × ℝ)))
    exact p12.contDiff.contDiffAt.comp t₀ hw_c1
  have h_c_c1 : ContDiffAt ℝ 1 (fun s ↦ (w_imp s).2.2) t₀ :=
    ((ContinuousLinearMap.snd ℝ H ℝ).comp
      (ContinuousLinearMap.snd ℝ H (H × ℝ))).contDiff.contDiffAt.comp t₀ hw_c1
  exact ⟨h_pair_op.congr_of_eventuallyEq
    (hw_agree.mono fun s hs ↦ Prod.ext hs.1.symm hs.2.1.symm),
    h_c_c1.congr_of_eventuallyEq (hw_agree.mono fun s hs ↦ hs.2.2.symm)⟩

end AbstractHilbert

end Papers.arxiv_2411_07951
