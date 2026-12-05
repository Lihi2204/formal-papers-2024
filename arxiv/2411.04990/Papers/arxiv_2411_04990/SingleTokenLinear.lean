module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2411_04990.Defs
public import TauCeti.Analysis.Normed.Module.Complexification
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapAreaExact
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Linear Flow Representation, Spherical Distance, and Complexification API

Foundational linear-algebraic and geometric infrastructure for single-token causal self-attention
dynamics (`arXiv:2411.04990v1`, Section 3):
- First-token specialization (`causalAttentionZ_zero`, `causalAttentionField_zero`,
  `hasDerivAt_zero_of_isCausalAttentionSolution`).
- Intrinsic spherical geodesic distance `sphereSubspaceDist` and chordal comparison bounds.
- Exponential representation `single_token_ode_eq_normalize_exp` for projected linear ODE flows.
- Complexification conjugation symmetry, proper-subspace uniform spherical nullity, and Jordan /
  generalized-eigenspace bridge lemmas between `complexEndo V` and `(matrixToCLM V).complexify`.
-/

public section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators InnerProductSpace Matrix TensorProduct

/-! ### First-Token Specialization -/

section FirstToken

/-- For `0 < n`, the causal normalizing denominator at token `0` reduces to the single
self-interaction weight `exp (β * ⟪Q (x 0), K (x 0)⟫)`. -/
theorem causalAttentionZ_zero {d n : ℕ} (hn : 0 < n) (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    causalAttentionZ β Q K x ⟨0, hn⟩ =
      Real.exp (β * ⟪matrixToCLM Q (x ⟨0, hn⟩), matrixToCLM K (x ⟨0, hn⟩)⟫_ℝ) := by
  have hIic : Finset.Iic (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  rw [causalAttentionZ_def, hIic, Finset.sum_singleton]

/-- For `0 < n`, the causal self-attention vector field at token `0` decouples from later tokens
and equals `tangentProj (x 0) (matrixToCLM V (x 0))`. -/
theorem causalAttentionField_zero {d n : ℕ} (hn : 0 < n) (β : ℝ)
    (Q K V : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    causalAttentionField β Q K V x ⟨0, hn⟩ =
      tangentProj (x ⟨0, hn⟩) (matrixToCLM V (x ⟨0, hn⟩)) := by
  have hIic : Finset.Iic (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  rw [causalAttentionField_def, causalAttentionZ_zero hn, hIic, Finset.sum_singleton, smul_smul,
    inv_mul_cancel₀ (Real.exp_ne_zero _), one_smul]

/-- Along any solution of the causal self-attention ODE with `0 < n`, token `0` evolves
autonomously according to `x₀'(t) = tangentProj (x₀(t)) (matrixToCLM V (x₀(t)))`. -/
theorem hasDerivAt_zero_of_isCausalAttentionSolution {d n : ℕ} (hn : 0 < n) (β : ℝ)
    (Q K V : Matrix (Fin d) (Fin d) ℝ)
    {x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : IsCausalAttentionSolution β Q K V x) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (x s ⟨0, hn⟩ : EuclideanSpace ℝ (Fin d)))
      (tangentProj (x t ⟨0, hn⟩ : EuclideanSpace ℝ (Fin d))
        (matrixToCLM V (x t ⟨0, hn⟩ : EuclideanSpace ℝ (Fin d)))) t := by
  have h0 := (isCausalAttentionSolution_iff β Q K V x).mp hx t ⟨0, hn⟩
  rwa [causalAttentionField_zero hn] at h0

end FirstToken

/-! ### Spherical Geodesic Distance to a Linear Subspace -/

section SphereSubspaceDist

/-- Intrinsic spherical geodesic distance from `p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`
to `{q | (q : EuclideanSpace ℝ (Fin d)) ∈ L}`. Defaults to `0` if `L ∩ S^{d-1}` is empty. -/
@[expose] noncomputable def sphereSubspaceDist {d : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  ⨅ q : {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      (q : EuclideanSpace ℝ (Fin d)) ∈ L}, Metric.sphericalDist 1 p q

/-- Definitional unfolding of `sphereSubspaceDist`. -/
theorem sphereSubspaceDist_def {d : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereSubspaceDist L p =
      ⨅ q : {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          (q : EuclideanSpace ℝ (Fin d)) ∈ L}, Metric.sphericalDist 1 p q :=
  rfl

/-- `sphereSubspaceDist` is always nonnegative. -/
theorem sphereSubspaceDist_nonneg {d : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : 0 ≤ sphereSubspaceDist L p :=
  Real.iInf_nonneg fun _ ↦ Metric.sphericalDist_nonneg zero_le_one _ _

/-- `sphereSubspaceDist L p` is at most `Metric.sphericalDist 1 p q` for any unit `q ∈ L`. -/
theorem sphereSubspaceDist_le_sphericalDist {d : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hq : (q : EuclideanSpace ℝ (Fin d)) ∈ L) :
    sphereSubspaceDist L p ≤ Metric.sphericalDist 1 p q :=
  ciInf_le (f := fun r : {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      (r : EuclideanSpace ℝ (Fin d)) ∈ L} ↦ Metric.sphericalDist 1 p r.1)
    ⟨0, Set.forall_mem_range.mpr fun r ↦ Metric.sphericalDist_nonneg zero_le_one p r.1⟩ ⟨q, hq⟩

/-- Every point on the unit sphere belonging to `L` has zero `sphereSubspaceDist` to `L`. -/
theorem sphereSubspaceDist_zero_of_mem {d : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hp : (p : EuclideanSpace ℝ (Fin d)) ∈ L) : sphereSubspaceDist L p = 0 :=
  le_antisymm ((sphereSubspaceDist_le_sphericalDist hp).trans_eq
    (Metric.sphericalDist_self zero_le_one p)) (sphereSubspaceDist_nonneg L p)

/-- Whenever `L ≠ ⊥`, the spherical distance `sphereSubspaceDist L p` is at most `π`. -/
theorem sphereSubspaceDist_le_pi_of_ne_bot {d : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hL : L ≠ ⊥)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : sphereSubspaceDist L p ≤ Real.pi := by
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),
      inv_mul_cancel₀ hnv.ne']⟩
  exact (sphereSubspaceDist_le_sphericalDist
      (L.smul_mem _ hvL : (q : EuclideanSpace ℝ (Fin d)) ∈ L)).trans
    (by simpa only [one_mul] using Metric.sphericalDist_le_mul_pi zero_le_one p q)

private lemma norm_sub_sphere_eq_two_mul_sin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q : Metric.sphere (0 : E) 1) :
    ‖(p : E) - (q : E)‖ = 2 * Real.sin (Metric.sphericalDist 1 p q / 2) := by
  let θ := Metric.sphericalDist 1 p q
  have hθ0 : 0 ≤ θ := Metric.sphericalDist_nonneg zero_le_one p q
  have hθπ : θ ≤ Real.pi := by
    simpa only [one_mul] using Metric.sphericalDist_le_mul_pi zero_le_one p q
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hp : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
  have hq : ‖(q : E)‖ = 1 := norm_eq_of_mem_sphere q
  have hsq : ‖(p : E) - (q : E)‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have hcos : Real.cos θ = ⟪(p : E), (q : E)⟫_ℝ := by
      simp [θ, InnerProductGeometry.cos_angle, hp, hq]
    have hqp : ⟪(q : E), (p : E)⟫_ℝ = ⟪(p : E), (q : E)⟫_ℝ := real_inner_comm _ _
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, hq, hqp, ← hcos]
    linarith [show Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 by
      rw [Real.sin_sq_eq_half_sub]; ring_nf]
  nlinarith [norm_nonneg ((p : E) - (q : E))]

/-- Ambient chordal distance on the unit sphere is bounded above by intrinsic geodesic
distance. -/
theorem norm_sub_le_sphericalDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : Metric.sphere (0 : E) 1) : ‖(p : E) - (q : E)‖ ≤ Metric.sphericalDist 1 p q := by
  rw [norm_sub_sphere_eq_two_mul_sin]
  linarith [Real.sin_le (div_nonneg (Metric.sphericalDist_nonneg zero_le_one p q) zero_le_two)]

/-- Intrinsic geodesic distance on the unit sphere is bounded above by `(π / 2)` times the
ambient chordal distance. -/
theorem sphericalDist_le_pi_div_two_mul_norm_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q : Metric.sphere (0 : E) 1) :
    Metric.sphericalDist 1 p q ≤ (Real.pi / 2) * ‖(p : E) - (q : E)‖ := by
  rw [norm_sub_sphere_eq_two_mul_sin]
  have hθ0 : 0 ≤ Metric.sphericalDist 1 p q / 2 :=
    div_nonneg (Metric.sphericalDist_nonneg zero_le_one p q) zero_le_two
  have hθπ : Metric.sphericalDist 1 p q / 2 ≤ Real.pi / 2 := by
    linarith [Metric.sphericalDist_le_mul_pi zero_le_one p q]
  calc
    Metric.sphericalDist 1 p q
        = (Real.pi / 2) * (2 * (2 / Real.pi * (Metric.sphericalDist 1 p q / 2))) := by
          field_simp [Real.pi_ne_zero]
    _ ≤ (Real.pi / 2) * (2 * Real.sin (Metric.sphericalDist 1 p q / 2)) := by
          gcongr; exact Real.mul_le_sin hθ0 hθπ

/-- Geodesic distance from a normalized vector `‖v‖⁻¹ • v` to a nontrivial subspace `L` is
bounded by `2 * π * (‖v - w‖ / ‖v‖)` for every `w ∈ L`. -/
theorem sphereSubspaceDist_le_mul_norm_div {d : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hL : L ≠ ⊥)
    {v w : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (hw : w ∈ L)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hp : (p : EuclideanSpace ℝ (Fin d)) = ‖v‖⁻¹ • v) :
    sphereSubspaceDist L p ≤ 2 * Real.pi * (‖v - w‖ / ‖v‖) := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_cases hclose : ‖v - w‖ < (1 / 2 : ℝ) * ‖v‖
  · have hnw_pos : 0 < ‖w‖ := by
      linarith [show ‖v‖ ≤ ‖v - w‖ + ‖w‖ by simpa [sub_add_cancel] using norm_add_le (v - w) w]
    let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨‖w‖⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw_pos.le),
        inv_mul_cancel₀ hnw_pos.ne']⟩
    have hdiff : (p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d)) =
        ‖v‖⁻¹ • (v - w) + (‖v‖⁻¹ - ‖w‖⁻¹) • w := by
      rw [hp]; change ‖v‖⁻¹ • v - ‖w‖⁻¹ • w = _; rw [smul_sub, sub_smul]; abel
    have hnorm_diff : ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ≤
        2 * (‖v - w‖ / ‖v‖) := by
      rw [hdiff]
      have h1 : ‖‖v‖⁻¹ • (v - w)‖ = ‖v - w‖ / ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_eq_div]
      have h2 : ‖(‖v‖⁻¹ - ‖w‖⁻¹) • w‖ ≤ ‖v - w‖ / ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          show (‖v‖⁻¹ - ‖w‖⁻¹) = (‖w‖ - ‖v‖) / (‖v‖ * ‖w‖) by field_simp [hnv.ne', hnw_pos.ne'],
          abs_div, abs_of_pos (mul_pos hnv hnw_pos),
          show |‖w‖ - ‖v‖| / (‖v‖ * ‖w‖) * ‖w‖ = |‖w‖ - ‖v‖| / ‖v‖ by
            field_simp [hnv.ne', hnw_pos.ne'], abs_sub_comm]
        exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le v w) hnv.le
      linarith [norm_add_le (‖v‖⁻¹ • (v - w)) ((‖v‖⁻¹ - ‖w‖⁻¹) • w)]
    calc
      sphereSubspaceDist L p ≤ Metric.sphericalDist 1 p q :=
          sphereSubspaceDist_le_sphericalDist (L.smul_mem _ hw : (q : EuclideanSpace ℝ (Fin d)) ∈ L)
      _ ≤ (Real.pi / 2) * ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ :=
          sphericalDist_le_pi_div_two_mul_norm_sub p q
      _ ≤ (Real.pi / 2) * (2 * (‖v - w‖ / ‖v‖)) := by gcongr
      _ ≤ 2 * Real.pi * (‖v - w‖ / ‖v‖) := by
          linarith [show 0 ≤ Real.pi * (‖v - w‖ / ‖v‖) by positivity]
  · have hge : 1 ≤ 2 * (‖v - w‖ / ‖v‖) := by
      rw [← mul_div_assoc, le_div_iff₀ hnv]; linarith [not_lt.mp hclose]
    calc
      sphereSubspaceDist L p ≤ Real.pi := sphereSubspaceDist_le_pi_of_ne_bot hL p
      _ = Real.pi * 1 := (mul_one _).symm
      _ ≤ Real.pi * (2 * (‖v - w‖ / ‖v‖)) := by gcongr
      _ = 2 * Real.pi * (‖v - w‖ / ‖v‖) := by ring

/-- A uniform chordal lower bound against `L ∩ S^{d-1}` yields a lower bound on
`sphereSubspaceDist L p` whenever `L ∩ S^{d-1}` is nonempty. -/
theorem le_sphereSubspaceDist_of_forall_norm_sub_le {d : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hne : ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (q : EuclideanSpace ℝ (Fin d)) ∈ L)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {r : ℝ}
    (hr : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (q : EuclideanSpace ℝ (Fin d)) ∈ L → r ≤ ‖(p : EuclideanSpace ℝ (Fin d)) - (q : _)‖) :
    r ≤ sphereSubspaceDist L p := by
  let _ : Nonempty {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      (q : EuclideanSpace ℝ (Fin d)) ∈ L} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine le_ciInf fun q ↦ (hr q.1 q.2).trans (norm_sub_le_sphericalDist p q.1)

end SphereSubspaceDist

/-! ### Exponential Representation of Single-Token Spherical Trajectories -/

section ExponentialRepresentation

/-- The linear flow `NormedSpace.exp (t • A) v` never vanishes when `v ≠ 0`. -/
theorem exp_smul_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) {v : E} (hv : v ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • A) v ≠ 0 := by
  intro h0
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hcomm : Commute ((-t) • A) (t • A) := ((Commute.refl A).smul_left (-t)).smul_right t
  have hback : NormedSpace.exp ((-t) • A) (NormedSpace.exp (t • A) v) = v := by
    rw [← mul_apply_eq_comp, ← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel,
      zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  rw [h0, map_zero] at hback
  exact hv hback.symm

/-- The normalized linear flow `‖exp (t • A) v‖⁻¹ • exp (t • A) v` satisfies the projected
linear ODE `x'(t) = tangentProj (x t) (A (x t))` whenever `v ≠ 0`. -/
theorem hasDerivAt_norm_inv_smul_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) {v : E} (hv : v ≠ 0) (t : ℝ) :
    let y : ℝ → E := fun s ↦ NormedSpace.exp (s • A) v
    HasDerivAt (fun s : ℝ ↦ ‖y s‖⁻¹ • y s)
      (tangentProj (‖y t‖⁻¹ • y t) (A (‖y t‖⁻¹ • y t))) t := by
  intro y
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (A (y s)) s := fun s ↦ by
    simpa [y, mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s).clm_apply (hasDerivAt_const s v)
  have hny_pos : 0 < ‖y t‖ := norm_pos_iff.mpr (exp_smul_ne_zero A hv t)
  have hinner_sq : HasDerivAt (fun s : ℝ ↦ ⟪y s, y s⟫_ℝ) (2 * ⟪y t, A (y t)⟫_ℝ) t := by
    refine ((hy_deriv t).inner ℝ (hy_deriv t)).congr_deriv ?_
    rw [real_inner_comm (A (y t)) (y t), two_mul]
  have hnorm_deriv : HasDerivAt (fun s : ℝ ↦ ‖y s‖) (⟪y t, A (y t)⟫_ℝ / ‖y t‖) t := by
    have hsqrt : HasDerivAt (fun s : ℝ ↦ √⟪y s, y s⟫_ℝ)
        ((2 * ⟪y t, A (y t)⟫_ℝ) / (2 * √⟪y t, y t⟫_ℝ)) t :=
      hinner_sq.sqrt (by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 hny_pos.ne')
    have hcongr : (fun s : ℝ ↦ √⟪y s, y s⟫_ℝ) = fun s : ℝ ↦ ‖y s‖ := by
      ext s; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hcongr] at hsqrt
    refine hsqrt.congr_deriv ?_
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hny_pos.le]
    field_simp [hny_pos.ne']
  refine ((hnorm_deriv.inv hny_pos.ne').smul (hy_deriv t)).congr_deriv ?_
  have hunit_norm : ‖‖y t‖⁻¹ • y t‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hny_pos.le), inv_mul_cancel₀ hny_pos.ne']
  rw [tangentProj_of_norm_eq_one hunit_norm, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, smul_smul]
  dsimp only [Pi.inv_apply]
  have hcoeff : -(⟪y t, A (y t)⟫_ℝ / ‖y t‖) / ‖y t‖ ^ 2 =
      -(‖y t‖⁻¹ * (‖y t‖⁻¹ * ⟪y t, A (y t)⟫_ℝ) * ‖y t‖⁻¹) := by field_simp [hny_pos.ne']
  rw [hcoeff, neg_smul, sub_eq_add_neg, add_comm]

/-- Any global spherical trajectory solving `x'(t) = tangentProj (x t) (A (x t))` with initial
value `x₀` is given at every `t : ℝ` by normalizing `NormedSpace.exp (t • A) (x₀ : E)`. -/
theorem single_token_ode_eq_normalize_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    {x₀ : Metric.sphere (0 : E) 1} {x : ℝ → Metric.sphere (0 : E) 1}
    (hx0 : x 0 = x₀)
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (x s : E))
      (tangentProj (x t : E) (A (x t : E))) t) (t : ℝ) :
    NormedSpace.exp (t • A) (x₀ : E) ≠ 0 ∧
      (x t : E) = ‖NormedSpace.exp (t • A) (x₀ : E)‖⁻¹ • NormedSpace.exp (t • A) (x₀ : E) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hx₀_ne : (x₀ : E) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero x₀
  refine ⟨exp_smul_ne_zero A hx₀_ne t, ?_⟩
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_tsupp⟩ :=
    (isCompact_singleton (x := (1 : ℝ))).exists_contDiff_cutoff
      (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 2)) (by norm_num)
  let fCut : E → E := fun u ↦ χ (‖u‖ ^ 2) • (A u - ⟪u, A u⟫_ℝ • u)
  have hfCut_cd : ContDiff ℝ 1 fCut := by
    have hnorm_sq : ContDiff ℝ 1 (fun u : E ↦ ‖u‖ ^ 2) := by
      rw [show (fun u : E ↦ ‖u‖ ^ 2) = fun u : E ↦ inner ℝ u u from
        funext fun u ↦ (real_inner_self_eq_norm_sq u).symm]
      exact contDiff_id.inner ℝ contDiff_id
    exact ((hχ_cd.of_le (by simp)).comp hnorm_sq).smul
      (A.contDiff.sub ((contDiff_id.inner ℝ A.contDiff).smul contDiff_id))
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : E) 2).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num))
    ((hfCut_cd.continuous_fderiv one_ne_zero).nnNorm).continuousOn
  have hfCut_lip : LipschitzWith ‖fderiv ℝ fCut z₀‖₊ fCut :=
    lipschitzWith_of_nnNorm_fderiv_le (hfCut_cd.differentiable one_ne_zero) fun u ↦ by
      by_cases hu : ‖u‖ ≤ 2
      · exact hz₀ (mem_closedBall_zero_iff.mpr hu)
      · have hev : fCut =ᶠ[𝓝 u] fun _ ↦ (0 : E) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hu)]
            with w hw
          have hw_not : ‖w‖ ^ 2 ∉ Function.support χ := fun hs ↦
            not_lt.mpr (by nlinarith [norm_nonneg w] : 2 ≤ ‖w‖ ^ 2)
              (hχ_tsupp (subset_tsupport χ hs)).2
          simp only [fCut, Function.notMem_support.mp hw_not, zero_smul]
        rw [hev.fderiv_eq, fderiv_const_apply, nnNorm_zero]; exact bot_le
  have hχ1 : χ 1 = 1 := Set.mem_preimage.mp (interior_subset (hχ_one (mem_singleton 1)))
  have hfCut_unit : ∀ u : E, ‖u‖ = 1 → fCut u = tangentProj u (A u) := fun u hu ↦ by
    simp only [fCut, hu, one_pow, hχ1, one_smul, tangentProj_of_norm_eq_one hu]
  have hx_flow : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (x r : E)) (fCut (x s : E)) s := fun s ↦ by
    rw [hfCut_unit (x s : E) (norm_eq_of_mem_sphere (x s))]; exact hderiv s
  let γ : ℝ → E := fun s ↦ ‖NormedSpace.exp (s • A) (x₀ : E)‖⁻¹ • NormedSpace.exp (s • A) (x₀ : E)
  have hγ_norm : ∀ s : ℝ, ‖γ s‖ = 1 := fun s ↦ by
    have hs_pos : 0 < ‖NormedSpace.exp (s • A) (x₀ : E)‖ :=
      norm_pos_iff.mpr (exp_smul_ne_zero A hx₀_ne s)
    simp only [γ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
      inv_mul_cancel₀ hs_pos.ne']
  have hγ_flow : ∀ s : ℝ, HasDerivAt γ (fCut (γ s)) s := fun s ↦ by
    rw [hfCut_unit (γ s) (hγ_norm s)]; exact hasDerivAt_norm_inv_smul_exp A hx₀_ne s
  have h0 : (x 0 : E) = γ 0 := by
    simp only [γ, hx0, zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
      norm_eq_of_mem_sphere x₀, inv_one, one_smul]
  rw [TauCeti.eq_flowOfLipschitz hfCut_lip hx_flow t, h0,
    ← TauCeti.eq_flowOfLipschitz hfCut_lip hγ_flow t]

end ExponentialRepresentation

/-! ### Complexification, Conjugation Symmetry, and Proper Subspace Nullity -/

section ComplexificationAndNullity

open TauCeti

/-- Any proper linear subspace `W ≠ ⊤` intersects `S^{d-1}` in a `uniformSphereMeasure`-null
set. -/
theorem uniformSphereMeasure_properSubmodule_eq_zero {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hW : W ≠ ⊤) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        (x : EuclideanSpace ℝ (Fin d)) ∈ W} = 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun x ↦ by simpa [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0] using
        norm_eq_of_mem_sphere x⟩
    simp [Set.eq_empty_of_isEmpty]
  · by_cases hd1 : d = 1
    · subst hd1
      have hbot : W = ⊥ := by
        have hlt : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
          rw [← finrank_top ℝ (EuclideanSpace ℝ (Fin 1))]
          exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW)
        rw [finrank_euclideanSpace_fin] at hlt
        exact Submodule.finrank_eq_zero.mp (by omega)
      have hempty : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
          (x : EuclideanSpace ℝ (Fin 1)) ∈ W} = ∅ := by
        ext x; simp only [mem_ofPred_eq, hbot, Submodule.mem_bot, mem_empty_iff_false, iff_false]
        exact ne_zero_of_mem_sphere one_ne_zero x
      rw [hempty, measure_empty]
    · have hd2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
        rw [finrank_euclideanSpace_fin]; omega
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hbot ↦ hW (Submodule.orthogonal_eq_bot_iff.mp hbot))
      rw [Submodule.mem_orthogonal] at hv_mem
      exact measure_mono_null (fun x hx ↦ hv_mem (x : EuclideanSpace ℝ (Fin d)) hx)
        (MeasureTheory.uniformSphereMeasure_inner_eq_const_zero hd2 hv_ne 0)

/-- Complexifying the real flow `NormedSpace.exp (t • A) v` equals
`NormedSpace.exp ((t : ℂ) • A.complexify) (Complexification.ofReal v)`. -/
theorem exp_complexify_ofReal {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • A.complexify) (Complexification.ofReal v) =
      Complexification.ofReal (NormedSpace.exp (t • A) v) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Φ : E →L[ℝ] Complexification E := (Complexification.ofRealLI E).toContinuousLinearMap
  have hΦ_sum : HasSum (fun n : ℕ ↦ Φ (((n.factorial : ℝ)⁻¹ • (t • A) ^ n) v))
      (Complexification.ofReal (NormedSpace.exp (t • A) v)) := by
    simpa [Φ, ContinuousLinearMap.apply_apply] using Φ.hasSum
      ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL
        (ContinuousLinearMap.apply ℝ E v))
  have h2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • ((t : ℂ) • A.complexify) ^ n)
      (Complexification.ofReal v))
      (NormedSpace.exp ((t : ℂ) • A.complexify) (Complexification.ofReal v)) := by
    simpa [ContinuousLinearMap.apply_apply] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A.complexify)).mapL
        (ContinuousLinearMap.apply ℂ (Complexification E) (Complexification.ofReal v))
  refine h2.unique (hΦ_sum.congr_fun fun n ↦ ?_)
  have hpow : (A.complexify ^ n) (Complexification.ofReal v) =
      Complexification.ofReal ((A ^ n) v) := by
    rw [← ContinuousLinearMap.complexify_pow, ContinuousLinearMap.complexify_ofReal]
  simp only [Φ, smul_apply, smul_pow, map_smul, hpow]
  apply Complexification.ext <;>
    simp [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_natCast]

/-- Finite Taylor expansion of `NormedSpace.exp (z • A) v` when `(A - μ • 1) ^ m` annihilates
`v`. -/
theorem exp_smul_apply_of_pow_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) {μ : ℂ} {m : ℕ} {v : E}
    (hv : ((A - μ • (1 : E →L[ℂ] E)) ^ m) v = 0) (z : ℂ) :
    NormedSpace.exp (z • A) v =
      Complex.exp (μ * z) •
        ∑ j ∈ Finset.range m,
          (z ^ j / (j.factorial : ℂ)) • (((A - μ • (1 : E →L[ℂ] E)) ^ j) v) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let N : E →L[ℂ] E := A - μ • (1 : E →L[ℂ] E)
  have hsplit : z • A = (μ * z) • (1 : E →L[ℂ] E) + z • N := by
    simp only [N, smul_sub, smul_smul, mul_comm μ z, add_sub_cancel]
  rw [hsplit, NormedSpace.exp_add_of_commute (((Commute.one_left _).smul_left _).smul_right _),
    mul_apply_eq_comp]
  have heig : ((μ * z) • (1 : E →L[ℂ] E)) (NormedSpace.exp (z • N) v) =
      (μ * z) • NormedSpace.exp (z • N) v := by simp
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, ← Complex.exp_eq_exp_ℂ]
  congr 1
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • N)).mapL
    (ContinuousLinearMap.apply ℂ E v)
  have h0 : HasSum (fun j : ℕ ↦ ((j.factorial : ℂ)⁻¹ • (z • N) ^ j) v)
      (∑ j ∈ Finset.range m, ((j.factorial : ℂ)⁻¹ • (z • N) ^ j) v) :=
    hasSum_sum_of_ne_finset_zero fun j hj ↦ by
      have hle : m ≤ j := by simpa [Finset.mem_range] using hj
      have hsub : (N ^ j) v = 0 := by
        rw [← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp, hv, map_zero]
      simp [smul_pow, hsub]
  have hsumEq : ∑ j ∈ Finset.range m, ((j.factorial : ℂ)⁻¹ • (z • N) ^ j) v =
      ∑ j ∈ Finset.range m, (z ^ j / (j.factorial : ℂ)) • ((N ^ j) v) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [smul_pow, smul_smul, div_eq_inv_mul]
  exact hsum.unique (hsumEq ▸ h0)

private instance instFiniteDimensionalComplexification (d : ℕ) :
    FiniteDimensional ℂ (Complexification (EuclideanSpace ℝ (Fin d))) :=
  (tensorEquivComplexification (EuclideanSpace ℝ (Fin d))).finiteDimensional

private lemma complexify_toLinearMap_eq_conj_complexEndo {d : ℕ}
    (V : Matrix (Fin d) (Fin d) ℝ) :
    ((matrixToCLM V).complexify : Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
        Complexification (EuclideanSpace ℝ (Fin d))) =
      (tensorEquivComplexification (EuclideanSpace ℝ (Fin d))).conj (complexEndo V) := by
  ext1 z
  apply Complexification.ext <;> simp [LinearEquiv.conj_apply, matrixToCLM_def, complexEndo_def]

private lemma complexify_charpoly {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    ((matrixToCLM V).complexify : Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
        Complexification (EuclideanSpace ℝ (Fin d))).charpoly =
      V.charpoly.map (algebraMap ℝ ℂ) := by
  rw [complexify_toLinearMap_eq_conj_complexEndo V, LinearEquiv.charpoly_conj, complexEndo_def,
    LinearMap.charpoly_baseChange, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.charpoly_toLin]

/-- Membership in `complexEigenvalues V` is equivalent to `Module.End.HasEigenvalue` for
`(matrixToCLM V).complexify`. -/
theorem mem_complexEigenvalues_iff_hasEigenvalue {d : ℕ}
    (V : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) :
    μ ∈ complexEigenvalues V ↔
      Module.End.HasEigenvalue
        ((matrixToCLM V).complexify : Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
          Complexification (EuclideanSpace ℝ (Fin d))) μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, complexify_charpoly, mem_complexEigenvalues_iff]

/-- Complex eigenvalues of a real matrix `V` are closed under complex conjugation. -/
theorem mem_complexEigenvalues_conj {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} {μ : ℂ}
    (hμ : μ ∈ complexEigenvalues V) : star μ ∈ complexEigenvalues V := by
  rw [mem_complexEigenvalues_iff, Polynomial.IsRoot.def] at hμ ⊢
  have hconj := congrArg (starRingEnd ℂ) hμ
  rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ by ext1 r; simp] at hconj
  simpa [Polynomial.eval_map] using hconj

/-- Complex conjugation intertwines `((A.complexify - μ • 1) ^ k)` with
`((A.complexify - star μ • 1) ^ k)`. -/
theorem conj_sub_smul_pow {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d)) (μ : ℂ) :
    ∀ (k : ℕ) (z : Complexification (EuclideanSpace ℝ (Fin d))),
      Complexification.conj _ (((A.complexify.toLinearMap - μ • 1) ^ k) z) =
        ((A.complexify.toLinearMap - star μ • 1) ^ k) (Complexification.conj _ z)
  | 0, z => by simp
  | k + 1, z => by
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← conj_sub_smul_pow A μ k z]
    set w := ((A.complexify.toLinearMap - μ • 1) ^ k) z
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, one_apply_eq_self, map_sub, map_smulₛₗ]
    change Complexification.conj _ (A.complexify w) - _ =
      A.complexify (Complexification.conj _ w) - _
    rw [Complexification.conj_complexify]; rfl

/-- Complex conjugation maps the `k`-fold generalized `μ`-eigenspace of `A.complexify` into the
`k`-fold generalized `star μ`-eigenspace. -/
theorem conj_mem_genEigenspace {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d)) {μ : ℂ} {k : ℕ∞}
    {z : Complexification (EuclideanSpace ℝ (Fin d))}
    (hz : z ∈ Module.End.genEigenspace A.complexify.toLinearMap μ k) :
    Complexification.conj _ z ∈ Module.End.genEigenspace A.complexify.toLinearMap (star μ) k := by
  rw [Module.End.mem_genEigenspace] at hz ⊢
  obtain ⟨m, hm, hm0⟩ := hz
  refine ⟨m, hm, ?_⟩
  rw [LinearMap.mem_ker, ← conj_sub_smul_pow A μ m z, LinearMap.mem_ker.mp hm0, map_zero]

/-- Powers of `B - μ • 1` as a continuous linear map agree pointwise with `Module.End` powers. -/
theorem clm_sub_smul_pow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] E) (μ : ℂ) :
    ∀ (k : ℕ) (v : E),
      ((B - μ • (1 : E →L[ℂ] E)) ^ k) v = ((B.toLinearMap - μ • 1) ^ k) v
  | 0, _ => rfl
  | k + 1, v => by
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
      clm_sub_smul_pow_apply B μ k v]; rfl

/-- `tensorEquivComplexification` conjugates powers of `complexEndo V - μ • 1` into powers of
`(matrixToCLM V).complexify - μ • 1`. -/
theorem tensorEquiv_sub_smul_pow {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) :
    ∀ (k : ℕ) (v : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin d)),
      tensorEquivComplexification _ (((complexEndo V - μ • 1) ^ k) v) =
        (((matrixToCLM V).complexify.toLinearMap - μ • 1) ^ k)
          (tensorEquivComplexification _ v)
  | 0, v => by simp
  | k + 1, v => by
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
      ← tensorEquiv_sub_smul_pow V μ k v]
    set w := ((complexEndo V - μ • 1) ^ k) v
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, one_apply_eq_self, map_sub, map_smul,
      complexify_toLinearMap_eq_conj_complexEndo, LinearEquiv.conj_apply]
    simp

/-- `tensorEquivComplexification` identifies the generalized eigenspaces of `complexEndo V` and
`(matrixToCLM V).complexify`. -/
theorem mem_genEigenspace_complexify_iff {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ)
    (k : ℕ∞) (v : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin d)) :
    tensorEquivComplexification _ v ∈
        Module.End.genEigenspace (matrixToCLM V).complexify.toLinearMap μ k ↔
      v ∈ (complexEndo V).genEigenspace μ k := by
  rw [Module.End.mem_genEigenspace, Module.End.mem_genEigenspace]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← tensorEquiv_sub_smul_pow]
  exact (tensorEquivComplexification _).map_eq_zero_iff

/-- Stabilization of the `k`-fold generalized `μ`-eigenspace is equivalent for
`(matrixToCLM V).complexify` and `complexEndo V`. -/
theorem genEigenspace_complexify_eq_top_iff {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (μ : ℂ) (k : ℕ∞) :
    Module.End.genEigenspace (matrixToCLM V).complexify.toLinearMap μ k =
        Module.End.genEigenspace (matrixToCLM V).complexify.toLinearMap μ ⊤ ↔
      (complexEndo V).genEigenspace μ k = (complexEndo V).genEigenspace μ ⊤ := by
  constructor <;> intro h
  · ext v; rw [← mem_genEigenspace_complexify_iff, ← mem_genEigenspace_complexify_iff, h]
  · ext z; obtain ⟨v, rfl⟩ := (tensorEquivComplexification _).surjective z
    rw [mem_genEigenspace_complexify_iff, mem_genEigenspace_complexify_iff, h]

/-- At `k = jordanHeight V μ`, the generalized `μ`-eigenspace of `complexEndo V` equals `⊤`. -/
theorem jordanHeight_spec {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) :
    (complexEndo V).genEigenspace μ (jordanHeight V μ) = (complexEndo V).genEigenspace μ ⊤ :=
  genEigenspace_jordanHeight_eq_top V μ

/-- For any `k < jordanHeight V μ`, the `k`-fold generalized `μ`-eigenspace of `complexEndo V` is
strictly smaller than `⊤`. -/
theorem jordanHeight_min {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) {k : ℕ}
    (hk : k < jordanHeight V μ) :
    (complexEndo V).genEigenspace μ k ≠ (complexEndo V).genEigenspace μ ⊤ :=
  fun heq ↦ not_le_of_gt hk (jordanHeight_le_of_genEigenspace_eq_top heq)

/-- Every complex eigenvalue `μ ∈ complexEigenvalues V` has `1 ≤ jordanHeight V μ`. -/
theorem one_le_jordanHeight_of_mem {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} {μ : ℂ}
    (hμ : μ ∈ complexEigenvalues V) : 1 ≤ jordanHeight V μ := by
  by_contra hlt
  have hspec := jordanHeight_spec V μ
  rw [show jordanHeight V μ = 0 by omega, Nat.cast_zero, Module.End.genEigenspace_zero] at hspec
  obtain ⟨z, hz_mem, hz_ne⟩ :=
    ((mem_complexEigenvalues_iff_hasEigenvalue V μ).mp hμ).exists_hasEigenvector
  obtain ⟨v, rfl⟩ := (tensorEquivComplexification _).surjective z
  have hv_mem : v ∈ (complexEndo V).genEigenspace μ ⊤ :=
    (mem_genEigenspace_complexify_iff V μ ⊤ v).mp (Module.End.eigenspace_le_maxGenEigenspace hz_mem)
  rw [← hspec, Submodule.mem_bot] at hv_mem
  exact hz_ne (by simp [hv_mem])

/-- A nontrivial maximal generalized `μ`-eigenspace yields `HasEigenvalue μ`. -/
theorem hasEigenvalue_of_maxGenEigenspace_ne_bot {d : ℕ}
    (T : Module.End ℂ (Complexification (EuclideanSpace ℝ (Fin d)))) {μ : ℂ}
    (h : T.maxGenEigenspace μ ≠ ⊥) : T.HasEigenvalue μ := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at h
  exact Module.End.hasEigenvalue_of_hasGenEigenvalue h

/-- Membership criterion for `topRealPartSubspace hd V` via `Complexification.ofReal x`. -/
theorem mem_topRealPartSubspace_of_ofReal {d : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : Complexification.ofReal x ∈
      ⨆ (μ : ℂ) (_ : μ ∈ (complexEigenvalues V).filter
          (fun μ ↦ μ.re = topEigenRealPart hd V)),
        Module.End.genEigenspace (matrixToCLM V).complexify.toLinearMap μ ⊤) :
    x ∈ topRealPartSubspace hd V := by
  rw [mem_topRealPartSubspace_iff]
  let e := tensorEquivComplexification (EuclideanSpace ℝ (Fin d))
  have hle :
      (⨆ (μ : ℂ) (_ : μ ∈ (complexEigenvalues V).filter
          (fun μ ↦ μ.re = topEigenRealPart hd V)),
        Module.End.genEigenspace (matrixToCLM V).complexify.toLinearMap μ ⊤) ≤
      Submodule.comap e.symm.toLinearMap
        (⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues V ∧ μ.re = topEigenRealPart hd V),
          (complexEndo V).genEigenspace μ ⊤) := by
    refine iSup₂_le fun μ hμ z hz ↦ ?_
    rw [Submodule.mem_comap, LinearEquiv.coe_coe]
    refine Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem (Finset.mem_filter.mp hμ) ?_)
    rw [← mem_genEigenspace_complexify_iff, e.apply_symm_apply]; exact hz
  have hx' := hle hx
  rw [Submodule.mem_comap, LinearEquiv.coe_coe] at hx'
  rwa [← show e ((1 : ℂ) ⊗ₜ[ℝ] x) = Complexification.ofReal x by simp [e],
    e.symm_apply_apply] at hx'

/-- Membership criterion for `topJordanBlockSubspace hd V` via `Complexification.ofReal x`. -/
theorem mem_topJordanBlockSubspace_of_ofReal {d : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : Complexification.ofReal x ∈
      ⨆ (μ : ℂ) (_ : μ ∈ (complexEigenvalues V).filter
          (fun μ ↦ μ.re = topEigenRealPart hd V)),
        (LinearMap.ker ((matrixToCLM V).complexify.toLinearMap - μ • 1) ⊓
          LinearMap.range
            ((((matrixToCLM V).complexify.toLinearMap - μ • 1) ^
              (maxTopJordanBlockSize hd V - 1)).domRestrict
              (Module.End.genEigenspace (matrixToCLM V).complexify.toLinearMap μ ⊤)))) :
    x ∈ topJordanBlockSubspace hd V := by
  rw [mem_topJordanBlockSubspace_iff]
  let e := tensorEquivComplexification (EuclideanSpace ℝ (Fin d))
  let ν := maxTopJordanBlockSize hd V - 1
  have hle :
      (⨆ (μ : ℂ) (_ : μ ∈ (complexEigenvalues V).filter
          (fun μ ↦ μ.re = topEigenRealPart hd V)),
        (LinearMap.ker ((matrixToCLM V).complexify.toLinearMap - μ • 1) ⊓
          LinearMap.range
            ((((matrixToCLM V).complexify.toLinearMap - μ • 1) ^ ν).domRestrict
              (Module.End.genEigenspace (matrixToCLM V).complexify.toLinearMap μ ⊤)))) ≤
      Submodule.comap e.symm.toLinearMap
        (⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues V ∧ μ.re = topEigenRealPart hd V),
          (LinearMap.ker (complexEndo V - μ • (1 : Module.End ℂ _)) ⊓
            LinearMap.range
              (((complexEndo V - μ • (1 : Module.End ℂ _)) ^ ν).domRestrict
                ((complexEndo V).genEigenspace μ ⊤)))) := by
    refine iSup₂_le fun μ hμ z hz ↦ ?_
    rw [Finset.mem_filter] at hμ
    rcases Submodule.mem_inf.mp hz with ⟨hz_ker, hz_range⟩
    rw [Submodule.mem_comap, LinearEquiv.coe_coe]
    refine Submodule.mem_iSup_of_mem μ
      (Submodule.mem_iSup_of_mem hμ (Submodule.mem_inf.mpr ⟨?_, ?_⟩))
    · rw [LinearMap.mem_ker] at hz_ker ⊢
      have h1 := tensorEquiv_sub_smul_pow V μ 1 (e.symm z)
      rw [pow_one, pow_one, e.apply_symm_apply] at h1
      exact e.injective (h1.trans (by rw [hz_ker, map_zero]))
    · rcases hz_range with ⟨⟨w, hw⟩, hw_eq⟩
      refine ⟨⟨e.symm w, (mem_genEigenspace_complexify_iff V μ ⊤ (e.symm w)).mp
        (by rwa [e.apply_symm_apply])⟩, ?_⟩
      change ((complexEndo V - μ • 1) ^ ν) (e.symm w) = e.symm z
      have hν := tensorEquiv_sub_smul_pow V μ ν (e.symm w)
      rw [e.apply_symm_apply] at hν
      change (((matrixToCLM V).complexify.toLinearMap - μ • 1) ^ ν) w = z at hw_eq
      rw [hw_eq] at hν
      exact e.injective (hν.trans (e.apply_symm_apply z).symm)
  have hx' := hle hx
  rw [Submodule.mem_comap, LinearEquiv.coe_coe] at hx'
  rwa [← show e ((1 : ℂ) ⊗ₜ[ℝ] x) = Complexification.ofReal x by simp [e],
    e.symm_apply_apply] at hx'

end ComplexificationAndNullity

end Papers.arxiv_2411_04990
