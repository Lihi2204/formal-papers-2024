module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Prediction of
   Multivalued Functions from Point Samples", arXiv:2412.09894,
   https://arxiv.org/abs/2412.09894. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2412_09894.DependentRecovery

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hilbert Space and RKHS Optimal Recovery, Representer Theorem, and Point-Sample Prediction

This module formalizes the Hilbert space specialization (`SubSecHil`), finite-dimensional
representer theorem, and reproducing kernel Hilbert space (RKHS) point-sample optimal prediction
theorem (`ThmIntroHilb`) from Simon Foucart, *Optimal Prediction of Multivalued Functions from
Point Samples* (`arXiv:2412.09894`, v1), under standard Lean axioms.

## Main declarations

- `supportFun_approxSet_hilbert`, `supportFun_approxSet_hilbert_mem_orthogonal`: closed-form
  support function of an operator-weighted approximability set $\mathcal{K}_{V,T}$ in a Hilbert
  space $H$ under the Riesz representation map.
- `hilbertProgramFeasible`, `hilbertProgramFeasible_iff_appSetProgramFeasible`, `corResHil`:
  Hilbert-space second-order cone feasibility predicate and optimal recovery theorem (`CorResHil`).
- `representerSubspace`, `finiteDimensional_representerSubspace`,
  `hilbertProgramFeasible_representer`: finite-dimensional representer subspace reduction when
  $T_n = \varepsilon_n^{-1} T$ for a common invertible operator $T$.
- `invScaleEquiv`, `rkhsIntroProgramFeasible`,
  `rkhsIntroProgramFeasible_iff_hilbertProgramFeasible`, `thmIntroHilb`: optimal recovery of
  multivalued RKHS functions summing to $1$ from point samples (`ThmIntroHilb`).

## Source correspondence

Corresponds to `main.tex`:
- Subsection `SubSecHil`, lines 1256–1262: `supportFun_approxSet_hilbert`.
- Corollary `CorResHil` and Equation `ProgramHilbert`, lines 1271–1292:
  `hilbertProgramFeasible`, `corResHil`.
- Subsection `SubSecHil` (Representer Theorem), lines 1304–1343: `representerSubspace`,
  `finiteDimensional_representerSubspace`, `hilbertProgramFeasible_representer`.
- Introduction Theorem `ThmIntroHilb`, lines 404–430: `rkhsIntroProgramFeasible`, `thmIntroHilb`.
-/

public section

open Module Set Filter
open scoped BigOperators ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2412_09894

/-! ### 1. Scaling Automorphisms and Internal Hilbert-Space / RKHS Helpers -/

/-- The continuous linear automorphism $f \mapsto \varepsilon^{-1} f$ for $\varepsilon > 0$. -/
@[expose] noncomputable def invScaleEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ε : ℝ} (hε : 0 < ε) : H ≃L[ℝ] H :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 ε⁻¹ (inv_ne_zero hε.ne'))

/-- Defining formula for `invScaleEquiv`. -/
theorem invScaleEquiv_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ε : ℝ} (hε : 0 < ε) :
    invScaleEquiv (H := H) hε =
      ContinuousLinearEquiv.smulLeft (Units.mk0 ε⁻¹ (inv_ne_zero hε.ne')) :=
  rfl

/-- Application formula for `invScaleEquiv`. -/
@[simp, grind =]
theorem invScaleEquiv_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ε : ℝ} (hε : 0 < ε) (f : H) :
    invScaleEquiv hε f = ε⁻¹ • f :=
  rfl

private theorem toDual_comp_eq_toDual_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : H →L[ℝ] H) (u : H) :
    (InnerProductSpace.toDual ℝ H u).comp S = InnerProductSpace.toDual ℝ H (S.adjoint u) := by
  ext x
  simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

private theorem norm_toDual_comp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : H →L[ℝ] H) (u : H) :
    ‖(InnerProductSpace.toDual ℝ H u).comp S‖ = ‖S.adjoint u‖ := by
  rw [toDual_comp_eq_toDual_adjoint, LinearIsometryEquiv.norm_map]

private theorem toDual_linear_combo {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M L N : ℕ} (j n : Fin N)
    (g : Fin N → H) (w : Fin M → H) (u : Fin L → H)
    (c : Matrix (Fin M) (Fin N) ℝ) (A : Matrix (Fin L) (Fin N) ℝ) :
    (if j = n then InnerProductSpace.toDual ℝ H (g j) else 0) -
      ∑ m, c m n • InnerProductSpace.toDual ℝ H (w m) -
      ∑ ℓ, A ℓ n • InnerProductSpace.toDual ℝ H (u ℓ) =
    InnerProductSpace.toDual ℝ H
      ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u ℓ) := by
  have hite : (if j = n then InnerProductSpace.toDual ℝ H (g j) else 0) =
      InnerProductSpace.toDual ℝ H (if j = n then g j else 0) := by
    split_ifs <;> simp
  rw [hite]
  simp only [← map_smul, ← map_sum, ← map_sub]

private theorem invScaleEquiv_symm_coe {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ε : ℝ} (hε : 0 < ε) :
    ((invScaleEquiv (H := H) hε).symm : H →L[ℝ] H) = ε • ContinuousLinearMap.id ℝ H := by
  ext x
  apply (invScaleEquiv (H := H) hε).injective
  simp [invScaleEquiv_apply, smul_smul, mul_inv_cancel₀ hε.ne']

private theorem invScaleEquiv_symm_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ε : ℝ} (hε : 0 < ε) :
    ((invScaleEquiv (H := H) hε).symm : H →L[ℝ] H).adjoint =
      ε • ContinuousLinearMap.id ℝ H := by
  rw [invScaleEquiv_symm_coe, map_smul, ContinuousLinearMap.adjoint_id]

private theorem infDist_invScaleEquiv_lt_one_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (V : Submodule ℝ H) {ε : ℝ} (hε : 0 < ε) (f : H) :
    Metric.infDist (invScaleEquiv hε f) (V : Set H) < 1 ↔
      Metric.infDist f (V : Set H) < ε := by
  have hVne : (V : Set H).Nonempty := ⟨0, V.zero_mem⟩
  simp only [invScaleEquiv_apply, Metric.infDist_lt_iff hVne, dist_eq_norm]
  constructor
  · rintro ⟨v, hvV, hdv⟩
    refine ⟨ε • v, V.smul_mem ε hvV, ?_⟩
    have heq : f - ε • v = ε • (ε⁻¹ • f - v) := by rw [smul_sub, smul_inv_smul₀ hε.ne']
    rw [heq, norm_smul, Real.norm_of_nonneg hε.le]
    simpa using mul_lt_mul_of_pos_left hdv hε
  · rintro ⟨v, hvV, hdv⟩
    refine ⟨ε⁻¹ • v, V.smul_mem ε⁻¹ hvV, ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact (inv_mul_lt_iff₀ hε).mpr (by simpa using hdv)

private theorem toDual_kerFun_one_eq_eval {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (x : X) :
    InnerProductSpace.toDual ℝ H (RKHS.kerFun H x (1 : ℝ)) = RKHS.eval H x := by
  ext f
  simp [InnerProductSpace.toDual_apply_apply, RKHS.kerFun_inner, RKHS.eval_apply]

private theorem inner_kerFun_one {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (x : X) (v : H) :
    ⟪RKHS.kerFun H x (1 : ℝ), v⟫_ℝ = v x := by
  simp [RKHS.kerFun_inner]

/-! ### 2. Support Function of Approximability Sets in a Hilbert Space -/

/-- Closed-form support function of `approxSet V T` in a Hilbert space $H$ evaluated at the
Riesz functional $\langle u, \cdot \rangle_H$: it equals $\|T^{-*} u\|_H$ when
$\langle T^{-*} u, v \rangle_H = 0$ for all $v \in V$, and $+\infty$ otherwise. -/
theorem supportFun_approxSet_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (V : Submodule ℝ H) (T : H ≃L[ℝ] H) (u : H) :
    supportFun (approxSet V T) (InnerProductSpace.toDual ℝ H u).toLinearMap =
      @ite _ (∀ v ∈ V, ⟪((T.symm : H →L[ℝ] H).adjoint) u, v⟫_ℝ = 0) (Classical.propDecidable _)
        ((‖((T.symm : H →L[ℝ] H).adjoint) u‖ : ℝ) : EReal) ⊤ := by
  classical
  rw [supportFun_approxSet V T (InnerProductSpace.toDual ℝ H u), norm_toDual_comp]
  have hpred : (∀ v ∈ V,
      ((InnerProductSpace.toDual ℝ H u).comp (T.symm : H →L[ℝ] H)) v = 0) ↔
      ∀ v ∈ V, ⟪((T.symm : H →L[ℝ] H).adjoint) u, v⟫_ℝ = 0 := by
    simp [toDual_comp_eq_toDual_adjoint, InnerProductSpace.toDual_apply_apply]
  by_cases hP : ∀ v ∈ V, ⟪((T.symm : H →L[ℝ] H).adjoint) u, v⟫_ℝ = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hpred.2 hP) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hP h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hpred.1 h) hP,
      ite_eq_right_iff.mpr fun h ↦ absurd h hP]

/-- Orthogonal-complement phrasing of `supportFun_approxSet_hilbert`: the support function is
finite (and equal to $\|T^{-*} u\|_H$) if and only if $T^{-*} u \in V^\perp$. -/
theorem supportFun_approxSet_hilbert_mem_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (V : Submodule ℝ H) (T : H ≃L[ℝ] H) (u : H) :
    supportFun (approxSet V T) (InnerProductSpace.toDual ℝ H u).toLinearMap =
      @ite _ (((T.symm : H →L[ℝ] H).adjoint) u ∈ Vᗮ) (Classical.propDecidable _)
        ((‖((T.symm : H →L[ℝ] H).adjoint) u‖ : ℝ) : EReal) ⊤ := by
  classical
  rw [supportFun_approxSet_hilbert]
  have horth : (∀ v ∈ V, ⟪((T.symm : H →L[ℝ] H).adjoint) u, v⟫_ℝ = 0) ↔
      ((T.symm : H →L[ℝ] H).adjoint) u ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal']
  by_cases hP : ((T.symm : H →L[ℝ] H).adjoint) u ∈ Vᗮ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (horth.2 hP) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hP h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (horth.1 h) hP,
      ite_eq_right_iff.mpr fun h ↦ absurd h hP]

/-! ### 3. Hilbert-Space Second-Order Cone Program (`CorResHil`) -/

/-- Feasibility predicate for the $j$-th coordinate Hilbert-space convex optimization program
(`CorResHil`, Equation `ProgramHilbert`). -/
@[expose] def hilbertProgramFeasible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M N L : ℕ} (V : Fin N → Submodule ℝ H) (T : Fin N → (H ≃L[ℝ] H))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → H)
    (w : Fin M → H) (g : Fin N → H) (j : Fin N)
    (u_pos u_neg : Fin L → H) (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) : Prop :=
  ((∑ ℓ, ⟪u_pos ℓ, b ℓ⟫_ℝ) +
      ∑ n, ‖((T n).symm : H →L[ℝ] H).adjoint
        ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_pos ℓ)‖ ≤ e + d) ∧
  (∀ n, ∀ v ∈ V n, ⟪((T n).symm : H →L[ℝ] H).adjoint
    ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_pos ℓ), v⟫_ℝ = 0) ∧
  (-(∑ ℓ, ⟪u_neg ℓ, b ℓ⟫_ℝ) +
      ∑ n, ‖((T n).symm : H →L[ℝ] H).adjoint
        ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_neg ℓ)‖ ≤ e - d) ∧
  (∀ n, ∀ v ∈ V n, ⟪((T n).symm : H →L[ℝ] H).adjoint
    ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_neg ℓ), v⟫_ℝ = 0)

/-- Defining formula for `hilbertProgramFeasible`. -/
theorem hilbertProgramFeasible_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M N L : ℕ} (V : Fin N → Submodule ℝ H) (T : Fin N → (H ≃L[ℝ] H))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → H)
    (w : Fin M → H) (g : Fin N → H) (j : Fin N)
    (u_pos u_neg : Fin L → H) (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) :
    hilbertProgramFeasible V T A b w g j u_pos u_neg c d e =
      (((∑ ℓ, ⟪u_pos ℓ, b ℓ⟫_ℝ) +
          ∑ n, ‖((T n).symm : H →L[ℝ] H).adjoint
            ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_pos ℓ)‖ ≤ e + d) ∧
      (∀ n, ∀ v ∈ V n, ⟪((T n).symm : H →L[ℝ] H).adjoint
        ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_pos ℓ), v⟫_ℝ = 0) ∧
      (-(∑ ℓ, ⟪u_neg ℓ, b ℓ⟫_ℝ) +
          ∑ n, ‖((T n).symm : H →L[ℝ] H).adjoint
            ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_neg ℓ)‖ ≤ e - d) ∧
      (∀ n, ∀ v ∈ V n, ⟪((T n).symm : H →L[ℝ] H).adjoint
        ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_neg ℓ), v⟫_ℝ = 0)) :=
  rfl

/-- Unfolding characterization of `hilbertProgramFeasible`. -/
@[simp, grind =]
theorem hilbertProgramFeasible_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M N L : ℕ} {V : Fin N → Submodule ℝ H} {T : Fin N → (H ≃L[ℝ] H)}
    {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → H}
    {w : Fin M → H} {g : Fin N → H} {j : Fin N}
    {u_pos u_neg : Fin L → H} {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    hilbertProgramFeasible V T A b w g j u_pos u_neg c d e ↔
      ((∑ ℓ, ⟪u_pos ℓ, b ℓ⟫_ℝ) +
          ∑ n, ‖((T n).symm : H →L[ℝ] H).adjoint
            ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_pos ℓ)‖ ≤ e + d) ∧
      (∀ n, ∀ v ∈ V n, ⟪((T n).symm : H →L[ℝ] H).adjoint
        ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_pos ℓ), v⟫_ℝ = 0) ∧
      (-(∑ ℓ, ⟪u_neg ℓ, b ℓ⟫_ℝ) +
          ∑ n, ‖((T n).symm : H →L[ℝ] H).adjoint
            ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_neg ℓ)‖ ≤ e - d) ∧
      (∀ n, ∀ v ∈ V n, ⟪((T n).symm : H →L[ℝ] H).adjoint
        ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u_neg ℓ), v⟫_ℝ = 0) :=
  Iff.rfl

/-- Equivalence between `hilbertProgramFeasible` and `appSetProgramFeasible` via the Riesz
representation map `InnerProductSpace.toDual ℝ H`. -/
theorem hilbertProgramFeasible_iff_appSetProgramFeasible
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M N L : ℕ} {V : Fin N → Submodule ℝ H} {T : Fin N → (H ≃L[ℝ] H)}
    {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → H}
    {w : Fin M → H} {g : Fin N → H} {j : Fin N}
    {u_pos u_neg : Fin L → H} {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    hilbertProgramFeasible V T A b w g j u_pos u_neg c d e ↔
      appSetProgramFeasible V T A b
        (fun m ↦ InnerProductSpace.toDual ℝ H (w m))
        (fun n ↦ InnerProductSpace.toDual ℝ H (g n)) j
        (fun ℓ ↦ InnerProductSpace.toDual ℝ H (u_pos ℓ))
        (fun ℓ ↦ InnerProductSpace.toDual ℝ H (u_neg ℓ)) c d e := by
  rw [hilbertProgramFeasible_iff, appSetProgramFeasible_iff]
  simp only [toDual_linear_combo, toDual_comp_eq_toDual_adjoint, LinearIsometryEquiv.norm_map,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearEquiv.coe_coe]

/-- Optimal recovery in a Hilbert space (`CorResHil`): for operator-weighted approximability
model sets $\mathcal{K}_n = \mathcal{K}_{V_n, T_n}$, coordinatewise minimizers of
`hilbertProgramFeasible` yield an $\ell_\infty$-optimal affine recovery map. -/
theorem corResHil
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M N L : ℕ} (V : Fin N → Submodule ℝ H) (T : Fin N → (H ≃L[ℝ] H))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → H)
    (w : Fin M → H) (g : Fin N → H)
    (hSlater : ∃ f₀ : Fin N → H,
      (∀ n, Metric.infDist (T n (f₀ n)) (V n : Set H) < 1) ∧
      ∀ ℓ, ∑ n, A ℓ n • f₀ n = b ℓ)
    (u_pos u_neg : Fin N → Fin L → H)
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d e : Fin N → ℝ)
    (hfeas : ∀ j, hilbertProgramFeasible V T A b w g j (u_pos j) (u_neg j) (c j) (d j) (e j))
    (hmin : ∀ (j : Fin N) (u_pos' u_neg' : Fin L → H)
      (c' : Matrix (Fin M) (Fin N) ℝ) (d' e' : ℝ),
      hilbertProgramFeasible V T A b w g j u_pos' u_neg' c' d' e' → e j ≤ e') :
    IsOptimalRecovery (depModelSet (fun n ↦ approxSet (V n) (T n)) A b)
        (multiObsMap (fun m ↦ (InnerProductSpace.toDual ℝ H (w m)).toLinearMap))
        (multiQoI ⊤ (fun n ↦ (InnerProductSpace.toDual ℝ H (g n)).toLinearMap))
        (affineRecoveryMap ⊤ c d) ∧
      gwce (depModelSet (fun n ↦ approxSet (V n) (T n)) A b)
          (multiObsMap (fun m ↦ (InnerProductSpace.toDual ℝ H (w m)).toLinearMap))
          (multiQoI ⊤ (fun n ↦ (InnerProductSpace.toDual ℝ H (g n)).toLinearMap))
          (affineRecoveryMap ⊤ c d) =
        ⨆ j : Fin N, ENNReal.ofReal (e j) := by
  let Φ := InnerProductSpace.toDual ℝ H
  refine thmAbs4AppSet V T A b (fun m ↦ Φ (w m)) (fun n ↦ Φ (g n)) hSlater
    (fun j ℓ ↦ Φ (u_pos j ℓ)) (fun j ℓ ↦ Φ (u_neg j ℓ)) c d e
    (fun j ↦ hilbertProgramFeasible_iff_appSetProgramFeasible.1 (hfeas j)) ?_
  intro j μ_pos' μ_neg' c' d' e' hfeas'
  refine hmin j (fun ℓ ↦ Φ.symm (μ_pos' ℓ)) (fun ℓ ↦ Φ.symm (μ_neg' ℓ)) c' d' e' ?_
  rw [hilbertProgramFeasible_iff_appSetProgramFeasible]
  simpa [Φ] using hfeas'

/-! ### 4. Finite-Dimensional Representer Theorem -/

/-- The representer subspace
$\widetilde{H} = \mathrm{span}\{T b_1, \ldots, T b_L, T^{-*} g_j, T^{-*} w_1, \ldots, T^{-*} w_M\}
+ V_1 + \cdots + V_N$
used to reduce the $j$-th Hilbert-space convex optimization program to finite dimensions. -/
@[expose] noncomputable def representerSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M N L : ℕ} (T : H ≃L[ℝ] H) (b : Fin L → H)
    (g_j : H) (w : Fin M → H) (V : Fin N → Submodule ℝ H) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range (fun ℓ ↦ T (b ℓ)) ∪
    {((T.symm : H →L[ℝ] H).adjoint) g_j} ∪
    Set.range (fun m ↦ ((T.symm : H →L[ℝ] H).adjoint) (w m))) ⊔ (⨆ n, V n : Submodule ℝ H)

/-- Defining formula for `representerSubspace`. -/
theorem representerSubspace_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M N L : ℕ} (T : H ≃L[ℝ] H) (b : Fin L → H) (g_j : H)
    (w : Fin M → H) (V : Fin N → Submodule ℝ H) :
    representerSubspace T b g_j w V =
      Submodule.span ℝ (Set.range (fun ℓ ↦ T (b ℓ)) ∪
        {((T.symm : H →L[ℝ] H).adjoint) g_j} ∪
        Set.range (fun m ↦ ((T.symm : H →L[ℝ] H).adjoint) (w m))) ⊔
        (⨆ n, V n : Submodule ℝ H) :=
  rfl

private theorem T_apply_mem_representerSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M N L : ℕ} (T : H ≃L[ℝ] H) (b : Fin L → H)
    (g_j : H) (w : Fin M → H) (V : Fin N → Submodule ℝ H) (ℓ : Fin L) :
    T (b ℓ) ∈ representerSubspace T b g_j w V :=
  Submodule.mem_sup_left (Submodule.subset_span (Or.inl (Or.inl ⟨ℓ, rfl⟩)))

private theorem adjoint_symm_g_mem_representerSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M N L : ℕ} (T : H ≃L[ℝ] H) (b : Fin L → H)
    (g_j : H) (w : Fin M → H) (V : Fin N → Submodule ℝ H) :
    ((T.symm : H →L[ℝ] H).adjoint) g_j ∈ representerSubspace T b g_j w V :=
  Submodule.mem_sup_left (Submodule.subset_span (Or.inl (Or.inr rfl)))

private theorem adjoint_symm_w_mem_representerSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M N L : ℕ} (T : H ≃L[ℝ] H) (b : Fin L → H)
    (g_j : H) (w : Fin M → H) (V : Fin N → Submodule ℝ H) (m : Fin M) :
    ((T.symm : H →L[ℝ] H).adjoint) (w m) ∈ representerSubspace T b g_j w V :=
  Submodule.mem_sup_left (Submodule.subset_span (Or.inr ⟨m, rfl⟩))

private theorem le_representerSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M N L : ℕ} (T : H ≃L[ℝ] H) (b : Fin L → H)
    (g_j : H) (w : Fin M → H) (V : Fin N → Submodule ℝ H) (n : Fin N) :
    V n ≤ representerSubspace T b g_j w V :=
  le_trans (le_iSup V n) le_sup_right

/-- When each $V_n$ is finite-dimensional, `representerSubspace` is finite-dimensional. -/
theorem finiteDimensional_representerSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M N L : ℕ} (T : H ≃L[ℝ] H) (b : Fin L → H)
    (g_j : H) (w : Fin M → H) (V : Fin N → Submodule ℝ H)
    (hV : ∀ n, FiniteDimensional ℝ (V n)) :
    FiniteDimensional ℝ (representerSubspace T b g_j w V) := by
  have hfin : (Set.range (fun ℓ ↦ T (b ℓ)) ∪
      {((T.symm : H →L[ℝ] H).adjoint) g_j} ∪
      Set.range (fun m ↦ ((T.symm : H →L[ℝ] H).adjoint) (w m))).Finite :=
    ((Set.finite_range _).union (Set.finite_singleton _)).union (Set.finite_range _)
  have hspan : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (fun ℓ ↦ T (b ℓ)) ∪
      {((T.symm : H →L[ℝ] H).adjoint) g_j} ∪
      Set.range (fun m ↦ ((T.symm : H →L[ℝ] H).adjoint) (w m)))) :=
    FiniteDimensional.span_of_finite ℝ hfin
  have hiSup : FiniteDimensional ℝ (⨆ n, V n : Submodule ℝ H) := by
    have hsup_eq : (⨆ n, V n : Submodule ℝ H) = (Finset.univ : Finset (Fin N)).sup V :=
      (Finset.sup_univ_eq_iSup V).symm
    rw [hsup_eq]
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; infer_instance
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      have := hV a
      exact Submodule.finiteDimensional_sup (V a) (s.sup V)
  rw [representerSubspace_def]
  exact Submodule.finiteDimensional_sup _ _

private theorem adjoint_symm_comp_adjoint_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H ≃L[ℝ] H) (z : H) :
    ((T.symm : H →L[ℝ] H).adjoint) (((T : H →L[ℝ] H).adjoint) z) = z := by
  have hcomp : (T : H →L[ℝ] H) ∘L (T.symm : H →L[ℝ] H) = ContinuousLinearMap.id ℝ H := by
    ext x; simp
  have hadj : ((T.symm : H →L[ℝ] H).adjoint) ∘L ((T : H →L[ℝ] H).adjoint) =
      ContinuousLinearMap.id ℝ H := by
    rw [← ContinuousLinearMap.adjoint_comp, hcomp, ContinuousLinearMap.adjoint_id]
  exact DFunLike.congr_fun hadj z

private theorem scaled_equiv_symm_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H ≃L[ℝ] H) {ε : ℝ} (hε : 0 < ε) :
    ((((Units.mk0 ε⁻¹ (inv_ne_zero hε.ne')) • T).symm : H →L[ℝ] H).adjoint) =
      ε • ((T.symm : H →L[ℝ] H).adjoint) := by
  have hsymm : (((Units.mk0 ε⁻¹ (inv_ne_zero hε.ne')) • T).symm : H →L[ℝ] H) =
      ε • (T.symm : H →L[ℝ] H) := by
    ext x
    apply ((Units.mk0 ε⁻¹ (inv_ne_zero hε.ne')) • T).injective
    simp [smul_smul, mul_inv_cancel₀ hε.ne']
  rw [hsymm, map_smul]

/-- Finite-dimensional representer theorem (`SubSecHil`): when $T_n = \varepsilon_n^{-1} T$ for
a common invertible operator $T$ and $\varepsilon_n > 0$, projecting dual vectors onto the
finite-dimensional subspace `representerSubspace` via
$\widetilde{u}_\ell^\pm = T^* P_{\widetilde{H}} T^{-*} u_\ell^\pm$ preserves feasibility in
`hilbertProgramFeasible`. -/
theorem hilbertProgramFeasible_representer
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M N L : ℕ} (V : Fin N → Submodule ℝ H) (hV : ∀ n, FiniteDimensional ℝ (V n))
    (T : H ≃L[ℝ] H) (ε : Fin N → ℝ) (hε : ∀ n, 0 < ε n)
    (T_n : Fin N → (H ≃L[ℝ] H))
    (hT : ∀ n, T_n n = (Units.mk0 (ε n)⁻¹ (inv_ne_zero (hε n).ne')) • T)
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → H)
    (w : Fin M → H) (g : Fin N → H) (j : Fin N)
    (u_pos u_neg : Fin L → H) (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ)
    (hfeas : hilbertProgramFeasible V T_n A b w g j u_pos u_neg c d e) :
    let Htilde := representerSubspace T b (g j) w V
    have : Htilde.HasOrthogonalProjection :=
      have := finiteDimensional_representerSubspace T b (g j) w V hV
      Submodule.HasOrthogonalProjection.ofCompleteSpace Htilde
    let u_pos_tilde : Fin L → H := fun ℓ ↦
      (T : H →L[ℝ] H).adjoint (Htilde.starProjection (((T.symm : H →L[ℝ] H).adjoint) (u_pos ℓ)))
    let u_neg_tilde : Fin L → H := fun ℓ ↦
      (T : H →L[ℝ] H).adjoint (Htilde.starProjection (((T.symm : H →L[ℝ] H).adjoint) (u_neg ℓ)))
    hilbertProgramFeasible V T_n A b w g j u_pos_tilde u_neg_tilde c d e := by
  intro Htilde u_pos_tilde u_neg_tilde
  have : Htilde.HasOrthogonalProjection := by
    have := finiteDimensional_representerSubspace T b (g j) w V hV
    exact Submodule.HasOrthogonalProjection.ofCompleteSpace Htilde
  let S : H →L[ℝ] H := (T.symm : H →L[ℝ] H).adjoint
  let P : H →L[ℝ] H := Htilde.starProjection
  have hP_symm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := fun x y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, (isSelfAdjoint_starProjection Htilde).adjoint_eq]
  have hS_tilde : ∀ (u : Fin L → H) (ℓ : Fin L),
      S ((T : H →L[ℝ] H).adjoint (P (S (u ℓ)))) = P (S (u ℓ)) :=
    fun u ℓ ↦ adjoint_symm_comp_adjoint_self T _
  have hinner_b : ∀ (u : Fin L → H),
      (∑ ℓ, ⟪(T : H →L[ℝ] H).adjoint (P (S (u ℓ))), b ℓ⟫_ℝ) = ∑ ℓ, ⟪u ℓ, b ℓ⟫_ℝ := by
    intro u
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    calc ⟪(T : H →L[ℝ] H).adjoint (P (S (u ℓ))), b ℓ⟫_ℝ
        = ⟪P (S (u ℓ)), T (b ℓ)⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left (T : H →L[ℝ] H) (b ℓ) _
      _ = ⟪S (u ℓ), P (T (b ℓ))⟫_ℝ := hP_symm _ _
      _ = ⟪S (u ℓ), T (b ℓ)⟫_ℝ := by
          rw [Htilde.starProjection_eq_self_iff.mpr
            (T_apply_mem_representerSubspace T b (g j) w V ℓ)]
      _ = ⟪u ℓ, T.symm (T (b ℓ))⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left (T.symm : H →L[ℝ] H) (T (b ℓ)) _
      _ = ⟪u ℓ, b ℓ⟫_ℝ := by rw [T.symm_apply_apply]
  have hres : ∀ (u : Fin L → H) (n : Fin N),
      S ((if j = n then g j else 0) - ∑ m, c m n • w m -
          ∑ ℓ, A ℓ n • (T : H →L[ℝ] H).adjoint (P (S (u ℓ)))) =
        P (S ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u ℓ)) := by
    intro u n
    have hmem : S ((if j = n then g j else 0) - ∑ m, c m n • w m) ∈ Htilde := by
      rw [map_sub]
      refine Htilde.sub_mem ?_ ?_
      · split_ifs
        · exact adjoint_symm_g_mem_representerSubspace T b (g j) w V
        · simp
      · rw [map_sum]
        refine Htilde.sum_mem fun m _ ↦ ?_
        rw [map_smul]
        exact Htilde.smul_mem _ (adjoint_symm_w_mem_representerSubspace T b (g j) w V m)
    rw [map_sub, ← Htilde.starProjection_eq_self_iff.mpr hmem]
    simp only [P, map_sub, map_sum, map_smul, hS_tilde]
  have hSn : ∀ n, ((T_n n).symm : H →L[ℝ] H).adjoint = ε n • S := fun n ↦ by
    rw [hT n, scaled_equiv_symm_adjoint T (hε n)]
  have hnorm_le : ∀ (u : Fin L → H) (n : Fin N),
      ‖((T_n n).symm : H →L[ℝ] H).adjoint
          ((if j = n then g j else 0) - ∑ m, c m n • w m -
            ∑ ℓ, A ℓ n • (T : H →L[ℝ] H).adjoint (P (S (u ℓ))))‖ ≤
        ‖((T_n n).symm : H →L[ℝ] H).adjoint
          ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u ℓ)‖ := by
    intro u n
    rw [hSn n, smul_apply, smul_apply,
      norm_smul, norm_smul, Real.norm_of_nonneg (hε n).le, hres u n]
    exact mul_le_mul_of_nonneg_left (Htilde.norm_starProjection_apply_le _) (hε n).le
  have horth_eq : ∀ (u : Fin L → H) (n : Fin N) (v : H), v ∈ V n →
      ⟪((T_n n).symm : H →L[ℝ] H).adjoint
          ((if j = n then g j else 0) - ∑ m, c m n • w m -
            ∑ ℓ, A ℓ n • (T : H →L[ℝ] H).adjoint (P (S (u ℓ)))), v⟫_ℝ =
        ⟪((T_n n).symm : H →L[ℝ] H).adjoint
          ((if j = n then g j else 0) - ∑ m, c m n • w m - ∑ ℓ, A ℓ n • u ℓ), v⟫_ℝ := by
    intro u n v hv
    have hv_tilde : v ∈ Htilde := le_representerSubspace T b (g j) w V n hv
    rw [hSn n, smul_apply, smul_apply,
      inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial, hres u n,
      hP_symm, Htilde.starProjection_eq_self_iff.mpr hv_tilde]
  rcases hilbertProgramFeasible_iff.1 hfeas with ⟨hpos1, hpos2, hneg1, hneg2⟩
  rw [hilbertProgramFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinner_b u_pos]
    exact (add_le_add_right (Finset.sum_le_sum fun n _ ↦ hnorm_le u_pos n) _).trans hpos1
  · intro n v hv
    rw [horth_eq u_pos n v hv]
    exact hpos2 n v hv
  · rw [hinner_b u_neg]
    exact (add_le_add_right (Finset.sum_le_sum fun n _ ↦ hnorm_le u_neg n) _).trans hneg1
  · intro n v hv
    rw [horth_eq u_neg n v hv]
    exact hneg2 n v hv

/-! ### 5. Reproducing Kernel Hilbert Space Point-Sample Prediction (`ThmIntroHilb`) -/

/-- Feasibility predicate for the $j$-th coordinate second-order cone program in Theorem
`ThmIntroHilb` (`main.tex:418-429`) for multivalued functions in a real RKHS summing to $1$. -/
@[expose] def rkhsIntroProgramFeasible {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {M N : ℕ}
    (oneH : H) (x₀ : X) (x_sample : Fin M → X)
    (V : Fin N → Submodule ℝ H) (ε : Fin N → ℝ) (j : Fin N)
    (u_pos u_neg : H) (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) : Prop :=
  (⟪u_pos, oneH⟫_ℝ + ∑ n, ε n * ‖(if j = n then RKHS.kerFun H x₀ (1 : ℝ) else 0) -
      ∑ m, c m n • RKHS.kerFun H (x_sample m) (1 : ℝ) - u_pos‖ ≤ e + d) ∧
  (∀ n, ∀ v ∈ V n,
    (if j = n then v x₀ else 0) - ∑ m, c m n * v (x_sample m) - ⟪u_pos, v⟫_ℝ = 0) ∧
  (-⟪u_neg, oneH⟫_ℝ + ∑ n, ε n * ‖(if j = n then RKHS.kerFun H x₀ (1 : ℝ) else 0) -
      ∑ m, c m n • RKHS.kerFun H (x_sample m) (1 : ℝ) - u_neg‖ ≤ e - d) ∧
  (∀ n, ∀ v ∈ V n,
    (if j = n then v x₀ else 0) - ∑ m, c m n * v (x_sample m) - ⟪u_neg, v⟫_ℝ = 0)

/-- Defining formula for `rkhsIntroProgramFeasible`. -/
theorem rkhsIntroProgramFeasible_def {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {M N : ℕ}
    (oneH : H) (x₀ : X) (x_sample : Fin M → X)
    (V : Fin N → Submodule ℝ H) (ε : Fin N → ℝ) (j : Fin N)
    (u_pos u_neg : H) (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) :
    rkhsIntroProgramFeasible oneH x₀ x_sample V ε j u_pos u_neg c d e =
      ((⟪u_pos, oneH⟫_ℝ + ∑ n, ε n * ‖(if j = n then RKHS.kerFun H x₀ (1 : ℝ) else 0) -
          ∑ m, c m n • RKHS.kerFun H (x_sample m) (1 : ℝ) - u_pos‖ ≤ e + d) ∧
      (∀ n, ∀ v ∈ V n,
        (if j = n then v x₀ else 0) - ∑ m, c m n * v (x_sample m) - ⟪u_pos, v⟫_ℝ = 0) ∧
      (-⟪u_neg, oneH⟫_ℝ + ∑ n, ε n * ‖(if j = n then RKHS.kerFun H x₀ (1 : ℝ) else 0) -
          ∑ m, c m n • RKHS.kerFun H (x_sample m) (1 : ℝ) - u_neg‖ ≤ e - d) ∧
      (∀ n, ∀ v ∈ V n,
        (if j = n then v x₀ else 0) - ∑ m, c m n * v (x_sample m) - ⟪u_neg, v⟫_ℝ = 0)) :=
  rfl

/-- Unfolding characterization of `rkhsIntroProgramFeasible`. -/
@[simp, grind =]
theorem rkhsIntroProgramFeasible_iff {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {M N : ℕ}
    {oneH : H} {x₀ : X} {x_sample : Fin M → X}
    {V : Fin N → Submodule ℝ H} {ε : Fin N → ℝ} {j : Fin N}
    {u_pos u_neg : H} {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    rkhsIntroProgramFeasible oneH x₀ x_sample V ε j u_pos u_neg c d e ↔
      (⟪u_pos, oneH⟫_ℝ + ∑ n, ε n * ‖(if j = n then RKHS.kerFun H x₀ (1 : ℝ) else 0) -
          ∑ m, c m n • RKHS.kerFun H (x_sample m) (1 : ℝ) - u_pos‖ ≤ e + d) ∧
      (∀ n, ∀ v ∈ V n,
        (if j = n then v x₀ else 0) - ∑ m, c m n * v (x_sample m) - ⟪u_pos, v⟫_ℝ = 0) ∧
      (-⟪u_neg, oneH⟫_ℝ + ∑ n, ε n * ‖(if j = n then RKHS.kerFun H x₀ (1 : ℝ) else 0) -
          ∑ m, c m n • RKHS.kerFun H (x_sample m) (1 : ℝ) - u_neg‖ ≤ e - d) ∧
      (∀ n, ∀ v ∈ V n,
        (if j = n then v x₀ else 0) - ∑ m, c m n * v (x_sample m) - ⟪u_neg, v⟫_ℝ = 0) :=
  Iff.rfl

/-- Equivalence between `rkhsIntroProgramFeasible` and `hilbertProgramFeasible` for $L = 1$,
$A = [1, \ldots, 1]$, $b = [1_H]$, $T_n = \varepsilon_n^{-1} \mathrm{id}_H$,
$w_m = K(\cdot, x^{(m)})$, and $g_j = K(\cdot, x^{(0)})$. -/
theorem rkhsIntroProgramFeasible_iff_hilbertProgramFeasible
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {M N : ℕ} {oneH : H} {x₀ : X} {x_sample : Fin M → X}
    {V : Fin N → Submodule ℝ H} {ε : Fin N → ℝ} (hε : ∀ n, 0 < ε n) {j : Fin N}
    {u_pos u_neg : H} {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    rkhsIntroProgramFeasible oneH x₀ x_sample V ε j u_pos u_neg c d e ↔
      hilbertProgramFeasible V (fun n ↦ invScaleEquiv (hε n))
        (fun (_ : Fin 1) (_ : Fin N) ↦ (1 : ℝ)) ![oneH]
        (fun m ↦ RKHS.kerFun H (x_sample m) (1 : ℝ))
        (fun _ ↦ RKHS.kerFun H x₀ (1 : ℝ)) j
        ![u_pos] ![u_neg] c d e := by
  have horth_iff : ∀ (u : H) (n : Fin N) (v : H),
      ⟪ε n • ((if j = n then RKHS.kerFun H x₀ (1 : ℝ) else 0) -
          ∑ m, c m n • RKHS.kerFun H (x_sample m) (1 : ℝ) - u), v⟫_ℝ = 0 ↔
        (if j = n then v x₀ else 0) - ∑ m, c m n * v (x_sample m) - ⟪u, v⟫_ℝ = 0 := by
    intro u n v
    rw [inner_smul_left, starRingEnd_apply, star_trivial, mul_eq_zero,
      or_iff_right (hε n).ne', inner_sub_left, inner_sub_left, sum_inner]
    have hite : ⟪if j = n then RKHS.kerFun H x₀ (1 : ℝ) else 0, v⟫_ℝ =
        if j = n then v x₀ else 0 := by
      split_ifs
      · exact inner_kerFun_one x₀ v
      · simp
    have hsum : ∑ m, ⟪c m n • RKHS.kerFun H (x_sample m) (1 : ℝ), v⟫_ℝ =
        ∑ m, c m n * v (x_sample m) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_kerFun_one]
    rw [hite, hsum]
  dsimp only [rkhsIntroProgramFeasible, hilbertProgramFeasible]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_smul, invScaleEquiv_symm_adjoint,
    smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg (hε _).le,
    horth_iff]

/-- Optimal prediction of multivalued RKHS functions from point samples (`ThmIntroHilb`,
`main.tex:404-430`): for $\mathbf{f} \in H^N$ satisfying
$\mathrm{dist}_H(f_n, V_n) \le \varepsilon_n$ and $\sum_{n=1}^N f_n(x) = 1$, coordinatewise
minimizers of `rkhsIntroProgramFeasible` construct an $\ell_\infty$-optimal affine recovery map
for $\mathbf{f}(x^{(0)})$ from $\mathbf{f}(x^{(1)}), \ldots, \mathbf{f}(x^{(M)})$. -/
theorem thmIntroHilb
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {M N : ℕ} (oneH : H) (honeH : ∀ x, oneH x = 1)
    (x₀ : X) (x_sample : Fin M → X)
    (V : Fin N → Submodule ℝ H) (ε : Fin N → ℝ) (hε : ∀ n, 0 < ε n)
    (hSlater : ∃ f₀ : Fin N → H,
      (∀ n, Metric.infDist (f₀ n) (V n : Set H) < ε n) ∧
      ∀ x, (∑ n, f₀ n) x = 1)
    (u_pos u_neg : Fin N → H)
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d e : Fin N → ℝ)
    (hfeas : ∀ j,
      rkhsIntroProgramFeasible oneH x₀ x_sample V ε j (u_pos j) (u_neg j) (c j) (d j) (e j))
    (hmin : ∀ (j : Fin N) (u_pos' u_neg' : H)
      (c' : Matrix (Fin M) (Fin N) ℝ) (d' e' : ℝ),
      rkhsIntroProgramFeasible oneH x₀ x_sample V ε j u_pos' u_neg' c' d' e' → e j ≤ e') :
    IsOptimalRecovery
        {f : Fin N → H | (∀ n, f n ∈ epsApproxSet (V n) (ε n)) ∧ ∀ x, (∑ n, f n) x = 1}
        (multiObsMap (fun m ↦ (RKHS.eval H (x_sample m)).toLinearMap))
        (multiQoI ⊤ (fun _ : Fin N ↦ (RKHS.eval H x₀).toLinearMap))
        (affineRecoveryMap ⊤ c d) ∧
      gwce
        {f : Fin N → H | (∀ n, f n ∈ epsApproxSet (V n) (ε n)) ∧ ∀ x, (∑ n, f n) x = 1}
        (multiObsMap (fun m ↦ (RKHS.eval H (x_sample m)).toLinearMap))
        (multiQoI ⊤ (fun _ : Fin N ↦ (RKHS.eval H x₀).toLinearMap))
        (affineRecoveryMap ⊤ c d) =
        ⨆ j : Fin N, ENNReal.ofReal (e j) := by
  let T : Fin N → (H ≃L[ℝ] H) := fun n ↦ invScaleEquiv (hε n)
  let A : Matrix (Fin 1) (Fin N) ℝ := fun _ _ ↦ 1
  let b : Fin 1 → H := ![oneH]
  let w : Fin M → H := fun m ↦ RKHS.kerFun H (x_sample m) (1 : ℝ)
  let g : Fin N → H := fun _ ↦ RKHS.kerFun H x₀ (1 : ℝ)
  have hsum_eq : ∀ f : Fin N → H, (∀ x, (∑ n, f n) x = 1) ↔ ∑ n, f n = oneH := fun f ↦
    ⟨fun hx ↦ RKHS.ext fun x ↦ by rw [hx x, honeH x],
     fun hf x ↦ by rw [hf, honeH x]⟩
  have hK_eq :
      {f : Fin N → H | (∀ n, f n ∈ epsApproxSet (V n) (ε n)) ∧ ∀ x, (∑ n, f n) x = 1} =
        depModelSet (fun n ↦ approxSet (V n) (T n)) A b := by
    ext f
    rw [mem_ofPred_eq, mem_depModelSet_iff, hsum_eq]
    simp only [epsApproxSet_eq_approxSet (V _) (hε _), T, invScaleEquiv_def,
      Fin.forall_fin_one, A, b, Matrix.cons_val_zero, one_smul]
  have hobs_eq : multiObsMap (N := N) (fun m ↦ (InnerProductSpace.toDual ℝ H (w m)).toLinearMap) =
      multiObsMap (N := N) (fun m ↦ (RKHS.eval H (x_sample m)).toLinearMap) := by
    simp only [w, toDual_kerFun_one_eq_eval]
  have hqoi_eq : multiQoI (N := N) ⊤ (fun n ↦ (InnerProductSpace.toDual ℝ H (g n)).toLinearMap) =
      multiQoI (N := N) ⊤ (fun _ : Fin N ↦ (RKHS.eval H x₀).toLinearMap) := by
    simp only [g, toDual_kerFun_one_eq_eval]
  have hSlater' : ∃ f₀ : Fin N → H,
      (∀ n, Metric.infDist (T n (f₀ n)) (V n : Set H) < 1) ∧
      ∀ ℓ, ∑ n, A ℓ n • f₀ n = b ℓ := by
    rcases hSlater with ⟨f₀, hf₀_dist, hf₀_sum⟩
    refine ⟨f₀, fun n ↦ (infDist_invScaleEquiv_lt_one_iff (V n) (hε n) (f₀ n)).2 (hf₀_dist n), ?_⟩
    simp [A, b, (hsum_eq f₀).1 hf₀_sum]
  rw [hK_eq, ← hobs_eq, ← hqoi_eq]
  refine corResHil V T A b w g hSlater' (fun j ↦ ![u_pos j]) (fun j ↦ ![u_neg j]) c d e
    (fun j ↦ (rkhsIntroProgramFeasible_iff_hilbertProgramFeasible hε).1 (hfeas j)) ?_
  intro j u_pos' u_neg' c' d' e' hfeas'
  refine hmin j (u_pos' 0) (u_neg' 0) c' d' e' ?_
  rw [rkhsIntroProgramFeasible_iff_hilbertProgramFeasible hε]
  have hu_pos' : ![u_pos' 0] = u_pos' := by ext i; fin_cases i; rfl
  have hu_neg' : ![u_neg' 0] = u_neg' := by ext i; fin_cases i; rfl
  rw [hu_pos', hu_neg']
  exact hfeas'

end Papers.arxiv_2412_09894
