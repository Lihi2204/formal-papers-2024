module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bahuaud, Sharmila Gunasekaran, Hari K
   Kunduri, Eric Woolgar, "Extreme 5-dimensional black holes with SU(2)-symmetric horizons",
   arXiv:2409.00910 (v1), https://arxiv.org/abs/2409.00910. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00910.SU2Berger
public import Papers.arxiv_2409_00910.Theorem12

import Papers.arxiv_2409_00910.HomothetyTransfer
import Papers.arxiv_2409_00910.SU2NonBerger
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita

/-!
# Errata 2 & 3: Impossibility Theorems for Section 3.2 of `arXiv:2409.00910v1`

This module formalizes disproofs and sharp impossibility repairs for the two mathematical errata
in Section 3.2 (lines 513–532) of `main.tex`:

1. **Erratum 2 (Section 3.2, lines 513–530)**: lines 513 and 530 assert that for any choice of
   Ricci eigenvalues $\rho_i$ (including pairwise distinct $\rho_i$, i.e. non-Berger metrics) there
   exist solutions of `\label{eq1.1}` with nonzero left-invariant Killing $X$ and Milnor-diagonal
   $B$. We prove:
   - `erratum_sec3_2_no_nonBerger_killing`: no non-Berger left-invariant metric admits any nonzero
     left-invariant Killing field;
   - `erratum_sec3_2_no_nonBerger_milnorDiag`: no non-Berger `su2ParamMetric` solves `\label{eq1.1}`
     with $m \ne 0$, smooth $X$ ($X_1 \ne 0$), and left-invariant Milnor-diagonal $B$;
   - `erratum_sec3_2_no_distinct_ricci_milnorDiag`: explicit witness ($\varepsilon = 1/2$,
     $\beta = 3/4$) with pairwise distinct Ricci eigenvalues admitting no Milnor-diagonal solution.
2. **Erratum 3 (Section 3.2, line 532, Sentence 1, scoped to `\label{eq3.11}`–`\label{eq3.12}` and
   Killing $X$)**: Sentence 1 of line 532 asserts that there exist Berger sphere solutions with
   $\rho_1 = \rho_2$ in which the $b_i$ are all distinct. Inside the Section 3.2 Milnor-diagonal
   / Killing-$X$ ansatz `\label{eq3.11}`–`\label{eq3.12}` (and for any left-invariant Killing-$X$
   solution), this is impossible (whereas dropping $\mathcal{L}_X\gamma = 0$ or Milnor-diagonality
   allows distinct eigenvalues of $B_1$, as constructed in `theorem1_2_not_necessary`). We prove:
   - `erratum_sec3_2_diag_rho12_forces_b12`: in `\label{eq3.11}`–`\label{eq3.12}` ($\kappa \ne 0$),
     $\rho_1 = \rho_2$ forces $b_1 = b_2$;
   - `erratum_sec3_2_su2Param_diag_rho12_forces_b12`: geometric `IsNearHorizonGeometry` version on
     `su2ParamMetric` with $X = k E_3$ and Milnor-diagonal $B$;
   - `erratum_sec3_2_killing_forces_repeated_orth_b`: for any smooth left-invariant metric $g$ on
     `TauCeti.SU2`, $\kappa \ne 0$, nonzero left-invariant Killing $X$, and solution $B$, $B_1$
     restricts to a scalar multiple of $g_1$ on $X_1^\perp$;
   - `erratum_sec3_2_berger_no_three_distinct_b`: consequently, in any $g_1$-orthonormal basis
     diagonalizing $B_1$, its three eigenvalues cannot be pairwise distinct.

## Main declarations

* `Papers.arxiv_2409_00910.erratum_sec3_2_no_nonBerger_killing`
* `Papers.arxiv_2409_00910.erratum_sec3_2_no_nonBerger_milnorDiag`
* `Papers.arxiv_2409_00910.erratum_sec3_2_no_distinct_ricci_milnorDiag`
* `Papers.arxiv_2409_00910.erratum_sec3_2_diag_rho12_forces_b12`
* `Papers.arxiv_2409_00910.erratum_sec3_2_su2Param_diag_rho12_forces_b12`
* `Papers.arxiv_2409_00910.erratum_sec3_2_killing_forces_repeated_orth_b`
* `Papers.arxiv_2409_00910.erratum_sec3_2_berger_no_three_distinct_b`

## Source correspondence

In `main.tex` (`arXiv:2409.00910v1`):
* Section 3.2 (lines 513–530, `\label{eq3.11}`–`\label{eq3.12}`):
  `erratum_sec3_2_no_nonBerger_killing`, `erratum_sec3_2_no_nonBerger_milnorDiag`,
  `erratum_sec3_2_no_distinct_ricci_milnorDiag`.
* Section 3.2 (line 532, Sentence 1): `erratum_sec3_2_diag_rho12_forces_b12`,
  `erratum_sec3_2_su2Param_diag_rho12_forces_b12`,
  `erratum_sec3_2_killing_forces_repeated_orth_b`, `erratum_sec3_2_berger_no_three_distinct_b`.

## Formalization Notes

All theorems in this module directly formalize the impossibility theorems and repairs for Errata 2
and 3 documented in `README.md#formalization-notes`.
-/

public section

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_00910

section AbstractLieHelpers

private theorem ricci_orth_scalar_of_berger_killing_abstract
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L)
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hric : LieAlgebra.metricRicci (E 0) (E 0) = ricciEigenvalue₁ ε β ∧
      LieAlgebra.metricRicci (E 1) (E 1) = ricciEigenvalue₂ ε β ∧
      LieAlgebra.metricRicci (E 2) (E 2) = ricciEigenvalue₃ ε β)
    (hm : LieAlgebra.IsMilnorBasis E (2 * ε / β) (2 * β / ε) (2 / (ε * β)))
    (ξ : L) (hξ : ξ ≠ 0)
    (hk0 : ⟪ξ, E 0⟫ * (1 - β ^ 2) = 0)
    (hk1 : ⟪ξ, E 1⟫ * (1 - ε ^ 2) = 0)
    (hk2 : ⟪ξ, E 2⟫ * (ε ^ 2 - β ^ 2) = 0) :
    ∃ lam : ℝ, ∀ u : L, ⟪ξ, u⟫ = 0 → ∀ v : L, LieAlgebra.metricRicci u v = lam * ⟪u, v⟫ := by
  have hexpand_ric (a b : L) :
      LieAlgebra.metricRicci a b =
        ricciEigenvalue₁ ε β * (⟪E 0, a⟫ * ⟪E 0, b⟫) +
          ricciEigenvalue₂ ε β * (⟪E 1, a⟫ * ⟪E 1, b⟫) +
          ricciEigenvalue₃ ε β * (⟪E 2, a⟫ * ⟪E 2, b⟫) := by
    have ha : a = ∑ i : Fin 3, ⟪E i, a⟫ • E i := (E.sum_repr' a).symm
    have hb : b = ∑ j : Fin 3, ⟪E j, b⟫ • E j := (E.sum_repr' b).symm
    conv_lhs => rw [ha, hb]
    simp only [Fin.sum_univ_three, LieAlgebra.metricRicci_add_left,
      LieAlgebra.metricRicci_add_right, LieAlgebra.metricRicci_smul_left,
      LieAlgebra.metricRicci_smul_right, hric.1, hric.2.1, hric.2.2,
      hm.metricRicci_eq_zero_of_ne (by decide : (0 : Fin 3) ≠ 1),
      hm.metricRicci_eq_zero_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hm.metricRicci_eq_zero_of_ne (by decide : (1 : Fin 3) ≠ 0),
      hm.metricRicci_eq_zero_of_ne (by decide : (1 : Fin 3) ≠ 2),
      hm.metricRicci_eq_zero_of_ne (by decide : (2 : Fin 3) ≠ 0),
      hm.metricRicci_eq_zero_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    ring
  have hexpand_in (a b : L) :
      ⟪a, b⟫ = ⟪E 0, a⟫ * ⟪E 0, b⟫ + ⟪E 1, a⟫ * ⟪E 1, b⟫ + ⟪E 2, a⟫ * ⟪E 2, b⟫ := by
    conv_lhs => rw [← E.sum_repr' a, Fin.sum_univ_three]
    simp only [inner_add_left, real_inner_smul_left]
  have hξ_in (u : L) :
      ⟪ξ, u⟫ = ⟪ξ, E 0⟫ * ⟪E 0, u⟫ + ⟪ξ, E 1⟫ * ⟪E 1, u⟫ + ⟪ξ, E 2⟫ * ⟪E 2, u⟫ := by
    conv_lhs => rw [← E.sum_repr' u, Fin.sum_univ_three]
    simp only [inner_add_right, real_inner_smul_right]; ring
  have hne : ⟪ξ, E 0⟫ ≠ 0 ∨ ⟪ξ, E 1⟫ ≠ 0 ∨ ⟪ξ, E 2⟫ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hξ (eq_zero_of_inner_orthonormalBasis E hall.1 hall.2.1 hall.2.2)
  by_cases hε1 : ε = 1 <;> by_cases hβ1 : β = 1
  · refine ⟨2, fun u _ v ↦ ?_⟩
    have hr1 : ricciEigenvalue₁ ε β = 2 := by rw [ricciEigenvalue₁_def, hε1, hβ1]; norm_num
    have hr2 : ricciEigenvalue₂ ε β = 2 := by rw [ricciEigenvalue₂_def, hε1, hβ1]; norm_num
    have hr3 : ricciEigenvalue₃ ε β = 2 := by rw [ricciEigenvalue₃_def, hε1, hβ1]; norm_num
    rw [hexpand_ric u v, hexpand_in u v, hr1, hr2, hr3]; ring
  · have h1mβ : 1 - β ^ 2 ≠ 0 := fun h ↦ hβ1 (by
      have hsq : β ^ 2 = 1 ^ 2 := by linarith
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith))
    have hεmβ : ε ^ 2 - β ^ 2 ≠ 0 := fun h ↦ hβ1 (by
      have hsq : β ^ 2 = 1 ^ 2 := by rw [← sub_eq_zero.mp h, hε1]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith))
    have ha0 : ⟪ξ, E 0⟫ = 0 := (mul_eq_zero.mp hk0).resolve_right h1mβ
    have ha2 : ⟪ξ, E 2⟫ = 0 := (mul_eq_zero.mp hk2).resolve_right hεmβ
    have ha1 : ⟪ξ, E 1⟫ ≠ 0 := by
      rcases hne with c0 | c1 | c2
      · exact absurd ha0 c0
      · exact c1
      · exact absurd ha2 c2
    have hr13 : ricciEigenvalue₁ ε β = ricciEigenvalue₃ ε β := by
      rw [ricciEigenvalue₁_def, ricciEigenvalue₃_def, hε1]; field_simp [hβ.ne']
    refine ⟨ricciEigenvalue₁ ε β, fun u hu v ↦ ?_⟩
    have hu1' : ⟪ξ, E 1⟫ * ⟪E 1, u⟫ = 0 := by rw [hξ_in, ha0, ha2] at hu; linarith
    have hu1 : ⟪E 1, u⟫ = 0 := (mul_eq_zero.mp hu1').resolve_left ha1
    rw [hexpand_ric u v, hexpand_in u v, hu1, hr13]; ring
  · have h1mε : 1 - ε ^ 2 ≠ 0 := fun h ↦ hε1 (by
      have hsq : ε ^ 2 = 1 ^ 2 := by linarith
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith))
    have hεmβ : ε ^ 2 - β ^ 2 ≠ 0 := fun h ↦ hε1 (by
      have hsq : ε ^ 2 = 1 ^ 2 := by rw [sub_eq_zero.mp h, hβ1]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith))
    have ha1 : ⟪ξ, E 1⟫ = 0 := (mul_eq_zero.mp hk1).resolve_right h1mε
    have ha2 : ⟪ξ, E 2⟫ = 0 := (mul_eq_zero.mp hk2).resolve_right hεmβ
    have ha0 : ⟪ξ, E 0⟫ ≠ 0 := by
      rcases hne with c0 | c1 | c2
      · exact c0
      · exact absurd ha1 c1
      · exact absurd ha2 c2
    have hr23 : ricciEigenvalue₂ ε β = ricciEigenvalue₃ ε β := by
      rw [ricciEigenvalue₂_def, ricciEigenvalue₃_def, hβ1]; field_simp [hε.ne']; ring
    refine ⟨ricciEigenvalue₂ ε β, fun u hu v ↦ ?_⟩
    have hu0' : ⟪ξ, E 0⟫ * ⟪E 0, u⟫ = 0 := by rw [hξ_in, ha1, ha2] at hu; linarith
    have hu0 : ⟪E 0, u⟫ = 0 := (mul_eq_zero.mp hu0').resolve_left ha0
    rw [hexpand_ric u v, hexpand_in u v, hu0, hr23]; ring
  · have h1mβ : 1 - β ^ 2 ≠ 0 := fun h ↦ hβ1 (by
      have hsq : β ^ 2 = 1 ^ 2 := by linarith
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith))
    have h1mε : 1 - ε ^ 2 ≠ 0 := fun h ↦ hε1 (by
      have hsq : ε ^ 2 = 1 ^ 2 := by linarith
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith))
    have ha0 : ⟪ξ, E 0⟫ = 0 := (mul_eq_zero.mp hk0).resolve_right h1mβ
    have ha1 : ⟪ξ, E 1⟫ = 0 := (mul_eq_zero.mp hk1).resolve_right h1mε
    have ha2 : ⟪ξ, E 2⟫ ≠ 0 := by
      rcases hne with c0 | c1 | c2
      · exact absurd ha0 c0
      · exact absurd ha1 c1
      · exact c2
    have hεβ : ε = β := by
      have hsq : ε ^ 2 = β ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hk2).resolve_left ha2)
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith)
    have hr12 : ricciEigenvalue₁ ε β = ricciEigenvalue₂ ε β := by
      rw [ricciEigenvalue₁_def, ricciEigenvalue₂_def, hεβ]
    refine ⟨ricciEigenvalue₁ ε β, fun u hu v ↦ ?_⟩
    have hu2' : ⟪ξ, E 2⟫ * ⟪E 2, u⟫ = 0 := by rw [hξ_in, ha0, ha1] at hu; linarith
    have hu2 : ⟪E 2, u⟫ = 0 := (mul_eq_zero.mp hu2').resolve_left ha2
    rw [hexpand_ric u v, hexpand_in u v, hu2, hr12]; ring

private theorem err2_b_eq_of_lam {Λ κ lam g_val b_val : ℝ} (hκ : κ ≠ 0)
    (heq : lam * g_val = Λ * g_val + κ * b_val) :
    b_val = ((lam - Λ) / κ) * g_val := by
  have hmul : κ * (b_val - ((lam - Λ) / κ) * g_val) = 0 := by
    have hsub : κ * (((lam - Λ) / κ) * g_val) = (lam - Λ) * g_val := by field_simp [hκ]
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hκ)

end AbstractLieHelpers

section PolymorphicTransfer

private theorem err2_tangent_bin_eq
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ F' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    (fn : ∀ z : P, TangentSpace K z → TangentSpace K z → ℝ)
    {y z : P} (hyz : y = z)
    {u₁ : TangentSpace K y} {v₁ : TangentSpace K y}
    {u₂ : TangentSpace K z} {v₂ : TangentSpace K z}
    (hu : u₁ = u₂) (hv : v₁ = v₂) :
    fn y u₁ v₁ = fn z u₂ v₂ := by
  subst hyz; rw [hu, hv]

private theorem err2_tangent_vec_eq
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ F' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    (V : Π x : P, TangentSpace K x) {x y : P} (h : x = y) :
    V x = V y := by
  subst h; rfl

private theorem nh_homothety_pullback_B
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c m Λ κ : ℝ} (hc : 0 < c) (Φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hg : ∀ (x : M) (u v : TangentSpace I x),
      g₁.inner x u v = c * g₀.inner (Φ x) (mfderiv I I Φ x u) (mfderiv I I Φ x v))
    (X : Π x : M, TangentSpace I x)
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hnh :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle g₁
      IsNearHorizonGeometry I X m Λ κ B) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle g₀
    IsNearHorizonGeometry I
      (VectorField.mpullback I I Φ.symm (c • X)) m (c * Λ) κ (pushforwardBilin Φ B) := by
  have hinj : ∀ x : M, Function.Injective (mfderiv I I Φ x) :=
    fun x ↦ (mfderiv_diffeomorph_bijective Φ x).1
  let gpull := g₀.pullback Φ (Φ.contMDiff.of_le (by simp)) hinj
  have hgp_eq : ∀ (x : M) (u v : TangentSpace I x),
      g₁.inner x u v = c * gpull.inner x u v := fun x u v ↦ by
    rw [hg x u v, g₀.pullback_inner Φ (Φ.contMDiff.of_le (by simp)) hinj x u v]
  have hnh_pull :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gpull.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle gpull
      IsNearHorizonGeometry I (c • X) m (c * Λ) κ B :=
    (isNearHorizonGeometry_iff_of_inner_eq_const_mul gpull g₁ hc hgp_eq X m Λ κ B).mp hnh
  exact (isNearHorizonGeometry_pullback_iff g₀ Φ (c • X) m (c * Λ) κ B).mp hnh_pull

private theorem pushforwardBilin_at_fix_mfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (Φ : M ≃ₘ^∞⟮I, I⟯ M)
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    {x₀ : M} (hx₀ : Φ x₀ = x₀) (u v : TangentSpace I x₀)
    {u' v' : TangentSpace I x₀}
    (hu' : HEq (mfderiv I I Φ x₀ u) u') (hv' : HEq (mfderiv I I Φ x₀ v) v') :
    pushforwardBilin Φ B x₀ u' v' = B x₀ u v := by
  have hbin : ∀ {y z : M} (hyz : y = z)
      {a₁ : TangentSpace I y} {a₂ : TangentSpace I z}
      {b₁ : TangentSpace I y} {b₂ : TangentSpace I z}
      (f : ∀ w : M, TangentSpace I w →ₗ[ℝ] TangentSpace I w →ₗ[ℝ] ℝ),
      HEq a₁ a₂ → HEq b₁ b₂ → f y a₁ b₁ = f z a₂ b₂ := by
    rintro y z rfl a₁ a₂ b₁ b₂ f ha hb
    rw [eq_of_heq ha, eq_of_heq hb]
  have h1 : pushforwardBilin Φ B (Φ x₀) (mfderiv I I Φ x₀ u) (mfderiv I I Φ x₀ v) = B x₀ u v := by
    rw [pushforwardBilin_apply]
    exact hbin (Φ.symm_apply_apply x₀) B
      (heq_of_eq (Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x₀ u))
      (heq_of_eq (Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x₀ v))
  have h2 : pushforwardBilin Φ B (Φ x₀) (mfderiv I I Φ x₀ u) (mfderiv I I Φ x₀ v) =
      pushforwardBilin Φ B x₀ u' v' :=
    hbin hx₀ (pushforwardBilin Φ B) hu' hv'
  exact h2.symm.trans h1

private theorem err2_clm_smul_left {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ) (v w : V) :
    B (r • v) w = r * B v w := by
  rw [map_smul]
  rfl

private theorem err2_orth_b_pullback_finish
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g g₀M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c b₀' : ℝ} (hc0 : 0 < c)
    (Φ : M ≃ₘ^∞⟮I, I⟯ M) {x₀ : M} (hΦ_one : Φ x₀ = x₀)
    (ad : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀)
    (hΦ_mfderiv : ∀ w : TangentSpace I x₀, mfderiv I I Φ x₀ w = ad w)
    (x₁ ξ₀ : TangentSpace I x₀) (hξ₀ : ξ₀ = c • ad x₁)
    (hg : ∀ (u v : TangentSpace I x₀),
      g.inner x₀ u v = c * g₀M.inner (Φ x₀) (mfderiv I I Φ x₀ u) (mfderiv I I Φ x₀ v))
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hb₀' : ∀ u : TangentSpace I x₀, g₀M.inner x₀ ξ₀ u = 0 →
      ∀ v : TangentSpace I x₀, pushforwardBilin Φ B x₀ u v = b₀' * g₀M.inner x₀ u v) :
    ∃ b₀ : ℝ, ∀ u : TangentSpace I x₀, g.inner x₀ x₁ u = 0 →
      ∀ v : TangentSpace I x₀, B x₀ u v = b₀ * g.inner x₀ u v := by
  refine ⟨b₀' / c, fun u hu v ↦ ?_⟩
  have hguv (a b : TangentSpace I x₀) :
      g.inner x₀ a b = c * g₀M.inner x₀ (ad a) (ad b) := by
    have hpt := hg a b
    have hbin := err2_tangent_bin_eq
      (fun z w₁ w₂ ↦ g₀M.inner z w₁ w₂) hΦ_one (hΦ_mfderiv a) (hΦ_mfderiv b)
    exact hpt.trans (congrArg (c * ·) hbin)
  have hξ_orth : g₀M.inner x₀ ξ₀ (ad u) = 0 := by
    have hXu := hguv x₁ u
    rw [hu] at hXu
    have h1' : g₀M.inner x₀ (ad x₁) (ad u) = 0 :=
      (mul_eq_zero.mp hXu.symm).resolve_left hc0.ne'
    have hms := err2_clm_smul_left (g₀M.inner x₀) c (ad x₁) (ad u)
    rw [hξ₀, hms, h1', mul_zero]
  have hb_pf := hb₀' (ad u) hξ_orth (ad v)
  have hpf_eq : pushforwardBilin Φ B x₀ (ad u) (ad v) = B x₀ u v :=
    pushforwardBilin_at_fix_mfderiv Φ B hΦ_one u v
      (heq_of_eq (hΦ_mfderiv u)) (heq_of_eq (hΦ_mfderiv v))
  rw [hpf_eq] at hb_pf
  rw [hb_pf, hguv u v]
  field_simp [hc0.ne']

private theorem lieGroup_nh_killing_metricRicci_eq_at_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun z : G ↦ TangentSpace I z)]
    [IsContMDiffRiemannianBundle I ∞ E (fun z : G ↦ TangentSpace I z)]
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (Y : Π g : G, TangentSpace I g)
    (hkilling : TauCeti.Manifold.IsKillingField I Y)
    {m Λ κ : ℝ} (B₀ : ∀ g : G, TangentSpace I g →ₗ[ℝ] TangentSpace I g →ₗ[ℝ] ℝ)
    (hnh : IsNearHorizonGeometry I Y m Λ κ B₀)
    (ξ₀ : TangentSpace I (1 : G)) (hY1 : Y 1 = ξ₀)
    (u v : TangentSpace I (1 : G)) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    LieAlgebra.metricRicci u v - (1 / m) * (⟪ξ₀, u⟫ * ⟪ξ₀, v⟫) =
      Λ * ⟪u, v⟫ + κ * B₀ 1 u v := by
  intro _ _ _
  have hcov := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := G) I
  have hlie0 : TauCeti.Manifold.lieDerivMetric I Y 1 = 0 :=
    (TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero.mp hkilling).2 1
  have heq := hnh.equation 1 u v
  have hlie_uv : TauCeti.Manifold.lieDerivMetric I Y 1 u v = 0 :=
    congrArg (fun T ↦ T u v) hlie0
  have hrt := hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci hL u v 1
  have hu1 : mulInvariantVectorField u (1 : G) = u := mulInvariantVectorField_one u
  have hv1 : mulInvariantVectorField v (1 : G) = v := mulInvariantVectorField_one v
  have hric :
      (CovariantDerivative.leviCivitaConnection I G).ricciTensor 1 u v =
        LieAlgebra.metricRicci u v :=
    (congrArg₂ (fun p q ↦ (CovariantDerivative.leviCivitaConnection I G).ricciTensor 1 p q)
      hu1 hv1).symm.trans hrt
  rw [hric, hlie_uv, hY1] at heq
  linarith

private theorem lieGroup_berger_killing_nh_orth_b
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun z : G ↦ TangentSpace I z)]
    [IsContMDiffRiemannianBundle I ∞ E (fun z : G ↦ TangentSpace I z)]
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (Y : Π g : G, TangentSpace I g)
    (hkilling : TauCeti.Manifold.IsKillingField I Y)
    {m Λ κ : ℝ} (hκ : κ ≠ 0)
    (B₀ : ∀ g : G, TangentSpace I g →ₗ[ℝ] TangentSpace I g →ₗ[ℝ] ℝ)
    (hnh : IsNearHorizonGeometry I Y m Λ κ B₀)
    (ξ₀ : TangentSpace I (1 : G)) (hY1 : Y 1 = ξ₀) (hξ₀ : ξ₀ ≠ 0)
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (E₀ : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    (hm :
      let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
      let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
      LieAlgebra.IsMilnorBasis E₀ (2 * ε / β) (2 * β / ε) (2 / (ε * β)))
    (hric :
      let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
      let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
      have _ := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
      LieAlgebra.metricRicci (E₀ 0) (E₀ 0) = ricciEigenvalue₁ ε β ∧
        LieAlgebra.metricRicci (E₀ 1) (E₀ 1) = ricciEigenvalue₂ ε β ∧
        LieAlgebra.metricRicci (E₀ 2) (E₀ 2) = ricciEigenvalue₃ ε β)
    (hk0 : ⟪ξ₀, E₀ 0⟫ * (1 - β ^ 2) = 0)
    (hk1 : ⟪ξ₀, E₀ 1⟫ * (1 - ε ^ 2) = 0)
    (hk2 : ⟪ξ₀, E₀ 2⟫ * (ε ^ 2 - β ^ 2) = 0) :
    ∃ b₀ : ℝ, ∀ u : TangentSpace I (1 : G), ⟪ξ₀, u⟫ = 0 → ∀ v, B₀ 1 u v = b₀ * ⟪u, v⟫ := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have _ := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  dsimp only at hm hric
  obtain ⟨lam, hlam⟩ := ricci_orth_scalar_of_berger_killing_abstract
    E₀ hε hβ hric hm ξ₀ hξ₀ hk0 hk1 hk2
  refine ⟨(lam - Λ) / κ, fun u hu v ↦ ?_⟩
  have h1 : LieAlgebra.metricRicci u v = lam * ⟪u, v⟫ := hlam u hu v
  have h2 := lieGroup_nh_killing_metricRicci_eq_at_one hL Y hkilling B₀ hnh ξ₀ hY1 u v
  dsimp only at h2
  rw [h1, hu, zero_mul, mul_zero, sub_zero] at h2
  exact err2_b_eq_of_lam hκ h2

end PolymorphicTransfer

section ErrataSec32Theorems

private theorem err2_su2_compactSpace_aux :
    @CompactSpace TauCeti.SU2 inferInstance := inferInstance

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

private theorem err2_su2_compactSpace : CompactSpace TauCeti.SU2 := by
  have heq := Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℂ
  change @CompactSpace TauCeti.SU2
    (@instTopologicalSpaceSubtype (Matrix (Fin 2) (Fin 2) ℂ)
      (· ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℂ))
  rw [heq]
  exact err2_su2_compactSpace_aux

private theorem err2_su2_t2Space_aux :
    @T2Space TauCeti.SU2 inferInstance := inferInstance

private theorem err2_su2_t2Space : T2Space TauCeti.SU2 := by
  have heq := Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℂ
  change @T2Space TauCeti.SU2
    (@instTopologicalSpaceSubtype (Matrix (Fin 2) (Fin 2) ℂ)
      (· ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℂ))
  rw [heq]
  exact err2_su2_t2Space_aux

/-- **Erratum 2 (Section 3.2, lines 513–530, general left-invariant metric)**: contrary to the
claim in lines 513 and 530 of `arXiv:2409.00910v1`, **no** non-Berger smooth left-invariant
metric $g$ on `TauCeti.SU2` (`¬IsBergerSphereMetric g`) admits a nonzero left-invariant Killing
vector field. -/
theorem erratum_sec3_2_no_nonBerger_killing
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hleft : ∀ (L x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner (L * x) (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x w) = g.inner x v w)
    (hnotBerger : ¬IsBergerSphereMetric g)
    (X : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x)
    (hX : ∀ x : TauCeti.SU2, X x = mulInvariantVectorField (X 1) x) (hX_ne : X 1 ≠ 0) :
    let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
      ⟨g.toRiemannianMetric⟩
    ¬TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X := by
  intro _ hk
  exact hnotBerger
    (isBergerSphereMetric_of_nonzero_leftInvariant_killing g hleft X hX hX_ne hk).1

private theorem lieGroup_ricciTensor_mulInvariant_eq_one_err2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun z : G ↦ TangentSpace I z)]
    [IsContMDiffRiemannianBundle I ∞ E (fun z : G ↦ TangentSpace I z)]
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    (g : G) (a c : TangentSpace I (1 : G)) :
    (CovariantDerivative.leviCivitaConnection I G).ricciTensor g
        (mulInvariantVectorField a g) (mulInvariantVectorField c g) =
      (CovariantDerivative.leviCivitaConnection I G).ricciTensor 1 a c := by
  let Φ : Diffeomorph I I G G ∞ :=
    { toFun := (g * ·)
      invFun := (g⁻¹ * ·)
      left_inv := fun x ↦ inv_mul_cancel_left g x
      right_inv := fun x ↦ mul_inv_cancel_left g x
      contMDiff_toFun := contMDiff_const.mul contMDiff_id
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }
  have hiso : TauCeti.IsLocalRiemannianIsometry I I (fun y : G ↦ g * y) :=
    ⟨contMDiff_const.mul contMDiff_id, fun x ↦ Φ.isInvertible_mfderiv (by simp),
      fun x u v ↦ TauCeti.inner_mfderiv_mul_left_of_inner_mulInvariantVectorField hL g x u v⟩
  have h1 := hiso.ricciTensor_mfderiv 1 a c
  have hbin : ∀ {x₁ x₂ : G} (hx : x₁ = x₂)
      {u₁ : TangentSpace I x₁} {u₂ : TangentSpace I x₂} (hu : HEq u₁ u₂)
      {v₁ : TangentSpace I x₁} {v₂ : TangentSpace I x₂} (hv : HEq v₁ v₂),
      (CovariantDerivative.leviCivitaConnection I G).ricciTensor x₁ u₁ v₁ =
        (CovariantDerivative.leviCivitaConnection I G).ricciTensor x₂ u₂ v₂ := by
    intro x₁ x₂ hx u₁ u₂ hu v₁ v₂ hv
    subst hx
    rw [eq_of_heq hu, eq_of_heq hv]
  exact (h1.symm.trans (hbin (mul_one g)
    (heq_of_eq (GroupLieAlgebra.mulInvariantVectorField_apply a g).symm)
    (heq_of_eq (GroupLieAlgebra.mulInvariantVectorField_apply c g).symm))).symm

/-- **Erratum 2 (Section 3.2, lines 513–530, impossibility of Milnor-diagonal solutions on
non-Berger metrics)**: for any non-Berger normalized metric `su2ParamMetric hε hβ`
(`¬IsBergerSphereParams ε β`), any $m \ne 0$, $\Lambda, \kappa \in \mathbb{R}$, any smooth vector
field $X$ with $X_1 \ne 0$, and any left-invariant symmetric $(0,2)$-tensor $B$ diagonal in
`su2ParamMilnorBasis hε hβ`, `(su2ParamMetric hε hβ, X, B)` **cannot** solve `\label{eq1.1}`. -/
theorem erratum_sec3_2_no_nonBerger_milnorDiag {ε β m Λ κ : ℝ}
    (hε0 : 0 < ε) (hβ0 : 0 < β) (hnotBerger : ¬IsBergerSphereParams ε β) (hm : m ≠ 0)
    (X : Π g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g)
    (hX_ne : X 1 ≠ 0)
    (B : ∀ g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) g →ₗ[ℝ] ℝ)
    (hB : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      B g (mulInvariantVectorField a g) (mulInvariantVectorField c g) = B 1 a c)
    (hdiag :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      ∀ a b : Fin 3, a ≠ b →
        B 1 (su2ParamMilnorBasis hε0 hβ0 a) (su2ParamMilnorBasis hε0 hβ0 b) = 0) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε0.ne' hβ0.ne')
    ¬IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ κ B := by
  intro _ _ hnh
  have _ : CompactSpace TauCeti.SU2 := err2_su2_compactSpace
  have _ : T2Space TauCeti.SU2 := err2_su2_t2Space
  have _ : ConnectedSpace TauCeti.SU2 := su2_connectedSpace
  have hL : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
    su2ParamMetric_inner_mulInvariant_bundle hε0.ne' hβ0.ne'
  have hq : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, su2ModelSpace) X g
          (mulInvariantVectorField a g) (mulInvariantVectorField c g) -
        (1 / m : ℝ) * (⟪X g, mulInvariantVectorField a g⟫ * ⟪X g, mulInvariantVectorField c g⟫) =
      (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, su2ModelSpace) X 1 a c -
        (1 / m : ℝ) * (⟪X 1, a⟫ * ⟪X 1, c⟫) := by
    intro g a c
    have heqg := hnh.equation g (mulInvariantVectorField a g) (mulInvariantVectorField c g)
    have heq1 := hnh.equation 1 a c
    have hric_eq := lieGroup_ricciTensor_mulInvariant_eq_one_err2 hL g a c
    have hL_eq := hL g a c
    have hrhs :
        Λ * ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ +
            κ * B g (mulInvariantVectorField a g) (mulInvariantVectorField c g) =
          Λ * ⟪a, c⟫ + κ * B 1 a c :=
      congrArg₂ (· + ·) (congrArg (Λ * ·) hL_eq) (congrArg (κ * ·) (hB g a c))
    linarith [heqg.trans hrhs, hric_eq, heq1]
  have hX : ∀ g : TauCeti.SU2, X g = mulInvariantVectorField (X 1) g :=
    lemma2_8 hL su2_finrank hm X hnh.contMDiff_field hq
  have hX_fun : X = mulInvariantVectorField (X 1) := funext hX
  have hnh' : IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
      (mulInvariantVectorField (X 1)) m Λ κ B := hX_fun ▸ hnh
  have hkill : TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace)
      (mulInvariantVectorField (X 1)) := by
    refine proposition2_7_manifold hL
      (let _ := LieAlgebra.normedLieRingTangentSpaceOne
         (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
       let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
         (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
       TauCeti.isUnimodular_groupLieAlgebra_of_compactSpace)
      (X 1) m Λ κ B hB hnh' ?_
    intro _ _ _
    have hhm := su2ParamMilnorBasis_isMilnor hε0 hβ0
    have halg := (isNearHorizonGeometry_mulInvariant_iff hL (X 1) m Λ κ B hB).mp hnh'
    dsimp only at hhm halg
    rw [lemma3_1_diag_eq_zero hhm halg.2.1 hdiag, mul_zero]
  exact hnotBerger (isBergerSphereParams_of_nonzero_leftInvariant_killing hε0 hβ0 (X 1) hX_ne hkill)

/-- **Erratum 2 (explicit non-Berger witness)**: for $\varepsilon = 1/2, \beta = 3/4$, the
metric has pairwise distinct Ricci eigenvalues ($\rho_1 \ne \rho_2 \ne \rho_3 \ne \rho_1$) and
is not a Berger sphere (`¬IsBergerSphereMetric`), and admits **no** solution `(X, B)` to
`\label{eq1.1}` with $m \ne 0$, $X_1 \ne 0$, and left-invariant Milnor-diagonal $B$. -/
theorem erratum_sec3_2_no_distinct_ricci_milnorDiag :
    let ε : ℝ := 1 / 2
    let β : ℝ := 3 / 4
    have hε : 0 < ε := by norm_num
    have hβ : 0 < β := by norm_num
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε.ne' hβ.ne')
    ¬IsBergerSphereParams ε β ∧
      ¬IsBergerSphereMetric (su2ParamMetric hε.ne' hβ.ne') ∧
      ricciEigenvalue₁ ε β ≠ ricciEigenvalue₂ ε β ∧
      ricciEigenvalue₂ ε β ≠ ricciEigenvalue₃ ε β ∧
      ricciEigenvalue₁ ε β ≠ ricciEigenvalue₃ ε β ∧
      ∀ {m Λ κ : ℝ} (_hm : m ≠ 0)
        (X : Π g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g)
        (_hX_ne : X 1 ≠ 0)
        (B : ∀ g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g →ₗ[ℝ]
          TangentSpace 𝓘(ℝ, su2ModelSpace) g →ₗ[ℝ] ℝ)
        (_hB : ∀ (g : TauCeti.SU2)
          (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
          B g (mulInvariantVectorField a g) (mulInvariantVectorField c g) = B 1 a c)
        (_hdiag : ∀ a b : Fin 3, a ≠ b →
          B 1 (su2ParamMilnorBasis hε hβ a) (su2ParamMilnorBasis hε hβ b) = 0),
        ¬IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ κ B := by
  intro ε β hε hβ _ _
  have hnb : ¬IsBergerSphereParams ε β := by rw [isBergerSphereParams_iff]; norm_num [ε, β]
  have hr12 : ricciEigenvalue₁ ε β ≠ ricciEigenvalue₂ ε β := by
    rw [ricciEigenvalue₁_def, ricciEigenvalue₂_def]; norm_num [ε, β]
  have hr23 : ricciEigenvalue₂ ε β ≠ ricciEigenvalue₃ ε β := by
    rw [ricciEigenvalue₂_def, ricciEigenvalue₃_def]; norm_num [ε, β]
  have hr13 : ricciEigenvalue₁ ε β ≠ ricciEigenvalue₃ ε β := by
    rw [ricciEigenvalue₁_def, ricciEigenvalue₃_def]; norm_num [ε, β]
  exact ⟨hnb, not_isBergerSphereMetric_of_pairwise_distinct_ricci hε hβ hr12 hr23 hr13,
    hr12, hr23, hr13, fun hm X hX_ne B hB hdiag ↦
      erratum_sec3_2_no_nonBerger_milnorDiag hε hβ hnb hm X hX_ne B hB hdiag⟩

/-- **Erratum 3 (Section 3.2, line 532, Sentence 1 — algebraic ansatz `\label{eq3.11}`–
`\label{eq3.12}`)**: contrary to Sentence 1 of line 532, in the Section 3.2 ansatz with
$\kappa \ne 0$ and $m \ne 0$, whenever $\rho_1 = \rho_2$ one necessarily has $b_1 = b_2$ and
$b_3 = (\rho_3 - \Lambda - k^2/m)/\kappa$, so $b_1, b_2, b_3$ cannot be all distinct. -/
theorem erratum_sec3_2_diag_rho12_forces_b12 {ρ₁ ρ₂ ρ₃ Λ κ k m b₁ b₂ b₃ : ℝ}
    (hκ : κ ≠ 0) (hm : m ≠ 0) (h1 : ρ₁ = Λ + κ * b₁) (h2 : ρ₂ = Λ + κ * b₂)
    (h3 : ρ₃ - k ^ 2 / m = Λ + κ * b₃) (hρ : ρ₁ = ρ₂) :
    b₁ = b₂ ∧ b₃ = (ρ₃ - Λ - k ^ 2 / m) / κ ∧ ¬(b₁ ≠ b₂ ∧ b₂ ≠ b₃ ∧ b₁ ≠ b₃) := by
  have hb : b₁ = b₂ := by
    have hdiff : κ * (b₁ - b₂) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hκ)
  have hb3 : b₃ = (ρ₃ - Λ - k ^ 2 / m) / κ := by
    have hdiff : κ * (b₃ - (ρ₃ - Λ - k ^ 2 / m) / κ) = 0 := by
      have hmul : κ * ((ρ₃ - Λ - k ^ 2 / m) / κ) = ρ₃ - Λ - k ^ 2 / m := by field_simp [hκ]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hκ)
  exact ⟨hb, hb3, fun ⟨h12, _, _⟩ ↦ h12 hb⟩

private theorem err3_alg_diag_rho12_forces_b12
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L)
    {ε β m Λ κ k b₁ b₂ b₃ : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hκ : κ ≠ 0)
    (hm_mil : LieAlgebra.IsMilnorBasis E (2 * ε / β) (2 * β / ε) (2 / (ε * β)))
    (hric : LieAlgebra.metricRicci (E 0) (E 0) = ricciEigenvalue₁ ε β ∧
      LieAlgebra.metricRicci (E 1) (E 1) = ricciEigenvalue₂ ε β ∧
      LieAlgebra.metricRicci (E 2) (E 2) = ricciEigenvalue₃ ε β)
    (hρ : ricciEigenvalue₁ ε β = ricciEigenvalue₂ ε β)
    (B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (hB₀ : ∀ i : Fin 3, B₀ (E i) (E i) = ![b₁, b₂, b₃] i)
    (halg : IsAlgebraicNearHorizon (k • E 2) m Λ κ B₀) :
    b₁ = b₂ ∧
      b₃ = (ricciEigenvalue₃ ε β - Λ - k ^ 2 / m) / κ ∧
      ¬(b₁ ≠ b₂ ∧ b₂ ≠ b₃ ∧ b₁ ≠ b₃) := by
  have hdiag := (algLieDerivMetric_milnor E hε hβ hm_mil (k • E 2)).1
  have h0 := halg.2.2 (E 0) (E 0)
  have h1 := halg.2.2 (E 1) (E 1)
  have h2 := halg.2.2 (E 2) (E 2)
  rw [← algLieDerivMetric_def, hdiag 0, hric.1, hB₀ 0, real_inner_smul_left,
    E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0), E.inner_eq_one] at h0
  rw [← algLieDerivMetric_def, hdiag 1, hric.2.1, hB₀ 1, real_inner_smul_left,
    E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), E.inner_eq_one] at h1
  rw [← algLieDerivMetric_def, hdiag 2, hric.2.2, hB₀ 2, real_inner_smul_left,
    E.inner_eq_one] at h2
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have h0' : ricciEigenvalue₁ ε β = Λ + κ * b₁ := by linarith
  have h1' : ricciEigenvalue₂ ε β = Λ + κ * b₂ := by linarith
  have h2' : ricciEigenvalue₃ ε β - k ^ 2 / m = Λ + κ * b₃ := by
    have hsq : (1 / m) * ((k * 1) * (k * 1)) = k ^ 2 / m := by ring
    linarith
  exact erratum_sec3_2_diag_rho12_forces_b12 hκ halg.1 h0' h1' h2' hρ

/-- **Erratum 3 (Section 3.2, line 532, Sentence 1 — geometric `su2ParamMetric` theorem)**: on
`su2ParamMetric hε hβ`, for any $X = k E_3$ and Milnor-diagonal left-invariant $B$ solving
`\label{eq1.1}` with $\kappa \ne 0$, if $\rho_1 = \rho_2$ then necessarily $b_1 = b_2$ and
$b_3 = (\rho_3 - \Lambda - k^2/m)/\kappa$, so $b_1, b_2, b_3$ cannot all be distinct. -/
theorem erratum_sec3_2_su2Param_diag_rho12_forces_b12
    {ε β m Λ κ k b₁ b₂ b₃ : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hκ : κ ≠ 0)
    (hρ : ricciEigenvalue₁ ε β = ricciEigenvalue₂ ε β) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε.ne' hβ.ne')
    let E := su2ParamMilnorBasis hε hβ
    IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) (mulInvariantVectorField (k • E 2)) m Λ κ
      (su2LeftInvariantTensor (su2MilnorDiagBilin hε hβ b₁ b₂ b₃)) →
    b₁ = b₂ ∧
      b₃ = (ricciEigenvalue₃ ε β - Λ - k ^ 2 / m) / κ ∧
      ¬(b₁ ≠ b₂ ∧ b₂ ≠ b₃ ∧ b₁ ≠ b₃) := by
  intro _ _ E hnh
  have _ : T2Space TauCeti.SU2 := err2_su2_t2Space
  have hB₀ : ∀ i : Fin 3,
      su2LeftInvariantTensor (su2MilnorDiagBilin hε hβ b₁ b₂ b₃) 1 (E i) (E i) =
        ![b₁, b₂, b₃] i := by
    intro i
    rw [su2LeftInvariantTensor_one]
    dsimp only [E]
    rw [su2MilnorDiagBilin_apply]
    fin_cases i <;>
      simp [(su2ParamMilnorBasis hε hβ).inner_eq_ite]
  have hL : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
    su2ParamMetric_inner_mulInvariant_bundle hε.ne' hβ.ne'
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ :=
    LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have _ :=
    LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have halg := (isNearHorizonGeometry_mulInvariant_iff hL (k • E 2) m Λ κ
    (su2LeftInvariantTensor (su2MilnorDiagBilin hε hβ b₁ b₂ b₃))
    (su2LeftInvariantTensor_leftInv _)).mp hnh
  have hhm := su2ParamMilnorBasis_isMilnor hε hβ
  have hric := su2ParamMilnorBasis_metricRicci hε hβ
  dsimp only at hhm hric
  exact err3_alg_diag_rho12_forces_b12 E hε hβ hκ hhm hric hρ _ hB₀ halg

private theorem err2_normalForm_Y_props
    {ε β c : ℝ} (hε0 : 0 < ε) (hβ0 : 0 < β) (hc0 : 0 < c)
    (g₀ : TauCeti.SU2)
    (Φ : Diffeomorph 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 TauCeti.SU2 ∞)
    (hΦ_one : Φ 1 = 1)
    (hΦ_mul : ∀ (x : TauCeti.SU2) (w : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x (mulInvariantVectorField w x) =
        mulInvariantVectorField
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀⁻¹ w) (Φ x))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hg : ∀ (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner x u v =
        c * (su2ParamMetric hε0.ne' hβ0.ne').inner (Φ x)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v))
    (X : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x)
    (hX : ∀ x : TauCeti.SU2, X x = mulInvariantVectorField (X 1) x) (hX_ne : X 1 ≠ 0)
    (hkilling :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X) :
    let ad := TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀⁻¹
    let ξ₀ := ad (c • X 1)
    let Y := VectorField.mpullback 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm (c • X)
    Y 1 = ξ₀ ∧ ξ₀ ≠ 0 ∧
      (let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
         ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
       TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) (mulInvariantVectorField ξ₀) ∧
         TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) Y) := by
  intro ad ξ₀ Y
  have hY_at_phi (x : TauCeti.SU2) : Y (Φ x) = mulInvariantVectorField ξ₀ (Φ x) := by
    have hinv : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm (Φ x) (Y (Φ x)) =
        (c • X) x :=
      (Diffeomorph.mfderiv_apply_mpullback Φ.symm (by simp) (c • X) (Φ x)).trans
        (err2_tangent_vec_eq (c • X) (Φ.symm_apply_apply x))
    have hΦ_lhs : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x ((c • X) x) = Y (Φ x) :=
      (mfderiv_diffeomorph_bijective Φ.symm (Φ x)).1
        ((Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x ((c • X) x)).trans hinv.symm)
    have hcX : (c • X) x = mulInvariantVectorField (c • X 1) x := by
      have h1' : (c • X) x = c • mulInvariantVectorField (X 1) x := congrArg (c • ·) (hX x)
      exact h1'.trans (congrFun (mulInvariantVectorField_smul c (X 1)) x).symm
    have hΦ_rhs : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x ((c • X) x) =
        mulInvariantVectorField ξ₀ (Φ x) := by
      rw [hcX]
      exact hΦ_mul x (c • X 1)
    exact hΦ_lhs.symm.trans hΦ_rhs
  have hY_eq : Y = mulInvariantVectorField ξ₀ := by
    ext y
    have hy := hY_at_phi (Φ.symm y)
    exact (err2_tangent_vec_eq Y (Φ.apply_symm_apply y)).symm.trans
      (hy.trans (err2_tangent_vec_eq (mulInvariantVectorField ξ₀) (Φ.apply_symm_apply y)))
  have hY1 : Y 1 = ξ₀ := by
    have h1 := hY_at_phi 1
    rw [hΦ_one, mulInvariantVectorField_one] at h1
    exact h1
  have hY_kill :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) Y := by
    have _ : T2Space TauCeti.SU2 := err2_su2_t2Space
    exact (isKillingField_pullback_iff (su2ParamMetric hε0.ne' hβ0.ne') g hc0 Φ hg X).mp hkilling
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h0
    have hcX0 : c • X 1 = 0 := by
      have hid := TauCeti.Lie.adjointContinuousLinearMap_mul
        (I := 𝓘(ℝ, su2ModelSpace)) g₀ g₀⁻¹
      have hm : g₀ * g₀⁻¹ = 1 := mul_inv_cancel g₀
      have h1' := congrArg
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀) h0
      have h2' :
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀ ∘SL
            TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀⁻¹)
            (c • X 1) = 0 :=
        h1'.trans (map_zero _)
      have h3' :
          TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) (g₀ * g₀⁻¹)
            (c • X 1) = 0 :=
        (congrArg (fun f ↦ f (c • X 1)) hid).trans h2'
      have h4' :
          TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) (1 : TauCeti.SU2)
            (c • X 1) = 0 :=
        (congrArg (fun x ↦ TauCeti.Lie.adjointContinuousLinearMap
          (I := 𝓘(ℝ, su2ModelSpace)) x (c • X 1)) hm.symm).trans h3'
      rw [TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply] at h4'
      exact h4'
    exact hX_ne ((smul_eq_zero.mp hcX0).resolve_left hc0.ne')
  exact ⟨hY1, hξ₀_ne, hY_eq ▸ hY_kill, hY_kill⟩

private theorem su2Param_nh_killing_orth_b
    {ε β m Λ κ : ℝ} (hε0 : 0 < ε) (hβ0 : 0 < β) (hκ : κ ≠ 0)
    (ξ₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) (hξ₀ : ξ₀ ≠ 0)
    (Y : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x) (hY1 : Y 1 = ξ₀)
    (B₀ : ∀ x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ] ℝ) :
    let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
      ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε0.ne' hβ0.ne')
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) (mulInvariantVectorField ξ₀) →
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) Y →
    IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) Y m Λ κ B₀ →
    ∃ b₀ : ℝ, ∀ u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      (su2ParamMetric hε0.ne' hβ0.ne').inner 1 ξ₀ u = 0 →
        ∀ v, B₀ 1 u v = b₀ * (su2ParamMetric hε0.ne' hβ0.ne').inner 1 u v := by
  intro _ _ hkill_linv hkill_Y hnh_Y
  have hkill_cond := (su2ParamMetric_isKillingField_mulInvariant_iff hε0 hβ0 ξ₀).mp hkill_linv
  have hhm := su2ParamMilnorBasis_isMilnor hε0 hβ0
  have hric := su2ParamMilnorBasis_metricRicci hε0 hβ0
  dsimp only at hkill_cond hhm hric
  have hL₀ : ∀ (x : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField c x⟫ = ⟪a, c⟫ :=
    su2ParamMetric_inner_mulInvariant_bundle hε0.ne' hβ0.ne'
  obtain ⟨b₀, hb₀⟩ := lieGroup_berger_killing_nh_orth_b hL₀ Y hkill_Y hκ B₀ hnh_Y ξ₀ hY1 hξ₀
    hε0 hβ0 (su2ParamMilnorBasis hε0 hβ0) hhm hric hkill_cond.1 hkill_cond.2.1 hkill_cond.2.2
  refine ⟨b₀, fun u hu v ↦ ?_⟩
  have hi (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      (su2ParamMetric hε0.ne' hβ0.ne').inner 1 a b = ⟪a, b⟫ :=
    (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle
      (su2ParamMetric hε0.ne' hβ0.ne') 1 a b).symm
  have hu' : ⟪ξ₀, u⟫ = 0 := (hi ξ₀ u).symm.trans hu
  rw [hi u v]
  exact hb₀ u hu' v

/-- **Erratum 3 (Section 3.2, line 532, Sentence 1 — full Killing rigidity of $B|_{X^\perp}$)**:
for **any** smooth left-invariant metric $g$ on `TauCeti.SU2`, any $\kappa \ne 0$, any nonzero
left-invariant Killing field $X$, and any $(0,2)$-tensor $B$ solving `\label{eq1.1}`, the
restriction of $B_1$ to $X_1^\perp$ is necessarily a scalar multiple of $g_1$. -/
theorem erratum_sec3_2_killing_forces_repeated_orth_b
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hleft : ∀ (L x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner (L * x) (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x w) = g.inner x v w)
    {m Λ κ : ℝ} (hκ : κ ≠ 0) (X : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x)
    (hX : ∀ x : TauCeti.SU2, X x = mulInvariantVectorField (X 1) x) (hX_ne : X 1 ≠ 0)
    (hkilling :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X)
    (B : ∀ x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ] ℝ)
    (hnh :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle g
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ κ B) :
    ∃ b₀ : ℝ, ∀ u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      g.inner 1 (X 1) u = 0 → ∀ v, B 1 u v = b₀ * g.inner 1 u v := by
  refine Exists.elim (exists_normalForm_metric_su2 g hleft) fun ε h1 ↦
    Exists.elim h1 fun β h2 ↦ Exists.elim h2 fun c h3 ↦ Exists.elim h3 fun g₀ h4 ↦
    Exists.elim h4 fun hε0 h5 ↦ Exists.elim h5 fun hβ0 h6 ↦ ?_
  have hc0 : 0 < c := h6.2.2.1
  have hg := h6.2.2.2
  let Φ := TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, su2ModelSpace)) (n := ∞) g₀⁻¹
  let ad := TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀⁻¹
  let g₀M := su2ParamMetric hε0.ne' hβ0.ne'
  let ξ₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) := ad (c • X 1)
  let Y := VectorField.mpullback 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm (c • X)
  have hΦ_one : Φ 1 = 1 := by
    dsimp only [Φ]
    rw [TauCeti.Lie.conjDiffeomorph_apply, mul_one, inv_inv, inv_mul_cancel]
  have hΦ_mfderiv (w : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 w = ad w := by
    have hm := su2_mfderiv_conjDiffeomorph_mulInvariant g₀⁻¹ 1 w
    have hw1 : mulInvariantVectorField w 1 = w := mulInvariantVectorField_one w
    change mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 (mulInvariantVectorField w 1) =
      mulInvariantVectorField (ad w) (Φ 1) at hm
    rw [hw1, hΦ_one, mulInvariantVectorField_one] at hm
    exact hm
  have hY_props := err2_normalForm_Y_props hε0 hβ0 hc0 g₀ Φ hΦ_one
    (su2_mfderiv_conjDiffeomorph_mulInvariant g₀⁻¹) g hg X hX hX_ne hkilling
  dsimp only at hY_props
  obtain ⟨hY1, hξ₀_ne, hkill_linv, hkill_Y⟩ := hY_props
  have hnh_Y :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g₀M.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle g₀M
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) Y m (c * Λ) κ (pushforwardBilin Φ B) :=
    nh_homothety_pullback_B g₀M g hc0 Φ hg X B hnh
  obtain ⟨b₀', hb₀'⟩ := su2Param_nh_killing_orth_b hε0 hβ0 hκ ξ₀ hξ₀_ne Y hY1
    (pushforwardBilin Φ B) hkill_linv hkill_Y hnh_Y
  exact err2_orth_b_pullback_finish g g₀M hc0 Φ hΦ_one ad hΦ_mfderiv (X 1) ξ₀
    (ContinuousLinearMap.map_smul ad c (X 1)) (hg 1) B hb₀'

private theorem err2_no_three_distinct_of_orth_scalar
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b₀ : ℝ)
    (hb₀ : ∀ u : V, ⟪x, u⟫ = 0 → ∀ v : V, B u v = b₀ * ⟪u, v⟫)
    (e : OrthonormalBasis (Fin 3) ℝ V)
    (hdiag : ∀ i j : Fin 3, i ≠ j → B (e i) (e j) = 0) :
    ¬(B (e 0) (e 0) ≠ B (e 1) (e 1) ∧
      B (e 1) (e 1) ≠ B (e 2) (e 2) ∧
      B (e 0) (e 0) ≠ B (e 2) (e 2)) := by
  have hpair {i j : Fin 3} (hij : i ≠ j)
      (hi_ne : B (e i) (e i) ≠ b₀) (hj_ne : B (e j) (e j) ≠ b₀) : False := by
    let u := ⟪x, e j⟫ • e i - ⟪x, e i⟫ • e j
    have hu_orth : ⟪x, u⟫ = 0 := by
      dsimp only [u]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have hBu_i := hb₀ u hu_orth (e i)
    have hBu_j := hb₀ u hu_orth (e j)
    dsimp only [u] at hBu_i hBu_j
    rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hdiag j i hij.symm, mul_zero, sub_zero,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, e.inner_eq_one i,
      e.inner_eq_zero hij.symm, mul_one, mul_zero, sub_zero] at hBu_i
    rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hdiag i j hij, mul_zero, zero_sub,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, e.inner_eq_one j,
      e.inner_eq_zero hij, mul_one, mul_zero, zero_sub] at hBu_j
    have hxj : ⟪x, e j⟫ = 0 := by
      have hmul : ⟪x, e j⟫ * (B (e i) (e i) - b₀) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hi_ne)
    have hxi : ⟪x, e i⟫ = 0 := by
      have hmul : ⟪x, e i⟫ * (B (e j) (e j) - b₀) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hj_ne)
    have hbi := hb₀ (e i) hxi (e i)
    rw [e.inner_eq_one i, mul_one] at hbi
    exact hi_ne hbi
  rintro ⟨h01, h12, h02⟩
  by_cases hb0 : B (e 0) (e 0) = b₀
  · exact h12 (by
      have hb1 : B (e 1) (e 1) ≠ b₀ := hb0 ▸ h01.symm
      have hb2 : B (e 2) (e 2) ≠ b₀ := hb0 ▸ h02.symm
      exact absurd (hpair (by decide : (1 : Fin 3) ≠ 2) hb1 hb2) False.elim)
  · by_cases hb1 : B (e 1) (e 1) = b₀
    · exact h02 (by
        have hb2 : B (e 2) (e 2) ≠ b₀ := hb1 ▸ h12.symm
        exact absurd (hpair (by decide : (0 : Fin 3) ≠ 2) hb0 hb2) False.elim)
    · exact hpair (by decide : (0 : Fin 3) ≠ 1) hb0 hb1

/-- **Erratum 3 (Section 3.2, line 532, Sentence 1 — impossibility of three distinct eigenvalues
of $B_1$ on any Berger or left-invariant solution with Killing $X \ne 0$)**: under the hypotheses
of `erratum_sec3_2_killing_forces_repeated_orth_b`, in **any** $g_1$-orthonormal basis
$\{e_0, e_1, e_2\}$ diagonalizing $B_1$, the three eigenvalues $B_1(e_i, e_i)$ **cannot** be
pairwise distinct. -/
theorem erratum_sec3_2_berger_no_three_distinct_b
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hleft : ∀ (L x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner (L * x) (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x w) = g.inner x v w)
    {m Λ κ : ℝ} (hκ : κ ≠ 0) (X : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x)
    (hX : ∀ x : TauCeti.SU2, X x = mulInvariantVectorField (X 1) x) (hX_ne : X 1 ≠ 0)
    (hkilling :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X)
    (B : ∀ x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ] ℝ)
    (hnh :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle g
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ κ B)
    (e :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)))
    (hdiag : ∀ i j : Fin 3, i ≠ j → B 1 (e i) (e j) = 0) :
    ¬(B 1 (e 0) (e 0) ≠ B 1 (e 1) (e 1) ∧
      B 1 (e 1) (e 1) ≠ B 1 (e 2) (e 2) ∧
      B 1 (e 0) (e 0) ≠ B 1 (e 2) (e 2)) := by
  have h0 := erratum_sec3_2_killing_forces_repeated_orth_b g hleft (m := m) (Λ := Λ) hκ X hX hX_ne
    hkilling B hnh
  obtain ⟨b₀, hb₀⟩ := h0
  let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
    ⟨g.toRiemannianMetric⟩
  have hi (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      g.inner 1 a b = ⟪a, b⟫ :=
    (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g 1 a b).symm
  have hb₀' (u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) (hu : ⟪X 1, u⟫ = 0)
      (v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      B 1 u v = b₀ * ⟪u, v⟫ := by
    rw [← hi]; exact hb₀ u (hi (X 1) u ▸ hu) v
  exact err2_no_three_distinct_of_orth_scalar (X 1) (B 1) b₀ hb₀' e hdiag

end ErrataSec32Theorems

end Papers.arxiv_2409_00910
