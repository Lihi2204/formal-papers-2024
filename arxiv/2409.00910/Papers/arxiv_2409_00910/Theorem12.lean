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

public import Papers.arxiv_2409_00910.SU2KillingRigidity
public import Papers.arxiv_2409_00910.SU2MilnorTensors

import Papers.arxiv_2409_00910.HomothetyTransfer
import Papers.arxiv_2409_00910.SU2NonBerger
import Papers.arxiv_2409_00910.Theorem11

/-!
# Theorem 1.2: Non-Extreme $\mathrm{SU}(2)$ Horizons and Sufficiency Analysis

This module formalizes **Theorem 1.2** (`\label{theorem1.2}`, Section 3.2,
`\label{eq3.11}`–`\label{eq3.12}`) of `arXiv:2409.00910v1`, building on left-invariant tensor
helpers in `SU2MilnorTensors.lean` and left-invariant Killing rigidity in `SU2KillingRigidity.lean`:
1. **Part I (`theorem1_2_existence`, `theorem1_2_nonBerger_offDiag_existence`)**: for every
   $m > 0$ and $\Lambda \in \mathbb{R}$, there exist left-invariant solutions $(\gamma, X, B)$ to
   `\label{eq1.1}` with $\kappa \ne 0$, nonzero left-invariant Killing $X$, and Milnor-diagonal
   left-invariant $B$; moreover, dropping $\mathcal{L}_X\gamma = 0$ and Milnor-diagonality yields
   non-Berger solutions (`¬IsBergerSphereMetric`) with pairwise distinct Ricci eigenvalues and
   off-diagonal $B$.
2. **Part II (`theorem1_2_sufficient_milnorDiag`, `theorem1_2_sufficient_general`,
   `theorem1_2_sufficient_general_of_leftInvariant_B`)**: if $X \ne 0$ and $B$ are left-invariant
   with $X^\perp$ a repeated-eigenvalue eigenspace of $B$ (in particular, Milnor-diagonal $B$ with
   $b_a = b_b$ for $a, b \ne i$ and $X = k E_i$, $k \ne 0$, or arbitrary smooth $X$ when $m \ne 0$
   and $B$ is left-invariant via Lemma 2.8), then $\mathcal{L}_X\gamma = 0$ and all metric and
   symmetry conclusions of Theorem 1.1 hold.
3. **Parts III & IV (`theorem1_2_not_necessary`, `theorem1_2_kappa_zero_limit`)**: having a repeated
   eigenvalue of $B$ on $X^\perp$ is not necessary for a Berger sphere solution (witnessed by
   $\varepsilon = \beta = 1/2$, non-Killing $X = E_1$); on the round 3-sphere $\varepsilon = \beta =
   1$ solutions exist for all $\kappa \ne 0, k \ne 0$, and for every solution $(\gamma_1, X, B)$
   with left-invariant $X \ne 0$, $X$ is Killing and $B_1$ has repeated eigenvalue $(2-\Lambda)/
   \kappa$ on $X_1^\perp$ distinct from its eigenvalue along $X_1$; finally, in any convergent
   $\kappa_n \to 0$ limit $(\varepsilon_n, \beta_n, \Lambda_n) \to (\varepsilon_0, \beta_0,
   \Lambda_0)$ with bounded $(\rho_1 - \Lambda_n)/\kappa_n$ and $(\rho_2 - \Lambda_n)/\kappa_n$,
   we recover $\rho_1 = \rho_2 = \Lambda_0$ and the limiting Ricci eigenvalues agree with those of a
   Berger sphere metric.

## Main declarations

* `Papers.arxiv_2409_00910.theorem1_2_existence`,
  `Papers.arxiv_2409_00910.theorem1_2_nonBerger_offDiag_existence`,
  `Papers.arxiv_2409_00910.theorem1_2_sufficient_milnorDiag`,
  `Papers.arxiv_2409_00910.theorem1_2_sufficient_general`,
  `Papers.arxiv_2409_00910.theorem1_2_sufficient_general_of_leftInvariant_B`,
  `Papers.arxiv_2409_00910.theorem1_2_not_necessary`,
  `Papers.arxiv_2409_00910.theorem1_2_kappa_zero_limit`: Theorem 1.2.

## Source correspondence

In `main.tex` (`arXiv:2409.00910v1`):
* `\label{theorem1.2}` (line 130) & Section 3.2 (`\label{eq3.11}`–`\label{eq3.12}`, lines
  513–535): all declarations above.

## Formalization Notes

* `\label{theorem1.2}` proof in Section 3.2 (lines 513–532) contains two false claims regarding
  non-Berger left-invariant metrics with Killing $X \ne 0$ and distinct $b_i$ under
  $\rho_1 = \rho_2$; explicit formal disproofs are provided in `ErrataSec32.lean` using
  `SU2KillingRigidity.lean`.
-/

public section

open Bundle CovariantDerivative Filter Manifold Matrix VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2409_00910

section CompactHelper

private theorem su2_compactSpace_aux :
    @CompactSpace TauCeti.SU2 inferInstance := inferInstance

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

private theorem su2_compactSpace : CompactSpace TauCeti.SU2 := by
  have heq := Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℂ
  change @CompactSpace TauCeti.SU2
    (@instTopologicalSpaceSubtype (Matrix (Fin 2) (Fin 2) ℂ)
      (· ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℂ))
  rw [heq]
  exact su2_compactSpace_aux

end CompactHelper

section AbstractLieHelpers

private theorem theorem1_2_nonBerger_offDiag_alg_abstract
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L) {m Λ : ℝ} (hm : m ≠ 0)
    (hm_mil : LieAlgebra.IsMilnorBasis E (2 * (1 / 2) / (3 / 4)) (2 * (3 / 4) / (1 / 2))
      (2 / ((1 / 2) * (3 / 4))))
    (hric : LieAlgebra.metricRicci (E 0) (E 0) = ricciEigenvalue₁ (1 / 2) (3 / 4) ∧
      LieAlgebra.metricRicci (E 1) (E 1) = ricciEigenvalue₂ (1 / 2) (3 / 4) ∧
      LieAlgebra.metricRicci (E 2) (E 2) = ricciEigenvalue₃ (1 / 2) (3 / 4))
    (B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (hB_symm : ∀ u v : L, B₀ u v = B₀ v u)
    (hB_vals : ∀ u v : L,
      B₀ u v =
        (ricciEigenvalue₁ (1 / 2) (3 / 4) - Λ) * (⟪E 0, u⟫ * ⟪E 0, v⟫) +
          (ricciEigenvalue₂ (1 / 2) (3 / 4) - Λ) * (⟪E 1, u⟫ * ⟪E 1, v⟫) +
          (ricciEigenvalue₃ (1 / 2) (3 / 4) - Λ - 1 / m) * (⟪E 2, u⟫ * ⟪E 2, v⟫) +
          (((1 / 2 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2) / ((1 / 2 : ℝ) * (3 / 4))) *
            (⟪E 0, u⟫ * ⟪E 1, v⟫ + ⟪E 1, u⟫ * ⟪E 0, v⟫)) :
    IsAlgebraicNearHorizon (E 2) m Λ 1 B₀ := by
  have hlie := algLieDerivMetric_milnor E (by norm_num) (by norm_num) hm_mil (E 2)
  refine isAlgebraicNearHorizon_of_orthonormalBasis E (E 2) m Λ 1 B₀ hm hB_symm fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, hric.1, hric.2.1, hric.2.2,
      hm_mil.metricRicci_eq_zero_of_ne (by decide : (0 : Fin 3) ≠ 1),
      hm_mil.metricRicci_eq_zero_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hm_mil.metricRicci_eq_zero_of_ne (by decide : (1 : Fin 3) ≠ 0),
      hm_mil.metricRicci_eq_zero_of_ne (by decide : (1 : Fin 3) ≠ 2),
      hm_mil.metricRicci_eq_zero_of_ne (by decide : (2 : Fin 3) ≠ 0),
      hm_mil.metricRicci_eq_zero_of_ne (by decide : (2 : Fin 3) ≠ 1),
      hlie.1 0, hlie.1 1, hlie.1 2, hlie.2.1, hlie.2.2.1, hlie.2.2.2,
      algLieDerivMetric_comm (E 2) (E 1) (E 0),
      algLieDerivMetric_comm (E 2) (E 0) (E 2),
      algLieDerivMetric_comm (E 2) (E 2) (E 1),
      E.inner_eq_ite, hB_vals] <;> norm_num; ring

private theorem theorem1_2_not_necessary_alg_abstract
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L) {m Λ : ℝ} (hm : m ≠ 0)
    (hm_mil : LieAlgebra.IsMilnorBasis E (2 * (1 / 2) / (1 / 2)) (2 * (1 / 2) / (1 / 2))
      (2 / ((1 / 2) * (1 / 2))))
    (hric : LieAlgebra.metricRicci (E 0) (E 0) = ricciEigenvalue₁ (1 / 2) (1 / 2) ∧
      LieAlgebra.metricRicci (E 1) (E 1) = ricciEigenvalue₂ (1 / 2) (1 / 2) ∧
      LieAlgebra.metricRicci (E 2) (E 2) = ricciEigenvalue₃ (1 / 2) (1 / 2))
    (B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (hB_symm : ∀ u v : L, B₀ u v = B₀ v u)
    (hB_vals : ∀ u v : L,
      B₀ u v =
        (-16 - 1 / m - Λ) * (⟪E 0, u⟫ * ⟪E 0, v⟫) + (-16 - Λ) * (⟪E 1, u⟫ * ⟪E 1, v⟫) +
          (32 - Λ) * (⟪E 2, u⟫ * ⟪E 2, v⟫) +
          (-3 : ℝ) * (⟪E 1, u⟫ * ⟪E 2, v⟫ + ⟪E 2, u⟫ * ⟪E 1, v⟫)) :
    IsAlgebraicNearHorizon (E 0) m Λ 1 B₀ ∧
      (¬∃ b₀ : ℝ, ∀ u : L, ⟪E 0, u⟫ = 0 → ∀ v : L, B₀ u v = b₀ * ⟪u, v⟫) ∧
      (∀ u₁ u₂ : L,
        ⟪E 0, u₁⟫ = 0 → ⟪E 0, u₂⟫ = 0 → ⟪u₁, u₁⟫ = 1 → ⟪u₂, u₂⟫ = 1 → ⟪u₁, u₂⟫ = 0 →
        B₀ u₁ u₂ = 0 → B₀ u₁ u₁ ≠ B₀ u₂ u₂) := by
  have hlie := algLieDerivMetric_milnor E (by norm_num) (by norm_num) hm_mil (E 0)
  have halg : IsAlgebraicNearHorizon (E 0) m Λ 1 B₀ := by
    refine isAlgebraicNearHorizon_of_orthonormalBasis E (E 0) m Λ 1 B₀ hm hB_symm fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, hric.1, hric.2.1, hric.2.2,
        hm_mil.metricRicci_eq_zero_of_ne (by decide : (0 : Fin 3) ≠ 1),
        hm_mil.metricRicci_eq_zero_of_ne (by decide : (0 : Fin 3) ≠ 2),
        hm_mil.metricRicci_eq_zero_of_ne (by decide : (1 : Fin 3) ≠ 0),
        hm_mil.metricRicci_eq_zero_of_ne (by decide : (1 : Fin 3) ≠ 2),
        hm_mil.metricRicci_eq_zero_of_ne (by decide : (2 : Fin 3) ≠ 0),
        hm_mil.metricRicci_eq_zero_of_ne (by decide : (2 : Fin 3) ≠ 1),
        hlie.1 0, hlie.1 1, hlie.1 2, hlie.2.1, hlie.2.2.1, hlie.2.2.2,
        algLieDerivMetric_comm (E 0) (E 1) (E 0),
        algLieDerivMetric_comm (E 0) (E 0) (E 2),
        algLieDerivMetric_comm (E 0) (E 2) (E 1),
        E.inner_eq_ite, hB_vals, ricciEigenvalue₁_def, ricciEigenvalue₂_def,
        ricciEigenvalue₃_def] <;> norm_num
  have hnot_scalar : ¬∃ b₀ : ℝ, ∀ u : L, ⟪E 0, u⟫ = 0 → ∀ v : L, B₀ u v = b₀ * ⟪u, v⟫ := by
    rintro ⟨b₀, hb₀⟩
    have h12 := hb₀ (E 1) (E.inner_eq_zero (by decide)) (E 2)
    simp only [hB_vals, E.inner_eq_ite] at h12
    norm_num at h12
  have hdistinct : ∀ u₁ u₂ : L,
      ⟪E 0, u₁⟫ = 0 → ⟪E 0, u₂⟫ = 0 → ⟪u₁, u₁⟫ = 1 → ⟪u₂, u₂⟫ = 1 → ⟪u₁, u₂⟫ = 0 →
      B₀ u₁ u₂ = 0 → B₀ u₁ u₁ ≠ B₀ u₂ u₂ := by
    intro u₁ u₂ h01 h02 hn1 hn2 h12 hB12 hBeq
    have hrepr1 : u₁ = ⟪E 1, u₁⟫ • E 1 + ⟪E 2, u₁⟫ • E 2 := by
      have h := (E.sum_repr' u₁).symm
      rw [Fin.sum_univ_three, h01, zero_smul, zero_add] at h
      exact h
    have hrepr2 : u₂ = ⟪E 1, u₂⟫ • E 1 + ⟪E 2, u₂⟫ • E 2 := by
      have h := (E.sum_repr' u₂).symm
      rw [Fin.sum_univ_three, h02, zero_smul, zero_add] at h
      exact h
    let a₁ := ⟪E 1, u₁⟫; let b₁ := ⟪E 2, u₁⟫
    let a₂ := ⟪E 1, u₂⟫; let b₂ := ⟪E 2, u₂⟫
    have hs1 : a₁ ^ 2 + b₁ ^ 2 = 1 := by
      have h := hn1; conv_lhs at h => rw [hrepr1]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        E.inner_eq_one, E.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2),
        E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)] at h
      linarith
    have hs2 : a₂ ^ 2 + b₂ ^ 2 = 1 := by
      have h := hn2; conv_lhs at h => rw [hrepr2]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        E.inner_eq_one, E.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2),
        E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)] at h
      linarith
    have hs12 : a₁ * a₂ + b₁ * b₂ = 0 := by
      have h := h12; conv_lhs at h => rw [hrepr1, hrepr2]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        E.inner_eq_one, E.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2),
        E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)] at h
      linarith
    let d := a₁ * b₂ - b₁ * a₂
    have hd2 : d ^ 2 = 1 := by
      linear_combination (a₂ ^ 2 + b₂ ^ 2) * hs1 + hs2 - (a₁ * a₂ + b₁ * b₂) * hs12
    have ha2 : a₂ = -d * b₁ := by
      linear_combination a₁ * hs12 - a₂ * hs1
    have hb2 : b₂ = d * a₁ := by
      linear_combination b₁ * hs12 - b₂ * hs1
    have hBval (w₁ w₂ : L) (hw01 : ⟪E 0, w₁⟫ = 0) (hw02 : ⟪E 0, w₂⟫ = 0) :
        B₀ w₁ w₂ = (-16 - Λ) * (⟪E 1, w₁⟫ * ⟪E 1, w₂⟫) + (32 - Λ) * (⟪E 2, w₁⟫ * ⟪E 2, w₂⟫) +
          (-3 : ℝ) * (⟪E 1, w₁⟫ * ⟪E 2, w₂⟫ + ⟪E 2, w₁⟫ * ⟪E 1, w₂⟫) := by
      rw [hB_vals, hw01, hw02]
      ring
    have h11_eq := hBval u₁ u₁ h01 h01
    have h22_eq := hBval u₂ u₂ h02 h02
    have h12_eq := hBval u₁ u₂ h01 h02
    have hdisc : (B₀ u₁ u₁ - B₀ u₂ u₂) ^ 2 + 4 * B₀ u₁ u₂ ^ 2 = 2340 := by
      rw [h11_eq, h22_eq, h12_eq]
      change ((-16 - Λ) * (a₁ * a₁) + (32 - Λ) * (b₁ * b₁) + (-3) * (a₁ * b₁ + b₁ * a₁) -
          ((-16 - Λ) * (a₂ * a₂) + (32 - Λ) * (b₂ * b₂) + (-3) * (a₂ * b₂ + b₂ * a₂))) ^ 2 +
        4 * ((-16 - Λ) * (a₁ * a₂) + (32 - Λ) * (b₁ * b₂) +
          (-3) * (a₁ * b₂ + b₁ * a₂)) ^ 2 = 2340
      rw [ha2, hb2]
      have hA :
          (-16 - Λ) * (-d * b₁ * (-d * b₁)) + (32 - Λ) * (d * a₁ * (d * a₁)) +
              (-3) * (-d * b₁ * (d * a₁) + d * a₁ * (-d * b₁)) =
            (-16 - Λ) * b₁ ^ 2 + (32 - Λ) * a₁ ^ 2 + 6 * a₁ * b₁ := by
        calc
          _ = ((-16 - Λ) * b₁ ^ 2 + (32 - Λ) * a₁ ^ 2 + 6 * a₁ * b₁) * d ^ 2 := by ring
          _ = (-16 - Λ) * b₁ ^ 2 + (32 - Λ) * a₁ ^ 2 + 6 * a₁ * b₁ := by rw [hd2, mul_one]
      have hB :
          (-16 - Λ) * (a₁ * (-d * b₁)) + (32 - Λ) * (b₁ * (d * a₁)) +
              (-3) * (a₁ * (d * a₁) + b₁ * (-d * b₁)) =
            d * (48 * a₁ * b₁ - 3 * (a₁ ^ 2 - b₁ ^ 2)) := by ring
      rw [hA, hB, mul_pow, hd2, one_mul]
      have hsq_id :
          ((-16 - Λ) * (a₁ * a₁) + (32 - Λ) * (b₁ * b₁) + (-3) * (a₁ * b₁ + b₁ * a₁) -
              ((-16 - Λ) * b₁ ^ 2 + (32 - Λ) * a₁ ^ 2 + 6 * a₁ * b₁)) ^ 2 +
            4 * (48 * a₁ * b₁ - 3 * (a₁ ^ 2 - b₁ ^ 2)) ^ 2 =
            2340 * (a₁ ^ 2 + b₁ ^ 2) ^ 2 := by ring
      rw [hsq_id, hs1]; norm_num
    rw [hBeq, hB12] at hdisc
    norm_num at hdisc
  exact ⟨halg, hnot_scalar, hdistinct⟩

end AbstractLieHelpers

section Theorem12Parts

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

private theorem isNearHorizonGeometry_su2Param_diag {ε β m Λ κ k : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hm : m ≠ 0) (hκ : κ ≠ 0) (i₀ : Fin 3)
    (b : Fin 3 → ℝ)
    (hb : ∀ i : Fin 3, b i =
      ((match i with
        | 0 => ricciEigenvalue₁ ε β
        | 1 => ricciEigenvalue₂ ε β
        | 2 => ricciEigenvalue₃ ε β) - Λ - if i = i₀ then k ^ 2 / m else 0) / κ) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε.ne' hβ.ne')
    let E := su2ParamMilnorBasis hε hβ
    let B₀ := su2MilnorDiagBilin hε hβ (b 0) (b 1) (b 2)
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) (mulInvariantVectorField (k • E i₀)) →
    IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
      (mulInvariantVectorField (k • E i₀)) m Λ κ (su2LeftInvariantTensor B₀) := by
  intro _ _ E B₀ hkill
  have hL : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
    su2ParamMetric_inner_mulInvariant_bundle hε.ne' hβ.ne'
  refine (isNearHorizonGeometry_mulInvariant_iff hL (k • E i₀) m Λ κ
    (su2LeftInvariantTensor B₀) (su2LeftInvariantTensor_leftInv B₀)).mpr ?_
  have hlie0 :
      let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
      let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
        (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
      ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
        algLieDerivMetric (k • E i₀) u v = 0 := by
    intro _ _ u v
    have _ :=
      LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    have hld := lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric hL (k • E i₀) u v 1
    dsimp only at hld
    rw [← hld]
    have h0 := (TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero.mp hkill).2 1
    rw [h0]; rfl
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ :=
    LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have _ :=
    LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have hhm := su2ParamMilnorBasis_isMilnor hε hβ
  have hric := su2ParamMilnorBasis_metricRicci hε hβ
  dsimp only at hhm hric hlie0
  rw [su2LeftInvariantTensor_at_one]
  refine isAlgebraicNearHorizon_su2Param_diag E hm hκ i₀ hhm hric hlie0 b hb B₀
    (su2MilnorDiagBilin_symm hε hβ (b 0) (b 1) (b 2)) fun i j ↦ ?_
  dsimp only [B₀, E]
  rw [su2MilnorDiagBilin_apply]
  fin_cases i <;> fin_cases j <;> simp [(su2ParamMilnorBasis hε hβ).inner_eq_ite]

/-- **Theorem 1.2, Part I (`\label{theorem1.2}`, `\label{eq3.11}`–`\label{eq3.12}`)**: for any
$m > 0$ and $\Lambda \in \mathbb{R}$, the left-invariant Berger metric $\gamma =
\mathrm{su2ParamMetric}\;(1/2)\;(1/2)$ on $\mathrm{SU}(2)$ solves `\label{eq1.1}` with nonzero
left-invariant Killing field $X = E_3$, $\kappa = 1 \ne 0$, and left-invariant Milnor-diagonal
$B$. -/
theorem theorem1_2_existence {m : ℝ} (hm : 0 < m) (Λ : ℝ) :
    let ε : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    have hε : 0 < ε := by norm_num
    have hβ : 0 < β := by norm_num
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε.ne' hβ.ne')
    let E := su2ParamMilnorBasis hε hβ
    let X : Π g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g :=
      mulInvariantVectorField (E 2)
    let B₀ := su2MilnorDiagBilin hε hβ
      (ricciEigenvalue₁ ε β - Λ) (ricciEigenvalue₂ ε β - Λ) (ricciEigenvalue₃ ε β - Λ - 1 / m)
    X 1 ≠ 0 ∧
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X ∧
      (∀ i j : Fin 3, i ≠ j → B₀ (E i) (E j) = 0) ∧
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ 1 (su2LeftInvariantTensor B₀) := by
  intro ε β hε hβ _ _ E X B₀
  have hX_ne : X (1 : TauCeti.SU2) ≠ 0 := by
    dsimp only [X]
    rw [mulInvariantVectorField_one]
    exact orthonormalBasis_ne_zero E 2
  have hkill : TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace)
      (mulInvariantVectorField ((1 : ℝ) • E 2)) := by
    have hk_iff := su2ParamMetric_isKillingField_mulInvariant_iff hε hβ (E 2)
    dsimp only at hk_iff
    rw [one_smul, hk_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [E]
      rw [(su2ParamMilnorBasis hε hβ).inner_eq_zero (by decide)]
      ring
    · dsimp only [E]
      rw [(su2ParamMilnorBasis hε hβ).inner_eq_zero (by decide)]
      ring
    · norm_num [ε, β]
  have hnh := isNearHorizonGeometry_su2Param_diag (m := m) (Λ := Λ) (κ := (1 : ℝ)) (k := (1 : ℝ))
    hε hβ hm.ne' one_ne_zero 2
    ![ricciEigenvalue₁ ε β - Λ, ricciEigenvalue₂ ε β - Λ, ricciEigenvalue₃ ε β - Λ - 1 / m]
    (fun i ↦ by fin_cases i <;> simp) hkill
  refine ⟨hX_ne, by simpa only [X, one_smul] using hkill, fun i j hij ↦ ?_,
    by simpa [X, B₀] using hnh⟩
  dsimp only [B₀, E]
  rw [su2MilnorDiagBilin_apply]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [(su2ParamMilnorBasis hε hβ).inner_eq_ite]
  · simp [(su2ParamMilnorBasis hε hβ).inner_eq_ite]
  · simp [(su2ParamMilnorBasis hε hβ).inner_eq_ite]
  · exact absurd rfl hij
  · simp [(su2ParamMilnorBasis hε hβ).inner_eq_ite]
  · simp [(su2ParamMilnorBasis hε hβ).inner_eq_ite]
  · simp [(su2ParamMilnorBasis hε hβ).inner_eq_ite]
  · exact absurd rfl hij

/-- **Theorem 1.2, Part I (non-Berger off-diagonal complement)**: dropping $\mathcal{L}_X\gamma = 0$
and Milnor-diagonality of $B$, for any $m > 0$ and $\Lambda \in \mathbb{R}$ the non-Berger metric
$\varepsilon = 1/2, \beta = 3/4$ (with pairwise distinct Ricci eigenvalues) solves `\label{eq1.1}`
with nonzero left-invariant $X = E_3$, $\kappa = 1$, and symmetric off-diagonal $B$ having
$B(E_1, E_2) = (\varepsilon^2 - \beta^2)/(\varepsilon\beta)$. -/
theorem theorem1_2_nonBerger_offDiag_existence {m : ℝ} (hm : 0 < m) (Λ : ℝ) :
    let ε : ℝ := 1 / 2
    let β : ℝ := 3 / 4
    have hε : 0 < ε := by norm_num
    have hβ : 0 < β := by norm_num
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε.ne' hβ.ne')
    let E := su2ParamMilnorBasis hε hβ
    let X : Π g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g :=
      mulInvariantVectorField (E 2)
    let b₁₂ : ℝ := (ε ^ 2 - β ^ 2) / (ε * β)
    let B₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ :=
      su2MilnorDiagBilin hε hβ (ricciEigenvalue₁ ε β - Λ) (ricciEigenvalue₂ ε β - Λ)
        (ricciEigenvalue₃ ε β - Λ - 1 / m) +
      su2MilnorOffDiagBilin hε hβ 0 1 b₁₂
    ¬IsBergerSphereParams ε β ∧
      ¬IsBergerSphereMetric (su2ParamMetric hε.ne' hβ.ne') ∧
      ricciEigenvalue₁ ε β ≠ ricciEigenvalue₂ ε β ∧
      ricciEigenvalue₂ ε β ≠ ricciEigenvalue₃ ε β ∧
      X 1 ≠ 0 ∧
      ¬TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X ∧
      B₀ (E 2) (E 2) < ricciEigenvalue₃ ε β - Λ ∧
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ 1 (su2LeftInvariantTensor B₀) := by
  intro ε β hε hβ _ _ E X b₁₂ B₀
  have hnb : ¬IsBergerSphereParams ε β := by
    rw [isBergerSphereParams_iff]; norm_num [ε, β]
  have hr12 : ricciEigenvalue₁ ε β ≠ ricciEigenvalue₂ ε β := by
    rw [ricciEigenvalue₁_def, ricciEigenvalue₂_def]; norm_num [ε, β]
  have hr23 : ricciEigenvalue₂ ε β ≠ ricciEigenvalue₃ ε β := by
    rw [ricciEigenvalue₂_def, ricciEigenvalue₃_def]; norm_num [ε, β]
  have hr13 : ricciEigenvalue₁ ε β ≠ ricciEigenvalue₃ ε β := by
    rw [ricciEigenvalue₁_def, ricciEigenvalue₃_def]; norm_num [ε, β]
  have hnot_metric : ¬IsBergerSphereMetric (su2ParamMetric hε.ne' hβ.ne') :=
    not_isBergerSphereMetric_of_pairwise_distinct_ricci hε hβ hr12 hr23 hr13
  have hX_ne : X 1 ≠ 0 := by
    dsimp only [X]
    rw [mulInvariantVectorField_one]
    exact orthonormalBasis_ne_zero E 2
  have hnot_kill : ¬TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X := by
    intro hk
    exact hnb (isBergerSphereParams_of_nonzero_leftInvariant_killing hε hβ
      (E 2) (orthonormalBasis_ne_zero E 2) hk)
  have hB22 : B₀ (E 2) (E 2) < ricciEigenvalue₃ ε β - Λ := by
    have hlt : 0 < 1 / m := one_div_pos.mpr hm
    dsimp only [B₀, E]
    simp only [LinearMap.add_apply, su2MilnorDiagBilin_apply, su2MilnorOffDiagBilin_apply,
      (su2ParamMilnorBasis hε hβ).inner_eq_ite]
    norm_num
    linarith
  have hL : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
    su2ParamMetric_inner_mulInvariant_bundle hε.ne' hβ.ne'
  have hnh : IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ 1 (su2LeftInvariantTensor B₀) := by
    refine (isNearHorizonGeometry_mulInvariant_iff hL (E 2) m Λ 1 (su2LeftInvariantTensor B₀)
      (su2LeftInvariantTensor_leftInv B₀)).mpr ?_
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    let _ :=
      LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    have _ :=
      LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    have hhm := su2ParamMilnorBasis_isMilnor hε hβ
    have hric := su2ParamMilnorBasis_metricRicci hε hβ
    dsimp only at hhm hric
    rw [su2LeftInvariantTensor_at_one]
    exact theorem1_2_nonBerger_offDiag_alg_abstract E hm.ne' hhm hric B₀
      (fun u v ↦ by
        simp only [B₀, LinearMap.add_apply, su2MilnorDiagBilin_apply,
          su2MilnorOffDiagBilin_apply]; ring)
      (fun u v ↦ by
        simp only [B₀, E, LinearMap.add_apply, su2MilnorDiagBilin_apply,
          su2MilnorOffDiagBilin_apply, b₁₂, ε, β])
  exact ⟨hnb, hnot_metric, hr12, hr23, hX_ne, hnot_kill, hB22, hnh⟩

/-- **Theorem 1.2, Part II (`\label{theorem1.2}`, `\label{eq3.11}`–`\label{eq3.12}`)**: for any
`su2ParamMetric ε β` ($\varepsilon, \beta \in (0, 1]$), $\kappa \in \mathbb{R}$, $k \ne 0$, and any
Milnor basis axis $i : \mathrm{Fin}\,3$ with $X = k E_i$ and Milnor-diagonal left-invariant $B$,
$X$ is Killing and the conclusions of Theorem 1.1 hold. -/
theorem theorem1_2_sufficient_milnorDiag {ε β m Λ κ k : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hk : k ≠ 0) (i : Fin 3)
    (B : ∀ g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) g →ₗ[ℝ] ℝ)
    (hB : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      B g (mulInvariantVectorField a g) (mulInvariantVectorField c g) = B 1 a c)
    (hnh :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε0.ne' hβ0.ne')
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
        (mulInvariantVectorField (k • su2ParamMilnorBasis hε0 hβ0 i)) m Λ κ B)
    (hdiag :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      ∀ a b : Fin 3, a ≠ b →
        B 1 (su2ParamMilnorBasis hε0 hβ0 a) (su2ParamMilnorBasis hε0 hβ0 b) = 0) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace)
        (mulInvariantVectorField (k • su2ParamMilnorBasis hε0 hβ0 i)) ∧
      IsBergerSphereParams ε β ∧
      IsBergerSphereMetric (su2ParamMetric hε0.ne' hβ0.ne') ∧
      ∃ Φ : TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2,
        Function.Injective (fun g : TauCeti.SU2 ↦ Φ (g, 1)) ∧
          Function.Injective (fun z : Circle ↦ Φ (1, z)) ∧
          ∀ (g : TauCeti.SU2) (z : Circle), Commute (Φ (g, 1)) (Φ (1, z)) := by
  intro _
  have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε0.ne' hβ0.ne')
  dsimp only at hnh hdiag
  have _ : CompactSpace TauCeti.SU2 := su2_compactSpace
  have hL : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
    su2ParamMetric_inner_mulInvariant_bundle hε0.ne' hβ0.ne'
  have hkill : TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace)
      (mulInvariantVectorField (k • su2ParamMilnorBasis hε0 hβ0 i)) := by
    refine proposition2_7_manifold hL
      (let _ := LieAlgebra.normedLieRingTangentSpaceOne
         (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
       let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
         (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
       TauCeti.isUnimodular_groupLieAlgebra_of_compactSpace)
      (k • su2ParamMilnorBasis hε0 hβ0 i) m Λ κ B hB hnh ?_
    intro _ _ _
    have hhm := su2ParamMilnorBasis_isMilnor hε0 hβ0
    dsimp only at hhm
    have halg := (isNearHorizonGeometry_mulInvariant_iff hL
      (k • su2ParamMilnorBasis hε0 hβ0 i) m Λ κ B hB).mp hnh
    dsimp only at halg
    rw [lemma3_1_diag_eq_zero hhm halg.2.1 hdiag, mul_zero]
  have hne0 : k • su2ParamMilnorBasis hε0 hβ0 i ≠ 0 :=
    smul_ne_zero hk (orthonormalBasis_ne_zero (su2ParamMilnorBasis hε0 hβ0) i)
  have hberger := isBergerSphereParams_of_nonzero_leftInvariant_killing
    hε0 hβ0 (k • su2ParamMilnorBasis hε0 hβ0 i) hne0 hkill
  exact ⟨hkill, hberger, IsBergerSphereMetric.of_params hε0 hε1 hβ0 hβ1 hberger,
    exists_su2U1Isom_of_isBergerSphereParams hε0 hβ0 hberger⟩

/-- **Theorem 1.2, Part II (`\label{theorem1.2}`, general coordinate-free form)**: for any smooth
left-invariant Riemannian metric $\gamma$ on `TauCeti.SU2`, left-invariant $X$ with $X_1 \ne 0$,
and left-invariant symmetric $(0,2)$-tensor $B$ solving `\label{eq1.1}` such that $X^\perp$ is an
eigenspace of $B$ with repeated eigenvalue $b_0$, we have $\mathcal{L}_X\gamma = 0$, $\gamma$ is
a Berger sphere metric, and $\mathrm{Isom}(\mathrm{SU}(2), \gamma)$ contains commuting faithful
$\mathrm{SU}(2)$ and $\mathrm{U}(1)$ subgroups. -/
theorem theorem1_2_sufficient_general
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hleft : ∀ (L x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner (L * x) (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x w) = g.inner x v w)
    {m Λ κ : ℝ} (X : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x)
    (hX : ∀ x : TauCeti.SU2, X x = mulInvariantVectorField (X 1) x) (hX_ne : X 1 ≠ 0)
    (B : ∀ x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ] ℝ)
    (hB : ∀ (x : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      B x (mulInvariantVectorField a x) (mulInvariantVectorField c x) = B 1 a c)
    (hnh :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle g
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ κ B)
    (hrep : ∃ b₀ : ℝ, ∀ u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      g.inner 1 (X 1) u = 0 → ∀ v, B 1 u v = b₀ * g.inner 1 u v) :
    let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
      ⟨g.toRiemannianMetric⟩
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X ∧
      IsBergerSphereMetric g ∧
      ∃ Φ : TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2,
        Function.Injective (fun s : TauCeti.SU2 ↦ Φ (s, 1)) ∧
          Function.Injective (fun z : Circle ↦ Φ (1, z)) ∧
          ∀ (s : TauCeti.SU2) (z : Circle), Commute (Φ (s, 1)) (Φ (1, z)) := by
  intro _
  have _ := Bundle.instIsContMDiffRiemannianBundle g
  dsimp only at hnh
  have hL : ∀ (x : TauCeti.SU2) (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫ := by
    intro x a b
    rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g,
      Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g]
    exact su2_leftInvariant_inner_mulInvariant_of_mul_left g hleft x a b
  have hkill : TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X := by
    have _ : CompactSpace TauCeti.SU2 := su2_compactSpace
    obtain ⟨b₀, hb₀⟩ := hrep
    have hi (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
        g.inner 1 a c = ⟪a, c⟫ :=
      (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g 1 a c).symm
    have hb₀' (u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) (hu : ⟪X 1, u⟫ = 0)
        (v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
        B 1 u v = b₀ * ⟪u, v⟫ := by
      rw [← hi]; exact hb₀ u (hi (X 1) u ▸ hu) v
    have hX_fun : X = mulInvariantVectorField (X 1) := funext hX
    have hnh' : IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
        (mulInvariantVectorField (X 1)) m Λ κ B := hX_fun ▸ hnh
    have hB_symm : ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
        B 1 u v = B 1 v u := fun u v ↦ hnh.symm_transverse 1 u v
    refine hX_fun ▸ proposition2_7_manifold hL
      (let _ := LieAlgebra.normedLieRingTangentSpaceOne
         (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
       let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
         (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
       TauCeti.isUnimodular_groupLieAlgebra_of_compactSpace)
      (X 1) m Λ κ B hB hnh' ?_
    intro _ _ _
    have _ : LieAlgebra.IsUnimodular ℝ (TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :=
      TauCeti.isUnimodular_groupLieAlgebra_of_compactSpace
    rw [innerAlgDivergence_eq_zero_of_orth_scalar (X 1) hX_ne (B 1) hB_symm b₀ hb₀', mul_zero]
  obtain ⟨hberg, Φ, hΦ⟩ :=
    isBergerSphereMetric_of_nonzero_leftInvariant_killing g hleft X hX hX_ne hkill
  exact ⟨hkill, hberg, Φ, hΦ⟩

private theorem lieGroup_ricciTensor_mulInvariant_eq_one_t12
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

/-- **Theorem 1.2, Part II (dropping left-invariance of $X$ via Lemma 2.8)**: when $m \ne 0$
and $B$ is left-invariant, left-invariance of any smooth solution field $X$ follows automatically
from Lemma 2.8, so the conclusions of Theorem 1.1 hold whenever $X_1 \ne 0$ and $B|_{X_1^\perp}$
is scalar. -/
theorem theorem1_2_sufficient_general_of_leftInvariant_B
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hleft : ∀ (L x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner (L * x) (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x w) = g.inner x v w)
    {m Λ κ : ℝ} (hm : m ≠ 0) (X : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x)
    (hX_ne : X 1 ≠ 0)
    (B : ∀ x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ] ℝ)
    (hB : ∀ (x : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      B x (mulInvariantVectorField a x) (mulInvariantVectorField c x) = B 1 a c)
    (hnh :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle g
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ κ B)
    (hrep : ∃ b₀ : ℝ, ∀ u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      g.inner 1 (X 1) u = 0 → ∀ v, B 1 u v = b₀ * g.inner 1 u v) :
    let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
      ⟨g.toRiemannianMetric⟩
    (∀ x : TauCeti.SU2, X x = mulInvariantVectorField (X 1) x) ∧
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X ∧
      IsBergerSphereMetric g ∧
      ∃ Φ : TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2,
        Function.Injective (fun s : TauCeti.SU2 ↦ Φ (s, 1)) ∧
          Function.Injective (fun z : Circle ↦ Φ (1, z)) ∧
          ∀ (s : TauCeti.SU2) (z : Circle), Commute (Φ (s, 1)) (Φ (1, z)) := by
  intro _
  have _ := Bundle.instIsContMDiffRiemannianBundle g
  dsimp only at hnh
  have _ : CompactSpace TauCeti.SU2 := su2_compactSpace
  have _ : ConnectedSpace TauCeti.SU2 := su2_connectedSpace
  have hL : ∀ (x : TauCeti.SU2) (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫ := by
    intro x a b
    rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g,
      Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g]
    exact su2_leftInvariant_inner_mulInvariant_of_mul_left g hleft x a b
  have hq : ∀ (x : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, su2ModelSpace) X x
          (mulInvariantVectorField a x) (mulInvariantVectorField c x) -
        (1 / m : ℝ) * (⟪X x, mulInvariantVectorField a x⟫ * ⟪X x, mulInvariantVectorField c x⟫) =
      (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, su2ModelSpace) X 1 a c -
        (1 / m : ℝ) * (⟪X 1, a⟫ * ⟪X 1, c⟫) := by
    intro x a c
    have heqx := hnh.equation x (mulInvariantVectorField a x) (mulInvariantVectorField c x)
    have heq1 := hnh.equation 1 a c
    have hric_eq := lieGroup_ricciTensor_mulInvariant_eq_one_t12 hL x a c
    have hL_eq := hL x a c
    have hrhs :
        Λ * ⟪mulInvariantVectorField a x, mulInvariantVectorField c x⟫ +
            κ * B x (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
          Λ * ⟪a, c⟫ + κ * B 1 a c :=
      congrArg₂ (· + ·) (congrArg (Λ * ·) hL_eq) (congrArg (κ * ·) (hB x a c))
    linarith [heqx.trans hrhs, hric_eq, heq1]
  have hX : ∀ x : TauCeti.SU2, X x = mulInvariantVectorField (X 1) x :=
    lemma2_8 hL su2_finrank hm X hnh.contMDiff_field hq
  obtain ⟨hk, hberg, hΦ⟩ := theorem1_2_sufficient_general g hleft X hX hX_ne B hB hnh hrep
  exact ⟨hX, hk, hberg, hΦ⟩

private theorem theorem1_2_round3_alg_abstract
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m Λ κ : ℝ} (hm : m ≠ 0) (hκ : κ ≠ 0)
    (B₁ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X₁ : V) (hX_ne : X₁ ≠ 0)
    (heq_master : ∀ a c : V,
      2 * ⟪a, c⟫ - (1 / m) * (⟪X₁, a⟫ * ⟪X₁, c⟫) = Λ * ⟪a, c⟫ + κ * B₁ a c) :
    (∀ u : V, ⟪X₁, u⟫ = 0 → ∀ v : V, B₁ u v = ((2 - Λ) / κ) * ⟪u, v⟫) ∧
      B₁ X₁ X₁ = ((2 - Λ - ⟪X₁, X₁⟫ / m) / κ) * ⟪X₁, X₁⟫ ∧
      (∀ u : V, ⟪X₁, u⟫ = 0 → ⟪u, u⟫ = 1 →
        let u_par := (1 / Real.sqrt ⟪X₁, X₁⟫) • X₁
        ⟪u_par, u_par⟫ = 1 ∧ ⟪u, u_par⟫ = 0 ∧
          B₁ u u_par = 0 ∧ B₁ u u ≠ B₁ u_par u_par) := by
  have horth_B (u : V) (hu : ⟪X₁, u⟫ = 0) (v : V) :
      B₁ u v = ((2 - Λ) / κ) * ⟪u, v⟫ := by
    have h1 := heq_master u v
    rw [hu, zero_mul, mul_zero, sub_zero] at h1
    have hmul : κ * (B₁ u v - ((2 - Λ) / κ) * ⟪u, v⟫) = 0 := by
      have hsub : κ * (((2 - Λ) / κ) * ⟪u, v⟫) = (2 - Λ) * ⟪u, v⟫ := by field_simp [hκ]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hκ)
  have hpar_B : B₁ X₁ X₁ = ((2 - Λ - ⟪X₁, X₁⟫ / m) / κ) * ⟪X₁, X₁⟫ := by
    have h1 := heq_master X₁ X₁
    have hmul : κ * (B₁ X₁ X₁ - ((2 - Λ - ⟪X₁, X₁⟫ / m) / κ) * ⟪X₁, X₁⟫) = 0 := by
      have hsub : κ * (((2 - Λ - ⟪X₁, X₁⟫ / m) / κ) * ⟪X₁, X₁⟫) =
          (2 - Λ - ⟪X₁, X₁⟫ / m) * ⟪X₁, X₁⟫ := by field_simp [hκ]
      have hdiv : (1 / m) * (⟪X₁, X₁⟫ * ⟪X₁, X₁⟫) = (⟪X₁, X₁⟫ / m) * ⟪X₁, X₁⟫ := by ring
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hκ)
  refine ⟨horth_B, hpar_B, fun u hu_orth hu_norm ↦ ?_⟩
  intro u_par
  have hn_pos : 0 < ⟪X₁, X₁⟫ :=
    lt_of_le_of_ne real_inner_self_nonneg fun h ↦ hX_ne (inner_self_eq_zero.mp h.symm)
  have hsq : Real.sqrt ⟪X₁, X₁⟫ ^ 2 = ⟪X₁, X₁⟫ := Real.sq_sqrt hn_pos.le
  have hup_norm : ⟪u_par, u_par⟫ = 1 := by
    dsimp only [u_par]
    rw [real_inner_smul_left, real_inner_smul_right]
    have hden : Real.sqrt ⟪X₁, X₁⟫ ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hden]
    exact hsq.symm
  have hup_orth : ⟪u, u_par⟫ = 0 := by
    dsimp only [u_par]
    have hcom : ⟪u, X₁⟫ = ⟪X₁, u⟫ := real_inner_comm _ _
    rw [real_inner_smul_right, hcom, hu_orth, mul_zero]
  have hB_off : B₁ u u_par = 0 := by
    rw [horth_B u hu_orth u_par, hup_orth, mul_zero]
  have hB_ne : B₁ u u ≠ B₁ u_par u_par := by
    have hBuu : B₁ u u = (2 - Λ) / κ := by rw [horth_B u hu_orth u, hu_norm, mul_one]
    have hBpp : B₁ u_par u_par = (2 - Λ - ⟪X₁, X₁⟫ / m) / κ := by
      dsimp only [u_par]
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hpar_B]
      calc
        1 / Real.sqrt ⟪X₁, X₁⟫ *
            (1 / Real.sqrt ⟪X₁, X₁⟫ *
              (((2 - Λ - ⟪X₁, X₁⟫ / m) / κ) * ⟪X₁, X₁⟫))
            = (((2 - Λ - ⟪X₁, X₁⟫ / m) / κ) * ⟪X₁, X₁⟫) /
                (Real.sqrt ⟪X₁, X₁⟫ ^ 2) := by ring
        _ = (((2 - Λ - ⟪X₁, X₁⟫ / m) / κ) * ⟪X₁, X₁⟫) / ⟪X₁, X₁⟫ := by rw [hsq]
        _ = (2 - Λ - ⟪X₁, X₁⟫ / m) / κ := by field_simp [hn_pos.ne']
    intro heq
    rw [hBuu, hBpp] at heq
    have hmul : (⟪X₁, X₁⟫ / m) / κ = 0 := by
      have hsub : (2 - Λ) / κ - (2 - Λ - ⟪X₁, X₁⟫ / m) / κ = (⟪X₁, X₁⟫ / m) / κ := by
        field_simp [hκ]; ring
      linarith
    exact (div_ne_zero (div_ne_zero hn_pos.ne' hm) hκ) hmul
  exact ⟨hup_norm, hup_orth, hB_off, hB_ne⟩

private theorem theorem1_2_round3_unicity
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hg : g = su2ParamMetric one_ne_zero one_ne_zero)
    {m Λ κ : ℝ} (hm : 0 < m) (hκ : κ ≠ 0)
    (X : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x)
    (hX : ∀ x : TauCeti.SU2, X x = mulInvariantVectorField (X 1) x) (hX_ne : X 1 ≠ 0)
    (B : ∀ x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ] ℝ)
    (hnh :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ κ B) :
    let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
      ⟨g.toRiemannianMetric⟩
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X ∧
      (∀ u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
        ⟪X 1, u⟫ = 0 → ∀ v, B 1 u v = ((2 - Λ) / κ) * ⟪u, v⟫) ∧
      B 1 (X 1) (X 1) = ((2 - Λ - ⟪X 1, X 1⟫ / m) / κ) * ⟪X 1, X 1⟫ ∧
      (∀ u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
        ⟪X 1, u⟫ = 0 → ⟪u, u⟫ = 1 →
        let u_par := (1 / Real.sqrt ⟪X 1, X 1⟫) • X 1
        ⟪u_par, u_par⟫ = 1 ∧ ⟪u, u_par⟫ = 0 ∧
          B 1 u u_par = 0 ∧ B 1 u u ≠ B 1 u_par u_par) := by
  subst hg
  intro _
  have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric one_ne_zero one_ne_zero)
  have hX_fun : X = mulInvariantVectorField (X 1) := funext hX
  have hkill : TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X := by
    rw [hX_fun]
    exact (su2ParamMetric_isKillingField_mulInvariant_iff zero_lt_one zero_lt_one (X 1)).mpr
      ⟨by simp, by simp, by simp⟩
  have hlie1 : TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, su2ModelSpace) X 1 = 0 :=
    (TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero.mp hkill).2 1
  have heq_master (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      2 * ⟪a, c⟫ - (1 / m) * (⟪X 1, a⟫ * ⟪X 1, c⟫) = Λ * ⟪a, c⟫ + κ * B 1 a c := by
    have heq := hnh.equation 1 a c
    have hric := su2ParamMetric_one_one_ricci 1 a c
    have hinn : (su2ParamMetric one_ne_zero one_ne_zero).inner 1 a c = ⟪a, c⟫ :=
      (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle
        (su2ParamMetric one_ne_zero one_ne_zero) 1 a c).symm
    have hric' :
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, su2ModelSpace) TauCeti.SU2).ricciTensor
          1 a c = 2 * ⟪a, c⟫ :=
      hric.trans (congrArg (2 * ·) hinn)
    have hlie_ac : TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, su2ModelSpace) X 1 a c = 0 :=
      congrArg (fun T ↦ T a c) hlie1
    have hstep :
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, su2ModelSpace) TauCeti.SU2).ricciTensor
            1 a c +
          (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, su2ModelSpace) X 1 a c -
          (1 / m : ℝ) * (⟪X 1, a⟫ * ⟪X 1, c⟫) =
        2 * ⟪a, c⟫ - (1 / m : ℝ) * (⟪X 1, a⟫ * ⟪X 1, c⟫) := by
      rw [hric', hlie_ac, mul_zero, add_zero]
    exact hstep.symm.trans heq
  exact ⟨hkill, theorem1_2_round3_alg_abstract hm.ne' hκ (B 1) (X 1) hX_ne heq_master⟩

/-- **Theorem 1.2, Part III (`\label{theorem1.2}`, line 532)**: having a repeated eigenvalue of $B$
orthogonal to $X$ is **not** necessary for the metric conclusions of Theorem 1.1:
1. on the Berger sphere $\varepsilon = \beta = 1/2$ with non-Killing $X = E_1 \ne 0$ and
   $\kappa = 1$, $(\gamma, X, B)$ solves `\label{eq1.1}` and Theorem 1.1's metric and
   $\mathrm{SU}(2)\times\mathrm{U}(1)$ conclusions hold, yet $B|_{X^\perp}$ is not scalar and has
   two strictly distinct eigenvalues (in every orthonormal basis $\{u_1, u_2\}$ of $X^\perp$
   $(B(u_1,u_1) - B(u_2,u_2))^2 = 2340 > 0$);
2. even on the round 3-sphere $\varepsilon = \beta = 1$ ($\rho_1 = \rho_2 = \rho_3 = 2$), for
   every $\kappa \ne 0$ and $k \ne 0$ there exist left-invariant solutions $(\gamma_1, k E_3, B)$,
   and for any left-invariant solution $(\gamma_1, X, B)$ with $X_1 \ne 0$, $X$ is Killing and
   $B_1$ restricts to $((2 - \Lambda)/\kappa)\gamma_1$ on $X_1^\perp$ while its eigenvalue along
   $X_1$ is strictly distinct from $(2 - \Lambda)/\kappa$. -/
theorem theorem1_2_not_necessary {m : ℝ} (hm : 0 < m) (Λ : ℝ) :
    (let ε : ℝ := 1 / 2
     let β : ℝ := 1 / 2
     have hε : 0 < ε := by norm_num
     have hβ : 0 < β := by norm_num
     let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
       ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε.ne' hβ.ne')
     let E := su2ParamMilnorBasis hε hβ
     let X := mulInvariantVectorField (E 0)
     let B₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
         TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ :=
       su2MilnorDiagBilin hε hβ (-16 - 1 / m - Λ) (-16 - Λ) (32 - Λ) +
       su2MilnorOffDiagBilin hε hβ 1 2 (-3)
     IsBergerSphereParams ε β ∧
       IsBergerSphereMetric (su2ParamMetric hε.ne' hβ.ne') ∧
       (∃ Φ : TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2,
         Function.Injective (fun g : TauCeti.SU2 ↦ Φ (g, 1)) ∧
           Function.Injective (fun z : Circle ↦ Φ (1, z)) ∧
           ∀ (g : TauCeti.SU2) (z : Circle), Commute (Φ (g, 1)) (Φ (1, z))) ∧
       X 1 ≠ 0 ∧
       ¬TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X ∧
       IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ 1 (su2LeftInvariantTensor B₀) ∧
       (¬∃ b₀ : ℝ, ∀ u, ⟪X 1, u⟫ = 0 → ∀ v, B₀ u v = b₀ * ⟪u, v⟫) ∧
       (∀ u₁ u₂ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
         ⟪X 1, u₁⟫ = 0 → ⟪X 1, u₂⟫ = 0 → ⟪u₁, u₁⟫ = 1 → ⟪u₂, u₂⟫ = 1 → ⟪u₁, u₂⟫ = 0 →
         B₀ u₁ u₂ = 0 → B₀ u₁ u₁ ≠ B₀ u₂ u₂)) ∧
    (let g₁ := su2ParamMetric one_ne_zero one_ne_zero
     let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
       ⟨g₁.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₁
     IsBergerSphereParams 1 1 ∧
       ricciEigenvalue₁ 1 1 = 2 ∧ ricciEigenvalue₂ 1 1 = 2 ∧ ricciEigenvalue₃ 1 1 = 2 ∧
       (∀ {κ k : ℝ}, κ ≠ 0 → k ≠ 0 →
         ∃ B₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
           TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ,
           IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
             (mulInvariantVectorField (k • su2ParamMilnorBasis zero_lt_one zero_lt_one 2))
             m Λ κ (su2LeftInvariantTensor B₀)) ∧
       (∀ {κ : ℝ}, κ ≠ 0 →
         ∀ (X : Π g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g),
           (∀ g : TauCeti.SU2, X g = mulInvariantVectorField (X 1) g) → X 1 ≠ 0 →
           ∀ (B : ∀ g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g →ₗ[ℝ]
             TangentSpace 𝓘(ℝ, su2ModelSpace) g →ₗ[ℝ] ℝ),
           IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ κ B →
           TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X ∧
             (∀ u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
               ⟪X 1, u⟫ = 0 → ∀ v, B 1 u v = ((2 - Λ) / κ) * ⟪u, v⟫) ∧
             B 1 (X 1) (X 1) = ((2 - Λ - ⟪X 1, X 1⟫ / m) / κ) * ⟪X 1, X 1⟫ ∧
             (∀ u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
               ⟪X 1, u⟫ = 0 → ⟪u, u⟫ = 1 →
               let u_par := (1 / Real.sqrt ⟪X 1, X 1⟫) • X 1
               ⟪u_par, u_par⟫ = 1 ∧ ⟪u, u_par⟫ = 0 ∧
                 B 1 u u_par = 0 ∧ B 1 u u ≠ B 1 u_par u_par))) := by
  refine ⟨?_, ?_⟩
  · intro ε β hε hβ _ _ E X B₀
    have hbp : IsBergerSphereParams ε β := by
      rw [isBergerSphereParams_iff]
      right; right; rfl
    have hL : ∀ (g : TauCeti.SU2)
        (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
        ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
      su2ParamMetric_inner_mulInvariant_bundle hε.ne' hβ.ne'
    have hX1 : X 1 = E 0 := mulInvariantVectorField_one (E 0)
    have hX_ne : X 1 ≠ 0 := by rw [hX1]; exact orthonormalBasis_ne_zero E 0
    have hnot_kill : ¬TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X := by
      intro hk
      have hkill := (su2ParamMetric_isKillingField_mulInvariant_iff hε hβ (E 0)).mp hk
      have h0 : ⟪E 0, E 0⟫ * (1 - β ^ 2) = 0 := hkill.1
      rw [E.inner_eq_one 0, one_mul] at h0
      norm_num [β] at h0
    have hB_symm : ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
        B₀ u v = B₀ v u := fun u v ↦ by
      simp only [B₀, LinearMap.add_apply, su2MilnorDiagBilin_apply,
        su2MilnorOffDiagBilin_apply]; ring
    have hB_vals : ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
        B₀ u v =
          (-16 - 1 / m - Λ) * (⟪E 0, u⟫ * ⟪E 0, v⟫) + (-16 - Λ) * (⟪E 1, u⟫ * ⟪E 1, v⟫) +
            (32 - Λ) * (⟪E 2, u⟫ * ⟪E 2, v⟫) +
            (-3 : ℝ) * (⟪E 1, u⟫ * ⟪E 2, v⟫ + ⟪E 2, u⟫ * ⟪E 1, v⟫) := fun u v ↦ by
      simp only [B₀, E, LinearMap.add_apply, su2MilnorDiagBilin_apply, su2MilnorOffDiagBilin_apply]
    have hsub :
        (let _ := LieAlgebra.normedLieRingTangentSpaceOne
           (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
         let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
           (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
         IsAlgebraicNearHorizon (E 0) m Λ 1 B₀) ∧
          (¬∃ b₀ : ℝ, ∀ u, ⟪E 0, u⟫ = 0 → ∀ v, B₀ u v = b₀ * ⟪u, v⟫) ∧
          (∀ u₁ u₂ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
            ⟪E 0, u₁⟫ = 0 → ⟪E 0, u₂⟫ = 0 → ⟪u₁, u₁⟫ = 1 → ⟪u₂, u₂⟫ = 1 → ⟪u₁, u₂⟫ = 0 →
            B₀ u₁ u₂ = 0 → B₀ u₁ u₁ ≠ B₀ u₂ u₂) := by
      let _ := LieAlgebra.normedLieRingTangentSpaceOne
        (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
      let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
        (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
      have _ := LieAlgebra.finiteDimensionalTangentSpaceOne
        (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
      have hhm := su2ParamMilnorBasis_isMilnor hε hβ
      have hric := su2ParamMilnorBasis_metricRicci hε hβ
      dsimp only at hhm hric
      exact theorem1_2_not_necessary_alg_abstract E hm.ne' hhm hric B₀ hB_symm hB_vals
    have hnh : IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ 1 (su2LeftInvariantTensor B₀) := by
      refine (isNearHorizonGeometry_mulInvariant_iff hL (E 0) m Λ 1 (su2LeftInvariantTensor B₀)
        (su2LeftInvariantTensor_leftInv B₀)).mpr ?_
      rw [su2LeftInvariantTensor_at_one]
      exact hsub.1
    refine ⟨hbp, IsBergerSphereMetric.of_params hε (by norm_num) hβ (by norm_num) hbp,
      exists_su2U1Isom_of_isBergerSphereParams hε hβ hbp, hX_ne, hnot_kill, hnh, ?_, ?_⟩
    · simpa only [hX1] using hsub.2.1
    · simpa only [hX1] using hsub.2.2
  · intro g₁ _ _
    have hr1 : ricciEigenvalue₁ 1 1 = 2 := by rw [ricciEigenvalue₁_def]; norm_num
    have hr2 : ricciEigenvalue₂ 1 1 = 2 := by rw [ricciEigenvalue₂_def]; norm_num
    have hr3 : ricciEigenvalue₃ 1 1 = 2 := by rw [ricciEigenvalue₃_def]; norm_num
    refine ⟨(isBergerSphereParams_iff 1 1).mpr (Or.inl rfl), hr1, hr2, hr3, ?_, ?_⟩
    · intro κ k hκ _
      let E₁ := su2ParamMilnorBasis zero_lt_one zero_lt_one
      let b : Fin 3 → ℝ :=
        ![(ricciEigenvalue₁ 1 1 - Λ) / κ, (ricciEigenvalue₂ 1 1 - Λ) / κ,
          (ricciEigenvalue₃ 1 1 - Λ - k ^ 2 / m) / κ]
      have hkill_k : TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace)
          (mulInvariantVectorField (k • E₁ 2)) :=
        (su2ParamMetric_isKillingField_mulInvariant_iff zero_lt_one zero_lt_one (k • E₁ 2)).mpr
          ⟨by simp, by simp, by simp⟩
      refine ⟨su2MilnorDiagBilin zero_lt_one zero_lt_one (b 0) (b 1) (b 2),
        isNearHorizonGeometry_su2Param_diag zero_lt_one zero_lt_one hm.ne' hκ 2 b
          (fun i ↦ by fin_cases i <;> simp [b]) hkill_k⟩
    · intro κ hκ X hX hX_ne B hnh
      exact theorem1_2_round3_unicity g₁ rfl hm hκ X hX hX_ne B hnh

/-- **Theorem 1.2, Part IV (`\label{theorem1.2}`, line 534)**: as $\kappa_n \to 0$
($\kappa_n \ne 0$) along a sequence $(\varepsilon_n, \beta_n, \Lambda_n) \to (\varepsilon_0,
\beta_0, \Lambda_0)$ in $(0, 1]^2 \times \mathbb{R}$ ($\varepsilon_0, \beta_0 > 0$), if
$b_{1,n} = (\rho_1(\varepsilon_n, \beta_n) - \Lambda_n)/\kappa_n$ and
$b_{2,n} = (\rho_2(\varepsilon_n, \beta_n) - \Lambda_n)/\kappa_n$ converge to finite limits
$b_1^*, b_2^*$, then $\rho_1(\varepsilon_n, \beta_n) - \Lambda_n \to 0$,
$\rho_2(\varepsilon_n, \beta_n) - \Lambda_n \to 0$,
$\rho_1(\varepsilon_n, \beta_n) - \rho_2(\varepsilon_n, \beta_n) \to 0$,
$\rho_1(\varepsilon_0, \beta_0) = \rho_2(\varepsilon_0, \beta_0) = \Lambda_0$, and the limiting
Ricci eigenvalues agree with those of a Berger sphere metric in $(0, 1]^2$. -/
theorem theorem1_2_kappa_zero_limit {ε β Λ κ : ℕ → ℝ} {ε₀ β₀ Λ₀ b₁_lim b₂_lim : ℝ}
    (hε : ∀ n : ℕ, 0 < ε n ∧ ε n ≤ 1)
    (hβ : ∀ n : ℕ, 0 < β n ∧ β n ≤ 1)
    (hε₀ : 0 < ε₀)
    (hε₀_lim : Tendsto ε atTop (𝓝 ε₀))
    (hβ₀ : 0 < β₀)
    (hβ₀_lim : Tendsto β atTop (𝓝 β₀))
    (hΛ_lim : Tendsto Λ atTop (𝓝 Λ₀))
    (hκ_lim : Tendsto κ atTop (𝓝 0))
    (hκ_ne : ∀ n : ℕ, κ n ≠ 0)
    (hb₁_lim : Tendsto (fun n ↦ (ricciEigenvalue₁ (ε n) (β n) - Λ n) / κ n) atTop (𝓝 b₁_lim))
    (hb₂_lim :
      Tendsto (fun n ↦ (ricciEigenvalue₂ (ε n) (β n) - Λ n) / κ n) atTop (𝓝 b₂_lim)) :
    Tendsto (fun n ↦ ricciEigenvalue₁ (ε n) (β n) - Λ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ricciEigenvalue₂ (ε n) (β n) - Λ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ricciEigenvalue₁ (ε n) (β n) - ricciEigenvalue₂ (ε n) (β n))
        atTop (𝓝 0) ∧
      ricciEigenvalue₁ ε₀ β₀ = Λ₀ ∧ ricciEigenvalue₂ ε₀ β₀ = Λ₀ ∧
      ricciEigenvalue₁ ε₀ β₀ = ricciEigenvalue₂ ε₀ β₀ ∧
      ∃ ε' β' : ℝ, 0 < ε' ∧ ε' ≤ 1 ∧ 0 < β' ∧ β' ≤ 1 ∧ IsBergerSphereParams ε' β' ∧
        ricciEigenvalue₁ ε' β' = ricciEigenvalue₁ ε₀ β₀ ∧
        ricciEigenvalue₂ ε' β' = ricciEigenvalue₂ ε₀ β₀ ∧
        ricciEigenvalue₃ ε' β' = ricciEigenvalue₃ ε₀ β₀ := by
  have h1_zero : Tendsto (fun n ↦ ricciEigenvalue₁ (ε n) (β n) - Λ n) atTop (𝓝 0) := by
    have hprod := hb₁_lim.mul hκ_lim
    rw [mul_zero] at hprod
    exact hprod.congr fun n ↦ div_mul_cancel₀ _ (hκ_ne n)
  have h2_zero : Tendsto (fun n ↦ ricciEigenvalue₂ (ε n) (β n) - Λ n) atTop (𝓝 0) := by
    have hprod := hb₂_lim.mul hκ_lim
    rw [mul_zero] at hprod
    exact hprod.congr fun n ↦ div_mul_cancel₀ _ (hκ_ne n)
  have h12_zero :
      Tendsto (fun n ↦ ricciEigenvalue₁ (ε n) (β n) - ricciEigenvalue₂ (ε n) (β n))
        atTop (𝓝 0) := by
    have hdiff := h1_zero.sub h2_zero
    rw [sub_zero] at hdiff
    exact hdiff.congr fun n ↦ by ring
  have hden0 : ε₀ ^ 2 * β₀ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hε₀.ne') (pow_ne_zero 2 hβ₀.ne')
  have hr1_tendsto :
      Tendsto (fun n ↦ ricciEigenvalue₁ (ε n) (β n)) atTop (𝓝 (ricciEigenvalue₁ ε₀ β₀)) := by
    simp only [ricciEigenvalue₁_def]
    exact (tendsto_const_nhds.mul
      ((hε₀_lim.pow 4).sub ((tendsto_const_nhds.sub (hβ₀_lim.pow 2)).pow 2))).div
      ((hε₀_lim.pow 2).mul (hβ₀_lim.pow 2)) hden0
  have hr2_tendsto :
      Tendsto (fun n ↦ ricciEigenvalue₂ (ε n) (β n)) atTop (𝓝 (ricciEigenvalue₂ ε₀ β₀)) := by
    simp only [ricciEigenvalue₂_def]
    exact (tendsto_const_nhds.mul
      ((hβ₀_lim.pow 4).sub ((tendsto_const_nhds.sub (hε₀_lim.pow 2)).pow 2))).div
      ((hε₀_lim.pow 2).mul (hβ₀_lim.pow 2)) hden0
  have hr1 : ricciEigenvalue₁ ε₀ β₀ = Λ₀ :=
    sub_eq_zero.mp (tendsto_nhds_unique (hr1_tendsto.sub hΛ_lim) h1_zero)
  have hr2 : ricciEigenvalue₂ ε₀ β₀ = Λ₀ :=
    sub_eq_zero.mp (tendsto_nhds_unique (hr2_tendsto.sub hΛ_lim) h2_zero)
  have hr12 : ricciEigenvalue₁ ε₀ β₀ = ricciEigenvalue₂ ε₀ β₀ := hr1.trans hr2.symm
  refine ⟨h1_zero, h2_zero, h12_zero, hr1, hr2, hr12, ?_⟩
  have hε₀_le : ε₀ ≤ 1 := le_of_tendsto hε₀_lim (Eventually.of_forall fun n ↦ (hε n).2)
  have hβ₀_le : β₀ ≤ 1 := le_of_tendsto hβ₀_lim (Eventually.of_forall fun n ↦ (hβ n).2)
  rcases lemma2_2 hε₀ hε₀_le hβ₀ hβ₀_le (Or.inr (Or.inr hr12)) with hberg | ⟨_, h01, h02, h03⟩
  · exact ⟨ε₀, β₀, hε₀, hε₀_le, hβ₀, hβ₀_le, hberg, rfl, rfl, rfl⟩
  · refine ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2, by positivity, ?_, by positivity, ?_,
        (isBergerSphereParams_iff _ _).mpr (Or.inr (Or.inr rfl)), ?_, ?_, ?_⟩
    · rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two)]
      exact Real.one_le_sqrt.mpr one_le_two
    · rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two)]
      exact Real.one_le_sqrt.mpr one_le_two
    · have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      rw [h01, ricciEigenvalue₁_def]
      have h4 : (1 / Real.sqrt 2) ^ 4 = 1 / 4 := by
        calc
          (1 / Real.sqrt 2) ^ 4 = ((1 / Real.sqrt 2) ^ 2) ^ 2 := by ring
          _ = (1 / 2) ^ 2 := by rw [hsq]
          _ = 1 / 4 := by norm_num
      rw [h4, hsq]; norm_num
    · have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      rw [h02, ricciEigenvalue₂_def]
      have h4 : (1 / Real.sqrt 2) ^ 4 = 1 / 4 := by
        calc
          (1 / Real.sqrt 2) ^ 4 = ((1 / Real.sqrt 2) ^ 2) ^ 2 := by ring
          _ = (1 / 2) ^ 2 := by rw [hsq]
          _ = 1 / 4 := by norm_num
      rw [h4, hsq]; norm_num
    · have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      rw [h03, ricciEigenvalue₃_def, hsq]; norm_num

end Theorem12Parts

end Papers.arxiv_2409_00910
