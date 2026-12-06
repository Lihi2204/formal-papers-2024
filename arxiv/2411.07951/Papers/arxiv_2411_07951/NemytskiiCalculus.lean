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

public import Papers.arxiv_2411_07951.CouplingEstimates
public import Papers.arxiv_2411_07951.LinearOperators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.MeasureTheory.Function.Holder

/-!
# `C¹` Critical Positive-Part Nemytskii Operators on `\dot{H}^1(ℝ³)`

Fréchet differentiability and `ContDiff ℝ 1` regularity of the critical positive-part Riesz-inverse
operator `posPartBilinRiesz u v = (-Δ)⁻¹(u₊² v₊³)` and cubic-coupling energy functional
`posPartCubeIntegral u v = ∫ u₊³ v₊³` on `\dot{H}^1(ℝ³)`, together with the exact identities
linking `L₁* - E₁* - N₁*` and `L₂* - E₂* - N₂*` to `posPartBilinRiesz`, for
Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in dimension 3*,
`arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.posPartBilinRiesz`, `d1p0Comp_posPartBilinRiesz`,
  `kelvin_posPartBilinRiesz`, `posPartBilinRiesz_mem_Xk`, `posPartBilinRiesz_mem_tildeXk`:
  equivariant positive-part Riesz-inverse operator on `\dot{H}^1(ℝ³)`.
* `L1StarDotH1_sub_E1Star_sub_N1Star`, `L2StarDotH1_sub_E2Star_sub_N2Star`:
  exact algebraic identities connecting the Lyapunov–Schmidt decomposition to `posPartBilinRiesz`.
* `hasFDerivAt_posPartBilinRiesz`, `contDiff_posPartBilinRiesz`, `posPartCubeIntegral`,
  `hasFDerivAt_posPartCubeIntegral`:
  `C¹` regularity and Fréchet derivatives on `DotH1 × DotH1`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * `\eqref{E.system2eq+}`, Proposition `\ref{P.nonlinear}` (`C^1` regularity), `\eqref{E.Fbeta}`,
    L1152, L1234–1236, L1360–1375.

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open EuclideanGeometry Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

private lemma fact_dual_nc : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
  ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩

private lemma rpow_neg_natCast_nc {x : ℝ} (hx : 0 < x) (n : ℕ) : x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma kelvinTransform_three_nc {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    kelvinTransform f x = ‖x‖⁻¹ * f (inversion 0 1 x) := by
  rw [kelvinTransform_of_ne_zero _ hx, finrank_euclideanSpace_fin, smul_eq_mul,
    show (2 : ℝ) - (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

private lemma kelvinDualTransform_three_nc {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Sobolev.kelvinDualTransform f x = (‖x‖⁻¹) ^ 5 * f (inversion 0 1 x) := by
  rw [Sobolev.kelvinDualTransform_of_ne_zero _ hx, finrank_euclideanSpace_fin,
    show -((3 : ℕ) : ℝ) - 2 = -((5 : ℕ) : ℝ) by norm_num,
    rpow_neg_natCast_nc (norm_pos_iff.mpr hx), inv_pow]

/-! ### 3. `C¹` Positive-Part Riesz-Inverse and Cubic-Coupling Energy Operators -/

private def posPartBilinFn (u v : DotH1) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3

private lemma memLp_posPartBilinFn (u v : DotH1) :
    MemLp (posPartBilinFn u v) (Sobolev.sobolevDualExp 3) volume := by
  have hu := memLp_posPart_six (memLp_embVal u)
  have hv := memLp_posPart_six (memLp_embVal v)
  exact (memLp_dual_of_five_memLp_six hu hu hv hv hv).ae_eq
    (ae_of_all _ fun _ ↦ by dsimp only [posPartBilinFn]; ring)

/-- Nonlinear positive-part Riesz-inverse operator `(-Δ)⁻¹(u₊² v₊³)` on `\dot{H}^1(ℝ³)`. -/
def posPartBilinRiesz (u v : DotH1) : DotH1 :=
  rieszInv ((memLp_posPartBilinFn u v).toLp (posPartBilinFn u v))

/-- Inner product characterization `⟪posPartBilinRiesz u v, w⟫ = ∫ u₊² v₊³ embVal w`. -/
theorem inner_posPartBilinRiesz (u v w : DotH1) :
    ⟪posPartBilinRiesz u v, w⟫_ℝ =
      ∫ x, max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3 * embVal w x :=
  inner_rieszInv_toLp (memLp_posPartBilinFn u v) w

/-- Diagonal evaluation `⟪posPartBilinRiesz u u, w⟫ = ∫ u₊⁵ embVal w`. -/
theorem inner_posPartBilinRiesz_self (u w : DotH1) :
    ⟪posPartBilinRiesz u u, w⟫_ℝ = ∫ x, max (embVal u x) 0 ^ 5 * embVal w x := by
  rw [inner_posPartBilinRiesz]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)

/-- Orthogonal equivariance of `posPartBilinRiesz`. -/
theorem d1p0Comp_posPartBilinRiesz (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u v : DotH1) :
    Sobolev.d1p0CompLinearIsometryEquiv T (posPartBilinRiesz u v) =
      posPartBilinRiesz (Sobolev.d1p0CompLinearIsometryEquiv T u)
        (Sobolev.d1p0CompLinearIsometryEquiv T v) := by
  let L := Sobolev.d1p0CompLinearIsometryEquiv T
  have hemb (z : DotH1) : embVal (L z) =ᵐ[volume] fun x ↦ embVal z (T x) := by
    simpa only [embVal_def, emb6_def] using
      Sobolev.sobolevEmbeddingL_d1p0CompLinearIsometryEquiv_ae (n := 3) (by omega) T z
  apply ext_inner_right ℝ; intro z
  let w := L.symm z
  have hLw : L w = z := L.apply_symm_apply z
  calc ⟪L (posPartBilinRiesz u v), z⟫_ℝ
      = ⟪posPartBilinRiesz u v, w⟫_ℝ := by rw [← hLw, L.inner_map_map]
    _ = ∫ y, max (embVal u y) 0 ^ 2 * max (embVal v y) 0 ^ 3 * embVal w y :=
          inner_posPartBilinRiesz u v w
    _ = ∫ x, max (embVal u (T x)) 0 ^ 2 * max (embVal v (T x)) 0 ^ 3 * embVal w (T x) :=
          (T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
            (fun y ↦ max (embVal u y) 0 ^ 2 * max (embVal v y) 0 ^ 3 * embVal w y)).symm
    _ = ⟪posPartBilinRiesz (L u) (L v), z⟫_ℝ := by
          rw [inner_posPartBilinRiesz, ← hLw]
          refine integral_congr_ae ?_
          filter_upwards [hemb u, hemb v, hemb w] with x hux hvx hwx
          rw [hux, hvx, hwx]

/-- Kelvin equivariance of `posPartBilinRiesz`. -/
theorem kelvin_posPartBilinRiesz (u v : DotH1) :
    Sobolev.kelvinD1p0Equiv 3 (by omega) (posPartBilinRiesz u v) =
      posPartBilinRiesz (Sobolev.kelvinD1p0Equiv 3 (by omega) u)
        (Sobolev.kelvinD1p0Equiv 3 (by omega) v) := by
  let K := Sobolev.kelvinD1p0Equiv 3 (by omega)
  have hemb (z : DotH1) : embVal (K z) =ᵐ[volume] kelvinTransform (embVal z) := by
    simpa only [embVal_def, emb6_def] using
      Sobolev.sobolevEmbeddingL_kelvinD1p0Equiv_ae 3 (by omega) inv_sobolevConjugate_three z
  apply ext_inner_right ℝ; intro z
  calc ⟪K (posPartBilinRiesz u v), z⟫_ℝ
      = ⟪posPartBilinRiesz u v, K z⟫_ℝ :=
          Sobolev.inner_kelvinD1p0Equiv_left 3 (by omega) _ z
    _ = ∫ y, posPartBilinFn u v y * kelvinTransform (embVal z) y := by
          rw [inner_posPartBilinRiesz]
          exact integral_congr_ae ((hemb z).mono fun y hy ↦ by
            dsimp only [posPartBilinFn]; rw [hy])
    _ = ∫ x, Sobolev.kelvinDualTransform (posPartBilinFn u v) x * embVal z x :=
          Sobolev.integral_mul_kelvinTransform (posPartBilinFn u v) (embVal z)
    _ = ⟪posPartBilinRiesz (K u) (K v), z⟫_ℝ := by
          rw [inner_posPartBilinRiesz]
          refine integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3))),
            hemb u, hemb v] with x hx0 hux hvx
          have hmax (r : ℝ) : ‖x‖⁻¹ * max r 0 = max (‖x‖⁻¹ * r) 0 := by
            rw [mul_max_of_nonneg r 0 (inv_nonneg.mpr (norm_nonneg x)), mul_zero]
          change Sobolev.kelvinDualTransform (posPartBilinFn u v) x * embVal z x = _
          rw [kelvinDualTransform_three_nc hx0, hux, hvx,
            kelvinTransform_three_nc hx0 (embVal u), kelvinTransform_three_nc hx0 (embVal v)]
          dsimp only [posPartBilinFn]
          rw [← hmax, ← hmax]
          ring

/-- `posPartBilinRiesz` preserves `Xk k`. -/
theorem posPartBilinRiesz_mem_Xk {k : ℕ} {u v : DotH1} (hu : u ∈ Xk k) (hv : v ∈ Xk k) :
    posPartBilinRiesz u v ∈ Xk k := by
  obtain ⟨hu1, hu2, hu3, huK⟩ := mem_Xk_iff.mp hu
  obtain ⟨hv1, hv2, hv3, hvK⟩ := mem_Xk_iff.mp hv
  exact mem_Xk_iff.mpr ⟨by rw [d1p0Comp_posPartBilinRiesz, hu1, hv1],
    by rw [d1p0Comp_posPartBilinRiesz, hu2, hv2],
    by rw [d1p0Comp_posPartBilinRiesz, hu3, hv3],
    by rw [kelvin_posPartBilinRiesz, huK, hvK]⟩

/-- `posPartBilinRiesz` preserves `tildeXk m k`. -/
theorem posPartBilinRiesz_mem_tildeXk {m k : ℕ} {u v : DotH1}
    (hu : u ∈ tildeXk m k) (hv : v ∈ tildeXk m k) :
    posPartBilinRiesz u v ∈ tildeXk m k := by
  obtain ⟨huX, huR⟩ := mem_tildeXk_iff.mp hu
  obtain ⟨hvX, hvR⟩ := mem_tildeXk_iff.mp hv
  exact mem_tildeXk_iff.mpr ⟨posPartBilinRiesz_mem_Xk huX hvX,
    fun r ↦ by rw [d1p0Comp_posPartBilinRiesz, huR r, hvR r]⟩

/-- Exact identity connecting `L1StarDotH1 φ - E1Star - N1Star` to `posPartBilinRiesz`. -/
theorem L1StarDotH1_sub_E1Star_sub_N1Star (k : ℕ) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (φ ψ : DotH1) :
    L1StarDotH1 φ - E1Star k t β - N1Star k t β φ ψ =
      (U_D1p0 + φ) - posPartBilinRiesz (U_D1p0 + φ) (U_D1p0 + φ) -
        β • posPartBilinRiesz (U_D1p0 + φ) (VD1p0 k t β + ψ) := by
  apply ext_inner_right ℝ; intro w
  let u := U_D1p0 + φ; let v := VD1p0 k t β + ψ
  have hu_ae : embVal u =ᵐ[volume] fun x ↦ U x + embVal φ x := by
    filter_upwards [embVal_add_ae U_D1p0 φ, embVal_U_D1p0_ae] with x hx1 hx2; rw [hx1, hx2]
  have hv_ae : embVal v =ᵐ[volume] fun x ↦ V k t β x + embVal ψ x := by
    filter_upwards [embVal_add_ae (VD1p0 k t β) ψ, embVal_VD1p0_ae ht hβ] with x hx1 hx2
    rw [hx1, hx2]
  have hiU5 : Integrable (fun x ↦ U x ^ 5 * embVal w x) volume :=
    integrable_mul_embVal ((memLp_dual_of_five_memLp_six memLp_U memLp_U memLp_U memLp_U
      memLp_U).ae_eq (ae_of_all _ fun _ ↦ by ring)) w
  have hi5U4 : Integrable (fun x ↦ 5 * U x ^ 4 * embVal φ x * embVal w x) volume :=
    integrable_mul_embVal (memLp_five_U4_embVal φ) w
  have hiE1 : Integrable (fun x ↦ E1 k t β x * embVal w x) volume :=
    integrable_mul_embVal (memLp_E1 ht hβ) w
  have hiN1 : Integrable (fun x ↦ N1 k t β φ ψ x * embVal w x) volume :=
    integrable_mul_embVal (memLp_N1 ht hβ φ ψ) w
  have hiu5 : Integrable (fun x ↦ max (embVal u x) 0 ^ 5 * embVal w x) volume :=
    (integrable_mul_embVal (memLp_posPartBilinFn u u) w).congr
      (ae_of_all _ fun _ ↦ by dsimp only [posPartBilinFn]; ring)
  have hiuv : Integrable
      (fun x ↦ β * (max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3 * embVal w x)) volume :=
    (integrable_mul_embVal (memLp_posPartBilinFn u v) w).const_mul β
  rw [inner_sub_left, inner_sub_left, inner_L1StarDotH1, E1Star_of_pos k ht hβ,
    N1Star_of_pos k ht hβ, inner_rieszInv_toLp, inner_rieszInv_toLp,
    inner_sub_left, inner_sub_left, inner_add_left, inner_U_D1p0, real_inner_smul_left,
    inner_posPartBilinRiesz_self, inner_posPartBilinRiesz]
  have h5_eq : 5 * ∫ x, U x ^ 4 * embVal φ x * embVal w x =
      ∫ x, 5 * U x ^ 4 * embVal φ x * embVal w x := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hβ_eq : β * ∫ x, max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3 * embVal w x =
      ∫ x, β * (max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3 * embVal w x) :=
    (integral_const_mul _ _).symm
  rw [h5_eq, hβ_eq]
  have hL : (∫ x, 5 * U x ^ 4 * embVal φ x * embVal w x) +
      (∫ x, E1 k t β x * embVal w x) + (∫ x, N1 k t β φ ψ x * embVal w x) =
      -(∫ x, U x ^ 5 * embVal w x) + (∫ x, max (embVal u x) 0 ^ 5 * embVal w x) +
        (∫ x, β * (max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3 * embVal w x)) := by
    have hiU5_neg : Integrable (fun x ↦ -(U x ^ 5 * embVal w x)) volume := hiU5.neg
    have hiL12 : Integrable (fun x ↦ 5 * U x ^ 4 * embVal φ x * embVal w x +
        E1 k t β x * embVal w x) volume := hi5U4.add hiE1
    have hiR12 : Integrable (fun x ↦ -(U x ^ 5 * embVal w x) +
        max (embVal u x) 0 ^ 5 * embVal w x) volume := hiU5_neg.add hiu5
    rw [← integral_add hi5U4 hiE1, ← integral_add hiL12 hiN1,
      ← integral_neg, ← integral_add hiU5_neg hiu5, ← integral_add hiR12 hiuv]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hv_ae] with x hux hvx
    rw [E1_def, N1_def, hux, hvx]; ring
  linarith

private lemma integral_sum_finset_nc {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume ∧
      ∫ x, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hsum⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hfs, by rw [integral_add hfa hfs, hsum]⟩

/-- Exact identity connecting `L2StarDotH1 ψ - E2Star - N2Star` to `posPartBilinRiesz`. -/
theorem L2StarDotH1_sub_E2Star_sub_N2Star (k : ℕ) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (φ ψ : DotH1) :
    L2StarDotH1 k t β ψ - E2Star k t β - N2Star k t β φ ψ =
      (VD1p0 k t β + ψ) - posPartBilinRiesz (VD1p0 k t β + ψ) (VD1p0 k t β + ψ) -
        β • posPartBilinRiesz (VD1p0 k t β + ψ) (U_D1p0 + φ) := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  apply ext_inner_right ℝ; intro w
  let u := U_D1p0 + φ; let v := VD1p0 k t β + ψ
  have hu_ae : embVal u =ᵐ[volume] fun x ↦ U x + embVal φ x := by
    filter_upwards [embVal_add_ae U_D1p0 φ, embVal_U_D1p0_ae] with x hx1 hx2; rw [hx1, hx2]
  have hv_ae : embVal v =ᵐ[volume] fun x ↦ V k t β x + embVal ψ x := by
    filter_upwards [embVal_add_ae (VD1p0 k t β) ψ, embVal_VD1p0_ae ht hβ] with x hx1 hx2
    rw [hx1, hx2]
  have hV_inner : ⟪VD1p0 k t β, w⟫_ℝ = ∫ x, (∑ j : Fin k, Utj k t β j x ^ 5) * embVal w x := by
    rw [VD1p0_def, sum_inner]
    have hterm (j : Fin k) : ⟪UtjD1p0 k t β j, w⟫_ℝ = ∫ x, Utj k t β j x ^ 5 * embVal w x := by
      rw [UtjD1p0_def, inner_bubbleD1p0 htd]
      simp_rw [← Utj_def]
    simp_rw [hterm]
    rw [← (integral_sum_finset_nc Finset.univ fun j _ ↦
      integrable_mul_embVal (memLp_Utj_pow_five ht hβ j) w).2]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ (Finset.sum_mul _ _ _).symm)
  have hiSum : Integrable (fun x ↦ (∑ j : Fin k, Utj k t β j x ^ 5) * embVal w x) volume :=
    integrable_mul_embVal (memLp_finsetSum Finset.univ fun j _ ↦ memLp_Utj_pow_five ht hβ j) w
  have hi5V4 : Integrable (fun x ↦ 5 * V k t β x ^ 4 * embVal ψ x * embVal w x) volume :=
    integrable_mul_embVal (memLp_five_V4_embVal ht hβ ψ) w
  have hiE2 : Integrable (fun x ↦ E2 k t β x * embVal w x) volume :=
    integrable_mul_embVal (memLp_E2 ht hβ) w
  have hiN2 : Integrable (fun x ↦ N2 k t β φ ψ x * embVal w x) volume :=
    integrable_mul_embVal (memLp_N2 ht hβ φ ψ) w
  have hiv5 : Integrable (fun x ↦ max (embVal v x) 0 ^ 5 * embVal w x) volume :=
    (integrable_mul_embVal (memLp_posPartBilinFn v v) w).congr
      (ae_of_all _ fun _ ↦ by dsimp only [posPartBilinFn]; ring)
  have hivu : Integrable
      (fun x ↦ β * (max (embVal v x) 0 ^ 2 * max (embVal u x) 0 ^ 3 * embVal w x)) volume :=
    (integrable_mul_embVal (memLp_posPartBilinFn v u) w).const_mul β
  rw [inner_sub_left, inner_sub_left, inner_L2StarDotH1 ht hβ, E2Star_of_pos k ht hβ,
    N2Star_of_pos k ht hβ, inner_rieszInv_toLp, inner_rieszInv_toLp,
    inner_sub_left, inner_sub_left, inner_add_left, hV_inner, real_inner_smul_left,
    inner_posPartBilinRiesz_self, inner_posPartBilinRiesz]
  have h5_eq : 5 * ∫ x, V k t β x ^ 4 * embVal ψ x * embVal w x =
      ∫ x, 5 * V k t β x ^ 4 * embVal ψ x * embVal w x := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hβ_eq : β * ∫ x, max (embVal v x) 0 ^ 2 * max (embVal u x) 0 ^ 3 * embVal w x =
      ∫ x, β * (max (embVal v x) 0 ^ 2 * max (embVal u x) 0 ^ 3 * embVal w x) :=
    (integral_const_mul _ _).symm
  rw [h5_eq, hβ_eq]
  have hL : (∫ x, 5 * V k t β x ^ 4 * embVal ψ x * embVal w x) +
      (∫ x, E2 k t β x * embVal w x) + (∫ x, N2 k t β φ ψ x * embVal w x) =
      -(∫ x, (∑ j : Fin k, Utj k t β j x ^ 5) * embVal w x) +
        (∫ x, max (embVal v x) 0 ^ 5 * embVal w x) +
        (∫ x, β * (max (embVal v x) 0 ^ 2 * max (embVal u x) 0 ^ 3 * embVal w x)) := by
    have hiSum_neg :
        Integrable (fun x ↦ -((∑ j : Fin k, Utj k t β j x ^ 5) * embVal w x)) volume := hiSum.neg
    have hiL12 : Integrable (fun x ↦ 5 * V k t β x ^ 4 * embVal ψ x * embVal w x +
        E2 k t β x * embVal w x) volume := hi5V4.add hiE2
    have hiR12 : Integrable (fun x ↦ -((∑ j : Fin k, Utj k t β j x ^ 5) * embVal w x) +
        max (embVal v x) 0 ^ 5 * embVal w x) volume := hiSum_neg.add hiv5
    rw [← integral_add hi5V4 hiE2, ← integral_add hiL12 hiN2,
      ← integral_neg, ← integral_add hiSum_neg hiv5, ← integral_add hiR12 hivu]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hv_ae] with x hux hvx
    rw [E2_def, N2_def, hux, hvx]; ring
  linarith

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [max_eq_left hx, max_eq_left hy]
  · rw [max_eq_left hx, max_eq_right hy.le, sub_zero]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
  · rw [max_eq_right hx.le, max_eq_left hy, zero_sub, abs_neg]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y)], by linarith [neg_abs_le (x - y)]⟩
  · rw [max_eq_right hx.le, max_eq_right hy.le, sub_self, abs_zero]; exact abs_nonneg _

private lemma max_zero_le_abs (x : ℝ) : max x 0 ≤ |x| :=
  max_le (le_abs_self x) (abs_nonneg x)

private lemma abs_posPart_sq_sub_le_gen (x y : ℝ) :
    |max x 0 ^ 2 - max y 0 ^ 2| ≤ (|x| + |y|) * |x - y| := by
  rw [show max x 0 ^ 2 - max y 0 ^ 2 = (max x 0 + max y 0) * (max x 0 - max y 0) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
  exact mul_le_mul (add_le_add (max_zero_le_abs x) (max_zero_le_abs y))
    (abs_max_zero_sub_le x y) (abs_nonneg _) (by positivity)

private lemma abs_posPart_cube_sub_le_gen (x y : ℝ) :
    |max x 0 ^ 3 - max y 0 ^ 3| ≤ 3 * (|x| + |y|) ^ 2 * |x - y| := by
  rw [show max x 0 ^ 3 - max y 0 ^ 3 =
      (max x 0 ^ 2 + max x 0 * max y 0 + max y 0 ^ 2) * (max x 0 - max y 0) by ring, abs_mul]
  have hnn : 0 ≤ max x 0 ^ 2 + max x 0 * max y 0 + max y 0 ^ 2 := by
    have := le_max_right x 0; have := le_max_right y 0; positivity
  rw [abs_of_nonneg hnn]
  have h1 : max x 0 ≤ |x| + |y| :=
    (max_zero_le_abs x).trans (le_add_of_nonneg_right (abs_nonneg y))
  have h2 : max y 0 ≤ |x| + |y| := (max_zero_le_abs y).trans (le_add_of_nonneg_left (abs_nonneg x))
  have h3 : max x 0 ^ 2 + max x 0 * max y 0 + max y 0 ^ 2 ≤ 3 * (|x| + |y|) ^ 2 := by
    nlinarith [le_max_right x 0, le_max_right y 0]
  exact mul_le_mul h3 (abs_max_zero_sub_le x y) (abs_nonneg _) (by positivity)

private lemma abs_posPart_sq_sub_lin_le (a h : ℝ) :
    |max (a + h) 0 ^ 2 - max a 0 ^ 2 - 2 * max a 0 * h| ≤ h ^ 2 := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 (a + h) with hah | hah
  · rw [max_eq_left ha, max_eq_left hah,
      show (a + h) ^ 2 - a ^ 2 - 2 * a * h = h ^ 2 by ring, abs_of_nonneg (sq_nonneg h)]
  · rw [max_eq_left ha, max_eq_right hah.le]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a + h)], by nlinarith [sq_nonneg a]⟩
  · rw [max_eq_right ha.le, max_eq_left hah]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a + h)], by nlinarith⟩
  · rw [max_eq_right ha.le, max_eq_right hah.le]; simp [sq_nonneg]

private lemma abs_posPart_cube_sub_lin_le (b w : ℝ) :
    |max (b + w) 0 ^ 3 - max b 0 ^ 3 - 3 * max b 0 ^ 2 * w| ≤ 6 * (|b| + |w|) * w ^ 2 := by
  have hd (t : ℝ) : HasDerivAt (fun s ↦ max (b + s) 0 ^ 3 - max b 0 ^ 3 - 3 * max b 0 ^ 2 * s)
      (3 * (max (b + t) 0 ^ 2 - max b 0 ^ 2)) t := by
    have h1 := ((hasDerivAt_posPart_pow (n := 3) (by omega) (b + t)).comp t
      ((hasDerivAt_id t).const_add b)).sub_const (max b 0 ^ 3)
    refine (h1.sub ((hasDerivAt_id t).const_mul (3 * max b 0 ^ 2))).congr_deriv ?_
    push_cast; ring
  have hm := abs_sub_le_of_hasDerivAt_le hd (u := w) (v := 0) (M := 6 * (|b| + |w|) * |w|)
    fun t ht ↦ by
      have ht_le : |t| ≤ |w| := by
        simpa only [abs_zero, add_zero] using abs_mem_Ioo_min_max_le ht
      have hsq := abs_posPart_sq_sub_le_gen (b + t) b
      rw [add_sub_cancel_left] at hsq
      have hbt : |b + t| + |b| ≤ 2 * (|b| + |w|) := by linarith [abs_add_le b t, abs_nonneg w]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |max (b + t) 0 ^ 2 - max b 0 ^ 2|
          ≤ 3 * ((|b + t| + |b|) * |t|) := by gcongr
        _ ≤ 3 * (2 * (|b| + |w|) * |w|) := by gcongr
        _ = 6 * (|b| + |w|) * |w| := by ring
  simp only [add_zero, mul_zero, sub_self, sub_zero] at hm
  exact hm.trans_eq (by rw [← sq_abs w]; ring)

private lemma abs_posPartBilin_rem_le (a b h w : ℝ) :
    |max (a + h) 0 ^ 2 * max (b + w) 0 ^ 3 - max a 0 ^ 2 * max b 0 ^ 3 -
        (2 * max a 0 * max b 0 ^ 3 * h + 3 * max a 0 ^ 2 * max b 0 ^ 2 * w)| ≤
      13 * (|a| + |b| + |h| + |w|) ^ 3 * (|h| + |w|) ^ 2 := by
  let M := |a| + |b| + |h| + |w|; let D := |h| + |w|
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have haM : max a 0 ≤ M := (max_zero_le_abs a).trans
    (by dsimp only [M]; linarith [abs_nonneg b, abs_nonneg h, abs_nonneg w])
  have hbwM : |b + w| + |b| ≤ 2 * M := by
    dsimp only [M]; linarith [abs_add_le b w, abs_nonneg a, abs_nonneg h]
  have hbw0 : max (b + w) 0 ≤ M := (max_zero_le_abs (b + w)).trans (by
    dsimp only [M]; linarith [abs_add_le b w, abs_nonneg a, abs_nonneg h])
  have h_id : max (a + h) 0 ^ 2 * max (b + w) 0 ^ 3 - max a 0 ^ 2 * max b 0 ^ 3 -
      (2 * max a 0 * max b 0 ^ 3 * h + 3 * max a 0 ^ 2 * max b 0 ^ 2 * w) =
      (max (a + h) 0 ^ 2 - max a 0 ^ 2 - 2 * max a 0 * h) * max (b + w) 0 ^ 3 +
        max a 0 ^ 2 * (max (b + w) 0 ^ 3 - max b 0 ^ 3 - 3 * max b 0 ^ 2 * w) +
        2 * max a 0 * h * (max (b + w) 0 ^ 3 - max b 0 ^ 3) := by ring
  rw [h_id]
  have h1 : |(max (a + h) 0 ^ 2 - max a 0 ^ 2 - 2 * max a 0 * h) * max (b + w) 0 ^ 3| ≤
      M ^ 3 * D ^ 2 := by
    rw [abs_mul, abs_of_nonneg (a := max (b + w) 0 ^ 3) (pow_nonneg (le_max_right _ _) 3)]
    have hhD : h ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs h]
      exact pow_le_pow_left₀ (abs_nonneg h) (by dsimp only [D]; linarith [abs_nonneg w]) 2
    calc |max (a + h) 0 ^ 2 - max a 0 ^ 2 - 2 * max a 0 * h| * max (b + w) 0 ^ 3
        ≤ h ^ 2 * M ^ 3 := mul_le_mul (abs_posPart_sq_sub_lin_le a h)
            (pow_le_pow_left₀ (le_max_right _ _) hbw0 3) (pow_nonneg (le_max_right _ _) 3)
            (sq_nonneg h)
      _ ≤ D ^ 2 * M ^ 3 := by gcongr
      _ = M ^ 3 * D ^ 2 := mul_comm _ _
  have h2 : |max a 0 ^ 2 * (max (b + w) 0 ^ 3 - max b 0 ^ 3 - 3 * max b 0 ^ 2 * w)| ≤
      6 * M ^ 3 * D ^ 2 := by
    rw [abs_mul, abs_of_nonneg (a := max a 0 ^ 2) (pow_nonneg (le_max_right _ _) 2)]
    have hbw_M : |b| + |w| ≤ M := by dsimp only [M]; linarith [abs_nonneg a, abs_nonneg h]
    have hwD : w ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs w]
      exact pow_le_pow_left₀ (abs_nonneg w) (by dsimp only [D]; linarith [abs_nonneg h]) 2
    calc max a 0 ^ 2 * |max (b + w) 0 ^ 3 - max b 0 ^ 3 - 3 * max b 0 ^ 2 * w|
        ≤ M ^ 2 * (6 * (|b| + |w|) * w ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (le_max_right _ _) haM 2)
            (abs_posPart_cube_sub_lin_le b w) (abs_nonneg _) (sq_nonneg M)
      _ ≤ M ^ 2 * (6 * M * D ^ 2) := by gcongr
      _ = 6 * M ^ 3 * D ^ 2 := by ring
  have h3 : |2 * max a 0 * h * (max (b + w) 0 ^ 3 - max b 0 ^ 3)| ≤ 6 * M ^ 3 * D ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (a := max a 0) (le_max_right _ _)]
    have hc' : |max (b + w) 0 ^ 3 - max b 0 ^ 3| ≤ 3 * M ^ 2 * D := by
      rw [show max (b + w) 0 ^ 3 - max b 0 ^ 3 =
        (max (b + w) 0 ^ 2 + max (b + w) 0 * max b 0 + max b 0 ^ 2) *
          (max (b + w) 0 - max b 0) by ring, abs_mul]
      have hbM : max b 0 ≤ M := (max_zero_le_abs b).trans
        (by dsimp only [M]; linarith [abs_nonneg a, abs_nonneg h, abs_nonneg w])
      have hnn : 0 ≤ max (b + w) 0 ^ 2 + max (b + w) 0 * max b 0 + max b 0 ^ 2 := by
        have := le_max_right (b + w) 0; have := le_max_right b 0; positivity
      rw [abs_of_nonneg (a := max (b + w) 0 ^ 2 + max (b + w) 0 * max b 0 + max b 0 ^ 2) hnn]
      have hq : max (b + w) 0 ^ 2 + max (b + w) 0 * max b 0 + max b 0 ^ 2 ≤ 3 * M ^ 2 := by
        nlinarith [le_max_right (b + w) 0, le_max_right b 0]
      have hw : |max (b + w) 0 - max b 0| ≤ D := by
        have h0 := abs_max_zero_sub_le (b + w) b
        rw [add_sub_cancel_left] at h0
        exact h0.trans (by dsimp only [D]; linarith [abs_nonneg h])
      exact mul_le_mul hq hw (abs_nonneg _) (by positivity)
    have hhD : |h| ≤ D := by dsimp only [D]; linarith [abs_nonneg w]
    calc 2 * max a 0 * |h| * |max (b + w) 0 ^ 3 - max b 0 ^ 3|
        ≤ 2 * M * D * (3 * M ^ 2 * D) :=
          mul_le_mul (mul_le_mul_of_nonneg_left haM two_pos.le |> fun h0 ↦
            mul_le_mul h0 hhD (abs_nonneg _) (by positivity)) hc' (abs_nonneg _) (by positivity)
      _ = 6 * M ^ 3 * D ^ 2 := by ring
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

private def posPartBilinDerivFn (p q : DotH1 × DotH1) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * max (embVal p.1 x) 0 * max (embVal p.2 x) 0 ^ 3 * embVal q.1 x +
    3 * max (embVal p.1 x) 0 ^ 2 * max (embVal p.2 x) 0 ^ 2 * embVal q.2 x

private lemma memLp_posPartBilinDerivFn (p q : DotH1 × DotH1) :
    MemLp (posPartBilinDerivFn p q) (Sobolev.sobolevDualExp 3) volume := by
  have hu := memLp_posPart_six (memLp_embVal p.1)
  have hv := memLp_posPart_six (memLp_embVal p.2)
  have h1 : MemLp (fun x ↦ 2 * max (embVal p.1 x) 0 * max (embVal p.2 x) 0 ^ 3 * embVal q.1 x)
      (Sobolev.sobolevDualExp 3) volume :=
    ((memLp_dual_of_five_memLp_six hu hv hv hv (memLp_embVal q.1)).const_mul 2).ae_eq
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have h2 : MemLp (fun x ↦ 3 * max (embVal p.1 x) 0 ^ 2 * max (embVal p.2 x) 0 ^ 2 * embVal q.2 x)
      (Sobolev.sobolevDualExp 3) volume :=
    ((memLp_dual_of_five_memLp_six hu hu hv hv (memLp_embVal q.2)).const_mul 3).ae_eq
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  exact h1.add h2

private def posPartBilinDerivLinear (p : DotH1 × DotH1) : (DotH1 × DotH1) →ₗ[ℝ] DotH1 where
  toFun q := rieszInv ((memLp_posPartBilinDerivFn p q).toLp (posPartBilinDerivFn p q))
  map_add' q₁ q₂ := by
    apply ext_inner_right ℝ; intro z
    rw [inner_rieszInv_toLp, inner_add_left, inner_rieszInv_toLp, inner_rieszInv_toLp,
      ← integral_add (integrable_mul_embVal (memLp_posPartBilinDerivFn p q₁) z)
        (integrable_mul_embVal (memLp_posPartBilinDerivFn p q₂) z)]
    refine integral_congr_ae ?_
    filter_upwards [embVal_add_ae q₁.1 q₂.1, embVal_add_ae q₁.2 q₂.2] with x hx1 hx2
    dsimp only [posPartBilinDerivFn, Prod.fst_add, Prod.snd_add]; rw [hx1, hx2]; ring
  map_smul' c q := by
    apply ext_inner_right ℝ; intro z
    rw [RingHom.id_apply, inner_rieszInv_toLp, real_inner_smul_left, inner_rieszInv_toLp,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [embVal_smul_ae c q.1, embVal_smul_ae c q.2] with x hx1 hx2
    dsimp only [posPartBilinDerivFn, Prod.smul_fst, Prod.smul_snd]; rw [hx1, hx2]; ring

private lemma memLp_abs_embVal_nc (w : DotH1) :
    MemLp (fun x ↦ |embVal w x|) 6 volume :=
  (memLp_embVal w).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)

private lemma eLpNorm_six_abs_embVal_toReal_le_nc (w : DotH1) :
    (eLpNorm (fun x ↦ |embVal w x|) 6 volume).toReal ≤
      TauCeti.sharpSobolevConst 3 2 * ‖w‖ := by
  simpa only [← Real.norm_eq_abs, eLpNorm_norm _ (memLp_embVal w).aestronglyMeasurable] using
    eLpNorm_six_embVal_toReal_le w

private lemma eLpNorm_six_abs_pair_prod_le_nc (q : DotH1 × DotH1) :
    (eLpNorm (fun x ↦ |embVal q.1 x| + |embVal q.2 x|) 6 volume).toReal ≤
      2 * TauCeti.sharpSobolevConst 3 2 * ‖q‖ := by
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have h1 := eLpNorm_six_add_toReal_le (memLp_abs_embVal_nc q.1) (memLp_abs_embVal_nc q.2)
    (eLpNorm_six_abs_embVal_toReal_le_nc q.1) (eLpNorm_six_abs_embVal_toReal_le_nc q.2)
  have hq1 := norm_fst_le q
  have hq2 := norm_snd_le q
  exact h1.trans (by nlinarith [hS.le])

private lemma norm_posPartBilinDerivLinear_le (p q : DotH1 × DotH1) :
    ‖posPartBilinDerivLinear p q‖ ≤
      10 * TauCeti.sharpSobolevConst 3 2 ^ 6 * (‖p.1‖ + ‖p.2‖) ^ 4 * ‖q‖ := by
  let _ := fact_dual_nc; set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  let P := fun x ↦ |embVal p.1 x| + |embVal p.2 x|
  let Q := fun x ↦ |embVal q.1 x| + |embVal q.2 x|
  have hP_m : MemLp P 6 volume := (memLp_abs_embVal_nc p.1).add (memLp_abs_embVal_nc p.2)
  have hQ_m : MemLp Q 6 volume := (memLp_abs_embVal_nc q.1).add (memLp_abs_embVal_nc q.2)
  have hP_n : (eLpNorm P 6 volume).toReal ≤ S * (‖p.1‖ + ‖p.2‖) :=
    (eLpNorm_six_add_toReal_le (memLp_abs_embVal_nc p.1) (memLp_abs_embVal_nc p.2)
      (eLpNorm_six_abs_embVal_toReal_le_nc p.1)
      (eLpNorm_six_abs_embVal_toReal_le_nc p.2)).trans_eq (by ring)
  have hQ_n : (eLpNorm Q 6 volume).toReal ≤ 2 * S * ‖q‖ := eLpNorm_six_abs_pair_prod_le_nc q
  have hlp := norm_toLp_dual_le_mul_five_six (memLp_posPartBilinDerivFn p q)
    hP_m hP_m hP_m hP_m hQ_m (c := 5) (by norm_num) (ae_of_all _ fun x ↦ by
      have hp1 : max (embVal p.1 x) 0 ≤ P x :=
        (max_zero_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))
      have hp2 : max (embVal p.2 x) 0 ≤ P x :=
        (max_zero_le_abs _).trans (le_add_of_nonneg_left (abs_nonneg _))
      have hq1 : |embVal q.1 x| ≤ Q x := le_add_of_nonneg_right (abs_nonneg _)
      have hq2 : |embVal q.2 x| ≤ Q x := le_add_of_nonneg_left (abs_nonneg _)
      have hP0 : 0 ≤ P x := by dsimp only [P]; positivity
      have hQ0 : 0 ≤ Q x := by dsimp only [Q]; positivity
      rw [abs_of_nonneg hP0, abs_of_nonneg hQ0]
      dsimp only [posPartBilinDerivFn]
      have ha1 : |2 * max (embVal p.1 x) 0 * max (embVal p.2 x) 0 ^ 3 * embVal q.1 x| ≤
          2 * P x * P x * P x * P x * Q x := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (le_max_right _ _),
          abs_of_nonneg (pow_nonneg (le_max_right _ _) 3)]
        calc 2 * max (embVal p.1 x) 0 * max (embVal p.2 x) 0 ^ 3 * |embVal q.1 x|
            ≤ 2 * P x * P x ^ 3 * Q x :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp1 two_pos.le)
                (pow_le_pow_left₀ (le_max_right _ _) hp2 3) (pow_nonneg (le_max_right _ _) 3)
                (by positivity)) hq1 (abs_nonneg _) (by positivity)
          _ = 2 * P x * P x * P x * P x * Q x := by ring
      have ha2 : |3 * max (embVal p.1 x) 0 ^ 2 * max (embVal p.2 x) 0 ^ 2 * embVal q.2 x| ≤
          3 * P x * P x * P x * P x * Q x := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_nonneg (pow_nonneg (le_max_right _ _) 2),
          abs_of_nonneg (pow_nonneg (le_max_right _ _) 2)]
        calc 3 * max (embVal p.1 x) 0 ^ 2 * max (embVal p.2 x) 0 ^ 2 * |embVal q.2 x|
            ≤ 3 * P x ^ 2 * P x ^ 2 * Q x :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (le_max_right _ _) hp1 2) (by norm_num))
                (pow_le_pow_left₀ (le_max_right _ _) hp2 2) (pow_nonneg (le_max_right _ _) 2)
                (by positivity)) hq2 (abs_nonneg _) (by positivity)
          _ = 3 * P x * P x * P x * P x * Q x := by ring
      exact (abs_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq (by ring)))
  calc ‖posPartBilinDerivLinear p q‖
      ≤ S * ‖(memLp_posPartBilinDerivFn p q).toLp _‖ := norm_rieszInv_le _
    _ ≤ S * (5 * (S * (‖p.1‖ + ‖p.2‖)) * (S * (‖p.1‖ + ‖p.2‖)) *
          (S * (‖p.1‖ + ‖p.2‖)) * (S * (‖p.1‖ + ‖p.2‖)) * (2 * S * ‖q‖)) := by
        gcongr; exact hlp.trans (by gcongr)
    _ = 10 * S ^ 6 * (‖p.1‖ + ‖p.2‖) ^ 4 * ‖q‖ := by ring

/-- Fréchet derivative of `p ↦ posPartBilinRiesz p.1 p.2` at `p : DotH1 × DotH1`. -/
def posPartBilinRieszDeriv (p : DotH1 × DotH1) : (DotH1 × DotH1) →L[ℝ] DotH1 :=
  (posPartBilinDerivLinear p).mkContinuous
    (10 * TauCeti.sharpSobolevConst 3 2 ^ 6 * (‖p.1‖ + ‖p.2‖) ^ 4)
    (norm_posPartBilinDerivLinear_le p)

/-- Inner product characterization of `posPartBilinRieszDeriv p q`. -/
theorem inner_posPartBilinRieszDeriv (p q : DotH1 × DotH1) (z : DotH1) :
    ⟪posPartBilinRieszDeriv p q, z⟫_ℝ =
      ∫ x, (2 * max (embVal p.1 x) 0 * max (embVal p.2 x) 0 ^ 3 * embVal q.1 x +
        3 * max (embVal p.1 x) 0 ^ 2 * max (embVal p.2 x) 0 ^ 2 * embVal q.2 x) * embVal z x :=
  inner_rieszInv_toLp (memLp_posPartBilinDerivFn p q) z

/-- `HasFDerivAt` for `(u, v) ↦ posPartBilinRiesz u v` everywhere on `DotH1 × DotH1`. -/
theorem hasFDerivAt_posPartBilinRiesz (p : DotH1 × DotH1) :
    HasFDerivAt (fun x : DotH1 × DotH1 ↦ posPartBilinRiesz x.1 x.2)
      (posPartBilinRieszDeriv p) p := by
  let _ := fact_dual_nc; set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C₀ : ℝ := 52 * S ^ 6 * (‖p.1‖ + ‖p.2‖ + 2) ^ 3
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hquad : ∀ q : DotH1 × DotH1, ‖q‖ ≤ 1 →
      ‖posPartBilinRiesz (p + q).1 (p + q).2 - posPartBilinRiesz p.1 p.2 -
          posPartBilinRieszDeriv p q‖ ≤ C₀ * ‖q‖ ^ 2 := fun q hq1 ↦ by
    let M := fun x ↦ |embVal p.1 x| + |embVal p.2 x| + |embVal q.1 x| + |embVal q.2 x|
    let D := fun x ↦ |embVal q.1 x| + |embVal q.2 x|
    have hM_m : MemLp M 6 volume :=
      (((memLp_abs_embVal_nc p.1).add (memLp_abs_embVal_nc p.2)).add
        (memLp_abs_embVal_nc q.1)).add (memLp_abs_embVal_nc q.2)
    have hD_m : MemLp D 6 volume := (memLp_abs_embVal_nc q.1).add (memLp_abs_embVal_nc q.2)
    have hD_n : (eLpNorm D 6 volume).toReal ≤ 2 * S * ‖q‖ := eLpNorm_six_abs_pair_prod_le_nc q
    have hM_n : (eLpNorm M 6 volume).toReal ≤ S * (‖p.1‖ + ‖p.2‖ + 2) := by
      have h12 := eLpNorm_six_add_toReal_le (memLp_abs_embVal_nc p.1) (memLp_abs_embVal_nc p.2)
        (eLpNorm_six_abs_embVal_toReal_le_nc p.1) (eLpNorm_six_abs_embVal_toReal_le_nc p.2)
      have h123 := eLpNorm_six_add_toReal_le
        ((memLp_abs_embVal_nc p.1).add (memLp_abs_embVal_nc p.2))
        (memLp_abs_embVal_nc q.1) h12 (eLpNorm_six_abs_embVal_toReal_le_nc q.1)
      have h1234 := eLpNorm_six_add_toReal_le
        (((memLp_abs_embVal_nc p.1).add (memLp_abs_embVal_nc p.2)).add (memLp_abs_embVal_nc q.1))
        (memLp_abs_embVal_nc q.2) h123 (eLpNorm_six_abs_embVal_toReal_le_nc q.2)
      have hq_fst := (norm_fst_le q).trans hq1; have hq_snd := (norm_snd_le q).trans hq1
      exact h1234.trans (by nlinarith [hS.le])
    let rem := fun x ↦ posPartBilinFn (p + q).1 (p + q).2 x - posPartBilinFn p.1 p.2 x -
      posPartBilinDerivFn p q x
    have hrem_m : MemLp rem (Sobolev.sobolevDualExp 3) volume :=
      ((memLp_posPartBilinFn (p + q).1 (p + q).2).sub (memLp_posPartBilinFn p.1 p.2)).sub
        (memLp_posPartBilinDerivFn p q)
    have h_eq : posPartBilinRiesz (p + q).1 (p + q).2 - posPartBilinRiesz p.1 p.2 -
        posPartBilinRieszDeriv p q = rieszInv (hrem_m.toLp rem) := by
      rw [eq_rieszInv_toLp_iff hrem_m]; intro z
      have hi1 := integrable_mul_embVal (memLp_posPartBilinFn (p + q).1 (p + q).2) z
      have hi2 := integrable_mul_embVal (memLp_posPartBilinFn p.1 p.2) z
      have hi12 : Integrable (fun x ↦ posPartBilinFn (p + q).1 (p + q).2 x * embVal z x -
          posPartBilinFn p.1 p.2 x * embVal z x) volume := hi1.sub hi2
      have hi3 := integrable_mul_embVal (memLp_posPartBilinDerivFn p q) z
      dsimp only [posPartBilinFn, posPartBilinDerivFn] at hi1 hi2 hi12 hi3
      rw [inner_sub_left, inner_sub_left, inner_posPartBilinRiesz, inner_posPartBilinRiesz,
        inner_posPartBilinRieszDeriv, ← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only [rem, posPartBilinFn, posPartBilinDerivFn]; ring)
    have hpt : ∀ᵐ x ∂volume, |rem x| ≤ 13 * |M x| * |M x| * |M x| * |D x| * |D x| := by
      filter_upwards [embVal_add_ae p.1 q.1, embVal_add_ae p.2 q.2] with x hx1 hx2
      have hM0 : 0 ≤ M x := by dsimp only [M]; positivity
      have hD0 : 0 ≤ D x := by dsimp only [D]; positivity
      rw [abs_of_nonneg hM0, abs_of_nonneg hD0]
      dsimp only [rem, posPartBilinFn, posPartBilinDerivFn, Prod.fst_add, Prod.snd_add]
      rw [hx1, hx2]
      exact (abs_posPartBilin_rem_le (embVal p.1 x) (embVal p.2 x)
        (embVal q.1 x) (embVal q.2 x)).trans_eq (by dsimp only [M, D]; ring)
    have hlp := norm_toLp_dual_le_mul_five_six hrem_m hM_m hM_m hM_m hD_m hD_m
      (c := 13) (by norm_num) hpt
    rw [h_eq]
    calc ‖rieszInv (hrem_m.toLp rem)‖ ≤ S * ‖hrem_m.toLp rem‖ := norm_rieszInv_le _
      _ ≤ S * (13 * (S * (‖p.1‖ + ‖p.2‖ + 2)) * (S * (‖p.1‖ + ‖p.2‖ + 2)) *
            (S * (‖p.1‖ + ‖p.2‖ + 2)) * (2 * S * ‖q‖) * (2 * S * ‖q‖)) := by
          gcongr; exact hlp.trans (by gcongr)
      _ = C₀ * ‖q‖ ^ 2 := by dsimp only [C₀]; ring
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : DotH1 × DotH1)
      (lt_min zero_lt_one (div_pos hε hC₀))) fun q hq ↦ ?_
  have hq_lt : ‖q‖ < min 1 (ε / C₀) := by simpa only [mem_ball_zero_iff] using hq
  have hq_eps : C₀ * ‖q‖ ≤ ε := (le_div_iff₀' hC₀).mp (hq_lt.le.trans (min_le_right _ _))
  calc ‖posPartBilinRiesz (p + q).1 (p + q).2 - posPartBilinRiesz p.1 p.2 -
          posPartBilinRieszDeriv p q‖
      ≤ C₀ * ‖q‖ ^ 2 := hquad q (hq_lt.le.trans (min_le_left _ _))
    _ = (C₀ * ‖q‖) * ‖q‖ := by ring
    _ ≤ ε * ‖q‖ := mul_le_mul_of_nonneg_right hq_eps (norm_nonneg q)

private lemma abs_posPartBilinDeriv_sub_le (a₁ b₁ a₂ b₂ h w : ℝ) :
    |(2 * max a₁ 0 * max b₁ 0 ^ 3 * h + 3 * max a₁ 0 ^ 2 * max b₁ 0 ^ 2 * w) -
        (2 * max a₂ 0 * max b₂ 0 ^ 3 * h + 3 * max a₂ 0 ^ 2 * max b₂ 0 ^ 2 * w)| ≤
      20 * (|a₁| + |b₁| + |a₂| + |b₂|) ^ 3 * (|a₁ - a₂| + |b₁ - b₂|) * (|h| + |w|) := by
  let M := |a₁| + |b₁| + |a₂| + |b₂|; let Δ := |a₁ - a₂| + |b₁ - b₂|; let Q := |h| + |w|
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have ha1M : max a₁ 0 ≤ M := (max_zero_le_abs a₁).trans
    (by dsimp only [M]; linarith [abs_nonneg b₁, abs_nonneg a₂, abs_nonneg b₂])
  have hb1M : max b₁ 0 ≤ M := (max_zero_le_abs b₁).trans
    (by dsimp only [M]; linarith [abs_nonneg a₁, abs_nonneg a₂, abs_nonneg b₂])
  have ha2M : max a₂ 0 ≤ M := (max_zero_le_abs a₂).trans
    (by dsimp only [M]; linarith [abs_nonneg a₁, abs_nonneg b₁, abs_nonneg b₂])
  have hb2M : max b₂ 0 ≤ M := (max_zero_le_abs b₂).trans
    (by dsimp only [M]; linarith [abs_nonneg a₁, abs_nonneg b₁, abs_nonneg a₂])
  have hda : |max a₁ 0 - max a₂ 0| ≤ Δ :=
    (abs_max_zero_sub_le a₁ a₂).trans (by dsimp only [Δ]; linarith [abs_nonneg (b₁ - b₂)])
  have hdb : |max b₁ 0 - max b₂ 0| ≤ Δ :=
    (abs_max_zero_sub_le b₁ b₂).trans (by dsimp only [Δ]; linarith [abs_nonneg (a₁ - a₂)])
  have hda2 : |max a₁ 0 ^ 2 - max a₂ 0 ^ 2| ≤ 2 * M * Δ := by
    rw [show max a₁ 0 ^ 2 - max a₂ 0 ^ 2 = (max a₁ 0 + max a₂ 0) * (max a₁ 0 - max a₂ 0) by ring,
      abs_mul, abs_of_nonneg (a := max a₁ 0 + max a₂ 0)
        (add_nonneg (le_max_right _ _) (le_max_right _ _))]
    exact mul_le_mul (by linarith) hda (abs_nonneg _) (by positivity)
  have hdb2 : |max b₁ 0 ^ 2 - max b₂ 0 ^ 2| ≤ 2 * M * Δ := by
    rw [show max b₁ 0 ^ 2 - max b₂ 0 ^ 2 = (max b₁ 0 + max b₂ 0) * (max b₁ 0 - max b₂ 0) by ring,
      abs_mul, abs_of_nonneg (a := max b₁ 0 + max b₂ 0)
        (add_nonneg (le_max_right _ _) (le_max_right _ _))]
    exact mul_le_mul (by linarith) hdb (abs_nonneg _) (by positivity)
  have hdb3 : |max b₁ 0 ^ 3 - max b₂ 0 ^ 3| ≤ 3 * M ^ 2 * Δ := by
    rw [show max b₁ 0 ^ 3 - max b₂ 0 ^ 3 =
      (max b₁ 0 ^ 2 + max b₁ 0 * max b₂ 0 + max b₂ 0 ^ 2) * (max b₁ 0 - max b₂ 0) by ring, abs_mul,
      abs_of_nonneg (a := max b₁ 0 ^ 2 + max b₁ 0 * max b₂ 0 + max b₂ 0 ^ 2)
        (by have := le_max_right b₁ 0; have := le_max_right b₂ 0; positivity)]
    have hq : max b₁ 0 ^ 2 + max b₁ 0 * max b₂ 0 + max b₂ 0 ^ 2 ≤ 3 * M ^ 2 := by
      nlinarith [le_max_right b₁ 0, le_max_right b₂ 0]
    exact mul_le_mul hq hdb (abs_nonneg _) (by positivity)
  have h1 : |2 * (max a₁ 0 * max b₁ 0 ^ 3 - max a₂ 0 * max b₂ 0 ^ 3) * h| ≤
      8 * M ^ 3 * Δ * Q := by
    rw [show max a₁ 0 * max b₁ 0 ^ 3 - max a₂ 0 * max b₂ 0 ^ 3 =
      (max a₁ 0 - max a₂ 0) * max b₁ 0 ^ 3 + max a₂ 0 * (max b₁ 0 ^ 3 - max b₂ 0 ^ 3) by ring,
      abs_mul, abs_mul, abs_of_pos two_pos]
    have hsub : |(max a₁ 0 - max a₂ 0) * max b₁ 0 ^ 3 +
        max a₂ 0 * (max b₁ 0 ^ 3 - max b₂ 0 ^ 3)| ≤ 4 * M ^ 3 * Δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (a := max b₁ 0 ^ 3) (pow_nonneg (le_max_right _ _) 3),
        abs_mul, abs_of_nonneg (a := max a₂ 0) (le_max_right _ _)]
      have ht1 : |max a₁ 0 - max a₂ 0| * max b₁ 0 ^ 3 ≤ Δ * M ^ 3 :=
        mul_le_mul hda (pow_le_pow_left₀ (le_max_right _ _) hb1M 3)
          (pow_nonneg (le_max_right _ _) 3) hΔ
      have ht2 : max a₂ 0 * |max b₁ 0 ^ 3 - max b₂ 0 ^ 3| ≤ M * (3 * M ^ 2 * Δ) :=
        mul_le_mul ha2M hdb3 (abs_nonneg _) hM
      linarith
    have hhQ : |h| ≤ Q := by dsimp only [Q]; linarith [abs_nonneg w]
    calc 2 * |(max a₁ 0 - max a₂ 0) * max b₁ 0 ^ 3 +
            max a₂ 0 * (max b₁ 0 ^ 3 - max b₂ 0 ^ 3)| * |h|
        ≤ 2 * (4 * M ^ 3 * Δ) * Q :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsub two_pos.le) hhQ (abs_nonneg _) (by positivity)
      _ = 8 * M ^ 3 * Δ * Q := by ring
  have h2 : |3 * (max a₁ 0 ^ 2 * max b₁ 0 ^ 2 - max a₂ 0 ^ 2 * max b₂ 0 ^ 2) * w| ≤
      12 * M ^ 3 * Δ * Q := by
    rw [show max a₁ 0 ^ 2 * max b₁ 0 ^ 2 - max a₂ 0 ^ 2 * max b₂ 0 ^ 2 =
      (max a₁ 0 ^ 2 - max a₂ 0 ^ 2) * max b₁ 0 ^ 2 +
        max a₂ 0 ^ 2 * (max b₁ 0 ^ 2 - max b₂ 0 ^ 2) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hsub : |(max a₁ 0 ^ 2 - max a₂ 0 ^ 2) * max b₁ 0 ^ 2 +
        max a₂ 0 ^ 2 * (max b₁ 0 ^ 2 - max b₂ 0 ^ 2)| ≤ 4 * M ^ 3 * Δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (a := max b₁ 0 ^ 2) (pow_nonneg (le_max_right _ _) 2),
        abs_mul, abs_of_nonneg (a := max a₂ 0 ^ 2) (pow_nonneg (le_max_right _ _) 2)]
      have ht1 : |max a₁ 0 ^ 2 - max a₂ 0 ^ 2| * max b₁ 0 ^ 2 ≤ (2 * M * Δ) * M ^ 2 :=
        mul_le_mul hda2 (pow_le_pow_left₀ (le_max_right _ _) hb1M 2)
          (pow_nonneg (le_max_right _ _) 2) (by positivity)
      have ht2 : max a₂ 0 ^ 2 * |max b₁ 0 ^ 2 - max b₂ 0 ^ 2| ≤ M ^ 2 * (2 * M * Δ) :=
        mul_le_mul (pow_le_pow_left₀ (le_max_right _ _) ha2M 2) hdb2 (abs_nonneg _) (sq_nonneg M)
      linarith
    have hwQ : |w| ≤ Q := by dsimp only [Q]; linarith [abs_nonneg h]
    calc 3 * |(max a₁ 0 ^ 2 - max a₂ 0 ^ 2) * max b₁ 0 ^ 2 +
            max a₂ 0 ^ 2 * (max b₁ 0 ^ 2 - max b₂ 0 ^ 2)| * |w|
        ≤ 3 * (4 * M ^ 3 * Δ) * Q :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsub (by norm_num)) hwQ
            (abs_nonneg _) (by positivity)
      _ = 12 * M ^ 3 * Δ * Q := by ring
  rw [show (2 * max a₁ 0 * max b₁ 0 ^ 3 * h + 3 * max a₁ 0 ^ 2 * max b₁ 0 ^ 2 * w) -
      (2 * max a₂ 0 * max b₂ 0 ^ 3 * h + 3 * max a₂ 0 ^ 2 * max b₂ 0 ^ 2 * w) =
      2 * (max a₁ 0 * max b₁ 0 ^ 3 - max a₂ 0 * max b₂ 0 ^ 3) * h +
        3 * (max a₁ 0 ^ 2 * max b₁ 0 ^ 2 - max a₂ 0 ^ 2 * max b₂ 0 ^ 2) * w by ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma opNorm_posPartBilinRieszDeriv_sub_le (p₁ p₂ : DotH1 × DotH1) :
    ‖posPartBilinRieszDeriv p₁ - posPartBilinRieszDeriv p₂‖ ≤
      80 * TauCeti.sharpSobolevConst 3 2 ^ 6 *
        (‖p₁.1‖ + ‖p₁.2‖ + ‖p₂.1‖ + ‖p₂.2‖) ^ 3 * ‖p₁ - p₂‖ := by
  let _ := fact_dual_nc; set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
  let M := fun x ↦ |embVal p₁.1 x| + |embVal p₁.2 x| + |embVal p₂.1 x| + |embVal p₂.2 x|
  let Δ := fun x ↦ |embVal p₁.1 x - embVal p₂.1 x| + |embVal p₁.2 x - embVal p₂.2 x|
  let Q := fun x ↦ |embVal q.1 x| + |embVal q.2 x|
  have hM_m : MemLp M 6 volume :=
    (((memLp_abs_embVal_nc p₁.1).add (memLp_abs_embVal_nc p₁.2)).add
      (memLp_abs_embVal_nc p₂.1)).add (memLp_abs_embVal_nc p₂.2)
  have hd1 : MemLp (fun x ↦ |embVal p₁.1 x - embVal p₂.1 x|) 6 volume :=
    ((memLp_embVal p₁.1).sub (memLp_embVal p₂.1)).norm.ae_eq
      (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hd2 : MemLp (fun x ↦ |embVal p₁.2 x - embVal p₂.2 x|) 6 volume :=
    ((memLp_embVal p₁.2).sub (memLp_embVal p₂.2)).norm.ae_eq
      (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hΔ_m : MemLp Δ 6 volume := hd1.add hd2
  have hQ_m : MemLp Q 6 volume := (memLp_abs_embVal_nc q.1).add (memLp_abs_embVal_nc q.2)
  have hM_n : (eLpNorm M 6 volume).toReal ≤ S * (‖p₁.1‖ + ‖p₁.2‖ + ‖p₂.1‖ + ‖p₂.2‖) := by
    have h12 := eLpNorm_six_add_toReal_le (memLp_abs_embVal_nc p₁.1) (memLp_abs_embVal_nc p₁.2)
      (eLpNorm_six_abs_embVal_toReal_le_nc p₁.1) (eLpNorm_six_abs_embVal_toReal_le_nc p₁.2)
    have h123 := eLpNorm_six_add_toReal_le
      ((memLp_abs_embVal_nc p₁.1).add (memLp_abs_embVal_nc p₁.2))
      (memLp_abs_embVal_nc p₂.1) h12 (eLpNorm_six_abs_embVal_toReal_le_nc p₂.1)
    have h1234 := eLpNorm_six_add_toReal_le
      (((memLp_abs_embVal_nc p₁.1).add (memLp_abs_embVal_nc p₁.2)).add (memLp_abs_embVal_nc p₂.1))
      (memLp_abs_embVal_nc p₂.2) h123 (eLpNorm_six_abs_embVal_toReal_le_nc p₂.2)
    exact h1234.trans_eq (by ring)
  have hΔ_n : (eLpNorm Δ 6 volume).toReal ≤ 2 * S * ‖p₁ - p₂‖ := by
    have h1 := eLpNorm_six_add_toReal_le hd1 hd2 (eLpNorm_six_abs_sub_le p₁.1 p₂.1)
      (eLpNorm_six_abs_sub_le p₁.2 p₂.2)
    have hp_fst : ‖p₁.1 - p₂.1‖ ≤ ‖p₁ - p₂‖ := norm_fst_le (p₁ - p₂)
    have hp_snd : ‖p₁.2 - p₂.2‖ ≤ ‖p₁ - p₂‖ := norm_snd_le (p₁ - p₂)
    change (eLpNorm Δ 6 volume).toReal ≤ S * ‖p₁.1 - p₂.1‖ + S * ‖p₁.2 - p₂.2‖ at h1
    exact h1.trans (by nlinarith [hS.le])
  have hQ_n : (eLpNorm Q 6 volume).toReal ≤ 2 * S * ‖q‖ := eLpNorm_six_abs_pair_prod_le_nc q
  have hm := (memLp_posPartBilinDerivFn p₁ q).sub (memLp_posPartBilinDerivFn p₂ q)
  have hlp := norm_toLp_dual_le_mul_five_six hm hM_m hM_m hM_m hΔ_m hQ_m (c := 20) (by norm_num)
    (ae_of_all _ fun x ↦ by
      have hM0 : 0 ≤ M x := by dsimp only [M]; positivity
      have hΔ0 : 0 ≤ Δ x := by dsimp only [Δ]; positivity
      have hQ0 : 0 ≤ Q x := by dsimp only [Q]; positivity
      rw [abs_of_nonneg hM0, abs_of_nonneg hΔ0, abs_of_nonneg hQ0]
      exact (abs_posPartBilinDeriv_sub_le (embVal p₁.1 x) (embVal p₁.2 x)
        (embVal p₂.1 x) (embVal p₂.2 x) (embVal q.1 x) (embVal q.2 x)).trans_eq
        (by dsimp only [M, Δ, Q]; ring))
  change ‖posPartBilinRieszDeriv p₁ q - posPartBilinRieszDeriv p₂ q‖ ≤ _
  calc ‖posPartBilinRieszDeriv p₁ q - posPartBilinRieszDeriv p₂ q‖
      ≤ S * ‖hm.toLp _‖ := norm_rieszInv_sub_le _ _ hm
    _ ≤ S * (20 * (S * (‖p₁.1‖ + ‖p₁.2‖ + ‖p₂.1‖ + ‖p₂.2‖)) *
          (S * (‖p₁.1‖ + ‖p₁.2‖ + ‖p₂.1‖ + ‖p₂.2‖)) *
          (S * (‖p₁.1‖ + ‖p₁.2‖ + ‖p₂.1‖ + ‖p₂.2‖)) *
          (2 * S * ‖p₁ - p₂‖) * (2 * S * ‖q‖)) := by
        gcongr; exact hlp.trans (by gcongr)
    _ = 80 * S ^ 6 * (‖p₁.1‖ + ‖p₁.2‖ + ‖p₂.1‖ + ‖p₂.2‖) ^ 3 * ‖p₁ - p₂‖ * ‖q‖ := by ring

/-- `(u, v) ↦ posPartBilinRiesz u v` is `ContDiff ℝ 1` on `DotH1 × DotH1`. -/
theorem contDiff_posPartBilinRiesz :
    ContDiff ℝ 1 (fun p : DotH1 × DotH1 ↦ posPartBilinRiesz p.1 p.2) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨posPartBilinRieszDeriv, continuous_iff_continuousAt.mpr fun p₀ ↦ ?_,
    hasFDerivAt_posPartBilinRiesz⟩
  rw [Metric.continuousAt_iff]; intro ε hε
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  let K : ℝ := 80 * S ^ 6 * (2 * ‖p₀.1‖ + 2 * ‖p₀.2‖ + 3) ^ 3
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun {p} hp ↦ ?_⟩
  rw [dist_eq_norm] at hp ⊢
  have hp1 : ‖p - p₀‖ < 1 := hp.trans_le (min_le_left _ _)
  have hp_eps : ‖p - p₀‖ < ε / K := hp.trans_le (min_le_right _ _)
  have h_sum : ‖p.1‖ + ‖p.2‖ + ‖p₀.1‖ + ‖p₀.2‖ ≤ 2 * ‖p₀.1‖ + 2 * ‖p₀.2‖ + 3 := by
    have h1 : ‖p.1‖ - ‖p₀.1‖ ≤ ‖p - p₀‖ :=
      (norm_sub_norm_le p.1 p₀.1).trans (norm_fst_le (p - p₀))
    have h2 : ‖p.2‖ - ‖p₀.2‖ ≤ ‖p - p₀‖ :=
      (norm_sub_norm_le p.2 p₀.2).trans (norm_snd_le (p - p₀))
    linarith
  calc ‖posPartBilinRieszDeriv p - posPartBilinRieszDeriv p₀‖
      ≤ 80 * S ^ 6 * (‖p.1‖ + ‖p.2‖ + ‖p₀.1‖ + ‖p₀.2‖) ^ 3 * ‖p - p₀‖ :=
        opNorm_posPartBilinRieszDeriv_sub_le p p₀
    _ ≤ K * ‖p - p₀‖ := by dsimp only [K]; gcongr
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hp_eps hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Positive-part cubic-coupling integral `∫ u₊³ v₊³` on `\dot{H}^1(ℝ³)`. -/
def posPartCubeIntegral (u v : DotH1) : ℝ :=
  ∫ x, max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 3

/-- Unfolding lemma for `posPartCubeIntegral`. -/
theorem posPartCubeIntegral_def (u v : DotH1) :
    posPartCubeIntegral u v = ∫ x, max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 3 := by rfl

/-- Diagonal evaluation `posPartCubeIntegral u u = ∫ u₊⁶`. -/
theorem posPartCubeIntegral_self (u : DotH1) :
    posPartCubeIntegral u u = ∫ x, max (embVal u x) 0 ^ 6 := by
  rw [posPartCubeIntegral]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

private lemma integrable_posPartCube (u v : DotH1) :
    Integrable (fun x ↦ max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 3) volume := by
  have hu := memLp_posPart_six (memLp_embVal u)
  have hv := memLp_posPart_six (memLp_embVal v)
  have h5 : MemLp (fun x ↦ max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 2)
      (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six hu hu hu hv hv).ae_eq (ae_of_all _ fun _ ↦ by ring)
  have _ : (Sobolev.sobolevDualExp 3).HolderConjugate
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    Sobolev.holderConjugate_sobolevDualExp (by omega : 3 ≤ 3)
  have hv6 : MemLp (fun x ↦ max (embVal v x) 0)
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    rwa [Sobolev.ofReal_sobolevConjugate_three_two]
  exact (memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 h5 hv6)).congr
    (ae_of_all _ fun _ ↦ by simp only [ContinuousLinearMap.mul_apply']; ring)

private lemma abs_posPartCube_rem_le (a b h w : ℝ) :
    |max (a + h) 0 ^ 3 * max (b + w) 0 ^ 3 - max a 0 ^ 3 * max b 0 ^ 3 -
        (3 * max a 0 ^ 2 * max b 0 ^ 3 * h + 3 * max a 0 ^ 3 * max b 0 ^ 2 * w)| ≤
      21 * (|a| + |b| + |h| + |w|) ^ 4 * (|h| + |w|) * (|h| + |w|) := by
  let M := |a| + |b| + |h| + |w|; let D := |h| + |w|
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have haM : max a 0 ≤ M := (max_zero_le_abs a).trans
    (by dsimp only [M]; linarith [abs_nonneg b, abs_nonneg h, abs_nonneg w])
  have hbM : max b 0 ≤ M := (max_zero_le_abs b).trans
    (by dsimp only [M]; linarith [abs_nonneg a, abs_nonneg h, abs_nonneg w])
  have hbw0 : max (b + w) 0 ≤ M := (max_zero_le_abs (b + w)).trans (by
    dsimp only [M]; linarith [abs_add_le b w, abs_nonneg a, abs_nonneg h])
  have h_id : max (a + h) 0 ^ 3 * max (b + w) 0 ^ 3 - max a 0 ^ 3 * max b 0 ^ 3 -
      (3 * max a 0 ^ 2 * max b 0 ^ 3 * h + 3 * max a 0 ^ 3 * max b 0 ^ 2 * w) =
      (max (a + h) 0 ^ 3 - max a 0 ^ 3 - 3 * max a 0 ^ 2 * h) * max (b + w) 0 ^ 3 +
        max a 0 ^ 3 * (max (b + w) 0 ^ 3 - max b 0 ^ 3 - 3 * max b 0 ^ 2 * w) +
        3 * max a 0 ^ 2 * h * (max (b + w) 0 ^ 3 - max b 0 ^ 3) := by ring
  rw [h_id]
  have h1 : |(max (a + h) 0 ^ 3 - max a 0 ^ 3 - 3 * max a 0 ^ 2 * h) * max (b + w) 0 ^ 3| ≤
      6 * M ^ 4 * D * D := by
    rw [abs_mul, abs_of_nonneg (a := max (b + w) 0 ^ 3) (pow_nonneg (le_max_right _ _) 3)]
    have hah_M : |a| + |h| ≤ M := by dsimp only [M]; linarith [abs_nonneg b, abs_nonneg w]
    have hhD : h ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs h]
      exact pow_le_pow_left₀ (abs_nonneg h) (by dsimp only [D]; linarith [abs_nonneg w]) 2
    calc |max (a + h) 0 ^ 3 - max a 0 ^ 3 - 3 * max a 0 ^ 2 * h| * max (b + w) 0 ^ 3
        ≤ (6 * (|a| + |h|) * h ^ 2) * M ^ 3 :=
          mul_le_mul (abs_posPart_cube_sub_lin_le a h)
            (pow_le_pow_left₀ (le_max_right _ _) hbw0 3) (pow_nonneg (le_max_right _ _) 3)
            (by positivity)
      _ ≤ (6 * M * D ^ 2) * M ^ 3 := by gcongr
      _ = 6 * M ^ 4 * D * D := by ring
  have h2 : |max a 0 ^ 3 * (max (b + w) 0 ^ 3 - max b 0 ^ 3 - 3 * max b 0 ^ 2 * w)| ≤
      6 * M ^ 4 * D * D := by
    rw [abs_mul, abs_of_nonneg (a := max a 0 ^ 3) (pow_nonneg (le_max_right _ _) 3)]
    have hbw_M : |b| + |w| ≤ M := by dsimp only [M]; linarith [abs_nonneg a, abs_nonneg h]
    have hwD : w ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs w]
      exact pow_le_pow_left₀ (abs_nonneg w) (by dsimp only [D]; linarith [abs_nonneg h]) 2
    calc max a 0 ^ 3 * |max (b + w) 0 ^ 3 - max b 0 ^ 3 - 3 * max b 0 ^ 2 * w|
        ≤ M ^ 3 * (6 * (|b| + |w|) * w ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (le_max_right _ _) haM 3)
            (abs_posPart_cube_sub_lin_le b w) (abs_nonneg _) (pow_nonneg hM 3)
      _ ≤ M ^ 3 * (6 * M * D ^ 2) := by gcongr
      _ = 6 * M ^ 4 * D * D := by ring
  have h3 : |3 * max a 0 ^ 2 * h * (max (b + w) 0 ^ 3 - max b 0 ^ 3)| ≤ 9 * M ^ 4 * D * D := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (a := max a 0 ^ 2) (pow_nonneg (le_max_right _ _) 2)]
    have hc' : |max (b + w) 0 ^ 3 - max b 0 ^ 3| ≤ 3 * M ^ 2 * D := by
      rw [show max (b + w) 0 ^ 3 - max b 0 ^ 3 =
        (max (b + w) 0 ^ 2 + max (b + w) 0 * max b 0 + max b 0 ^ 2) *
          (max (b + w) 0 - max b 0) by ring, abs_mul,
        abs_of_nonneg (a := max (b + w) 0 ^ 2 + max (b + w) 0 * max b 0 + max b 0 ^ 2)
          (by have := le_max_right (b + w) 0; have := le_max_right b 0; positivity)]
      have hq : max (b + w) 0 ^ 2 + max (b + w) 0 * max b 0 + max b 0 ^ 2 ≤ 3 * M ^ 2 := by
        nlinarith [le_max_right (b + w) 0, le_max_right b 0]
      have hw : |max (b + w) 0 - max b 0| ≤ D := by
        have h0 := abs_max_zero_sub_le (b + w) b
        rw [add_sub_cancel_left] at h0
        exact h0.trans (by dsimp only [D]; linarith [abs_nonneg h])
      exact mul_le_mul hq hw (abs_nonneg _) (by positivity)
    have hhD : |h| ≤ D := by dsimp only [D]; linarith [abs_nonneg w]
    calc 3 * max a 0 ^ 2 * |h| * |max (b + w) 0 ^ 3 - max b 0 ^ 3|
        ≤ 3 * M ^ 2 * D * (3 * M ^ 2 * D) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_max_right _ _) haM 2) (by norm_num)) hhD (abs_nonneg _)
            (by positivity)) hc' (abs_nonneg _) (by positivity)
      _ = 9 * M ^ 4 * D * D := by ring
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

private lemma integral_mul_dual_six_le {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (Sobolev.sobolevDualExp 3) volume) (hg : MemLp g 6 volume)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) :
    let _ := fact_dual_nc
    Integrable (fun x ↦ f x * g x) volume ∧
      ∫ x, f x * g x ≤ ‖hf.toLp f‖ * (eLpNorm g 6 volume).toReal := by
  let _ := fact_dual_nc
  have _ : (Sobolev.sobolevDualExp 3).HolderConjugate
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    Sobolev.holderConjugate_sobolevDualExp (by omega : 3 ≤ 3)
  have hg' : MemLp g (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    rwa [Sobolev.ofReal_sobolevConjugate_three_two]
  have h1 : MemLp (fun x ↦ f x * g x) 1 volume :=
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hf hg'
  have hint : Integrable (fun x ↦ f x * g x) volume := memLp_one_iff_integrable.mp h1
  refine ⟨hint, ?_⟩
  have hle : eLpNorm (fun x ↦ f x * g x) 1 volume ≤
      eLpNorm f (Sobolev.sobolevDualExp 3) volume * eLpNorm g 6 volume := by
    rw [← Sobolev.ofReal_sobolevConjugate_three_two]
    simpa only [ENNReal.coe_one, one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm (μ := volume)
      (p := Sobolev.sobolevDualExp 3) (q := ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) (r := 1)
      (· * ·) 1 continuous_mul hf.aestronglyMeasurable hg'.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by rw [one_mul, nnNorm_mul])
  have hint_eq : ∫ x, f x * g x = (eLpNorm (fun x ↦ f x * g x) 1 volume).toReal := by
    have hcongr : (∫⁻ x, ‖f x * g x‖ₑ) = ∫⁻ x, ENNReal.ofReal (f x * g x) :=
      lintegral_congr_ae
        (ae_of_all _ fun x ↦ Real.eNorm_of_nonneg (mul_nonneg (hf_nn x) (hg_nn x)))
    rw [eLpNorm_one_eq_lintegral_eNorm, hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ mul_nonneg (hf_nn x) (hg_nn x)),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (hg_nn x))]
    exact hint.aestronglyMeasurable
  rw [hint_eq, Lp.norm_toLp]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle).trans_eq
    (ENNReal.toReal_mul)

/-- Fréchet derivative of `(u, v) ↦ posPartCubeIntegral u v` at `p = (u, v)`. -/
def posPartCubeIntegralDeriv (p : DotH1 × DotH1) : (DotH1 × DotH1) →L[ℝ] ℝ :=
  (3 : ℝ) • (innerSL ℝ (posPartBilinRiesz p.1 p.2)).comp
      (ContinuousLinearMap.fst ℝ DotH1 DotH1) +
    (3 : ℝ) • (innerSL ℝ (posPartBilinRiesz p.2 p.1)).comp
      (ContinuousLinearMap.snd ℝ DotH1 DotH1)

/-- Evaluation formula for `posPartCubeIntegralDeriv`. -/
@[simp]
theorem posPartCubeIntegralDeriv_apply (p q : DotH1 × DotH1) :
    posPartCubeIntegralDeriv p q =
      3 * ⟪posPartBilinRiesz p.1 p.2, q.1⟫_ℝ + 3 * ⟪posPartBilinRiesz p.2 p.1, q.2⟫_ℝ := by
  simp [posPartCubeIntegralDeriv]

/-- `HasFDerivAt` for `(u, v) ↦ ∫ u₊³ v₊³` everywhere on `DotH1 × DotH1`. -/
theorem hasFDerivAt_posPartCubeIntegral (p : DotH1 × DotH1) :
    HasFDerivAt (fun x : DotH1 × DotH1 ↦ posPartCubeIntegral x.1 x.2)
      (posPartCubeIntegralDeriv p) p := by
  let _ := fact_dual_nc; set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C₀ : ℝ := 84 * S ^ 6 * (‖p.1‖ + ‖p.2‖ + 2) ^ 4
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hquad : ∀ q : DotH1 × DotH1, ‖q‖ ≤ 1 →
      ‖posPartCubeIntegral (p + q).1 (p + q).2 - posPartCubeIntegral p.1 p.2 -
          posPartCubeIntegralDeriv p q‖ ≤ C₀ * ‖q‖ ^ 2 := fun q hq1 ↦ by
    let M := fun x ↦ |embVal p.1 x| + |embVal p.2 x| + |embVal q.1 x| + |embVal q.2 x|
    let D := fun x ↦ |embVal q.1 x| + |embVal q.2 x|
    have hM_m : MemLp M 6 volume :=
      (((memLp_abs_embVal_nc p.1).add (memLp_abs_embVal_nc p.2)).add
        (memLp_abs_embVal_nc q.1)).add (memLp_abs_embVal_nc q.2)
    have hD_m : MemLp D 6 volume := (memLp_abs_embVal_nc q.1).add (memLp_abs_embVal_nc q.2)
    have hD_n : (eLpNorm D 6 volume).toReal ≤ 2 * S * ‖q‖ := eLpNorm_six_abs_pair_prod_le_nc q
    have hM_n : (eLpNorm M 6 volume).toReal ≤ S * (‖p.1‖ + ‖p.2‖ + 2) := by
      have h12 := eLpNorm_six_add_toReal_le (memLp_abs_embVal_nc p.1) (memLp_abs_embVal_nc p.2)
        (eLpNorm_six_abs_embVal_toReal_le_nc p.1) (eLpNorm_six_abs_embVal_toReal_le_nc p.2)
      have h123 := eLpNorm_six_add_toReal_le
        ((memLp_abs_embVal_nc p.1).add (memLp_abs_embVal_nc p.2))
        (memLp_abs_embVal_nc q.1) h12 (eLpNorm_six_abs_embVal_toReal_le_nc q.1)
      have h1234 := eLpNorm_six_add_toReal_le
        (((memLp_abs_embVal_nc p.1).add (memLp_abs_embVal_nc p.2)).add (memLp_abs_embVal_nc q.1))
        (memLp_abs_embVal_nc q.2) h123 (eLpNorm_six_abs_embVal_toReal_le_nc q.2)
      have hq_fst := (norm_fst_le q).trans hq1; have hq_snd := (norm_snd_le q).trans hq1
      exact h1234.trans (by nlinarith [hS.le])
    let fDual := fun x ↦ 21 * M x * M x * M x * M x * D x
    have hfDual_m : MemLp fDual (Sobolev.sobolevDualExp 3) volume :=
      ((memLp_dual_of_five_memLp_six hM_m hM_m hM_m hM_m hD_m).const_mul 21).ae_eq
        (ae_of_all _ fun _ ↦ by dsimp only [fDual]; ring)
    have hM0 (x) : 0 ≤ M x := by dsimp only [M]; positivity
    have hD0 (x) : 0 ≤ D x := by dsimp only [D]; positivity
    have hfDual_n : ‖hfDual_m.toLp fDual‖ ≤
        42 * S ^ 5 * (‖p.1‖ + ‖p.2‖ + 2) ^ 4 * ‖q‖ := by
      have hlp := norm_toLp_dual_le_mul_five_six hfDual_m hM_m hM_m hM_m hM_m hD_m
        (c := 21) (by norm_num) (ae_of_all _ fun x ↦ by
          rw [abs_of_nonneg (by dsimp only [fDual]; have := hM0 x; have := hD0 x; positivity),
            abs_of_nonneg (hM0 x), abs_of_nonneg (hD0 x)])
      calc ‖hfDual_m.toLp fDual‖
          ≤ 21 * (S * (‖p.1‖ + ‖p.2‖ + 2)) * (S * (‖p.1‖ + ‖p.2‖ + 2)) *
              (S * (‖p.1‖ + ‖p.2‖ + 2)) * (S * (‖p.1‖ + ‖p.2‖ + 2)) * (2 * S * ‖q‖) :=
            hlp.trans (by gcongr)
        _ = 42 * S ^ 5 * (‖p.1‖ + ‖p.2‖ + 2) ^ 4 * ‖q‖ := by ring
    obtain ⟨hdom_int, hdom_le⟩ := integral_mul_dual_six_le hfDual_m hD_m
      (fun x ↦ by dsimp only [fDual]; have := hM0 x; have := hD0 x; positivity) hD0
    have hi1 := integrable_posPartCube (p + q).1 (p + q).2
    have hi2 := integrable_posPartCube p.1 p.2
    have hi12 : Integrable (fun x ↦
        max (embVal (p + q).1 x) 0 ^ 3 * max (embVal (p + q).2 x) 0 ^ 3 -
          max (embVal p.1 x) 0 ^ 3 * max (embVal p.2 x) 0 ^ 3) volume := hi1.sub hi2
    have hi3 := (integrable_mul_embVal (memLp_posPartBilinFn p.1 p.2) q.1).const_mul 3
    have hi4 := (integrable_mul_embVal (memLp_posPartBilinFn p.2 p.1) q.2).const_mul 3
    dsimp only [posPartBilinFn] at hi3 hi4
    have hi34 : Integrable (fun x ↦
        3 * (max (embVal p.1 x) 0 ^ 2 * max (embVal p.2 x) 0 ^ 3 * embVal q.1 x) +
          3 * (max (embVal p.2 x) 0 ^ 2 * max (embVal p.1 x) 0 ^ 3 * embVal q.2 x)) volume :=
      hi3.add hi4
    rw [Real.norm_eq_abs, posPartCubeIntegralDeriv_apply, inner_posPartBilinRiesz,
      inner_posPartBilinRiesz, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hi3 hi4, posPartCubeIntegral, posPartCubeIntegral,
      ← integral_sub hi1 hi2, ← integral_sub hi12 hi34]
    have habs : |∫ x, (max (embVal (p + q).1 x) 0 ^ 3 * max (embVal (p + q).2 x) 0 ^ 3 -
          max (embVal p.1 x) 0 ^ 3 * max (embVal p.2 x) 0 ^ 3 -
          (3 * (max (embVal p.1 x) 0 ^ 2 * max (embVal p.2 x) 0 ^ 3 * embVal q.1 x) +
            3 * (max (embVal p.2 x) 0 ^ 2 * max (embVal p.1 x) 0 ^ 3 * embVal q.2 x)))| ≤
        ∫ x, fDual x * D x := by
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _) hdom_int ?_)
      filter_upwards [embVal_add_ae p.1 q.1, embVal_add_ae p.2 q.2] with x hx1 hx2
      dsimp only [Prod.fst_add, Prod.snd_add]; rw [hx1, hx2]
      have h_alg : max (embVal p.1 x + embVal q.1 x) 0 ^ 3 *
            max (embVal p.2 x + embVal q.2 x) 0 ^ 3 -
          max (embVal p.1 x) 0 ^ 3 * max (embVal p.2 x) 0 ^ 3 -
          (3 * (max (embVal p.1 x) 0 ^ 2 * max (embVal p.2 x) 0 ^ 3 * embVal q.1 x) +
            3 * (max (embVal p.2 x) 0 ^ 2 * max (embVal p.1 x) 0 ^ 3 * embVal q.2 x)) =
          max (embVal p.1 x + embVal q.1 x) 0 ^ 3 *
            max (embVal p.2 x + embVal q.2 x) 0 ^ 3 -
          max (embVal p.1 x) 0 ^ 3 * max (embVal p.2 x) 0 ^ 3 -
          (3 * max (embVal p.1 x) 0 ^ 2 * max (embVal p.2 x) 0 ^ 3 * embVal q.1 x +
            3 * max (embVal p.1 x) 0 ^ 3 * max (embVal p.2 x) 0 ^ 2 * embVal q.2 x) := by ring
      rw [h_alg]
      exact (abs_posPartCube_rem_le (embVal p.1 x) (embVal p.2 x)
        (embVal q.1 x) (embVal q.2 x)).trans_eq (by dsimp only [fDual, M, D]; ring)
    calc _ ≤ ∫ x, fDual x * D x := habs
      _ ≤ ‖hfDual_m.toLp fDual‖ * (eLpNorm D 6 volume).toReal := hdom_le
      _ ≤ (42 * S ^ 5 * (‖p.1‖ + ‖p.2‖ + 2) ^ 4 * ‖q‖) * (2 * S * ‖q‖) := by gcongr
      _ = C₀ * ‖q‖ ^ 2 := by dsimp only [C₀]; ring
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : DotH1 × DotH1)
      (lt_min zero_lt_one (div_pos hε hC₀))) fun q hq ↦ ?_
  have hq_lt : ‖q‖ < min 1 (ε / C₀) := by simpa only [mem_ball_zero_iff] using hq
  have hq_eps : C₀ * ‖q‖ ≤ ε := (le_div_iff₀' hC₀).mp (hq_lt.le.trans (min_le_right _ _))
  calc ‖posPartCubeIntegral (p + q).1 (p + q).2 - posPartCubeIntegral p.1 p.2 -
          posPartCubeIntegralDeriv p q‖
      ≤ C₀ * ‖q‖ ^ 2 := hquad q (hq_lt.le.trans (min_le_left _ _))
    _ = (C₀ * ‖q‖) * ‖q‖ := by ring
    _ ≤ ε * ‖q‖ := mul_le_mul_of_nonneg_right hq_eps (norm_nonneg q)

end Papers.arxiv_2411_07951

