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

public import PaperLib.Analysis.Sobolev.KelvinTransform
public import PaperLib.Analysis.Sobolev.RieszInverse

import PaperLib.Analysis.Sobolev.SharpStability.TalentiD1p0
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Holder

/-!
# Sobolev Carriers and Riesz Inverse for Competitive Critical Systems in Dimension 3

Canonical homogeneous Sobolev space `\dot{H}^1(ℝ³) = D^{1,2}_0(ℝ³)`, critical `L⁶` Sobolev
embedding, and Riesz inverse Laplacian `(-Δ)⁻¹ : L^{6/5}(ℝ³) →L[ℝ] \dot{H}^1(ℝ³)` for
Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in dimension 3*,
`arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.DotH1`, `inv_sobolevConjugate_three`, `emb6`, `embVal`, `rieszInv`:
  homogeneous Sobolev space `\dot{H}^1(ℝ³)` on `TauCeti.D1p0`, critical `L⁶` embedding, and
  Riesz inverse `(-Δ)⁻¹ : L^{6/5}(ℝ³) →L[ℝ] \dot{H}^1(ℝ³)`.
* `inner_rieszInv`, `inner_rieszInv_toLp`, `norm_rieszInv_le`, `eq_rieszInv_iff`,
  `eq_rieszInv_toLp_iff`:
  Hilbert inner-product and operator-norm bounds for `(-Δ)⁻¹`.
* `memLp_dual_of_five_memLp_six`, `memLp_dual_of_le_abs`, `memLp_posPart_six`,
  `integrable_mul_embVal`, `abs_integral_mul_embVal_le`:
  multilinear `L⁶`/`L^{6/5}` Hölder/Sobolev duality helpers.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Section 1 & Section 2 (`\|\phi\|`, `(-Δ)^{-1}`): `DotH1`, `emb6`, `embVal`, `rieszInv`.
  * `\eqref{E.continuityDeltaminus1}`: `norm_rieszInv_le`.

## Formalization Notes

None in this module (shared Sobolev carrier setup; see `SymmetryAndProjections.lean` and
`Errata.lean` for `\eqref{E.Kk}`, `\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Real Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-- The homogeneous Sobolev Hilbert space `\dot{H}^1(ℝ³) = D^{1,2}_0(ℝ³)`. -/
abbrev DotH1 : Type :=
  TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2

private lemma ae_vol_of_top {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (h : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))), P x) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), P x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma ae_eq_restrict_top {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : f =ᵐ[volume] g) :
    f =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))] g := by
  rwa [Opens.coe_top, Measure.restrict_univ]

private lemma memLp_vol_of_top {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : MemLp f p ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3))))) :
    MemLp f p volume := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

/-- Critical Sobolev exponent relation `(2*)⁻¹ + 3⁻¹ = 2⁻¹` in `ℝ≥0∞`. -/
theorem inv_sobolevConjugate_three :
    (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2))⁻¹ +
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
  Sobolev.inv_sobolevConjugate_two_add_inv_finrank (by omega : 3 ≤ 3)

private lemma one_lt_two : (1 : ℝ) < 2 := by norm_num

private lemma dim_three_gt_two : (2 : ℝ) < (3 : ℕ) := by norm_num

private lemma fact_one_le_six :
    Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
  ⟨TauCeti.one_le_of_inv_add_eq_inv inv_sobolevConjugate_three⟩

private lemma one_le_dual_exp : (1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3 :=
  Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)

/-- Critical Sobolev embedding `emb6 : \dot{H}^1(ℝ³) →L[ℝ] L⁶(ℝ³)`. -/
def emb6 :
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
      ⟨TauCeti.one_le_of_inv_add_eq_inv inv_sobolevConjugate_three⟩
    DotH1 →L[ℝ] Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))) :=
  TauCeti.D1p0.sobolevEmbeddingL inv_sobolevConjugate_three

/-- Unfolding lemma for `emb6`. -/
theorem emb6_def :
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
      ⟨TauCeti.one_le_of_inv_add_eq_inv inv_sobolevConjugate_three⟩
    emb6 = TauCeti.D1p0.sobolevEmbeddingL inv_sobolevConjugate_three := by rfl

/-- Canonical measurable representative `embVal u : ℝ³ → ℝ` of `emb6 u`. -/
def embVal (u : DotH1) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  (emb6 u : EuclideanSpace ℝ (Fin 3) → ℝ)

/-- Unfolding lemma for `embVal`. -/
theorem embVal_def (u : DotH1) :
    embVal u = (emb6 u : EuclideanSpace ℝ (Fin 3) → ℝ) := by rfl

/-- `embVal u x` evaluates the `L⁶` representative of `u` at `x`. -/
@[simp]
theorem embVal_apply (u : DotH1) (x : EuclideanSpace ℝ (Fin 3)) :
    embVal u x = (emb6 u : EuclideanSpace ℝ (Fin 3) → ℝ) x := by rfl

/-- Sharp Sobolev inequality `‖emb6 u‖_{L⁶} ≤ S_{3,2} ‖u‖_{\dot{H}^1}`. -/
theorem norm_emb6_le (u : DotH1) :
    ‖emb6 u‖ ≤ TauCeti.sharpSobolevConst 3 2 * ‖u‖ :=
  Sobolev.norm_sobolevEmbeddingL_two_le (by omega : 3 ≤ 3) u

/-- `embVal u` belongs to `L⁶(ℝ³)` wrt `volume`. -/
theorem memLp_embVal (u : DotH1) :
    MemLp (embVal u) (6 : ℝ≥0∞) volume := by
  let _ := fact_one_le_six
  have h : MemLp (embVal u) (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume :=
    memLp_vol_of_top (Lp.memLp (emb6 u))
  rwa [Sobolev.ofReal_sobolevConjugate_three_two] at h

/-- `embVal u` is `AEStronglyMeasurable` wrt `volume`. -/
theorem aestronglyMeasurable_embVal (u : DotH1) :
    AEStronglyMeasurable (embVal u) volume :=
  (memLp_embVal u).aestronglyMeasurable

/-- `L⁶` integrability of `|embVal u x|⁶` on `ℝ³`. -/
theorem integrable_embVal_rpow_six (u : DotH1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ |embVal u x| ^ (6 : ℝ)) volume := by
  have h := (memLp_embVal u).integrable_norm_rpow (by norm_num) (by norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs] using h

/-- `∫ |embVal u x|⁶ dx = ‖emb6 u‖⁶`. -/
theorem integral_abs_embVal_pow_six (u : DotH1) :
    ∫ x : EuclideanSpace ℝ (Fin 3), |embVal u x| ^ (6 : ℝ) = ‖emb6 u‖ ^ (6 : ℝ) := by
  let _ := fact_one_le_six
  have h := TauCeti.Lp.integral_abs_rpow_sobolevConjugate_eq_norm_rpow (n := 3) (p := 2)
    one_lt_two dim_three_gt_two (emb6 u)
  have hsc : TauCeti.sobolevConjugate 3 2 = 6 := by
    rw [TauCeti.sobolevConjugate_def]; norm_num
  simpa only [hsc, embVal_def] using h

/-- `∫ |embVal u x|⁶ dx ≤ (S_{3,2} ‖u‖)⁶`. -/
theorem integral_abs_embVal_pow_six_le (u : DotH1) :
    ∫ x : EuclideanSpace ℝ (Fin 3), |embVal u x| ^ (6 : ℝ) ≤
      (TauCeti.sharpSobolevConst 3 2 * ‖u‖) ^ (6 : ℝ) := by
  let _ := fact_one_le_six
  rw [integral_abs_embVal_pow_six]
  exact Real.rpow_le_rpow (norm_nonneg (emb6 u)) (norm_emb6_le u) (by norm_num)

/-- Injectivity of `embVal` up to `volume`-a.e. equality. -/
theorem eq_of_embVal_ae_eq {u v : DotH1} (h : embVal u =ᵐ[volume] embVal v) : u = v := by
  let _ := fact_one_le_six
  refine TauCeti.D1p0.sobolevEmbeddingL_injective
    ENNReal.ofReal_ne_top inv_sobolevConjugate_three ?_
  apply Lp.ext
  exact ae_eq_restrict_top h

/-- `embVal 0 =ᵐ 0`. -/
theorem embVal_zero_ae :
    embVal 0 =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  let _ := fact_one_le_six
  rw [embVal_def, map_zero]
  exact ae_vol_of_top (Lp.coeFn_zero ℝ _ _)

/-- `embVal (u + v) =ᵐ embVal u + embVal v`. -/
theorem embVal_add_ae (u v : DotH1) :
    embVal (u + v) =ᵐ[volume] fun x ↦ embVal u x + embVal v x := by
  let _ := fact_one_le_six
  rw [embVal_def, map_add]
  exact (ae_vol_of_top (Lp.coeFn_add (emb6 u) (emb6 v))).mono fun _ hx ↦ hx

/-- `embVal (u - v) =ᵐ embVal u - embVal v`. -/
theorem embVal_sub_ae (u v : DotH1) :
    embVal (u - v) =ᵐ[volume] fun x ↦ embVal u x - embVal v x := by
  let _ := fact_one_le_six
  rw [embVal_def, map_sub]
  exact (ae_vol_of_top (Lp.coeFn_sub (emb6 u) (emb6 v))).mono fun _ hx ↦ hx

/-- `embVal (-u) =ᵐ -embVal u`. -/
theorem embVal_neg_ae (u : DotH1) :
    embVal (-u) =ᵐ[volume] fun x ↦ -embVal u x := by
  let _ := fact_one_le_six
  rw [embVal_def, map_neg]
  exact (ae_vol_of_top (Lp.coeFn_neg (emb6 u))).mono fun _ hx ↦ hx

/-- `embVal (c • u) =ᵐ c * embVal u`. -/
theorem embVal_smul_ae (c : ℝ) (u : DotH1) :
    embVal (c • u) =ᵐ[volume] fun x ↦ c * embVal u x := by
  let _ := fact_one_le_six
  rw [embVal_def, map_smul]
  exact (ae_vol_of_top (Lp.coeFn_smul c (emb6 u))).mono fun _ hx ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, ← embVal_def] using hx

/-- `embVal (∑ i ∈ s, f i) =ᵐ ∑ i ∈ s, embVal (f i)`. -/
theorem embVal_sum_ae {ι : Type*} (s : Finset ι) (f : ι → DotH1) :
    embVal (∑ i ∈ s, f i) =ᵐ[volume] fun x ↦ ∑ i ∈ s, embVal (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact embVal_zero_ae.mono fun x hx ↦ by simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [embVal_add_ae (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, hx2, Finset.sum_insert ha]

/-- The Riesz inverse Laplacian `(-Δ)⁻¹ : L^{6/5}(ℝ³) →L[ℝ] \dot{H}^1(ℝ³)`. -/
def rieszInv :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    Lp ℝ (Sobolev.sobolevDualExp 3) (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℝ] DotH1 :=
  Sobolev.rieszInverseLaplacian 3 (by omega : 3 ≤ 3)

/-- Unfolding lemma for `rieszInv`. -/
theorem rieszInv_def :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    rieszInv = Sobolev.rieszInverseLaplacian 3 (by omega : 3 ≤ 3) := by rfl

/-- Inner product characterization `⟪rieszInv f, v⟫ = ∫ f * embVal v`. -/
theorem inner_rieszInv
    (f : Lp ℝ (Sobolev.sobolevDualExp 3) (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (v : DotH1) :
    ⟪rieszInv f, v⟫_ℝ = ∫ x, (f : EuclideanSpace ℝ (Fin 3) → ℝ) x * embVal v x := by
  rw [rieszInv_def, embVal_def, emb6_def]
  exact Sobolev.inner_rieszInverseLaplacian (by omega : 3 ≤ 3) f v

/-- Inner product characterization `⟪rieszInv (hf.toLp f), v⟫ = ∫ f * embVal v`. -/
theorem inner_rieszInv_toLp {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (Sobolev.sobolevDualExp 3) volume) (v : DotH1) :
    ⟪rieszInv (hf.toLp f), v⟫_ℝ = ∫ x, f x * embVal v x := by
  rw [rieszInv_def, embVal_def, emb6_def]
  exact Sobolev.inner_rieszInverseLaplacian_toLp (by omega : 3 ≤ 3) hf v

/-- Sharp Sobolev bound `‖rieszInv f‖_{\dot{H}^1} ≤ S_{3,2} ‖f‖_{L^{6/5}}`. -/
theorem norm_rieszInv_le
    (f : Lp ℝ (Sobolev.sobolevDualExp 3) (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ‖rieszInv f‖ ≤ TauCeti.sharpSobolevConst 3 2 * ‖f‖ := by
  rw [rieszInv_def]
  exact Sobolev.norm_rieszInverseLaplacian_le (by omega : 3 ≤ 3) f

/-- Weak Poisson equivalence: `u = rieszInv f` iff `⟪u, v⟫ = ∫ f * embVal v` for all `v`. -/
theorem eq_rieszInv_iff
    {f : Lp ℝ (Sobolev.sobolevDualExp 3) (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    {u : DotH1} :
    u = rieszInv f ↔
      ∀ v : DotH1, ⟪u, v⟫_ℝ = ∫ x, (f : EuclideanSpace ℝ (Fin 3) → ℝ) x * embVal v x := by
  refine ⟨fun h v ↦ by rw [h, inner_rieszInv], fun h ↦ ?_⟩
  apply ext_inner_right ℝ
  intro v
  rw [h v, inner_rieszInv]

/-- Weak Poisson equivalence for `MemLp` right-hand side `f`. -/
theorem eq_rieszInv_toLp_iff {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (Sobolev.sobolevDualExp 3) volume) {u : DotH1} :
    u = rieszInv (hf.toLp f) ↔ ∀ v : DotH1, ⟪u, v⟫_ℝ = ∫ x, f x * embVal v x := by
  rw [eq_rieszInv_iff]
  refine forall_congr' fun v ↦ ?_
  have hint : ∫ x, (hf.toLp f : EuclideanSpace ℝ (Fin 3) → ℝ) x * embVal v x =
      ∫ x, f x * embVal v x :=
    integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ congrArg (· * embVal v x) hx)
  rw [hint]

private lemma holderTriple_ofReal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a⁻¹ + b⁻¹ = c⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal c) :=
  ⟨by
    rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
      ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_add (by positivity) (by positivity), h]⟩

/-- Product of five functions in `L⁶(ℝ³)` lies in `L^{6/5}(ℝ³)`. -/
theorem memLp_dual_of_five_memLp_six {f₁ f₂ f₃ f₄ f₅ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : MemLp f₁ 6 volume) (h₂ : MemLp f₂ 6 volume) (h₃ : MemLp f₃ 6 volume)
    (h₄ : MemLp f₄ 6 volume) (h₅ : MemLp f₅ 6 volume) :
    MemLp (fun x ↦ f₁ x * f₂ x * f₃ x * f₄ x * f₅ x) (Sobolev.sobolevDualExp 3) volume := by
  have hp12 : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := by
    simpa only [ENNReal.ofReal_ofNat] using
      holderTriple_ofReal (a := 6) (b := 6) (c := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  have hp23 : ENNReal.HolderTriple (3 : ℝ≥0∞) 6 2 := by
    simpa only [ENNReal.ofReal_ofNat] using
      holderTriple_ofReal (a := 3) (b := 6) (c := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  have hp34 : ENNReal.HolderTriple (2 : ℝ≥0∞) 6 (ENNReal.ofReal (3 / 2)) := by
    simpa only [ENNReal.ofReal_ofNat] using
      holderTriple_ofReal (a := 2) (b := 6) (c := 3 / 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  have hp45 :
      ENNReal.HolderTriple (ENNReal.ofReal (3 / 2)) (6 : ℝ≥0∞) (Sobolev.sobolevDualExp 3) := by
    rw [Sobolev.sobolevDualExp_three]
    simpa only [ENNReal.ofReal_ofNat] using
      holderTriple_ofReal (a := 3 / 2) (b := 6) (c := 6 / 5) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  have h12 : MemLp (fun x ↦ f₁ x * f₂ x) 3 volume := h₁.fun_mul h₂
  have h123 : MemLp (fun x ↦ f₁ x * f₂ x * f₃ x) 2 volume := h12.fun_mul h₃
  have h1234 : MemLp (fun x ↦ f₁ x * f₂ x * f₃ x * f₄ x) (ENNReal.ofReal (3 / 2)) volume :=
    h123.fun_mul h₄
  exact h1234.fun_mul h₅

/-- Membership in `L^{6/5}(ℝ³)` via pointwise domination by `|g|` for `g ∈ L^{6/5}(ℝ³)`. -/
theorem memLp_dual_of_le_abs {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g (Sobolev.sobolevDualExp 3) volume) (hf : AEStronglyMeasurable f volume)
    (hle : ∀ᵐ x ∂volume, |f x| ≤ |g x|) :
    MemLp f (Sobolev.sobolevDualExp 3) volume :=
  hg.mono hf (hle.mono fun _ hx ↦ by simpa only [Real.norm_eq_abs] using hx)

/-- Membership in `L⁶(ℝ³)` for `x ↦ max (f x) 0` when `f ∈ L⁶(ℝ³)`. -/
theorem memLp_posPart_six {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : MemLp f 6 volume) :
    MemLp (fun x ↦ max (f x) 0) 6 volume :=
  hf.mono ((continuous_id.max continuous_const).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_le.mpr ⟨(neg_nonpos.mpr (abs_nonneg _)).trans (le_max_right _ _),
        max_le (le_abs_self _) (abs_nonneg _)⟩)

/-- Integrability of `f * embVal v` for `f ∈ L^{6/5}(ℝ³)` and `v : DotH1`. -/
theorem integrable_mul_embVal {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (Sobolev.sobolevDualExp 3) volume) (v : DotH1) :
    Integrable (fun x ↦ f x * embVal v x) volume := by
  have _ : (Sobolev.sobolevDualExp 3).HolderConjugate
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    Sobolev.holderConjugate_sobolevDualExp (by omega : 3 ≤ 3)
  have hv6 : MemLp (embVal v) (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    rw [Sobolev.ofReal_sobolevConjugate_three_two]
    exact memLp_embVal v
  exact memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hf hv6)

/-- Hölder/Sobolev bound `|∫ f * embVal v| ≤ S_{3,2} * ‖hf.toLp f‖ * ‖v‖`. -/
theorem abs_integral_mul_embVal_le {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (Sobolev.sobolevDualExp 3) volume) (v : DotH1) :
    |∫ x, f x * embVal v x| ≤ TauCeti.sharpSobolevConst 3 2 * ‖hf.toLp f‖ * ‖v‖ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) := ⟨one_le_dual_exp⟩
  rw [← inner_rieszInv_toLp hf v]
  calc |⟪rieszInv (hf.toLp f), v⟫_ℝ|
      ≤ ‖rieszInv (hf.toLp f)‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (TauCeti.sharpSobolevConst 3 2 * ‖hf.toLp f‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_rieszInv_le _) (norm_nonneg _)

end Papers.arxiv_2411_07951
