module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v1), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06661.Defs
import Papers.arxiv_2407_06661.IntervalLifts

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Two-Edge Tadpole Metamaterial Networks: Reflection Parity and Well-Posedness

This module formalizes the stationary conductivity problem on two-edge tadpole-shaped metric
graphs under standard Lean axioms, covering Section 4.1 of Ammari--Bonnetier--Duca
(`arXiv:2407.06661v1`):

* Single-edge and loop-reflection symmetries `R(ψ₁, ψ₂)(x, y) = (ψ₁(L₁ - x), ψ₂(y))` on
  `EdgeL2`, `EdgeH1`, `TadpoleL2`, and `TadpoleH10`, together with the antisymmetric/symmetric
  orthogonal decomposition of the variational problem.
* Two-phase tadpole well-posedness via explicit involutive $T$-coercivity for all nonzero edge
  conductivities `k₁ ≠ 0, k₂ ≠ 0` (specializing to opposite-sign conductivities `k₁ * k₂ < 0`),
  strong `H²` Kirchhoff equivalence, a genuine-carrier counterexample to the Section 4.1 printed
  vertex flux typo, and pure-Neumann zero-mean solvability on `TadpoleH1`.

## Main declarations

* Reflections and parity decomposition on two-edge tadpoles:
  `Papers.arxiv_2407_06661.edgeReflectL2`, `Papers.arxiv_2407_06661.edgeReflectH1`,
  `Papers.arxiv_2407_06661.tadpoleReflectL2`, `Papers.arxiv_2407_06661.tadpoleReflectH10`,
  `Papers.arxiv_2407_06661.tadpoleAntisymH10`, `Papers.arxiv_2407_06661.tadpoleSymH10`, and
  `Papers.arxiv_2407_06661.isTadpoleWeakSolution_iff_antisym_sym`.
* Two-edge tadpole variational theory and pure-Neumann counterpart:
  `Papers.arxiv_2407_06661.tadpoleFormConst`,
  `Papers.arxiv_2407_06661.IsTadpoleWeakSolution`,
  `Papers.arxiv_2407_06661.tadpoleFormConst_eq_neg_secondDeriv_iff`,
  `Papers.arxiv_2407_06661.exists_ne_zero_tadpole_literal_flux_counterexample`,
  `Papers.arxiv_2407_06661.isTCoercive_tadpoleFormConst`,
  `Papers.arxiv_2407_06661.existsUnique_tadpole_twoPhase`,
  `Papers.arxiv_2407_06661.tadpoleNeumannFormConst`,
  `Papers.arxiv_2407_06661.tadpoleConstOneState`,
  `Papers.arxiv_2407_06661.tadpoleTotalIntegral`, and
  `Papers.arxiv_2407_06661.existsUnique_tadpoleNeumann_zeroMean`.

## Source correspondence

* Section 4.1 (`\label{simple}`, `\eqref{mainxT}`, `\eqref{decomposition}`, Theorem 4.1
  `\label{th_tadpole}`, Remark 4.2): two-edge tadpole reflection, parity splitting, $T$-coercivity,
  and pure-Neumann zero-mean solvability.

## Formalization Notes

* In Section 4.1 (`arXiv:2407.06661v1`, p. 13, display below `\eqref{mainxT}`), the third summand
  of the vertex flux condition is printed as `+ k₁ ∂_x ψ₁(L₁)` rather than the tail flux
  `+ k₂ ∂_x ψ₂(L₂)` coming from integration by parts on `TadpoleH10` (and used in the symmetric
  star reduction at the end of the proof of Theorem 4.1). Under the literal printed flux condition,
  the nonzero affine pair `ψ₁(x) = 1`, `ψ₂(x) = x / L₂` satisfies the homogeneous problem for any
  `k₁ * k₂ < 0` (`exists_ne_zero_tadpole_literal_flux_counterexample`), whereas the variational
  formulation corresponds to `k₁ ψ₁'(L₁) - k₁ ψ₁'(0) + k₂ ψ₂'(L₂) = 0`
  (`tadpoleFormConst_eq_neg_secondDeriv_iff`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace

/-! ### Interval reflection on `EdgeL2` and `EdgeH1` -/

private theorem preimage_sub_left_Ioo (L : ℝ) : (fun x : ℝ ↦ L - x) ⁻¹' Ioo 0 L = Ioo 0 L := by
  ext x; simp only [mem_preimage, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private theorem measurePreserving_sub_left_Ioo (L : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ L - x)
      (volume.restrict (Ioo 0 L)) (volume.restrict (Ioo 0 L)) := by
  have h := ((volume : Measure ℝ).measurePreserving_sub_left L).restrict_preimage
    (measurableSet_Ioo (a := 0) (b := L))
  simpa only [preimage_sub_left_Ioo] using h

private theorem edgeL2_reflect_ae_inv (L : ℝ) :
    (fun x : ℝ ↦ L - x) ∘ (fun x : ℝ ↦ L - x) =ᵐ[volume.restrict (Ioo 0 L)] id :=
  Eventually.of_forall fun x ↦ sub_sub_cancel L x

/-- Isometric involution `f ↦ (x ↦ f(L - x))` on `EdgeL2 L`. -/
def edgeReflectL2 (L : ℝ) : EdgeL2 L ≃ₗᵢ[ℝ] EdgeL2 L :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_sub_left_Ioo L)
    (measurePreserving_sub_left_Ioo L) (edgeL2_reflect_ae_inv L)

/-- Almost everywhere on `(0, L)`, `edgeReflectL2 L f` evaluates to `x ↦ f(L - x)`. -/
theorem edgeReflectL2_ae (L : ℝ) (f : EdgeL2 L) :
    edgeReflectL2 L f =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ f (L - x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℝ) (measurePreserving_sub_left_Ioo L)
    (measurePreserving_sub_left_Ioo L) (edgeL2_reflect_ae_inv L) f

@[simp]
theorem edgeReflectL2_symm (L : ℝ) : (edgeReflectL2 L).symm = edgeReflectL2 L := by
  ext f : 1
  exact Lp.ext ((Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm (𝕜 := ℝ)
    (measurePreserving_sub_left_Ioo L) (measurePreserving_sub_left_Ioo L)
    (edgeL2_reflect_ae_inv L) f).trans (edgeReflectL2_ae L f).symm)

@[simp]
theorem edgeReflectL2_apply_apply (L : ℝ) (f : EdgeL2 L) :
    edgeReflectL2 L (edgeReflectL2 L f) = f := by
  simpa using (edgeReflectL2 L).symm_apply_apply f

private theorem symm_constVSub_real (L : ℝ) :
    (AffineIsometryEquiv.constVSub ℝ L).symm = AffineIsometryEquiv.constVSub ℝ L := by
  ext x; simp [AffineIsometryEquiv.symm_constVSub]; ring

private theorem edgeOpen_eq_preimage_constVSub (L : ℝ) :
    (edgeOpen L : Set ℝ) = AffineIsometryEquiv.constVSub ℝ L ⁻¹' (edgeOpen L : Set ℝ) := by
  simp [AffineIsometryEquiv.coe_constVSub]

private def edgeReflectH1Map (L : ℝ) : EdgeH1 L →L[ℝ] EdgeH1 L :=
  TauCeti.W1p.compAffineIsometryEquivL (AffineIsometryEquiv.constVSub ℝ L)
    (edgeOpen_eq_preimage_constVSub L)

private theorem edgeReflectH1Map_involutive (L : ℝ) (u : EdgeH1 L) :
    edgeReflectH1Map L (edgeReflectH1Map L u) = u := by
  have hcongr : ∀ (g : ℝ ≃ᵃⁱ[ℝ] ℝ) (_ : g = AffineIsometryEquiv.constVSub ℝ L)
      (hU : (edgeOpen L : Set ℝ) = g ⁻¹' (edgeOpen L : Set ℝ)),
      TauCeti.W1p.compAffineIsometryEquivL (p := 2) g hU = edgeReflectH1Map L := by
    rintro g rfl hU; rfl
  have h := TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
    (p := 2) (AffineIsometryEquiv.constVSub ℝ L) (edgeOpen_eq_preimage_constVSub L)
    (by rw [symm_constVSub_real]; exact edgeOpen_eq_preimage_constVSub L) u
  rwa [hcongr _ (symm_constVSub_real L) _] at h

/-- Continuous linear involution `u ↦ (x ↦ u(L - x))` on `EdgeH1 L`. -/
def edgeReflectH1 (L : ℝ) : EdgeH1 L ≃L[ℝ] EdgeH1 L :=
  ContinuousLinearEquiv.equivOfInverse (edgeReflectH1Map L) (edgeReflectH1Map L)
    (edgeReflectH1Map_involutive L) (edgeReflectH1Map_involutive L)

@[simp]
theorem edgeReflectH1_symm (L : ℝ) : (edgeReflectH1 L).symm = edgeReflectH1 L := (rfl)

@[simp]
theorem edgeReflectH1_apply_apply (L : ℝ) (u : EdgeH1 L) :
    edgeReflectH1 L (edgeReflectH1 L u) = u :=
  edgeReflectH1Map_involutive L u

/-- Value projection commutes with interval reflection: `(R u) = R(u)` in `EdgeL2 L`. -/
@[simp]
theorem edgeValueL2_edgeReflectH1 (L : ℝ) (u : EdgeH1 L) :
    edgeValueL2 L (edgeReflectH1 L u) = edgeReflectL2 L (edgeValueL2 L u) := by
  apply Lp.ext
  have h1 : edgeValueL2 L (edgeReflectH1 L u) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ edgeValueL2 L u (L - x) := by
    rw [edgeValueL2_eq_value, edgeValueL2_eq_value]
    exact TauCeti.W1p.value_compAffineIsometryEquivL_ae
      (AffineIsometryEquiv.constVSub ℝ L) (edgeOpen_eq_preimage_constVSub L) u
  exact h1.trans (edgeReflectL2_ae L (edgeValueL2 L u)).symm

private theorem constVSub_linearIsometryEquiv_symm (L y : ℝ) :
    (AffineIsometryEquiv.constVSub ℝ L).linearIsometryEquiv.symm y = -y := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  have h := (AffineIsometryEquiv.constVSub ℝ L).map_vadd (0 : ℝ) (-y)
  simp only [AffineIsometryEquiv.coe_constVSub, vsub_eq_sub, vadd_eq_add, add_zero, sub_zero] at h
  linarith

/-- Weak derivative anticommutates with interval reflection: `(R u)' = -R(u')` in `EdgeL2 L`. -/
@[simp]
theorem edgeDerivL2_edgeReflectH1 (L : ℝ) (u : EdgeH1 L) :
    edgeDerivL2 L (edgeReflectH1 L u) = -edgeReflectL2 L (edgeDerivL2 L u) := by
  apply Lp.ext
  have h1 : edgeDerivL2 L (edgeReflectH1 L u) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ -edgeDerivL2 L u (L - x) := by
    rw [edgeDerivL2_eq_gradient, edgeDerivL2_eq_gradient]
    change TauCeti.W1p.gradient (TauCeti.W1p.compAffineIsometryEquivL
      (AffineIsometryEquiv.constVSub ℝ L) (edgeOpen_eq_preimage_constVSub L) u) =ᵐ[
      volume.restrict (Ioo 0 L)] _
    filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae
      (AffineIsometryEquiv.constVSub ℝ L) (edgeOpen_eq_preimage_constVSub L) u] with x hx
    simp only [hx, constVSub_linearIsometryEquiv_symm, AffineIsometryEquiv.coe_constVSub,
      vsub_eq_sub]
  filter_upwards [h1, Lp.coeFn_neg (edgeReflectL2 L (edgeDerivL2 L u)),
    edgeReflectL2_ae L (edgeDerivL2 L u)] with x hx hneg hrefl
  rw [hx, hneg, Pi.neg_apply, hrefl]

/-- `edgeReflectH1 L` preserves the Hilbert norm on `EdgeH1 L`. -/
theorem norm_edgeReflectH1 (L : ℝ) (u : EdgeH1 L) : ‖edgeReflectH1 L u‖ = ‖u‖ := by
  refine le_antisymm
    (TauCeti.W1p.norm_compAffineIsometryEquivL_le (AffineIsometryEquiv.constVSub ℝ L)
      (edgeOpen_eq_preimage_constVSub L) u) ?_
  have h := TauCeti.W1p.norm_compAffineIsometryEquivL_le (AffineIsometryEquiv.constVSub ℝ L)
    (edgeOpen_eq_preimage_constVSub L) (edgeReflectH1 L u)
  change ‖edgeReflectH1 L (edgeReflectH1 L u)‖ ≤ ‖edgeReflectH1 L u‖ at h
  rwa [edgeReflectH1_apply_apply] at h

/-- Continuous representative of `edgeReflectH1 L u` at `t ∈ [0, L]` equals `u(L - t)`. -/
theorem edgeRepC0_edgeReflectH1 {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) (t : Icc 0 L) :
    edgeRepC0 hL (edgeReflectH1 L u) t =
      edgeRepC0 hL u ⟨L - t.val, ⟨sub_nonneg.mpr t.2.2, sub_le_self L t.2.1⟩⟩ := by
  let reflIcc : C(Icc 0 L, Icc 0 L) :=
    ⟨fun s ↦ ⟨L - s.val, ⟨sub_nonneg.mpr s.2.2, sub_le_self L s.2.1⟩⟩,
      Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _⟩
  have hrep : edgeRepC0 hL (edgeReflectH1 L u) = (edgeRepC0 hL u).comp reflIcc := by
    apply (edgeRepC0_eq_iff hL _ _).mpr
    have hpull := (measurePreserving_sub_left_Ioo L).quasiMeasurePreserving.ae_eq_comp
      (edgeValueL2_ae_eq_edgeRepC0 hL u)
    have hval : edgeValueL2 L (edgeReflectH1 L u) =ᵐ[volume.restrict (Ioo 0 L)]
        fun x ↦ edgeValueL2 L u (L - x) := by
      rw [edgeValueL2_edgeReflectH1]
      exact edgeReflectL2_ae L (edgeValueL2 L u)
    filter_upwards [hval, hpull, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxI
    have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hxI
    have hLxIcc : L - x ∈ Icc 0 L := ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
    rw [hx1]
    exact (hx2 : edgeValueL2 L u (L - x) = _).trans
      (by simp [reflIcc, projIcc_of_mem hL.le hxIcc, projIcc_of_mem hL.le hLxIcc])
  exact congrArg (fun f : C(Icc 0 L, ℝ) ↦ f t) hrep

@[simp]
theorem edgeTrace0_edgeReflectH1 {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) :
    edgeTrace0 hL (edgeReflectH1 L u) = edgeTraceL hL u := by
  rw [edgeTrace0_eq_edgeRepC0, edgeRepC0_edgeReflectH1, edgeTraceL_eq_edgeRepC0]
  congr 1; ext; simp

@[simp]
theorem edgeTraceL_edgeReflectH1 {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) :
    edgeTraceL hL (edgeReflectH1 L u) = edgeTrace0 hL u := by
  rw [edgeTraceL_eq_edgeRepC0, edgeRepC0_edgeReflectH1, edgeTrace0_eq_edgeRepC0]
  congr 1; ext; simp

/-! ### Loop reflection and parity decomposition on two-edge tadpoles -/

private theorem tadpoleL2_ext {L₁ L₂ : ℝ} {f g : TadpoleL2 L₁ L₂}
    (h1 : f.fst = g.fst) (h2 : f.snd = g.snd) : f = g :=
  (WithLp.equiv 2 _).injective (Prod.ext h1 h2)

private theorem tadpoleH1Hat_ext {L₁ L₂ : ℝ} {u v : TadpoleH1Hat L₁ L₂}
    (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v :=
  (WithLp.equiv 2 _).injective (Prod.ext h1 h2)

/-- Isometric loop-reflection operator `R(f₁, f₂) = (f₁(L₁ - ·), f₂)` on `TadpoleL2 L₁ L₂`. -/
def tadpoleReflectL2 (L₁ L₂ : ℝ) : TadpoleL2 L₁ L₂ ≃ₗᵢ[ℝ] TadpoleL2 L₁ L₂ :=
  LinearIsometryEquiv.ofLinearIsometry
    { toFun := fun f ↦ WithLp.toLp 2 (edgeReflectL2 L₁ f.fst, f.snd)
      map_add' := fun f g ↦ tadpoleL2_ext (by simp) (by simp)
      map_smul' := fun c f ↦ tadpoleL2_ext (by simp) (by simp)
      norm_map' := fun f ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        simp }
    { toFun := fun f ↦ WithLp.toLp 2 (edgeReflectL2 L₁ f.fst, f.snd)
      map_add' := fun f g ↦ tadpoleL2_ext (by simp) (by simp)
      map_smul' := fun c f ↦ tadpoleL2_ext (by simp) (by simp) }
    (LinearMap.ext fun f ↦ tadpoleL2_ext (by simp) rfl)
    (LinearMap.ext fun f ↦ tadpoleL2_ext (by simp) rfl)

@[simp]
theorem tadpoleReflectL2_fst (L₁ L₂ : ℝ) (f : TadpoleL2 L₁ L₂) :
    (tadpoleReflectL2 L₁ L₂ f).fst = edgeReflectL2 L₁ f.fst := (rfl)

@[simp]
theorem tadpoleReflectL2_snd (L₁ L₂ : ℝ) (f : TadpoleL2 L₁ L₂) :
    (tadpoleReflectL2 L₁ L₂ f).snd = f.snd := (rfl)

@[simp]
theorem tadpoleReflectL2_symm (L₁ L₂ : ℝ) :
    (tadpoleReflectL2 L₁ L₂).symm = tadpoleReflectL2 L₁ L₂ := by
  ext f; rfl

@[simp]
theorem tadpoleReflectL2_apply_apply (L₁ L₂ : ℝ) (f : TadpoleL2 L₁ L₂) :
    tadpoleReflectL2 L₁ L₂ (tadpoleReflectL2 L₁ L₂ f) = f :=
  tadpoleL2_ext (by simp) rfl

private def tadpoleReflectH1HatMap (L₁ L₂ : ℝ) : TadpoleH1Hat L₁ L₂ →L[ℝ] TadpoleH1Hat L₁ L₂ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)).symm.toContinuousLinearMap.comp
    (((edgeReflectH1 L₁).toContinuousLinearMap.comp (WithLp.fstL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂))).prod
      (WithLp.sndL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)))

private theorem tadpoleReflectH1HatMap_fst (L₁ L₂ : ℝ) (ψ : TadpoleH1Hat L₁ L₂) :
    (tadpoleReflectH1HatMap L₁ L₂ ψ).fst = edgeReflectH1 L₁ ψ.fst := by
  simp [tadpoleReflectH1HatMap, ContinuousLinearEquiv.coe_coe]

private theorem tadpoleReflectH1HatMap_snd (L₁ L₂ : ℝ) (ψ : TadpoleH1Hat L₁ L₂) :
    (tadpoleReflectH1HatMap L₁ L₂ ψ).snd = ψ.snd := by
  simp [tadpoleReflectH1HatMap, ContinuousLinearEquiv.coe_coe]

private def tadpoleReflectH10Map {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH10 hL₁ hL₂ →L[ℝ] TadpoleH10 hL₁ hL₂ :=
  ((tadpoleReflectH1HatMap L₁ L₂).comp (tadpoleH10Submodule hL₁ hL₂).subtypeL).codRestrict
    (tadpoleH10Submodule hL₁ hL₂) fun ψ ↦ by
      obtain ⟨h20, h01, h12⟩ := mem_tadpoleH10Submodule_iff.mp ψ.property
      refine mem_tadpoleH10Submodule_iff.mpr ⟨?_, ?_, ?_⟩
      · simp [tadpoleReflectH1HatMap_snd, h20]
      · simp [tadpoleReflectH1HatMap_fst, h01]
      · simp [tadpoleReflectH1HatMap_fst, tadpoleReflectH1HatMap_snd, h01, h12]

/-- Continuous linear loop-reflection equivalence `R(ψ₁, ψ₂) = (ψ₁(L₁ - ·), ψ₂)` on
`TadpoleH10 hL₁ hL₂`. -/
def tadpoleReflectH10 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH10 hL₁ hL₂ ≃L[ℝ] TadpoleH10 hL₁ hL₂ :=
  ContinuousLinearEquiv.equivOfInverse
    (tadpoleReflectH10Map hL₁ hL₂) (tadpoleReflectH10Map hL₁ hL₂)
    (fun ψ ↦ Subtype.ext <| tadpoleH1Hat_ext
      (by simp [tadpoleReflectH10Map, tadpoleReflectH1HatMap_fst])
      (by simp [tadpoleReflectH10Map, tadpoleReflectH1HatMap_snd]))
    (fun ψ ↦ Subtype.ext <| tadpoleH1Hat_ext
      (by simp [tadpoleReflectH10Map, tadpoleReflectH1HatMap_fst])
      (by simp [tadpoleReflectH10Map, tadpoleReflectH1HatMap_snd]))

@[simp]
theorem tadpoleReflectH10_coe_fst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH10 hL₁ hL₂) :
    (tadpoleReflectH10 hL₁ hL₂ ψ).val.fst = edgeReflectH1 L₁ ψ.val.fst := by
  simp [tadpoleReflectH10, tadpoleReflectH10Map, tadpoleReflectH1HatMap_fst]

@[simp]
theorem tadpoleReflectH10_coe_snd {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH10 hL₁ hL₂) :
    (tadpoleReflectH10 hL₁ hL₂ ψ).val.snd = ψ.val.snd := by
  simp [tadpoleReflectH10, tadpoleReflectH10Map, tadpoleReflectH1HatMap_snd]

@[simp]
theorem tadpoleReflectH10_symm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (tadpoleReflectH10 hL₁ hL₂).symm = tadpoleReflectH10 hL₁ hL₂ := (rfl)

@[simp]
theorem tadpoleReflectH10_apply_apply {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH10 hL₁ hL₂) :
    tadpoleReflectH10 hL₁ hL₂ (tadpoleReflectH10 hL₁ hL₂ ψ) = ψ :=
  (tadpoleReflectH10 hL₁ hL₂).symm_apply_apply ψ

/-- `tadpoleReflectH10` intertwines with `tadpoleReflectL2` under the `L²` embedding. -/
theorem tadpoleH1HatToL2_tadpoleReflectH10 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH10 hL₁ hL₂) :
    tadpoleH1HatToL2 L₁ L₂ (tadpoleReflectH10 hL₁ hL₂ ψ).val =
      tadpoleReflectL2 L₁ L₂ (tadpoleH1HatToL2 L₁ L₂ ψ.val) :=
  tadpoleL2_ext (by simp) (by simp)

/-- `tadpoleReflectH10` is an isometry on `TadpoleH10 hL₁ hL₂`. -/
theorem norm_tadpoleReflectH10 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH10 hL₁ hL₂) : ‖tadpoleReflectH10 hL₁ hL₂ ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe, ← Submodule.norm_coe,
    norm_tadpoleH1Hat_sq_eq, norm_tadpoleH1Hat_sq_eq]
  simp only [tadpoleReflectH10_coe_fst, tadpoleReflectH10_coe_snd, norm_edgeReflectH1]

/-! ### Two-edge tadpole bilinear form, strong `H²` equivalence, and parity splitting -/

private def tadpoleH10DerivFst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH10 hL₁ hL₂ →L[ℝ] EdgeL2 L₁ :=
  (edgeDerivL2 L₁).comp ((WithLp.fstL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)).comp
    (tadpoleH10Submodule hL₁ hL₂).subtypeL)

private def tadpoleH10DerivSnd {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH10 hL₁ hL₂ →L[ℝ] EdgeL2 L₂ :=
  (edgeDerivL2 L₂).comp ((WithLp.sndL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)).comp
    (tadpoleH10Submodule hL₁ hL₂).subtypeL)

/-- Continuous bilinear form on `TadpoleH10 hL₁ hL₂` for constant conductivities `k₁, k₂ : ℝ`,
sending `(ψ, φ)` to `k₁ * ⟪ψ₁', φ₁'⟫_{L²(0, L₁)} + k₂ * ⟪ψ₂', φ₂'⟫_{L²(0, L₂)}`. -/
def tadpoleFormConst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k₁ k₂ : ℝ) :
    TadpoleH10 hL₁ hL₂ →L[ℝ] TadpoleH10 hL₁ hL₂ →L[ℝ] ℝ :=
  k₁ • ((((innerSL ℝ).comp (tadpoleH10DerivFst hL₁ hL₂)).flip.comp
    (tadpoleH10DerivFst hL₁ hL₂)).flip) +
  k₂ • ((((innerSL ℝ).comp (tadpoleH10DerivSnd hL₁ hL₂)).flip.comp
    (tadpoleH10DerivSnd hL₁ hL₂)).flip)

@[simp]
theorem tadpoleFormConst_apply {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k₁ k₂ : ℝ)
    (ψ φ : TadpoleH10 hL₁ hL₂) :
    tadpoleFormConst hL₁ hL₂ k₁ k₂ ψ φ =
      k₁ * ⟪edgeDerivL2 L₁ ψ.val.fst, edgeDerivL2 L₁ φ.val.fst⟫_ℝ +
        k₂ * ⟪edgeDerivL2 L₂ ψ.val.snd, edgeDerivL2 L₂ φ.val.snd⟫_ℝ := by
  simp only [tadpoleFormConst, tadpoleH10DerivFst, tadpoleH10DerivSnd, add_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Submodule.subtypeL_apply, WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul]

theorem tadpoleFormConst_def {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k₁ k₂ : ℝ)
    (ψ φ : TadpoleH10 hL₁ hL₂) :
    tadpoleFormConst hL₁ hL₂ k₁ k₂ ψ φ =
      k₁ * ⟪edgeDerivL2 L₁ ψ.val.fst, edgeDerivL2 L₁ φ.val.fst⟫_ℝ +
        k₂ * ⟪edgeDerivL2 L₂ ψ.val.snd, edgeDerivL2 L₂ φ.val.snd⟫_ℝ :=
  tadpoleFormConst_apply hL₁ hL₂ k₁ k₂ ψ φ

/-- Symmetry of `tadpoleFormConst`. -/
theorem tadpoleFormConst_symm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k₁ k₂ : ℝ)
    (ψ φ : TadpoleH10 hL₁ hL₂) :
    tadpoleFormConst hL₁ hL₂ k₁ k₂ ψ φ = tadpoleFormConst hL₁ hL₂ k₁ k₂ φ ψ := by
  rw [tadpoleFormConst_apply, tadpoleFormConst_apply,
    real_inner_comm (edgeDerivL2 L₁ ψ.val.fst), real_inner_comm (edgeDerivL2 L₂ ψ.val.snd)]

/-- Weak-solution predicate on `TadpoleH10 hL₁ hL₂` for constant conductivities `k₁, k₂` and
source functional `f ∈ H⁻¹(𝒯)`. -/
def IsTadpoleWeakSolution {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k₁ k₂ : ℝ)
    (f : TadpoleHMinus1 hL₁ hL₂) (ψ : TadpoleH10 hL₁ hL₂) : Prop :=
  ∀ φ : TadpoleH10 hL₁ hL₂, tadpoleFormConst hL₁ hL₂ k₁ k₂ ψ φ = f φ

theorem isTadpoleWeakSolution_def {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k₁ k₂ : ℝ)
    (f : TadpoleHMinus1 hL₁ hL₂) (ψ : TadpoleH10 hL₁ hL₂) :
    IsTadpoleWeakSolution hL₁ hL₂ k₁ k₂ f ψ ↔
      ∀ φ : TadpoleH10 hL₁ hL₂, tadpoleFormConst hL₁ hL₂ k₁ k₂ ψ φ = f φ := Iff.rfl

theorem isTadpoleWeakSolution_iff {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂} {k₁ k₂ : ℝ}
    {f : TadpoleHMinus1 hL₁ hL₂} {ψ : TadpoleH10 hL₁ hL₂} :
    IsTadpoleWeakSolution hL₁ hL₂ k₁ k₂ f ψ ↔
      ∀ φ : TadpoleH10 hL₁ hL₂, tadpoleFormConst hL₁ hL₂ k₁ k₂ ψ φ = f φ := Iff.rfl

/-- Loop reflection preserves `tadpoleFormConst`. -/
theorem tadpoleFormConst_tadpoleReflectH10 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k₁ k₂ : ℝ) (ψ φ : TadpoleH10 hL₁ hL₂) :
    tadpoleFormConst hL₁ hL₂ k₁ k₂ (tadpoleReflectH10 hL₁ hL₂ ψ) (tadpoleReflectH10 hL₁ hL₂ φ) =
      tadpoleFormConst hL₁ hL₂ k₁ k₂ ψ φ := by
  simp only [tadpoleFormConst_apply, tadpoleReflectH10_coe_fst, tadpoleReflectH10_coe_snd,
    edgeDerivL2_edgeReflectH1, inner_neg_left, inner_neg_right, neg_neg,
    (edgeReflectL2 L₁).inner_map_map]

/-- Antisymmetric projection `ψ ↦ (1 / 2) • (ψ - R ψ)` on `TadpoleH10 hL₁ hL₂`. -/
def tadpoleAntisymH10 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH10 hL₁ hL₂ →L[ℝ] TadpoleH10 hL₁ hL₂ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (TadpoleH10 hL₁ hL₂) -
    (tadpoleReflectH10 hL₁ hL₂).toContinuousLinearMap)

/-- Symmetric projection `ψ ↦ (1 / 2) • (ψ + R ψ)` on `TadpoleH10 hL₁ hL₂`. -/
def tadpoleSymH10 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH10 hL₁ hL₂ →L[ℝ] TadpoleH10 hL₁ hL₂ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (TadpoleH10 hL₁ hL₂) +
    (tadpoleReflectH10 hL₁ hL₂).toContinuousLinearMap)

/-- Every state in `TadpoleH10 hL₁ hL₂` decomposes as the sum of its antisymmetric and symmetric
parts. -/
theorem tadpoleAntisymH10_add_tadpoleSymH10 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH10 hL₁ hL₂) :
    tadpoleAntisymH10 hL₁ hL₂ ψ + tadpoleSymH10 hL₁ hL₂ ψ = ψ := by
  ext1
  simp only [tadpoleAntisymH10, tadpoleSymH10, smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, Submodule.coe_add,
    Submodule.coe_smul, Submodule.coe_sub]
  module

/-- The antisymmetric projection vanishes identically on the tail edge `e₂` and satisfies
homogeneous Dirichlet boundary conditions at both endpoints of `e₁`. -/
theorem tadpoleAntisymH10_tail_and_traces {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH10 hL₁ hL₂) :
    (tadpoleAntisymH10 hL₁ hL₂ ψ).val.snd = 0 ∧
      edgeTrace0 hL₁ (tadpoleAntisymH10 hL₁ hL₂ ψ).val.fst = 0 ∧
      edgeTraceL hL₁ (tadpoleAntisymH10 hL₁ hL₂ ψ).val.fst = 0 := by
  obtain ⟨_, h01, _⟩ := mem_tadpoleH10Submodule_iff.mp ψ.property
  refine ⟨?_, ?_, ?_⟩
  · simp [tadpoleAntisymH10]
  · simp [tadpoleAntisymH10, h01]
  · simp [tadpoleAntisymH10, h01]

/-- Antisymmetric and symmetric projections are orthogonal under `tadpoleFormConst`. -/
theorem tadpoleFormConst_tadpoleAntisymH10_tadpoleSymH10 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (k₁ k₂ : ℝ) (ψ φ : TadpoleH10 hL₁ hL₂) :
    tadpoleFormConst hL₁ hL₂ k₁ k₂
      (tadpoleAntisymH10 hL₁ hL₂ ψ) (tadpoleSymH10 hL₁ hL₂ φ) = 0 := by
  have hR : ∀ u v : TadpoleH10 hL₁ hL₂,
      tadpoleFormConst hL₁ hL₂ k₁ k₂ (tadpoleReflectH10 hL₁ hL₂ u) v =
        tadpoleFormConst hL₁ hL₂ k₁ k₂ u (tadpoleReflectH10 hL₁ hL₂ v) := fun u v ↦ by
    simpa using (tadpoleFormConst_tadpoleReflectH10 hL₁ hL₂ k₁ k₂
      (tadpoleReflectH10 hL₁ hL₂ u) v).symm
  simp only [tadpoleAntisymH10, tadpoleSymH10, smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_smul, map_sub,
    map_add, smul_eq_mul]
  rw [hR ψ φ, tadpoleFormConst_tadpoleReflectH10]
  ring

private theorem tadpoleFormConst_comm_antisym {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k₁ k₂ : ℝ) (ψ φ : TadpoleH10 hL₁ hL₂) :
    tadpoleFormConst hL₁ hL₂ k₁ k₂ (tadpoleAntisymH10 hL₁ hL₂ ψ) φ =
      tadpoleFormConst hL₁ hL₂ k₁ k₂ ψ (tadpoleAntisymH10 hL₁ hL₂ φ) := by
  have hR := tadpoleFormConst_tadpoleReflectH10 hL₁ hL₂ k₁ k₂ (tadpoleReflectH10 hL₁ hL₂ ψ) φ
  rw [tadpoleReflectH10_apply_apply] at hR
  simp only [tadpoleAntisymH10, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, map_sub, smul_eq_mul, hR]

private theorem tadpoleFormConst_comm_sym {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k₁ k₂ : ℝ) (ψ φ : TadpoleH10 hL₁ hL₂) :
    tadpoleFormConst hL₁ hL₂ k₁ k₂ (tadpoleSymH10 hL₁ hL₂ ψ) φ =
      tadpoleFormConst hL₁ hL₂ k₁ k₂ ψ (tadpoleSymH10 hL₁ hL₂ φ) := by
  have hR := tadpoleFormConst_tadpoleReflectH10 hL₁ hL₂ k₁ k₂ (tadpoleReflectH10 hL₁ hL₂ ψ) φ
  rw [tadpoleReflectH10_apply_apply] at hR
  simp only [tadpoleSymH10, smul_apply, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, map_add, smul_eq_mul, hR]

/-- Parity decoupling of the two-edge tadpole problem into antisymmetric and symmetric
subproblems. -/
theorem isTadpoleWeakSolution_iff_antisym_sym {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k₁ k₂ : ℝ) (f : TadpoleHMinus1 hL₁ hL₂) (ψ : TadpoleH10 hL₁ hL₂) :
    IsTadpoleWeakSolution hL₁ hL₂ k₁ k₂ f ψ ↔
      IsTadpoleWeakSolution hL₁ hL₂ k₁ k₂ (f.comp (tadpoleAntisymH10 hL₁ hL₂))
        (tadpoleAntisymH10 hL₁ hL₂ ψ) ∧
      IsTadpoleWeakSolution hL₁ hL₂ k₁ k₂ (f.comp (tadpoleSymH10 hL₁ hL₂))
        (tadpoleSymH10 hL₁ hL₂ ψ) := by
  refine ⟨fun h ↦ ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩, fun ⟨ha, hs⟩ φ ↦ ?_⟩
  · rw [tadpoleFormConst_comm_antisym]; exact h (tadpoleAntisymH10 hL₁ hL₂ φ)
  · rw [tadpoleFormConst_comm_sym]; exact h (tadpoleSymH10 hL₁ hL₂ φ)
  · rw [← tadpoleAntisymH10_add_tadpoleSymH10 hL₁ hL₂ ψ, map_add, add_apply,
      ha φ, hs φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
      tadpoleAntisymH10_add_tadpoleSymH10]

private def tadpoleHarmonicState {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH10 hL₁ hL₂ :=
  ⟨WithLp.toLp 2 (w1pAffine hL₁ 0 1, w1pAffine hL₂ (1 / L₂) 0),
    mem_tadpoleH10Submodule_iff.mpr
      ⟨by simp, by simp, by simp [inv_mul_cancel₀ hL₂.ne']⟩⟩

/-- Strong `H²` integration-by-parts characterization on `TadpoleH10 hL₁ hL₂`: a broken `H²` state
with `TadpoleH10` traces represents `-k₁ u₁''` and `-k₂ u₂''` variationally if and only if it
satisfies the Kirchhoff flux condition `k₁ u₁'(L₁) - k₁ u₁'(0) + k₂ u₂'(L₂) = 0`. -/
theorem tadpoleFormConst_eq_neg_secondDeriv_iff {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k₁ k₂ : ℝ) (u₁ : EdgeH2 L₁) (u₂ : EdgeH2 L₂)
    (hu : WithLp.toLp 2 (edgeH2ToH1 L₁ u₁, edgeH2ToH1 L₂ u₂) ∈ tadpoleH10Submodule hL₁ hL₂) :
    (∀ φ : TadpoleH10 hL₁ hL₂,
      tadpoleFormConst hL₁ hL₂ k₁ k₂ ⟨WithLp.toLp 2 (edgeH2ToH1 L₁ u₁, edgeH2ToH1 L₂ u₂), hu⟩ φ =
        -(k₁ * ⟪edgeSecondDerivL2 L₁ u₁, edgeValueL2 L₁ φ.val.fst⟫_ℝ +
          k₂ * ⟪edgeSecondDerivL2 L₂ u₂, edgeValueL2 L₂ φ.val.snd⟫_ℝ)) ↔
      k₁ * edgeH2DerivTraceL hL₁ u₁ - k₁ * edgeH2DerivTrace0 hL₁ u₁ +
        k₂ * edgeH2DerivTraceL hL₂ u₂ = 0 := by
  have hibp : ∀ φ : TadpoleH10 hL₁ hL₂,
      tadpoleFormConst hL₁ hL₂ k₁ k₂ ⟨WithLp.toLp 2 (edgeH2ToH1 L₁ u₁, edgeH2ToH1 L₂ u₂), hu⟩ φ =
        (k₁ * edgeH2DerivTraceL hL₁ u₁ - k₁ * edgeH2DerivTrace0 hL₁ u₁ +
          k₂ * edgeH2DerivTraceL hL₂ u₂) * edgeTraceL hL₂ φ.val.snd -
        (k₁ * ⟪edgeSecondDerivL2 L₁ u₁, edgeValueL2 L₁ φ.val.fst⟫_ℝ +
          k₂ * ⟪edgeSecondDerivL2 L₂ u₂, edgeValueL2 L₂ φ.val.snd⟫_ℝ) := fun φ ↦ by
    obtain ⟨h20, h01, h12⟩ := mem_tadpoleH10Submodule_iff.mp φ.property
    have h1 := inner_edgeSecondDerivL2_eq hL₁ u₁ φ.val.fst
    have h2 := inner_edgeSecondDerivL2_eq hL₂ u₂ φ.val.snd
    rw [h01, h12] at h1
    rw [h20, mul_zero, sub_zero] at h2
    simp only [tadpoleFormConst_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    linarith [congrArg (k₁ * ·) h1, congrArg (k₂ * ·) h2]
  refine ⟨fun h ↦ ?_, fun hflux φ ↦ by rw [hibp φ, hflux, zero_mul, zero_sub]⟩
  have htest := h (tadpoleHarmonicState hL₁ hL₂)
  rw [hibp (tadpoleHarmonicState hL₁ hL₂)] at htest
  have htr : edgeTraceL hL₂ (tadpoleHarmonicState hL₁ hL₂).val.snd = 1 := by
    simp [tadpoleHarmonicState, inv_mul_cancel₀ hL₂.ne']
  rw [htr, mul_one] at htest
  linarith

/-- Counterexample to the literal printed flux condition `k₁ u₁'(L₁) - k₁ u₁'(0) + k₁ u₁'(L₁) = 0`:
for any positive lengths `L₁, L₂` and conductivities `k₁, k₂`, the nonzero affine pair
`u₁(x) = 1`, `u₂(x) = x / L₂` satisfies `-k₁ u₁'' = 0`, `-k₂ u₂'' = 0`, all `TadpoleH10`
continuity/Dirichlet conditions, and `k₁ u₁'(L₁) - k₁ u₁'(0) + k₁ u₁'(L₁) = 0`. -/
theorem exists_ne_zero_tadpole_literal_flux_counterexample {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (k₁ k₂ : ℝ) :
    ∃ (u₁ : EdgeH2 L₁) (u₂ : EdgeH2 L₂)
      (hu : WithLp.toLp 2 (edgeH2ToH1 L₁ u₁, edgeH2ToH1 L₂ u₂) ∈ tadpoleH10Submodule hL₁ hL₂),
      (⟨WithLp.toLp 2 (edgeH2ToH1 L₁ u₁, edgeH2ToH1 L₂ u₂), hu⟩ : TadpoleH10 hL₁ hL₂) ≠ 0 ∧
      k₁ • edgeSecondDerivL2 L₁ u₁ = 0 ∧
      k₂ • edgeSecondDerivL2 L₂ u₂ = 0 ∧
      k₁ * edgeH2DerivTraceL hL₁ u₁ - k₁ * edgeH2DerivTrace0 hL₁ u₁ +
        k₁ * edgeH2DerivTraceL hL₁ u₁ = 0 := by
  refine ⟨w22Affine hL₁ 0 1, w22Affine hL₂ (1 / L₂) 0, ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_tadpoleH10Submodule_iff.mpr ?_
    rw [WithLp.toLp_snd, WithLp.toLp_fst, edgeH2ToH1_w22Affine, edgeH2ToH1_w22Affine]
    simp [inv_mul_cancel₀ hL₂.ne']
  · intro h0
    have htr := congrArg (fun ψ : TadpoleH10 hL₁ hL₂ ↦ edgeTraceL hL₁ ψ.val.fst) h0
    dsimp only at htr
    rw [WithLp.toLp_fst, edgeH2ToH1_w22Affine] at htr
    simp at htr
  · rw [edgeSecondDerivL2_w22Affine, smul_zero]
  · rw [edgeSecondDerivL2_w22Affine, smul_zero]
  · rw [edgeH2DerivTrace0_w22Affine, edgeH2DerivTraceL_w22Affine]; ring

/-! ### Two-phase tadpole $T$-coercivity, well-posedness, and pure-Neumann zero-mean theory -/

private theorem norm_lpConst_sq {L : ℝ} (hL : 0 < L) (c : ℝ) :
    ‖Lp.const 2 (volume.restrict (Ioo 0 L)) c‖ ^ 2 = L * c ^ 2 := by
  rw [norm_edgeL2_sq_eq_setIntegral]
  have hcongr : ∫ x in Ioo 0 L, (Lp.const 2 (volume.restrict (Ioo 0 L)) c x) ^ 2 =
      ∫ _ in Ioo 0 L, c ^ 2 :=
    integral_congr_ae <| (Lp.coeFn_const 2 (volume.restrict (Ioo 0 L)) c).mono fun _ hx ↦ by
      dsimp only; rw [hx, Function.const_apply]
  rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hL.le, smul_eq_mul]

private theorem sq_edgeTraceL_le_mul_norm_edgeDerivL2_sq {L : ℝ} (hL : 0 < L) {u : EdgeH1 L}
    (hu0 : edgeTrace0 hL u = 0) :
    (edgeTraceL hL u) ^ 2 ≤ L * ‖edgeDerivL2 L u‖ ^ 2 := by
  have heq : edgeTraceL hL u =
      ⟪Lp.const 2 (volume.restrict (Ioo 0 L)) (1 : ℝ), edgeDerivL2 L u⟫_ℝ := by
    rw [inner_edgeL2_eq_intervalIntegral hL.le]
    have hcongr : (∫ x in (0 : ℝ)..L,
        Lp.const 2 (volume.restrict (Ioo 0 L)) (1 : ℝ) x * edgeDerivL2 L u x) =
        ∫ x in (0 : ℝ)..L, edgeDerivL2 L u x := by
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae <|
        (Lp.coeFn_const 2 (volume.restrict (Ioo 0 L)) (1 : ℝ)).mono fun _ hx ↦ by
          dsimp only; rw [hx, Function.const_apply, one_mul]
    rw [hcongr, integral_edgeDerivL2_eq_sub hL u, hu0, sub_zero]
  have hcs := abs_real_inner_le_norm (Lp.const 2 (volume.restrict (Ioo 0 L)) (1 : ℝ))
    (edgeDerivL2 L u)
  rw [← heq] at hcs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, norm_lpConst_sq hL 1, one_pow, mul_one] at hsq
  exact hsq

private def signScalar (r : ℝ) : ℝ := if 0 < r then 1 else -1

private theorem signScalar_mul_self (r : ℝ) : signScalar r * signScalar r = 1 := by
  simp only [signScalar]; split_ifs <;> norm_num

private theorem mul_signScalar_eq_abs {r : ℝ} (hr : r ≠ 0) : r * signScalar r = |r| := by
  simp only [signScalar]; split_ifs with h
  · rw [mul_one, abs_of_pos h]
  · rw [mul_neg_one, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hr)]

private def tadpoleSignMap {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (s₁ s₂ : ℝ) :
    TadpoleH10 hL₁ hL₂ →L[ℝ] TadpoleH10 hL₁ hL₂ :=
  let fstL := (WithLp.fstL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)).comp (tadpoleH10Submodule hL₁ hL₂).subtypeL
  let sndL := (WithLp.sndL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)).comp (tadpoleH10Submodule hL₁ hL₂).subtypeL
  let trL := (edgeTraceL hL₂).comp sndL
  let mapFst := s₁ • fstL + ((s₂ - s₁) • trL).smulRight (TauCeti.W1p.const 1)
  let mapHat := (WithLp.prodContinuousLinearEquiv 2 ℝ (EdgeH1 L₁)
    (EdgeH1 L₂)).symm.toContinuousLinearMap.comp (mapFst.prod (s₂ • sndL))
  mapHat.codRestrict (tadpoleH10Submodule hL₁ hL₂) fun ψ ↦ by
    obtain ⟨h20, h01, h12⟩ := mem_tadpoleH10Submodule_iff.mp ψ.property
    refine mem_tadpoleH10Submodule_iff.mpr ⟨by simp [mapHat, sndL, h20], ?_, ?_⟩
    · simp [mapHat, mapFst, fstL, sndL, trL, h01]
    · simp only [mapHat, mapFst, fstL, sndL, trL, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
        ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        Submodule.subtypeL_apply, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst,
        WithLp.toLp_snd, map_add, map_smul, edgeTraceL_const, smul_eq_mul, h12]
      ring

private theorem tadpoleSignMap_coe_fst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (s₁ s₂ : ℝ) (ψ : TadpoleH10 hL₁ hL₂) :
    (tadpoleSignMap hL₁ hL₂ s₁ s₂ ψ).val.fst =
      s₁ • ψ.val.fst + ((s₂ - s₁) * edgeTraceL hL₂ ψ.val.snd) • TauCeti.W1p.const 1 := by
  simp only [tadpoleSignMap, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, Submodule.subtypeL_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst, smul_eq_mul]

private theorem tadpoleSignMap_coe_snd {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (s₁ s₂ : ℝ) (ψ : TadpoleH10 hL₁ hL₂) :
    (tadpoleSignMap hL₁ hL₂ s₁ s₂ ψ).val.snd = s₂ • ψ.val.snd := by
  simp only [tadpoleSignMap, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply, smul_apply,
    Submodule.subtypeL_apply, WithLp.sndL_apply, WithLp.toLp_snd]

private theorem tadpoleSignMap_involutive {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k₁ k₂ : ℝ) (ψ : TadpoleH10 hL₁ hL₂) :
    tadpoleSignMap hL₁ hL₂ (signScalar k₁) (signScalar k₂)
      (tadpoleSignMap hL₁ hL₂ (signScalar k₁) (signScalar k₂) ψ) = ψ := by
  have hs₁ := signScalar_mul_self k₁
  have hs₂ := signScalar_mul_self k₂
  apply Subtype.ext; apply tadpoleH1Hat_ext
  · rw [tadpoleSignMap_coe_fst, tadpoleSignMap_coe_fst, tadpoleSignMap_coe_snd,
      map_smul, smul_eq_mul, smul_add, smul_smul, smul_smul, hs₁, one_smul, add_assoc, ← add_smul]
    have hcoef : signScalar k₁ * ((signScalar k₂ - signScalar k₁) * edgeTraceL hL₂ ψ.val.snd) +
        (signScalar k₂ - signScalar k₁) * (signScalar k₂ * edgeTraceL hL₂ ψ.val.snd) = 0 := by
      linear_combination (-(edgeTraceL hL₂ ψ.val.snd)) * hs₁ +
        (edgeTraceL hL₂ ψ.val.snd) * hs₂
    rw [hcoef, zero_smul, add_zero]
  · rw [tadpoleSignMap_coe_snd, tadpoleSignMap_coe_snd, smul_smul, hs₂, one_smul]

private def tadpoleTEquiv {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k₁ k₂ : ℝ) :
    TadpoleH10 hL₁ hL₂ ≃L[ℝ] TadpoleH10 hL₁ hL₂ :=
  ContinuousLinearEquiv.equivOfInverse
    (tadpoleSignMap hL₁ hL₂ (signScalar k₁) (signScalar k₂))
    (tadpoleSignMap hL₁ hL₂ (signScalar k₁) (signScalar k₂))
    (tadpoleSignMap_involutive hL₁ hL₂ k₁ k₂)
    (tadpoleSignMap_involutive hL₁ hL₂ k₁ k₂)

private theorem norm_tadpoleH10_sq_le_deriv_sq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH10 hL₁ hL₂) :
    ‖ψ‖ ^ 2 ≤ (1 + 2 * L₁ ^ 2) * ‖edgeDerivL2 L₁ ψ.val.fst‖ ^ 2 +
      (1 + L₂ ^ 2 + 2 * L₁ * L₂) * ‖edgeDerivL2 L₂ ψ.val.snd‖ ^ 2 := by
  obtain ⟨h20, h01, h12⟩ := mem_tadpoleH10Submodule_iff.mp ψ.property
  set v : ℝ := edgeTraceL hL₂ ψ.val.snd
  have hvsq : v ^ 2 ≤ L₂ * ‖edgeDerivL2 L₂ ψ.val.snd‖ ^ 2 :=
    sq_edgeTraceL_le_mul_norm_edgeDerivL2_sq hL₂ h20
  have h2 := norm_edgeH1_sq_le_of_edgeTrace0_eq_zero hL₂ h20
  set w₁ : EdgeH1 L₁ := ψ.val.fst - TauCeti.W1p.const v
  have hw₁0 : edgeTrace0 hL₁ w₁ = 0 := by simp [w₁, v, h01, h12]
  have hw₁d : edgeDerivL2 L₁ w₁ = edgeDerivL2 L₁ ψ.val.fst := by simp [w₁]
  have hw₁v : ‖edgeValueL2 L₁ w₁‖ ≤ L₁ * ‖edgeDerivL2 L₁ ψ.val.fst‖ := by
    rw [← hw₁d]; exact norm_edgeValueL2_le_of_edgeTrace0_eq_zero hL₁ hw₁0
  have hval1 : edgeValueL2 L₁ ψ.val.fst =
      edgeValueL2 L₁ w₁ + Lp.const 2 (volume.restrict (Ioo 0 L₁)) v := by
    simp [w₁]
  have htri : ‖edgeValueL2 L₁ ψ.val.fst‖ ≤
      ‖edgeValueL2 L₁ w₁‖ + ‖Lp.const 2 (volume.restrict (Ioo 0 L₁)) v‖ := by
    rw [hval1]; exact norm_add_le _ _
  have hsq1 : ‖edgeValueL2 L₁ ψ.val.fst‖ ^ 2 ≤
      2 * (L₁ ^ 2 * ‖edgeDerivL2 L₁ ψ.val.fst‖ ^ 2) + 2 * (L₁ * v ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hwsq := pow_le_pow_left₀ (norm_nonneg _) hw₁v 2
    rw [mul_pow] at hwsq
    have hcsq := norm_lpConst_sq hL₁ v
    nlinarith [sq_nonneg (‖edgeValueL2 L₁ w₁‖ - ‖Lp.const 2 (volume.restrict (Ioo 0 L₁)) v‖)]
  rw [← Submodule.norm_coe, norm_tadpoleH1Hat_sq_eq, norm_edgeH1_sq_eq ψ.val.fst]
  nlinarith

/-- For any nonzero conductivities `k₁ ≠ 0` and `k₂ ≠ 0`, the two-edge tadpole bilinear form
`tadpoleFormConst hL₁ hL₂ k₁ k₂` is $T$-coercive on `TadpoleH10 hL₁ hL₂`. -/
theorem isTCoercive_tadpoleFormConst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {k₁ k₂ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    IsTCoercive (tadpoleFormConst hL₁ hL₂ k₁ k₂) := by
  let M : ℝ := max (1 + 2 * L₁ ^ 2) (1 + L₂ ^ 2 + 2 * L₁ * L₂)
  let m : ℝ := min |k₁| |k₂|
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hm : 0 < m := lt_min (abs_pos.mpr hk₁) (abs_pos.mpr hk₂)
  refine IsTCoercive.of_apply_right (tadpoleTEquiv hL₁ hL₂ k₁ k₂) (div_pos hm hM) fun ψ ↦ ?_
  have hd1 : edgeDerivL2 L₁ (tadpoleTEquiv hL₁ hL₂ k₁ k₂ ψ).val.fst =
      signScalar k₁ • edgeDerivL2 L₁ ψ.val.fst := by
    change edgeDerivL2 L₁ (tadpoleSignMap hL₁ hL₂ (signScalar k₁) (signScalar k₂) ψ).val.fst = _
    rw [tadpoleSignMap_coe_fst]; simp
  have hd2 : edgeDerivL2 L₂ (tadpoleTEquiv hL₁ hL₂ k₁ k₂ ψ).val.snd =
      signScalar k₂ • edgeDerivL2 L₂ ψ.val.snd := by
    change edgeDerivL2 L₂ (tadpoleSignMap hL₁ hL₂ (signScalar k₁) (signScalar k₂) ψ).val.snd = _
    rw [tadpoleSignMap_coe_snd]; simp
  have hBT : tadpoleFormConst hL₁ hL₂ k₁ k₂ ψ (tadpoleTEquiv hL₁ hL₂ k₁ k₂ ψ) =
      |k₁| * ‖edgeDerivL2 L₁ ψ.val.fst‖ ^ 2 + |k₂| * ‖edgeDerivL2 L₂ ψ.val.snd‖ ^ 2 := by
    rw [tadpoleFormConst_apply, hd1, hd2, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← mul_assoc, mul_signScalar_eq_abs hk₁, ← mul_assoc, mul_signScalar_eq_abs hk₂]
  rw [hBT]
  have hpoinc := norm_tadpoleH10_sq_le_deriv_sq hL₁ hL₂ ψ
  have hm1 : m ≤ |k₁| := min_le_left _ _
  have hm2 : m ≤ |k₂| := min_le_right _ _
  have hM1 : 1 + 2 * L₁ ^ 2 ≤ M := le_max_left _ _
  have hM2 : 1 + L₂ ^ 2 + 2 * L₁ * L₂ ≤ M := le_max_right _ _
  have hstep : m * ‖ψ‖ ^ 2 ≤
      M * (|k₁| * ‖edgeDerivL2 L₁ ψ.val.fst‖ ^ 2 + |k₂| * ‖edgeDerivL2 L₂ ψ.val.snd‖ ^ 2) := by
    calc m * ‖ψ‖ ^ 2
        ≤ m * ((1 + 2 * L₁ ^ 2) * ‖edgeDerivL2 L₁ ψ.val.fst‖ ^ 2 +
            (1 + L₂ ^ 2 + 2 * L₁ * L₂) * ‖edgeDerivL2 L₂ ψ.val.snd‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpoinc hm.le
      _ ≤ m * (M * ‖edgeDerivL2 L₁ ψ.val.fst‖ ^ 2 + M * ‖edgeDerivL2 L₂ ψ.val.snd‖ ^ 2) := by
          gcongr
      _ = M * (m * ‖edgeDerivL2 L₁ ψ.val.fst‖ ^ 2 + m * ‖edgeDerivL2 L₂ ψ.val.snd‖ ^ 2) := by ring
      _ ≤ M * (|k₁| * ‖edgeDerivL2 L₁ ψ.val.fst‖ ^ 2 +
            |k₂| * ‖edgeDerivL2 L₂ ψ.val.snd‖ ^ 2) := by gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  linarith

/-- **Theorem 4.1 (`\label{th_tadpole}`, Two-Phase Tadpole Well-Posedness)**: when `k₁` and `k₂`
have opposite signs (`k₁ * k₂ < 0`), for every `f ∈ H⁻¹(𝒯)` there exists a unique weak solution
`ψ ∈ H¹₀(𝒯)`. -/
theorem existsUnique_tadpole_twoPhase {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {k₁ k₂ : ℝ}
    (hk : k₁ * k₂ < 0) (f : TadpoleHMinus1 hL₁ hL₂) :
    ∃! ψ : TadpoleH10 hL₁ hL₂, IsTadpoleWeakSolution hL₁ hL₂ k₁ k₂ f ψ := by
  have hk₁ : k₁ ≠ 0 := fun h ↦ by simp [h] at hk
  have hk₂ : k₂ ≠ 0 := fun h ↦ by simp [h] at hk
  exact (isTCoercive_tadpoleFormConst hL₁ hL₂ hk₁ hk₂).existsUnique_forall_eq f

/-- Pure-Neumann bilinear form on `TadpoleH1 hL₁ hL₂` for constant conductivities `k₁, k₂`. -/
def tadpoleNeumannFormConst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k₁ k₂ : ℝ) :
    TadpoleH1 hL₁ hL₂ →L[ℝ] TadpoleH1 hL₁ hL₂ →L[ℝ] ℝ :=
  let d1 := (edgeDerivL2 L₁).comp ((WithLp.fstL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)).comp
    (tadpoleH1Submodule hL₁ hL₂).subtypeL)
  let d2 := (edgeDerivL2 L₂).comp ((WithLp.sndL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)).comp
    (tadpoleH1Submodule hL₁ hL₂).subtypeL)
  k₁ • ((((innerSL ℝ).comp d1).flip.comp d1).flip) +
    k₂ • ((((innerSL ℝ).comp d2).flip.comp d2).flip)

@[simp]
theorem tadpoleNeumannFormConst_apply {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k₁ k₂ : ℝ)
    (ψ φ : TadpoleH1 hL₁ hL₂) :
    tadpoleNeumannFormConst hL₁ hL₂ k₁ k₂ ψ φ =
      k₁ * ⟪edgeDerivL2 L₁ ψ.val.fst, edgeDerivL2 L₁ φ.val.fst⟫_ℝ +
        k₂ * ⟪edgeDerivL2 L₂ ψ.val.snd, edgeDerivL2 L₂ φ.val.snd⟫_ℝ := by
  simp only [tadpoleNeumannFormConst, add_apply, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.subtypeL_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul]

/-- Constant-one state `(1, 1)` in the pure-Neumann space `TadpoleH1 hL₁ hL₂`. -/
def tadpoleConstOneState {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) : TadpoleH1 hL₁ hL₂ :=
  ⟨WithLp.toLp 2 (TauCeti.W1p.const 1, TauCeti.W1p.const 1),
    mem_tadpoleH1Submodule_iff.mpr ⟨by simp, by simp⟩⟩

@[simp]
theorem tadpoleConstOneState_coe_fst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (tadpoleConstOneState hL₁ hL₂).val.fst = TauCeti.W1p.const 1 := (rfl)

@[simp]
theorem tadpoleConstOneState_coe_snd {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (tadpoleConstOneState hL₁ hL₂).val.snd = TauCeti.W1p.const 1 := (rfl)

/-- Total integral functional `ψ ↦ ∫_0^{L₁} ψ₁ + ∫_0^{L₂} ψ₂` on `TadpoleH1 hL₁ hL₂`. -/
def tadpoleTotalIntegral {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH1 hL₁ hL₂ →L[ℝ] ℝ :=
  ((innerSL ℝ (Lp.const 2 (volume.restrict (Ioo 0 L₁)) (1 : ℝ))).comp
    ((edgeValueL2 L₁).comp ((WithLp.fstL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)).comp
      (tadpoleH1Submodule hL₁ hL₂).subtypeL))) +
  ((innerSL ℝ (Lp.const 2 (volume.restrict (Ioo 0 L₂)) (1 : ℝ))).comp
    ((edgeValueL2 L₂).comp ((WithLp.sndL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)).comp
      (tadpoleH1Submodule hL₁ hL₂).subtypeL)))

@[simp]
theorem tadpoleTotalIntegral_apply {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH1 hL₁ hL₂) :
    tadpoleTotalIntegral hL₁ hL₂ ψ =
      (∫ x in (0 : ℝ)..L₁, edgeValueL2 L₁ ψ.val.fst x) +
        (∫ x in (0 : ℝ)..L₂, edgeValueL2 L₂ ψ.val.snd x) := by
  simp only [tadpoleTotalIntegral, add_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply,
    inner_edgeL2_eq_intervalIntegral hL₁.le, inner_edgeL2_eq_intervalIntegral hL₂.le]
  congr 1 <;>
  · rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae <| (Lp.coeFn_const 2 _ (1 : ℝ)).mono fun _ hx ↦ by
      dsimp only; rw [hx, Function.const_apply, one_mul]

private theorem tadpoleTotalIntegral_constOne {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    tadpoleTotalIntegral hL₁ hL₂ (tadpoleConstOneState hL₁ hL₂) = L₁ + L₂ := by
  have h1 : ∀ {L : ℝ} (hL : 0 < L),
      ∫ x in (0 : ℝ)..L, edgeValueL2 L (TauCeti.W1p.const 1) x = L := fun {L} hL ↦ by
    rw [edgeValueL2_const, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    rw [integral_congr_ae (Lp.coeFn_const 2 (volume.restrict (Ioo 0 L)) (1 : ℝ))]
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le]
  rw [tadpoleTotalIntegral_apply, tadpoleConstOneState_coe_fst, tadpoleConstOneState_coe_snd]
  exact congrArg₂ (· + ·) (h1 hL₁) (h1 hL₂)

private theorem tadpoleTotalIntegral_sub_smul_constOne {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (u : TadpoleH1 hL₁ hL₂) (r : ℝ) :
    tadpoleTotalIntegral hL₁ hL₂ (u - r • tadpoleConstOneState hL₁ hL₂) =
      tadpoleTotalIntegral hL₁ hL₂ u - r * (L₁ + L₂) := by
  rw [(tadpoleTotalIntegral hL₁ hL₂).map_sub, (tadpoleTotalIntegral hL₁ hL₂).map_smul,
    tadpoleTotalIntegral_constOne, smul_eq_mul]

private def tadpoleIncl {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH10 hL₁ hL₂ →L[ℝ] TadpoleH1 hL₁ hL₂ :=
  (tadpoleH10Submodule hL₁ hL₂).subtypeL.codRestrict (tadpoleH1Submodule hL₁ hL₂) fun ψ ↦
    mem_tadpoleH1Submodule_iff.mpr (mem_tadpoleH10Submodule_iff.mp ψ.property).2

private theorem tadpoleIncl_coe {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH10 hL₁ hL₂) : (tadpoleIncl hL₁ hL₂ ψ).val = ψ.val := rfl

private def tadpoleTailLeftTrace {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH1 hL₁ hL₂ →L[ℝ] ℝ :=
  (edgeTrace0 hL₂).comp ((WithLp.sndL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)).comp
    (tadpoleH1Submodule hL₁ hL₂).subtypeL)

private theorem tadpoleTailLeftTrace_apply {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH1 hL₁ hL₂) :
    tadpoleTailLeftTrace hL₁ hL₂ ψ = edgeTrace0 hL₂ ψ.val.snd := rfl

private def tadpoleRetract {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    TadpoleH1 hL₁ hL₂ →L[ℝ] TadpoleH10 hL₁ hL₂ :=
  ((tadpoleH1Submodule hL₁ hL₂).subtypeL.comp
    (ContinuousLinearMap.id ℝ (TadpoleH1 hL₁ hL₂) -
      (tadpoleTailLeftTrace hL₁ hL₂).smulRight (tadpoleConstOneState hL₁ hL₂))).codRestrict
    (tadpoleH10Submodule hL₁ hL₂) fun φ ↦ by
      obtain ⟨h01, h12⟩ := mem_tadpoleH1Submodule_iff.mp φ.property
      exact mem_tadpoleH10Submodule_iff.mpr
        ⟨by simp [tadpoleTailLeftTrace], by simp [tadpoleTailLeftTrace, h01],
          by simp [tadpoleTailLeftTrace, h12]⟩

private theorem tadpoleRetract_coe_fst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH1 hL₁ hL₂) :
    (tadpoleRetract hL₁ hL₂ ψ).val.fst =
      ψ.val.fst - tadpoleTailLeftTrace hL₁ hL₂ ψ • TauCeti.W1p.const 1 := by
  simp only [tadpoleRetract, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, WithLp.sub_fst, WithLp.smul_fst, tadpoleConstOneState_coe_fst]

private theorem tadpoleRetract_coe_snd {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH1 hL₁ hL₂) :
    (tadpoleRetract hL₁ hL₂ ψ).val.snd =
      ψ.val.snd - tadpoleTailLeftTrace hL₁ hL₂ ψ • TauCeti.W1p.const 1 := by
  simp only [tadpoleRetract, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, WithLp.sub_snd, WithLp.smul_snd, tadpoleConstOneState_coe_snd]

private theorem tadpoleIncl_retract {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (φ : TadpoleH1 hL₁ hL₂) :
    tadpoleIncl hL₁ hL₂ (tadpoleRetract hL₁ hL₂ φ) =
      φ - tadpoleTailLeftTrace hL₁ hL₂ φ • tadpoleConstOneState hL₁ hL₂ := by
  apply Subtype.ext; apply tadpoleH1Hat_ext
  · rw [tadpoleIncl_coe, tadpoleRetract_coe_fst, Submodule.coe_sub, Submodule.coe_smul_of_tower,
      WithLp.sub_fst, WithLp.smul_fst, tadpoleConstOneState_coe_fst]
  · rw [tadpoleIncl_coe, tadpoleRetract_coe_snd, Submodule.coe_sub, Submodule.coe_smul_of_tower,
      WithLp.sub_snd, WithLp.smul_snd, tadpoleConstOneState_coe_snd]

private theorem tadpoleRetract_incl {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ψ : TadpoleH10 hL₁ hL₂) :
    tadpoleRetract hL₁ hL₂ (tadpoleIncl hL₁ hL₂ ψ) = ψ := by
  obtain ⟨h20, _, _⟩ := mem_tadpoleH10Submodule_iff.mp ψ.property
  have htr : tadpoleTailLeftTrace hL₁ hL₂ (tadpoleIncl hL₁ hL₂ ψ) = 0 := by
    rw [tadpoleTailLeftTrace_apply, tadpoleIncl_coe]; exact h20
  apply Subtype.ext; apply tadpoleH1Hat_ext
  · rw [tadpoleRetract_coe_fst, htr, zero_smul, sub_zero, tadpoleIncl_coe]
  · rw [tadpoleRetract_coe_snd, htr, zero_smul, sub_zero, tadpoleIncl_coe]

private theorem tadpoleRetract_constOne {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    tadpoleRetract hL₁ hL₂ (tadpoleConstOneState hL₁ hL₂) = 0 := by
  have htr : tadpoleTailLeftTrace hL₁ hL₂ (tadpoleConstOneState hL₁ hL₂) = 1 := by
    rw [tadpoleTailLeftTrace_apply, tadpoleConstOneState_coe_snd, edgeTrace0_const]
  apply Subtype.ext; apply tadpoleH1Hat_ext
  · rw [tadpoleRetract_coe_fst, htr, one_smul, tadpoleConstOneState_coe_fst, sub_self,
      Submodule.coe_zero, WithLp.zero_fst]
  · rw [tadpoleRetract_coe_snd, htr, one_smul, tadpoleConstOneState_coe_snd, sub_self,
      Submodule.coe_zero, WithLp.zero_snd]

private theorem tadpoleNeumannFormConst_eq_retract {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k₁ k₂ : ℝ) (ψ φ : TadpoleH1 hL₁ hL₂) :
    tadpoleNeumannFormConst hL₁ hL₂ k₁ k₂ ψ φ =
      tadpoleFormConst hL₁ hL₂ k₁ k₂
        (tadpoleRetract hL₁ hL₂ ψ) (tadpoleRetract hL₁ hL₂ φ) := by
  rw [tadpoleNeumannFormConst_apply, tadpoleFormConst_apply, tadpoleRetract_coe_fst,
    tadpoleRetract_coe_fst, tadpoleRetract_coe_snd, tadpoleRetract_coe_snd]
  simp only [map_sub, map_smul, edgeDerivL2_const, smul_zero, sub_zero]

private theorem eval_tadpoleIncl_retract {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (f : StrongDual ℝ (TadpoleH1 hL₁ hL₂)) (hf0 : f (tadpoleConstOneState hL₁ hL₂) = 0)
    (φ : TadpoleH1 hL₁ hL₂) :
    f (tadpoleIncl hL₁ hL₂ (tadpoleRetract hL₁ hL₂ φ)) = f φ := by
  rw [tadpoleIncl_retract, f.map_sub, f.map_smul, smul_eq_mul, hf0, mul_zero, sub_zero]

private theorem tadpoleNeumann_zeroMean_unique {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (f : StrongDual ℝ (TadpoleH1 hL₁ hL₂))
    (hf0 : f (tadpoleConstOneState hL₁ hL₂) = 0) :
    ∃! ψ : TadpoleH1 hL₁ hL₂, tadpoleTotalIntegral hL₁ hL₂ ψ = 0 ∧
      ∀ φ : TadpoleH1 hL₁ hL₂, tadpoleNeumannFormConst hL₁ hL₂ k₁ k₂ ψ φ = f φ := by
  obtain ⟨ψD, hψD, huniqD⟩ :=
    (isTCoercive_tadpoleFormConst hL₁ hL₂ hk₁ hk₂).existsUnique_forall_eq
      (f.comp (tadpoleIncl hL₁ hL₂))
  have hLsum : (L₁ + L₂) ≠ 0 := (add_pos hL₁ hL₂).ne'
  let c : ℝ := -tadpoleTotalIntegral hL₁ hL₂ (tadpoleIncl hL₁ hL₂ ψD) / (L₁ + L₂)
  obtain ⟨ψ, hψ_eq⟩ :
      ∃ ψ : TadpoleH1 hL₁ hL₂, ψ = tadpoleIncl hL₁ hL₂ ψD + c • tadpoleConstOneState hL₁ hL₂ :=
    ⟨_, rfl⟩
  have hmean_ψ : tadpoleTotalIntegral hL₁ hL₂ ψ = 0 := by
    rw [hψ_eq, (tadpoleTotalIntegral hL₁ hL₂).map_add, (tadpoleTotalIntegral hL₁ hL₂).map_smul,
      tadpoleTotalIntegral_constOne, smul_eq_mul]
    dsimp only [c]; field_simp [hLsum]; ring
  have hπψ : tadpoleRetract hL₁ hL₂ ψ = ψD := by
    rw [hψ_eq, (tadpoleRetract hL₁ hL₂).map_add, (tadpoleRetract hL₁ hL₂).map_smul,
      tadpoleRetract_incl, tadpoleRetract_constOne, smul_zero, add_zero]
  refine ⟨ψ, ⟨hmean_ψ, fun φ ↦ ?_⟩, fun ψ' ⟨hmean', hsol'⟩ ↦ ?_⟩
  · rw [tadpoleNeumannFormConst_eq_retract, hπψ, hψD (tadpoleRetract hL₁ hL₂ φ),
      ContinuousLinearMap.comp_apply, eval_tadpoleIncl_retract hL₁ hL₂ f hf0 φ]
  · have hπ_eq : tadpoleRetract hL₁ hL₂ ψ' = ψD :=
      huniqD (tadpoleRetract hL₁ hL₂ ψ') fun φD ↦ by
        have hstep :=
          tadpoleNeumannFormConst_eq_retract hL₁ hL₂ k₁ k₂ ψ' (tadpoleIncl hL₁ hL₂ φD)
        rw [tadpoleRetract_incl, hsol' (tadpoleIncl hL₁ hL₂ φD)] at hstep
        exact hstep.symm.trans
          (ContinuousLinearMap.comp_apply f (tadpoleIncl hL₁ hL₂) φD).symm
    have h := congrArg (tadpoleIncl hL₁ hL₂) (hπ_eq.trans hπψ.symm)
    rw [tadpoleIncl_retract, tadpoleIncl_retract] at h
    have hI1 := tadpoleTotalIntegral_sub_smul_constOne hL₁ hL₂ ψ'
      (tadpoleTailLeftTrace hL₁ hL₂ ψ')
    have hI2 := tadpoleTotalIntegral_sub_smul_constOne hL₁ hL₂ ψ
      (tadpoleTailLeftTrace hL₁ hL₂ ψ)
    have hI := hI1.symm.trans ((congrArg (tadpoleTotalIntegral hL₁ hL₂) h).trans hI2)
    rw [hmean', hmean_ψ, zero_sub, zero_sub, neg_inj] at hI
    have htr_eq : tadpoleTailLeftTrace hL₁ hL₂ ψ' = tadpoleTailLeftTrace hL₁ hL₂ ψ :=
      mul_right_cancel₀ hLsum hI
    rw [htr_eq] at h
    exact sub_left_inj.mp h

/-- Pure-Neumann two-edge tadpole solvability: for any `k₁ ≠ 0` and `k₂ ≠ 0`, the pure-Neumann
problem admits a weak solution iff `f (tadpoleConstOneState hL₁ hL₂) = 0`, in which case there is
a unique zero-mean weak solution. -/
theorem existsUnique_tadpoleNeumann_zeroMean {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (f : StrongDual ℝ (TadpoleH1 hL₁ hL₂)) :
    ((∃ ψ : TadpoleH1 hL₁ hL₂,
        ∀ φ : TadpoleH1 hL₁ hL₂, tadpoleNeumannFormConst hL₁ hL₂ k₁ k₂ ψ φ = f φ) ↔
      f (tadpoleConstOneState hL₁ hL₂) = 0) ∧
    (f (tadpoleConstOneState hL₁ hL₂) = 0 →
      ∃! ψ : TadpoleH1 hL₁ hL₂, tadpoleTotalIntegral hL₁ hL₂ ψ = 0 ∧
        ∀ φ : TadpoleH1 hL₁ hL₂, tadpoleNeumannFormConst hL₁ hL₂ k₁ k₂ ψ φ = f φ) := by
  refine ⟨⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun hf0 ↦
    let ⟨ψ, ⟨_, hsol⟩, _⟩ := tadpoleNeumann_zeroMean_unique hL₁ hL₂ hk₁ hk₂ f hf0
    ⟨ψ, hsol⟩⟩, tadpoleNeumann_zeroMean_unique hL₁ hL₂ hk₁ hk₂ f⟩
  rw [← hψ (tadpoleConstOneState hL₁ hL₂), tadpoleNeumannFormConst_apply]
  simp only [tadpoleConstOneState_coe_fst, tadpoleConstOneState_coe_snd, edgeDerivL2_const,
    inner_zero_right, mul_zero, add_zero]

end Papers.arxiv_2407_06661
