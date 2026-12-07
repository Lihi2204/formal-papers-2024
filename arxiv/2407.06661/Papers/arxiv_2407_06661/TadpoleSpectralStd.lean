module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v2), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06661.IntervalLifts
public import Papers.arxiv_2407_06661.TadpoleSpectralOp

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Standard Spectral Representation for Two-Phase Tadpole Networks (Section 7.1)

Formalization of Section 7.1 (`\eqref{condis_tad1}`, Proposition 7.3 `\label{base_tad}`) of
Ammari--Bonnetier--Duca (`arXiv:2407.06661v2`) under standard Lean axioms, building on the
operators and antisymmetric eigenpairs in `Papers.arxiv_2407_06661.TadpoleSpectralOp`.

## Formalization Notes

* In Section 7.1 (`arXiv:2407.06661v2`, L1443--1445 and Proposition 7.3 `\label{base_tad}`),
  the symmetric spectral characterization retains only positive eigenvalues `θ_j > 0` solving
  `2 tan(√θ L₁/2) + √|k⁻| coth((√θ/√|k⁻|) L₂) = 0`. For every `L₁ > 0`, `L₂ > 0`, and `k⁻ < 0`,
  `tadpoleStdOperator` also possesses infinitely many negative symmetric eigenvalues `θ = -κ² < 0`
  solving `√|k⁻| cot((κ/√|k⁻|) L₂) = 2 tanh(κ L₁/2)`, each orthogonal to all `λ > 0`
  eigenfunctions, so the positive-only eigenfunctions are incomplete in `L²(𝒯)`. Including the
  negative symmetric branch restores a complete orthonormal eigenbasis of `L²(𝒯)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 7. Section 7.1: Symmetric positive eigenpairs (`θ > 0`, L1431--1445) -/

/-- Positive-branch symmetric dispersion equation (`L1443`):
`2 tan(ω L₁ / 2) + √(-kMinus) coth((ω / √(-kMinus)) L₂) = 0`. -/
def tadpoleSymPosDispersion (L₁ L₂ kMinus ω : ℝ) : Prop :=
  2 * Real.tan (ω * L₁ / 2) +
    Real.sqrt (-kMinus) *
      (Real.cosh ((ω / Real.sqrt (-kMinus)) * L₂) /
        Real.sinh ((ω / Real.sqrt (-kMinus)) * L₂)) = 0

theorem tadpoleSymPosDispersion_def (L₁ L₂ kMinus ω : ℝ) :
    tadpoleSymPosDispersion L₁ L₂ kMinus ω ↔
      2 * Real.tan (ω * L₁ / 2) +
        Real.sqrt (-kMinus) *
          (Real.cosh ((ω / Real.sqrt (-kMinus)) * L₂) /
            Real.sinh ((ω / Real.sqrt (-kMinus)) * L₂)) = 0 := Iff.rfl

/-- Canonical positive-branch symmetric `H²` profile (`L1445`):
`(cos(ω (x - L₁/2)), (cos(ω L₁/2) / sinh((ω / √(-kMinus)) L₂)) * sinh((ω / √(-kMinus)) x))`. -/
def tadpoleSymPosMode {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus ω : ℝ) :
    TadpoleH2Hat L₁ L₂ :=
  (w22CosSub hL₁ ω (L₁ / 2),
   (Real.cos (ω * L₁ / 2) / Real.sinh ((ω / Real.sqrt (-kMinus)) * L₂)) •
     w22Sinh hL₂ (ω / Real.sqrt (-kMinus)))

theorem tadpoleSymPosMode_def {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus ω : ℝ) :
    tadpoleSymPosMode hL₁ hL₂ kMinus ω =
      (w22CosSub hL₁ ω (L₁ / 2),
       (Real.cos (ω * L₁ / 2) / Real.sinh ((ω / Real.sqrt (-kMinus)) * L₂)) •
         w22Sinh hL₂ (ω / Real.sqrt (-kMinus))) := (rfl)

private lemma w22CosSub_half_reflect {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeReflectL2 L (edgeValueL2 L (edgeH2ToH1 L (w22CosSub hL ω (L / 2)))) =
      edgeValueL2 L (edgeH2ToH1 L (w22CosSub hL ω (L / 2))) := by
  rw [edgeH2ToH1_w22CosSub]; apply Lp.ext
  have hmp : MeasurePreserving (fun x : ℝ ↦ L - x)
      (volume.restrict (Ioo 0 L)) (volume.restrict (Ioo 0 L)) := by
    have h := ((volume : Measure ℝ).measurePreserving_sub_left L).restrict_preimage
      (measurableSet_Ioo (a := 0) (b := L))
    rwa [preimage_const_sub_Ioo, sub_zero, sub_self] at h
  filter_upwards [edgeReflectL2_ae L (edgeValueL2 L (w1pCosSub hL ω (L / 2))),
    hmp.quasiMeasurePreserving.ae_eq_comp (edgeValueL2_w1pCosSub_ae hL ω (L / 2)),
    edgeValueL2_w1pCosSub_ae hL ω (L / 2)] with x h1 h2 h3
  have h2' : (edgeValueL2 L (w1pCosSub hL ω (L / 2)) : ℝ → ℝ) (L - x) =
      Real.cos (ω * (L - x - L / 2)) := h2
  rw [h1, h2', h3, show ω * (L - x - L / 2) = -(ω * (x - L / 2)) by ring, Real.cos_neg]

private lemma w22CosSub_half_ne_zero {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeValueL2 L (edgeH2ToH1 L (w22CosSub hL ω (L / 2))) ≠ 0 := by
  intro h0
  have h1 : edgeH2ToH1 L (w22CosSub hL ω (L / 2)) = 0 :=
    ext_edgeValueL2 (h0.trans (map_zero _).symm)
  have hrep := congrArg (fun u : EdgeH1 L ↦ edgeRepC0 hL u ⟨L / 2, by constructor <;> linarith⟩) h1
  rw [edgeH2ToH1_w22CosSub, edgeRepC0_w1pCosSub, map_zero, ContinuousMap.zero_apply] at hrep
  simp at hrep

/-- Forward direction for positive symmetric eigenpairs (`L1443--1445`): every `ω > 0` with
`cos(ω L₁ / 2) ≠ 0` solving `tadpoleSymPosDispersion` gives a nonzero symmetric eigenpair
`(ω², tadpoleH2HatToL2 (tadpoleSymPosMode ...))` of `tadpoleStdOperator`. -/
theorem tadpoleSymPosMode_eigenpair {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus ω : ℝ} (hkM : kMinus < 0) (hω : 0 < ω) (hcos : Real.cos (ω * L₁ / 2) ≠ 0)
    (hdisp : tadpoleSymPosDispersion L₁ L₂ kMinus ω) :
    let ψ : TadpoleL2 L₁ L₂ := tadpoleH2HatToL2 L₁ L₂ (tadpoleSymPosMode hL₁ hL₂ kMinus ω)
    ∃ hmem : ψ ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain,
      ψ ≠ 0 ∧ tadpoleReflectL2 L₁ L₂ ψ = ψ ∧
      tadpoleStdOperator hL₁ hL₂ kMinus ⟨ψ, hmem⟩ = (ω ^ 2) • ψ := by
  let s : ℝ := Real.sqrt (-kMinus)
  have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  have hs_sq : s ^ 2 = -kMinus := Real.sq_sqrt (neg_pos.mpr hkM).le
  let α : ℝ := ω / s
  have hα : 0 < α := div_pos hω hs
  have hsh : Real.sinh (α * L₂) ≠ 0 := Real.sinh_ne_zero.mpr (mul_pos hα hL₂).ne'
  let U : TadpoleH2Hat L₁ L₂ := tadpoleSymPosMode hL₁ hL₂ kMinus ω
  have hhalf : L₁ - L₁ / 2 = L₁ / 2 := by ring
  have hmul : ω * (L₁ / 2) = ω * L₁ / 2 := by ring
  have hH10 : tadpoleH2HatToH1Hat L₁ L₂ U ∈ tadpoleH10Submodule hL₁ hL₂ := by
    refine mem_tadpoleH10Submodule_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [tadpoleH2HatToH1Hat_snd]
      change edgeTrace0 hL₂ (edgeH2ToH1 L₂
        ((Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) • w22Sinh hL₂ α)) = 0
      rw [map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTrace0_w1pSinh, smul_zero]
    · rw [tadpoleH2HatToH1Hat_fst]
      change edgeTrace0 hL₁ (edgeH2ToH1 L₁ (w22CosSub hL₁ ω (L₁ / 2))) =
        edgeTraceL hL₁ (edgeH2ToH1 L₁ (w22CosSub hL₁ ω (L₁ / 2)))
      rw [edgeH2ToH1_w22CosSub, edgeTrace0_w1pCosSub, edgeTraceL_w1pCosSub, hhalf]
    · rw [tadpoleH2HatToH1Hat_fst, tadpoleH2HatToH1Hat_snd]
      change edgeTraceL hL₁ (edgeH2ToH1 L₁ (w22CosSub hL₁ ω (L₁ / 2))) =
        edgeTraceL hL₂ (edgeH2ToH1 L₂
          ((Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) • w22Sinh hL₂ α))
      rw [edgeH2ToH1_w22CosSub, edgeTraceL_w1pCosSub, hhalf, hmul,
        map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTraceL_w1pSinh, smul_eq_mul]
      exact (div_mul_cancel₀ _ hsh).symm
  have hflux : edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
      kMinus * edgeH2DerivTraceL hL₂ U.2 = 0 := by
    change edgeH2DerivTrace0 hL₁ (w22CosSub hL₁ ω (L₁ / 2)) -
      edgeH2DerivTraceL hL₁ (w22CosSub hL₁ ω (L₁ / 2)) -
      kMinus * edgeH2DerivTraceL hL₂
        ((Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) • w22Sinh hL₂ α) = 0
    rw [edgeH2DerivTrace0_w22CosSub, edgeH2DerivTraceL_w22CosSub, hhalf, hmul,
      map_smul, edgeH2DerivTraceL_w22Sinh, smul_eq_mul]
    rw [tadpoleSymPosDispersion_def, Real.tan_eq_sin_div_cos] at hdisp
    have hdisp' : 2 * (Real.sin (ω * L₁ / 2) / Real.cos (ω * L₁ / 2)) +
        s * (Real.cosh (α * L₂) / Real.sinh (α * L₂)) = 0 := hdisp
    have h1 : 2 * Real.sin (ω * L₁ / 2) * Real.sinh (α * L₂) +
        s * Real.cos (ω * L₁ / 2) * Real.cosh (α * L₂) = 0 := by
      have hmul' := congrArg (· * (Real.cos (ω * L₁ / 2) * Real.sinh (α * L₂))) hdisp'
      simp only [zero_mul] at hmul'
      field_simp [hcos, hsh] at hmul'
      linarith
    have hks : -kMinus * α = s * ω := by dsimp [α]; field_simp [hs.ne']; linarith [hs_sq]
    have hgoal : (2 * Real.sin (ω * L₁ / 2) * ω +
        (-kMinus * α) * (Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) * Real.cosh (α * L₂)) *
        Real.sinh (α * L₂) = 0 := by
      rw [hks]
      calc (2 * Real.sin (ω * L₁ / 2) * ω +
              s * ω * (Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) * Real.cosh (α * L₂)) *
            Real.sinh (α * L₂)
          = ω * (2 * Real.sin (ω * L₁ / 2) * Real.sinh (α * L₂) +
              s * Real.cos (ω * L₁ / 2) * Real.cosh (α * L₂)) := by
            field_simp [hsh]
        _ = 0 := by rw [h1, mul_zero]
    have hgoal' : 2 * Real.sin (ω * L₁ / 2) * ω +
        (-kMinus * α) * (Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) * Real.cosh (α * L₂) = 0 :=
      (mul_eq_zero.mp hgoal).resolve_right hsh
    linarith
  have hmem : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain :=
    (tadpoleStdOperator_domain hL₁ hL₂ kMinus).symm ▸
      tadpoleH2HatToL2_mem_tadpoleOperatorDomainSubmodule hH10 hflux
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro h0
    exact w22CosSub_half_ne_zero hL₁ ω (by
      simpa [U, tadpoleSymPosMode_def] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) h0)
  · exact tadpoleL2_ext (by simpa [U, tadpoleSymPosMode_def] using w22CosSub_half_reflect hL₁ ω)
      (by simp)
  · refine tadpoleL2_ext ?_ ?_
    · rw [tadpoleStdOperator_apply_of_lift_fst, WithLp.smul_fst, tadpoleH2HatToL2_fst]
      change -(edgeSecondDerivL2 L₁ (w22CosSub hL₁ ω (L₁ / 2))) =
        ω ^ 2 • edgeValueL2 L₁ (edgeH2ToH1 L₁ (w22CosSub hL₁ ω (L₁ / 2)))
      rw [edgeSecondDerivL2_w22CosSub, edgeH2ToH1_w22CosSub, neg_smul, neg_neg]
    · rw [tadpoleStdOperator_apply_of_lift_snd, WithLp.smul_snd, tadpoleH2HatToL2_snd]
      change -(kMinus • edgeSecondDerivL2 L₂
        ((Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) • w22Sinh hL₂ α)) =
        ω ^ 2 • edgeValueL2 L₂ (edgeH2ToH1 L₂
          ((Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) • w22Sinh hL₂ α))
      rw [map_smul, edgeSecondDerivL2_w22Sinh, map_smul, map_smul, edgeH2ToH1_w22Sinh,
        smul_smul, smul_smul, ← neg_smul, smul_smul]
      congr 1
      have hα2 : -kMinus * α ^ 2 = ω ^ 2 := by dsimp [α]; field_simp [hs.ne']; exact hs_sq.symm
      linear_combination (Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) * hα2

private lemma sym_w22CosSub_of_ode {L : ℝ} (hL : 0 < L) {ω : ℝ} (hω : ω ≠ 0) {U : EdgeH2 L}
    (hode : edgeSecondDerivL2 L U = -(ω ^ 2) • edgeValueL2 L (edgeH2ToH1 L U))
    (hsym : edgeReflectH1 L (edgeH2ToH1 L U) = edgeH2ToH1 L U) :
    ∃ β : ℝ, U = β • w22CosSub hL ω (L / 2) := by
  let a := edgeH2DerivTrace0 hL U
  let b := edgeTrace0 hL (edgeH2ToH1 L U)
  have hrep := eq_smul_w22Sin_add_smul_w22CosSub hL hω hode
  have htrL : edgeTraceL hL (edgeH2ToH1 L U) = b := by
    have := congrArg (edgeTrace0 hL) hsym; rwa [edgeTrace0_edgeReflectH1] at this
  obtain ⟨RU, hRU1, -, -, hRUdL⟩ := exists_edgeH2_reflect hL U
  have hRU_eq : RU = U := edgeH2ToH1_injective L (hRU1.trans hsym)
  have hdL : edgeH2DerivTraceL hL U = -a := by rwa [hRU_eq] at hRUdL
  have h1 : (a / ω) * Real.sin (ω * L) + b * Real.cos (ω * L) = b := by
    have h := congrArg (fun V ↦ edgeTraceL hL (edgeH2ToH1 L V)) hrep
    rw [map_add, map_smul, map_smul, map_add, edgeH2ToH1_w22Sin, edgeH2ToH1_w22CosSub,
      map_smul (edgeTraceL hL), map_smul (edgeTraceL hL), edgeTraceL_w1pSin,
      edgeTraceL_w1pCosSub, sub_zero, smul_eq_mul, smul_eq_mul, htrL] at h
    exact h.symm
  have h2 : a * Real.cos (ω * L) - b * ω * Real.sin (ω * L) = -a := by
    have h := congrArg (edgeH2DerivTraceL hL) hrep
    rw [map_add, map_smul, map_smul, edgeH2DerivTraceL_w22Sin, edgeH2DerivTraceL_w22CosSub,
      sub_zero, smul_eq_mul, smul_eq_mul, hdL] at h
    change -a = (a / ω) * (ω * Real.cos (ω * L)) + b * -(ω * Real.sin (ω * L)) at h
    rw [← mul_assoc (a / ω) ω, div_mul_cancel₀ _ hω] at h
    linarith
  let β : ℝ := b * Real.cos (ω * (L / 2)) + (a / ω) * Real.sin (ω * (L / 2))
  have h2a : ω * L = 2 * (ω * (L / 2)) := by ring
  have hcos2 := Real.cos_two_mul (ω * (L / 2))
  have hsin2 := Real.sin_two_mul (ω * (L / 2))
  have hsq := Real.sin_sq_add_cos_sq (ω * (L / 2))
  rw [← h2a] at hcos2 hsin2
  refine ⟨β, sub_eq_zero.mp (eq_zero_of_edgeSecondDerivL2_eq_smul_of_traces_eq_zero (c₀ := -(ω ^ 2))
    hL ?_ ?_ ?_)⟩
  · rw [map_sub, map_smul, hode, edgeSecondDerivL2_w22CosSub, map_sub, map_smul,
      edgeH2ToH1_w22CosSub, map_sub, map_smul, smul_sub, smul_comm _ (-(ω ^ 2))]
  · rw [map_sub, map_smul, edgeH2ToH1_w22CosSub, map_sub, map_smul, edgeTrace0_w1pCosSub,
      smul_eq_mul]
    change b - β * Real.cos (ω * (L / 2)) = 0
    dsimp [β]; linear_combination -1 / 2 * h1 + b / 2 * hcos2 + a / (2 * ω) * hsin2
  · rw [map_sub, map_smul, edgeH2DerivTrace0_w22CosSub, smul_eq_mul]
    change a - β * (ω * Real.sin (ω * (L / 2))) = 0
    dsimp [β]
    have hω_cancel :
        a / ω * Real.sin (ω * (L / 2)) * (ω * Real.sin (ω * (L / 2))) =
          a * Real.sin (ω * (L / 2)) ^ 2 := by
      field_simp [hω]
    rw [add_mul, hω_cancel]
    linear_combination 1 / 2 * h2 - a / 2 * hcos2 + b * ω / 2 * hsin2 - a * hsq

/-- **Exact classification of positive symmetric eigenfunctions** (`θ > 0`, L1431--1445): every
nonzero symmetric eigenfunction of `tadpoleStdOperator` with `lam > 0` has `ω = √lam`,
`cos(ω L₁ / 2) ≠ 0`, satisfies `tadpoleSymPosDispersion`, and is a nonzero scalar multiple of
`tadpoleSymPosMode`. -/
theorem tadpoleStdOperator_sym_pos_eigenpair {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus lam : ℝ} (hkM : kMinus < 0) (hlam : 0 < lam)
    (ψ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain) (hψ : (ψ : TadpoleL2 L₁ L₂) ≠ 0)
    (hsym : tadpoleReflectL2 L₁ L₂ ψ.1 = ψ.1)
    (heig : tadpoleStdOperator hL₁ hL₂ kMinus ψ = lam • (ψ : TadpoleL2 L₁ L₂)) :
    let ω : ℝ := Real.sqrt lam
    Real.cos (ω * L₁ / 2) ≠ 0 ∧ tadpoleSymPosDispersion L₁ L₂ kMinus ω ∧
      ∃ c : ℝ, c ≠ 0 ∧
        (ψ : TadpoleL2 L₁ L₂) =
          c • tadpoleH2HatToL2 L₁ L₂ (tadpoleSymPosMode hL₁ hL₂ kMinus ω) := by
  let ω : ℝ := Real.sqrt lam
  have hω : 0 < ω := Real.sqrt_pos.mpr hlam
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  let s : ℝ := Real.sqrt (-kMinus)
  have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  have hs_sq : s ^ 2 = -kMinus := Real.sq_sqrt (neg_pos.mpr hkM).le
  let α : ℝ := ω / s
  have hα : 0 < α := div_pos hω hs
  have hsh : Real.sinh (α * L₂) ≠ 0 := Real.sinh_ne_zero.mpr (mul_pos hα hL₂).ne'
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  let U := tadpoleOperatorLift ψ'
  have hU_L2 : tadpoleH2HatToL2 L₁ L₂ U = ψ.1 := tadpoleH2HatToL2_tadpoleOperatorLift ψ'
  have hmemU : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain :=
    (tadpoleStdOperator_domain hL₁ hL₂ kMinus).symm ▸ (hU_L2.symm ▸ ψ'.2)
  have hdom : ψ = ⟨tadpoleH2HatToL2 L₁ L₂ U, hmemU⟩ := Subtype.ext hU_L2.symm
  have heigU : tadpoleStdOperator hL₁ hL₂ kMinus ⟨tadpoleH2HatToL2 L₁ L₂ U, hmemU⟩ =
      lam • tadpoleH2HatToL2 L₁ L₂ U := by rw [← hdom, heig, hU_L2]
  have hode1 : edgeSecondDerivL2 L₁ U.1 = -(ω ^ 2) • edgeValueL2 L₁ (edgeH2ToH1 L₁ U.1) := by
    have hf := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) heigU
    rw [tadpoleStdOperator_apply_of_lift_fst, WithLp.smul_fst, tadpoleH2HatToL2_fst, ← hω_sq] at hf
    simpa [neg_smul] using congrArg Neg.neg hf
  have hode2 : edgeSecondDerivL2 L₂ U.2 = (α ^ 2) • edgeValueL2 L₂ (edgeH2ToH1 L₂ U.2) := by
    have h2 := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) heigU
    rw [tadpoleStdOperator_apply_of_lift_snd, WithLp.smul_snd, tadpoleH2HatToL2_snd,
      ← hω_sq, ← smul_neg] at h2
    have h2' := congrArg ((-kMinus)⁻¹ • ·) h2
    rw [smul_smul, show (-kMinus)⁻¹ * kMinus = -1 by field_simp [hkM.ne], neg_one_smul, neg_neg,
      smul_smul] at h2'
    rw [h2']; congr 1; dsimp [α]; field_simp [hs.ne', hkM.ne]; rw [hs_sq]; ring
  have hsym1 : edgeReflectH1 L₁ (edgeH2ToH1 L₁ U.1) = edgeH2ToH1 L₁ U.1 := by
    apply ext_edgeValueL2
    rw [edgeValueL2_edgeReflectH1, ← tadpoleH2HatToL2_fst L₁ L₂ U, hU_L2]
    simpa [tadpoleReflectL2_fst] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) hsym
  obtain ⟨β₁, hU1⟩ := sym_w22CosSub_of_ode hL₁ hω.ne' hode1 hsym1
  obtain ⟨h20, _, h12⟩ := mem_tadpoleH10Submodule_iff.mp (tadpoleOperatorLift_mem_tadpoleH10 ψ')
  rw [tadpoleH2HatToH1Hat_snd] at h20
  rw [tadpoleH2HatToH1Hat_fst, tadpoleH2HatToH1Hat_snd] at h12
  change edgeTrace0 hL₂ (edgeH2ToH1 L₂ U.2) = 0 at h20
  change edgeTraceL hL₁ (edgeH2ToH1 L₁ U.1) = edgeTraceL hL₂ (edgeH2ToH1 L₂ U.2) at h12
  have hU2 : U.2 = (edgeH2DerivTrace0 hL₂ U.2 / α) • w22Sinh hL₂ α := by
    have h := eq_smul_w22Sinh_add_smul_w22CoshSub hL₂ hα.ne' hode2
    rwa [h20, zero_smul, add_zero] at h
  set β₂ : ℝ := edgeH2DerivTrace0 hL₂ U.2 / α
  have hhalf : L₁ - L₁ / 2 = L₁ / 2 := by ring
  have hmul : ω * (L₁ / 2) = ω * L₁ / 2 := by ring
  have hcont : β₁ * Real.cos (ω * L₁ / 2) = β₂ * Real.sinh (α * L₂) := by
    rw [hU1, hU2, map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22CosSub,
      edgeH2ToH1_w22Sinh, edgeTraceL_w1pCosSub, edgeTraceL_w1pSinh, hhalf, hmul,
      smul_eq_mul, smul_eq_mul] at h12
    exact h12
  have hflux : 2 * β₁ * ω * Real.sin (ω * L₁ / 2) - kMinus * β₂ * α * Real.cosh (α * L₂) = 0 := by
    have hf : edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
        kMinus * edgeH2DerivTraceL hL₂ U.2 = 0 := tadpoleOperatorLift_kirchhoff ψ'
    rw [hU1, hU2, map_smul, map_smul, map_smul, edgeH2DerivTrace0_w22CosSub,
      edgeH2DerivTraceL_w22CosSub, edgeH2DerivTraceL_w22Sinh, hhalf, hmul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at hf
    linarith
  have hcos_ne : Real.cos (ω * L₁ / 2) ≠ 0 := by
    intro hcos0
    have hβ₂ : β₂ = 0 :=
      (mul_eq_zero.mp (by rw [hcos0, mul_zero] at hcont; exact hcont.symm)).resolve_right hsh
    rw [hβ₂, mul_zero, zero_mul, zero_mul, sub_zero] at hflux
    have hsin_ne : Real.sin (ω * L₁ / 2) ≠ 0 := by
      intro hsin0
      have hsc := Real.sin_sq_add_cos_sq (ω * L₁ / 2)
      rw [hsin0, hcos0] at hsc; norm_num at hsc
    have hβ₁ : β₁ = 0 := by
      have h0 : (2 * ω * Real.sin (ω * L₁ / 2)) * β₁ = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero hω.ne') hsin_ne)
    exact hψ (by rw [← hU_L2]; exact tadpoleL2_ext (by simp [hU1, hβ₁]) (by simp [hU2, hβ₂]))
  have hβ₁_ne : β₁ ≠ 0 := by
    intro h0
    have hβ₂ : β₂ = 0 :=
      (mul_eq_zero.mp (by rw [h0, zero_mul] at hcont; exact hcont.symm)).resolve_right hsh
    exact hψ (by rw [← hU_L2]; exact tadpoleL2_ext (by simp [hU1, h0]) (by simp [hU2, hβ₂]))
  have hβ₂_eq : β₂ = β₁ * (Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) := by
    field_simp [hsh]; linarith
  have hdisp : tadpoleSymPosDispersion L₁ L₂ kMinus ω := by
    rw [tadpoleSymPosDispersion_def, Real.tan_eq_sin_div_cos]
    have hks : -kMinus * α = s * ω := by dsimp [α]; field_simp [hs.ne']; linarith [hs_sq]
    have h1 : β₁ * ω * (2 * Real.sin (ω * L₁ / 2) +
        s * (Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) * Real.cosh (α * L₂)) = 0 := by
      rw [hβ₂_eq] at hflux
      have h2 : -kMinus * (β₁ * (Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂))) * α *
          Real.cosh (α * L₂) =
          β₁ * (s * ω) * (Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) * Real.cosh (α * L₂) := by
        linear_combination β₁ * (Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) *
          Real.cosh (α * L₂) * hks
      linarith
    have h2 : 2 * Real.sin (ω * L₁ / 2) +
        s * (Real.cos (ω * L₁ / 2) / Real.sinh (α * L₂)) * Real.cosh (α * L₂) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hβ₁_ne hω.ne')
    change 2 * (Real.sin (ω * L₁ / 2) / Real.cos (ω * L₁ / 2)) +
      s * (Real.cosh (α * L₂) / Real.sinh (α * L₂)) = 0
    field_simp [hcos_ne, hsh] at h2 ⊢; linarith
  refine ⟨hcos_ne, hdisp, β₁, hβ₁_ne, ?_⟩
  rw [← hU_L2]
  refine tadpoleL2_ext ?_ ?_
  · rw [WithLp.smul_fst, tadpoleH2HatToL2_fst, tadpoleH2HatToL2_fst, hU1]
    simp [tadpoleSymPosMode_def, ω]
  · rw [WithLp.smul_snd, tadpoleH2HatToL2_snd, tadpoleH2HatToL2_snd, hU2, hβ₂_eq]
    simp [tadpoleSymPosMode_def, smul_smul, α, s, ω]

private lemma coth_le_one_add_inv {y : ℝ} (hy : 0 < y) :
    Real.cosh y / Real.sinh y ≤ 1 + 1 / y := by
  have h2y : 0 < Real.exp (2 * y) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hlin : 2 * y ≤ Real.exp (2 * y) - 1 := by linarith [Real.add_one_le_exp (2 * y)]
  have hEq : Real.cosh y / Real.sinh y = 1 + 2 / (Real.exp (2 * y) - 1) := by
    have h2 : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [Real.cosh_eq, Real.sinh_eq, h2, Real.exp_neg]
    have hexp : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
    have hsub : Real.exp y ^ 2 - 1 ≠ 0 := by rw [← h2]; exact h2y.ne'
    field_simp [hexp, hsub]; ring
  rw [hEq, add_le_add_iff_left]
  rw [div_le_div_iff₀ h2y hy]; linarith

private lemma cot_ge_inv_two_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi / 3) :
    1 / (2 * δ) ≤ Real.cos δ / Real.sin δ := by
  have hlt : δ < Real.pi := lt_of_le_of_lt hδ (by linarith [Real.pi_pos])
  have hcos : 1 / 2 ≤ Real.cos δ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hδ0.le, hlt.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hδ
  calc 1 / (2 * δ) = (1 / 2 : ℝ) / δ := by ring
    _ ≤ Real.cos δ / Real.sin δ :=
      div_le_div₀ (by positivity) hcos (Real.sin_pos_of_pos_of_lt_pi hδ0 hlt) (Real.sin_le hδ0.le)

/-- **Existence of infinitely many positive symmetric eigenvalues**: for every `m : ℕ`, there exists
`ω > 0` with `ω * L₁ / 2 ∈ ((m + 1/2) π, (m + 1) π)` solving `tadpoleSymPosDispersion`, yielding
a strictly increasing sequence of positive symmetric eigenvalues `θ_m = ω_m²`. -/
theorem exists_infinite_sym_pos_eigenvalues_tadpoleStdOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {kMinus : ℝ} (hkM : kMinus < 0) :
    ∃ (ω : ℕ → ℝ) (ψ : ℕ → (tadpoleStdOperator hL₁ hL₂ kMinus).domain), ∀ m : ℕ,
      ω m * L₁ / 2 ∈ Ioo (((m : ℝ) + 1 / 2) * Real.pi) (((m + 1 : ℕ) : ℝ) * Real.pi) ∧
      0 < ω m ∧ ω m < ω (m + 1) ∧ Real.cos (ω m * L₁ / 2) ≠ 0 ∧
      tadpoleSymPosDispersion L₁ L₂ kMinus (ω m) ∧
      (ψ m : TadpoleL2 L₁ L₂) ≠ 0 ∧
      tadpoleReflectL2 L₁ L₂ (ψ m : TadpoleL2 L₁ L₂) = (ψ m : TadpoleL2 L₁ L₂) ∧
      tadpoleStdOperator hL₁ hL₂ kMinus (ψ m) = (ω m ^ 2) • (ψ m : TadpoleL2 L₁ L₂) := by
  let s : ℝ := Real.sqrt (-kMinus)
  have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  let σ : ℝ := 2 * L₂ / (s * L₁)
  have hσ : 0 < σ := by positivity
  have hroot : ∀ m : ℕ, ∃ u ∈ Ioo (((m : ℝ) + 1 / 2) * Real.pi) (((m + 1 : ℕ) : ℝ) * Real.pi),
      Real.cos u ≠ 0 ∧ 2 * Real.tan u + s * (Real.cosh (σ * u) / Real.sinh (σ * u)) = 0 := by
    intro m
    let a : ℝ := ((m : ℝ) + 1 / 2) * Real.pi
    let b : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi
    have ha_pos : 0 < a := mul_pos (by positivity) Real.pi_pos
    let B : ℝ := s * (1 + 1 / (σ * a))
    have hB_pos : 0 < B := by positivity
    let δ : ℝ := min (Real.pi / 4) (1 / (2 * B))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_le4 : δ ≤ Real.pi / 4 := min_le_left _ _
    have hδ_leB : δ ≤ 1 / (2 * B) := min_le_right _ _
    let uL : ℝ := a + δ
    have huL_lt_b : uL < b := by dsimp [uL, a, b]; push_cast; linarith [Real.pi_pos]
    let f : ℝ → ℝ := fun u ↦ 2 * Real.tan u + s * (Real.cosh (σ * u) / Real.sinh (σ * u))
    have hcos_Icc : ∀ u ∈ Icc uL b, Real.cos u ≠ 0 := fun u hu ↦ by
      set t : ℝ := u - a
      have ht0 : 0 < t := by dsimp [t]; linarith [hu.1]
      have ht_le : t ≤ Real.pi / 2 := by
        dsimp [t, a, b] at hu ⊢; push_cast at hu; linarith [hu.2]
      have hu_eq : u = (m : ℝ) * Real.pi + (Real.pi / 2 + t) := by dsimp [t, a]; ring
      have hcos_shift : Real.cos (Real.pi / 2 + t) = -Real.sin t := by
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      rw [hu_eq, Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, sub_zero,
        hcos_shift]
      exact mul_ne_zero (pow_ne_zero m (by norm_num))
        (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])).ne')
    have hf_cont : ContinuousOn f (Icc uL b) := fun u hu ↦ by
      have htan : ContinuousAt Real.tan u := Real.continuousAt_tan.mpr (hcos_Icc u hu)
      have hσu : σ * u ≠ 0 := (mul_pos hσ (lt_of_lt_of_le (by dsimp [uL]; linarith) hu.1)).ne'
      have hcoth : ContinuousAt (fun x ↦ Real.cosh (σ * x) / Real.sinh (σ * x)) u :=
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt.div
          (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt
          (Real.sinh_ne_zero.mpr hσu)
      exact ((continuousAt_const.mul htan).add (continuousAt_const.mul hcoth)).continuousWithinAt
    have hfuL : f uL < 0 := by
      have htan_eq : Real.tan uL = -(Real.cos δ / Real.sin δ) := by
        have harg : uL = (m : ℝ) * Real.pi + (Real.pi / 2 + δ) := by dsimp [uL, a]; ring
        have hsin_shift : Real.sin (Real.pi / 2 + δ) = Real.cos δ := by
          rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        have hcos_shift : Real.cos (Real.pi / 2 + δ) = -Real.sin δ := by
          rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
        rw [harg, Real.tan_eq_sin_div_cos, Real.sin_add ((m : ℝ) * Real.pi),
          Real.cos_add ((m : ℝ) * Real.pi), Real.sin_nat_mul_pi,
          Real.cos_nat_mul_pi, hsin_shift, hcos_shift]
        simp only [zero_mul, sub_zero, mul_neg, neg_zero, zero_add, div_neg]
        exact congrArg Neg.neg
          (mul_div_mul_left (Real.cos δ) (Real.sin δ) (pow_ne_zero m (by norm_num)))
      have hcot := cot_ge_inv_two_mul hδ_pos (hδ_le4.trans (by linarith [Real.pi_pos]))
      have hB_le : 2 * B ≤ 1 / δ := by
        rw [le_div_iff₀ hδ_pos]
        have h1 : δ * (2 * B) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδ_leB
        linarith
      have hcoth_le : s * (Real.cosh (σ * uL) / Real.sinh (σ * uL)) ≤ B := by
        have h1 := coth_le_one_add_inv (mul_pos hσ (by dsimp [uL]; linarith : 0 < uL))
        have h2 : 1 / (σ * uL) ≤ 1 / (σ * a) :=
          one_div_le_one_div_of_le (mul_pos hσ ha_pos) (by dsimp [uL]; nlinarith)
        dsimp [B]; nlinarith
      dsimp [f]; rw [htan_eq]
      have h2cot : 1 / δ ≤ 2 * (Real.cos δ / Real.sin δ) := by
        have := mul_le_mul_of_nonneg_left hcot zero_le_two
        linarith [show 2 * (1 / (2 * δ)) = 1 / δ by field_simp [hδ_pos.ne']]
      linarith
    have hfb : 0 < f b := by
      dsimp [f, b]
      rw [Real.tan_eq_sin_div_cos, Real.sin_nat_mul_pi, zero_div, mul_zero, zero_add]
      exact mul_pos hs (div_pos (Real.cosh_pos _)
        (Real.sinh_pos_iff.mpr (mul_pos hσ (mul_pos (by positivity) Real.pi_pos))))
    obtain ⟨u, hu_mem, hfu⟩ := intermediate_value_Ioo huL_lt_b.le hf_cont ⟨hfuL, hfb⟩
    have hu_Ioo : u ∈ Ioo a b := ⟨by dsimp [uL] at hu_mem; linarith [hu_mem.1], hu_mem.2⟩
    exact ⟨u, hu_Ioo, hcos_Icc u (Ioo_subset_Icc_self hu_mem), hfu⟩
  let ω : ℕ → ℝ := fun m ↦ 2 * (hroot m).choose / L₁
  have hω_mul : ∀ m, ω m * L₁ / 2 = (hroot m).choose := fun m ↦ by
    dsimp [ω]; field_simp [hL₁.ne']
  have hω_pos : ∀ m, 0 < ω m := fun m ↦ by
    have h1 := (hroot m).choose_spec.1.1
    have hpos : 0 < (hroot m).choose := lt_of_le_of_lt (by positivity) h1
    dsimp [ω]; positivity
  have hdisp : ∀ m, tadpoleSymPosDispersion L₁ L₂ kMinus (ω m) := fun m ↦ by
    rw [tadpoleSymPosDispersion_def, hω_mul m]
    have harg : ω m / s * L₂ = σ * (hroot m).choose := by
      dsimp [ω, σ]; field_simp [hL₁.ne', hs.ne']
    simpa [s, harg] using (hroot m).choose_spec.2.2
  have heig : ∀ m, ∃ hmem : tadpoleH2HatToL2 L₁ L₂ (tadpoleSymPosMode hL₁ hL₂ kMinus (ω m)) ∈
      (tadpoleStdOperator hL₁ hL₂ kMinus).domain,
      tadpoleH2HatToL2 L₁ L₂ (tadpoleSymPosMode hL₁ hL₂ kMinus (ω m)) ≠ 0 ∧
      tadpoleReflectL2 L₁ L₂ (tadpoleH2HatToL2 L₁ L₂ (tadpoleSymPosMode hL₁ hL₂ kMinus (ω m))) =
        tadpoleH2HatToL2 L₁ L₂ (tadpoleSymPosMode hL₁ hL₂ kMinus (ω m)) ∧
      tadpoleStdOperator hL₁ hL₂ kMinus ⟨_, hmem⟩ =
        (ω m ^ 2) • tadpoleH2HatToL2 L₁ L₂ (tadpoleSymPosMode hL₁ hL₂ kMinus (ω m)) := fun m ↦
    tadpoleSymPosMode_eigenpair hL₁ hL₂ hkM (hω_pos m)
      (by rw [hω_mul m]; exact (hroot m).choose_spec.2.1) (hdisp m)
  refine ⟨ω, fun m ↦ ⟨_, (heig m).choose⟩, fun m ↦ ?_⟩
  refine ⟨hω_mul m ▸ (hroot m).choose_spec.1, hω_pos m, ?_,
    hω_mul m ▸ (hroot m).choose_spec.2.1, hdisp m, (heig m).choose_spec⟩
  have h1 := (hroot m).choose_spec.1.2
  have h2 := (hroot (m + 1)).choose_spec.1.1
  have hlt : (hroot m).choose < (hroot (m + 1)).choose := by
    have hgap : ((m + 1 : ℕ) : ℝ) * Real.pi < (((m + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi := by
      have hpos : (0 : ℝ) < (1 / 2) * Real.pi := by positivity
      linarith [show (((m + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi =
        ((m + 1 : ℕ) : ℝ) * Real.pi + (1 / 2) * Real.pi by ring]
    exact lt_trans h1 (lt_trans hgap h2)
  dsimp [ω]; gcongr

/-! ### 8. Section 7.1: Negative symmetric eigenpairs (`θ = -κ² < 0`) -/

/-- Negative-branch symmetric dispersion equation (`θ = -κ² < 0`):
`√(-kMinus) cot((κ / √(-kMinus)) L₂) = 2 tanh(κ L₁ / 2)`. -/
def tadpoleSymNegDispersion (L₁ L₂ kMinus κ : ℝ) : Prop :=
  Real.sqrt (-kMinus) *
      (Real.cos ((κ / Real.sqrt (-kMinus)) * L₂) /
        Real.sin ((κ / Real.sqrt (-kMinus)) * L₂)) =
    2 * Real.tanh (κ * L₁ / 2)

theorem tadpoleSymNegDispersion_def (L₁ L₂ kMinus κ : ℝ) :
    tadpoleSymNegDispersion L₁ L₂ kMinus κ ↔
      Real.sqrt (-kMinus) *
          (Real.cos ((κ / Real.sqrt (-kMinus)) * L₂) /
            Real.sin ((κ / Real.sqrt (-kMinus)) * L₂)) =
        2 * Real.tanh (κ * L₁ / 2) := Iff.rfl

/-- Canonical negative-branch symmetric `H²` profile for `tadpoleStdOperator` (`θ = -κ² < 0`):
`(cosh(κ (x - L₁/2)), (cosh(κ L₁/2) / sin((κ / √(-kMinus)) L₂)) * sin((κ / √(-kMinus)) x))`. -/
def tadpoleStdSymNegMode {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus κ : ℝ) :
    TadpoleH2Hat L₁ L₂ :=
  (w22CoshSub hL₁ κ (L₁ / 2),
   (Real.cosh (κ * L₁ / 2) / Real.sin ((κ / Real.sqrt (-kMinus)) * L₂)) •
     w22Sin hL₂ (κ / Real.sqrt (-kMinus)))

theorem tadpoleStdSymNegMode_def {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (kMinus κ : ℝ) :
    tadpoleStdSymNegMode hL₁ hL₂ kMinus κ =
      (w22CoshSub hL₁ κ (L₁ / 2),
       (Real.cosh (κ * L₁ / 2) / Real.sin ((κ / Real.sqrt (-kMinus)) * L₂)) •
         w22Sin hL₂ (κ / Real.sqrt (-kMinus))) := (rfl)

private lemma w22CoshSub_half_reflect {L : ℝ} (hL : 0 < L) (κ : ℝ) :
    edgeReflectL2 L (edgeValueL2 L (edgeH2ToH1 L (w22CoshSub hL κ (L / 2)))) =
      edgeValueL2 L (edgeH2ToH1 L (w22CoshSub hL κ (L / 2))) := by
  rw [edgeH2ToH1_w22CoshSub]; apply Lp.ext
  have hmp : MeasurePreserving (fun x : ℝ ↦ L - x)
      (volume.restrict (Ioo 0 L)) (volume.restrict (Ioo 0 L)) := by
    have h := ((volume : Measure ℝ).measurePreserving_sub_left L).restrict_preimage
      (measurableSet_Ioo (a := 0) (b := L))
    rwa [preimage_const_sub_Ioo, sub_zero, sub_self] at h
  filter_upwards [edgeReflectL2_ae L (edgeValueL2 L (w1pCoshSub hL κ (L / 2))),
    hmp.quasiMeasurePreserving.ae_eq_comp (edgeValueL2_w1pCoshSub_ae hL κ (L / 2)),
    edgeValueL2_w1pCoshSub_ae hL κ (L / 2)] with x h1 h2 h3
  have h2' : (edgeValueL2 L (w1pCoshSub hL κ (L / 2)) : ℝ → ℝ) (L - x) =
      Real.cosh (κ * (L - x - L / 2)) := h2
  rw [h1, h2', h3, show κ * (L - x - L / 2) = -(κ * (x - L / 2)) by ring, Real.cosh_neg]

private lemma w22CoshSub_half_ne_zero {L : ℝ} (hL : 0 < L) (κ : ℝ) :
    edgeValueL2 L (edgeH2ToH1 L (w22CoshSub hL κ (L / 2))) ≠ 0 := by
  intro h0
  have h1 : edgeH2ToH1 L (w22CoshSub hL κ (L / 2)) = 0 :=
    ext_edgeValueL2 (h0.trans (map_zero _).symm)
  have hrep := congrArg (fun u : EdgeH1 L ↦ edgeRepC0 hL u ⟨L / 2, by constructor <;> linarith⟩) h1
  rw [edgeH2ToH1_w22CoshSub, edgeRepC0_w1pCoshSub, map_zero, ContinuousMap.zero_apply] at hrep
  simp at hrep

/-- Forward direction for negative symmetric eigenpairs (`θ = -κ² < 0`): every `κ : ℝ` with
`sin((κ / √(-kMinus)) L₂) ≠ 0` solving `tadpoleSymNegDispersion` gives a nonzero symmetric
eigenpair `(-κ², tadpoleH2HatToL2 (tadpoleStdSymNegMode ...))` of `tadpoleStdOperator`. -/
theorem tadpoleStdSymNegMode_eigenpair {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus κ : ℝ} (hkM : kMinus < 0)
    (hsin : Real.sin ((κ / Real.sqrt (-kMinus)) * L₂) ≠ 0)
    (hdisp : tadpoleSymNegDispersion L₁ L₂ kMinus κ) :
    let ψ : TadpoleL2 L₁ L₂ := tadpoleH2HatToL2 L₁ L₂ (tadpoleStdSymNegMode hL₁ hL₂ kMinus κ)
    ∃ hmem : ψ ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain,
      ψ ≠ 0 ∧ tadpoleReflectL2 L₁ L₂ ψ = ψ ∧
      tadpoleStdOperator hL₁ hL₂ kMinus ⟨ψ, hmem⟩ = (-(κ ^ 2)) • ψ := by
  let s : ℝ := Real.sqrt (-kMinus)
  have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  have hs_sq : s ^ 2 = -kMinus := Real.sq_sqrt (neg_pos.mpr hkM).le
  let α : ℝ := κ / s
  have hsin' : Real.sin (α * L₂) ≠ 0 := hsin
  let U : TadpoleH2Hat L₁ L₂ := tadpoleStdSymNegMode hL₁ hL₂ kMinus κ
  have hhalf : L₁ - L₁ / 2 = L₁ / 2 := by ring
  have hmul : κ * (L₁ / 2) = κ * L₁ / 2 := by ring
  have hH10 : tadpoleH2HatToH1Hat L₁ L₂ U ∈ tadpoleH10Submodule hL₁ hL₂ := by
    refine mem_tadpoleH10Submodule_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [tadpoleH2HatToH1Hat_snd]
      change edgeTrace0 hL₂ (edgeH2ToH1 L₂
        ((Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) • w22Sin hL₂ α)) = 0
      rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, smul_zero]
    · rw [tadpoleH2HatToH1Hat_fst]
      change edgeTrace0 hL₁ (edgeH2ToH1 L₁ (w22CoshSub hL₁ κ (L₁ / 2))) =
        edgeTraceL hL₁ (edgeH2ToH1 L₁ (w22CoshSub hL₁ κ (L₁ / 2)))
      rw [edgeH2ToH1_w22CoshSub, edgeTrace0_w1pCoshSub, edgeTraceL_w1pCoshSub, hhalf]
    · rw [tadpoleH2HatToH1Hat_fst, tadpoleH2HatToH1Hat_snd]
      change edgeTraceL hL₁ (edgeH2ToH1 L₁ (w22CoshSub hL₁ κ (L₁ / 2))) =
        edgeTraceL hL₂ (edgeH2ToH1 L₂
          ((Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) • w22Sin hL₂ α))
      rw [edgeH2ToH1_w22CoshSub, edgeTraceL_w1pCoshSub, hhalf, hmul,
        map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, smul_eq_mul]
      exact (div_mul_cancel₀ _ hsin').symm
  have hflux : edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
      kMinus * edgeH2DerivTraceL hL₂ U.2 = 0 := by
    change edgeH2DerivTrace0 hL₁ (w22CoshSub hL₁ κ (L₁ / 2)) -
      edgeH2DerivTraceL hL₁ (w22CoshSub hL₁ κ (L₁ / 2)) -
      kMinus * edgeH2DerivTraceL hL₂
        ((Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) • w22Sin hL₂ α) = 0
    rw [edgeH2DerivTrace0_w22CoshSub, edgeH2DerivTraceL_w22CoshSub, hhalf, hmul,
      map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul]
    rw [tadpoleSymNegDispersion_def, Real.tanh_eq_sinh_div_cosh] at hdisp
    have hdisp' : s * (Real.cos (α * L₂) / Real.sin (α * L₂)) =
        2 * (Real.sinh (κ * L₁ / 2) / Real.cosh (κ * L₁ / 2)) := hdisp
    have hcosh_ne : Real.cosh (κ * L₁ / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have h1 : s * Real.cos (α * L₂) * Real.cosh (κ * L₁ / 2) =
        2 * Real.sinh (κ * L₁ / 2) * Real.sin (α * L₂) := by
      have hmul' := congrArg (· * (Real.sin (α * L₂) * Real.cosh (κ * L₁ / 2))) hdisp'
      field_simp [hsin', hcosh_ne] at hmul'
      linarith
    have hks : -kMinus * α = s * κ := by dsimp [α]; field_simp [hs.ne']; rw [hs_sq]; ring
    have hgoal : (-(κ * Real.sinh (κ * L₁ / 2)) - κ * Real.sinh (κ * L₁ / 2) -
        kMinus * ((Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) * (α * Real.cos (α * L₂)))) *
        Real.sin (α * L₂) = 0 := by
      have h2 : (-kMinus * α) * Real.cosh (κ * L₁ / 2) * Real.cos (α * L₂) =
          κ * (s * Real.cos (α * L₂) * Real.cosh (κ * L₁ / 2)) := by
        rw [hks]; ring
      calc (-(κ * Real.sinh (κ * L₁ / 2)) - κ * Real.sinh (κ * L₁ / 2) -
            kMinus * ((Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) * (α * Real.cos (α * L₂)))) *
            Real.sin (α * L₂)
          = -2 * κ * Real.sinh (κ * L₁ / 2) * Real.sin (α * L₂) +
              (-kMinus * α) * Real.cosh (κ * L₁ / 2) * Real.cos (α * L₂) := by
            field_simp [hsin']; ring
        _ = -2 * κ * Real.sinh (κ * L₁ / 2) * Real.sin (α * L₂) +
              κ * (2 * Real.sinh (κ * L₁ / 2) * Real.sin (α * L₂)) := by rw [h2, h1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hgoal).resolve_right hsin'
  have hmem : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain :=
    (tadpoleStdOperator_domain hL₁ hL₂ kMinus).symm ▸
      tadpoleH2HatToL2_mem_tadpoleOperatorDomainSubmodule hH10 hflux
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro h0
    exact w22CoshSub_half_ne_zero hL₁ κ (by
      simpa [U, tadpoleStdSymNegMode_def] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) h0)
  · exact tadpoleL2_ext
      (by simpa [U, tadpoleStdSymNegMode_def] using w22CoshSub_half_reflect hL₁ κ) (by simp)
  · refine tadpoleL2_ext ?_ ?_
    · rw [tadpoleStdOperator_apply_of_lift_fst, WithLp.smul_fst, tadpoleH2HatToL2_fst]
      change -(edgeSecondDerivL2 L₁ (w22CoshSub hL₁ κ (L₁ / 2))) =
        (-(κ ^ 2)) • edgeValueL2 L₁ (edgeH2ToH1 L₁ (w22CoshSub hL₁ κ (L₁ / 2)))
      rw [edgeSecondDerivL2_w22CoshSub, edgeH2ToH1_w22CoshSub, neg_smul]
    · rw [tadpoleStdOperator_apply_of_lift_snd, WithLp.smul_snd, tadpoleH2HatToL2_snd]
      change -(kMinus • edgeSecondDerivL2 L₂
        ((Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) • w22Sin hL₂ α)) =
        (-(κ ^ 2)) • edgeValueL2 L₂ (edgeH2ToH1 L₂
          ((Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) • w22Sin hL₂ α))
      rw [map_smul, edgeSecondDerivL2_w22Sin, map_smul, map_smul, edgeH2ToH1_w22Sin,
        smul_smul, smul_smul, ← neg_smul, smul_smul]
      congr 1
      have hα2 : kMinus * α ^ 2 = -(κ ^ 2) := by
        dsimp [α]; field_simp [hs.ne']; rw [hs_sq]; ring
      linear_combination (Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) * hα2

/-- **Existence of infinitely many negative symmetric eigenvalues**: for every `m : ℕ`, there exists
`κ > 0` with `(κ / √(-kMinus)) * L₂ ∈ (m π, (m + 1/2) π)` solving `tadpoleSymNegDispersion`,
yielding a strictly increasing sequence `κ m` and symmetric eigenfunctions with eigenvalues
`-(κ m ^ 2) < 0`. -/
theorem exists_infinite_sym_neg_eigenvalues_tadpoleStdOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {kMinus : ℝ} (hkM : kMinus < 0) :
    ∃ (κ : ℕ → ℝ) (ψ : ℕ → (tadpoleStdOperator hL₁ hL₂ kMinus).domain), ∀ m : ℕ,
      (κ m / Real.sqrt (-kMinus)) * L₂ ∈
        Ioo ((m : ℝ) * Real.pi) (((m : ℝ) + 1 / 2) * Real.pi) ∧
      0 < κ m ∧ κ m < κ (m + 1) ∧
      Real.sin ((κ m / Real.sqrt (-kMinus)) * L₂) ≠ 0 ∧
      tadpoleSymNegDispersion L₁ L₂ kMinus (κ m) ∧
      (ψ m : TadpoleL2 L₁ L₂) ≠ 0 ∧
      tadpoleReflectL2 L₁ L₂ (ψ m : TadpoleL2 L₁ L₂) = (ψ m : TadpoleL2 L₁ L₂) ∧
      tadpoleStdOperator hL₁ hL₂ kMinus (ψ m) = (-(κ m ^ 2)) • (ψ m : TadpoleL2 L₁ L₂) := by
  let s : ℝ := Real.sqrt (-kMinus)
  have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  let σ : ℝ := s * L₁ / (2 * L₂)
  have hσ : 0 < σ := by positivity
  have htanh_cont : Continuous Real.tanh := by
    have heq : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'
  have hroot : ∀ m : ℕ, ∃ u ∈ Ioo ((m : ℝ) * Real.pi) (((m : ℝ) + 1 / 2) * Real.pi),
      Real.sin u ≠ 0 ∧ s * (Real.cos u / Real.sin u) = 2 * Real.tanh (σ * u) := by
    intro m
    let a : ℝ := (m : ℝ) * Real.pi
    let b : ℝ := ((m : ℝ) + 1 / 2) * Real.pi
    let δ : ℝ := min (Real.pi / 4) (s / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_le4 : δ ≤ Real.pi / 4 := min_le_left _ _
    have hδ_les : δ ≤ s / 4 := min_le_right _ _
    let uL : ℝ := a + δ
    have huL_lt_b : uL < b := by dsimp [uL, a, b]; linarith [Real.pi_pos]
    have hsin_Icc : ∀ u ∈ Icc uL b, Real.sin u ≠ 0 := fun u hu ↦ by
      set t : ℝ := u - a
      have ht0 : 0 < t := by dsimp [t]; linarith [hu.1]
      have ht_le : t ≤ Real.pi / 2 := by dsimp [t, a, b] at hu ⊢; linarith [hu.2]
      have hu_eq : u = (m : ℝ) * Real.pi + t := by dsimp [t, a]; ring
      rw [hu_eq, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_add]
      exact mul_ne_zero (pow_ne_zero m (by norm_num))
        (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])).ne'
    let f : ℝ → ℝ := fun u ↦ s * (Real.cos u / Real.sin u) - 2 * Real.tanh (σ * u)
    have hf_cont : ContinuousOn f (Icc uL b) := fun u hu ↦ by
      have hcot : ContinuousAt (fun x ↦ Real.cos x / Real.sin x) u :=
        Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt (hsin_Icc u hu)
      have ht : ContinuousAt (fun x ↦ Real.tanh (σ * x)) u :=
        (htanh_cont.comp (continuous_const.mul continuous_id)).continuousAt
      exact ((continuousAt_const.mul hcot).sub (continuousAt_const.mul ht)).continuousWithinAt
    have hfuL : 0 < f uL := by
      have hcot_eq : Real.cos uL / Real.sin uL = Real.cos δ / Real.sin δ := by
        have harg : uL = (m : ℝ) * Real.pi + δ := rfl
        rw [harg, Real.cos_add ((m : ℝ) * Real.pi), Real.sin_add ((m : ℝ) * Real.pi),
          Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
        simp only [zero_mul, sub_zero, zero_add]
        exact mul_div_mul_left (Real.cos δ) (Real.sin δ) (pow_ne_zero m (by norm_num))
      have hcot := cot_ge_inv_two_mul hδ_pos (hδ_le4.trans (by linarith [Real.pi_pos]))
      have hs_ge : 2 ≤ s * (Real.cos uL / Real.sin uL) := by
        rw [hcot_eq]
        have h1 : 2 ≤ s / (2 * δ) := by
          rw [le_div_iff₀ (mul_pos two_pos hδ_pos)]
          linarith
        have h2 : s / (2 * δ) ≤ s * (Real.cos δ / Real.sin δ) := by
          rw [show s / (2 * δ) = s * (1 / (2 * δ)) by ring]
          exact mul_le_mul_of_nonneg_left hcot hs.le
        exact h1.trans h2
      have ht_lt : 2 * Real.tanh (σ * uL) < 2 := by
        linarith [Real.tanh_lt_one (σ * uL)]
      dsimp [f]; linarith
    have hfb : f b < 0 := by
      have hcosb : Real.cos b = 0 := by
        have harg : b = (m : ℝ) * Real.pi + Real.pi / 2 := by dsimp [b]; ring
        rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]
        ring
      have hb_pos : 0 < σ * b := by
        have hb0 : 0 < b := mul_pos (by positivity) Real.pi_pos
        exact mul_pos hσ hb0
      have ht_pos : 0 < Real.tanh (σ * b) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hb_pos) (Real.cosh_pos _)
      dsimp [f]; rw [hcosb, zero_div, mul_zero, zero_sub]; linarith
    obtain ⟨u, hu_mem, hfu⟩ := intermediate_value_Ioo' huL_lt_b.le hf_cont ⟨hfb, hfuL⟩
    have hu_Ioo : u ∈ Ioo a b := ⟨by dsimp [uL] at hu_mem; linarith [hu_mem.1], hu_mem.2⟩
    exact ⟨u, hu_Ioo, hsin_Icc u (Ioo_subset_Icc_self hu_mem), sub_eq_zero.mp hfu⟩
  let κ : ℕ → ℝ := fun m ↦ (hroot m).choose * s / L₂
  have hκ_mul : ∀ m, (κ m / s) * L₂ = (hroot m).choose := fun m ↦ by
    dsimp [κ]; field_simp [hs.ne', hL₂.ne']
  have hκ_pos : ∀ m, 0 < κ m := fun m ↦ by
    have h1 := (hroot m).choose_spec.1.1
    have hpos : 0 < (hroot m).choose := lt_of_le_of_lt (by positivity) h1
    dsimp [κ]; positivity
  have hdisp : ∀ m, tadpoleSymNegDispersion L₁ L₂ kMinus (κ m) := fun m ↦ by
    rw [tadpoleSymNegDispersion_def, hκ_mul m]
    have harg : κ m * L₁ / 2 = σ * (hroot m).choose := by
      dsimp [κ, σ]; field_simp [hs.ne', hL₂.ne']
    simpa [s, harg] using (hroot m).choose_spec.2.2
  have heig : ∀ m, ∃ hmem :
      tadpoleH2HatToL2 L₁ L₂ (tadpoleStdSymNegMode hL₁ hL₂ kMinus (κ m)) ∈
        (tadpoleStdOperator hL₁ hL₂ kMinus).domain,
      tadpoleH2HatToL2 L₁ L₂ (tadpoleStdSymNegMode hL₁ hL₂ kMinus (κ m)) ≠ 0 ∧
      tadpoleReflectL2 L₁ L₂
          (tadpoleH2HatToL2 L₁ L₂ (tadpoleStdSymNegMode hL₁ hL₂ kMinus (κ m))) =
        tadpoleH2HatToL2 L₁ L₂ (tadpoleStdSymNegMode hL₁ hL₂ kMinus (κ m)) ∧
      tadpoleStdOperator hL₁ hL₂ kMinus ⟨_, hmem⟩ =
        (-(κ m ^ 2)) • tadpoleH2HatToL2 L₁ L₂ (tadpoleStdSymNegMode hL₁ hL₂ kMinus (κ m)) :=
    fun m ↦ tadpoleStdSymNegMode_eigenpair hL₁ hL₂ hkM
      (by rw [hκ_mul m]; exact (hroot m).choose_spec.2.1) (hdisp m)
  refine ⟨κ, fun m ↦ ⟨_, (heig m).choose⟩, fun m ↦ ?_⟩
  refine ⟨hκ_mul m ▸ (hroot m).choose_spec.1, hκ_pos m, ?_,
    hκ_mul m ▸ (hroot m).choose_spec.2.1, hdisp m, (heig m).choose_spec⟩
  have h1 := (hroot m).choose_spec.1.2
  have h2 := (hroot (m + 1)).choose_spec.1.1
  have hlt : (hroot m).choose < (hroot (m + 1)).choose := by
    have hgap : ((m : ℝ) + 1 / 2) * Real.pi < ((m + 1 : ℕ) : ℝ) * Real.pi := by
      have hpos : (0 : ℝ) < (1 / 2) * Real.pi := by positivity
      push_cast; linarith
    exact lt_trans h1 (lt_trans hgap h2)
  dsimp [κ]; gcongr

/-! ### 9. Section 7.1: Complete symmetric & full eigenpair classification and simplicity -/

private lemma real_cosh_two_mul (x : ℝ) :
    Real.cosh (2 * x) = Real.cosh x ^ 2 + Real.sinh x ^ 2 := by
  have h2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hm2 : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by
    rw [show -(2 * x) = -x + -x by ring, Real.exp_add, sq]
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, h2, hm2]; ring

private lemma real_sinh_two_mul (x : ℝ) :
    Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x := by
  have h2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hm2 : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by
    rw [show -(2 * x) = -x + -x by ring, Real.exp_add, sq]
  rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, h2, hm2]; ring

private lemma sym_w22CoshSub_of_ode {L : ℝ} (hL : 0 < L) {κ : ℝ} (hκ : κ ≠ 0) {U : EdgeH2 L}
    (hode : edgeSecondDerivL2 L U = (κ ^ 2) • edgeValueL2 L (edgeH2ToH1 L U))
    (hsym : edgeReflectH1 L (edgeH2ToH1 L U) = edgeH2ToH1 L U) :
    ∃ β : ℝ, U = β • w22CoshSub hL κ (L / 2) := by
  let a := edgeH2DerivTrace0 hL U
  let b := edgeTrace0 hL (edgeH2ToH1 L U)
  have hrep := eq_smul_w22Sinh_add_smul_w22CoshSub hL hκ hode
  have htrL : edgeTraceL hL (edgeH2ToH1 L U) = b := by
    have := congrArg (edgeTrace0 hL) hsym; rwa [edgeTrace0_edgeReflectH1] at this
  obtain ⟨RU, hRU1, -, -, hRUdL⟩ := exists_edgeH2_reflect hL U
  have hRU_eq : RU = U := edgeH2ToH1_injective L (hRU1.trans hsym)
  have hdL : edgeH2DerivTraceL hL U = -a := by rwa [hRU_eq] at hRUdL
  have h1 : (a / κ) * Real.sinh (κ * L) + b * Real.cosh (κ * L) = b := by
    have h := congrArg (fun V ↦ edgeTraceL hL (edgeH2ToH1 L V)) hrep
    rw [map_add, map_smul, map_smul, map_add, edgeH2ToH1_w22Sinh, edgeH2ToH1_w22CoshSub,
      map_smul (edgeTraceL hL), map_smul (edgeTraceL hL), edgeTraceL_w1pSinh,
      edgeTraceL_w1pCoshSub, sub_zero, smul_eq_mul, smul_eq_mul, htrL] at h
    exact h.symm
  have h2 : a * Real.cosh (κ * L) + b * κ * Real.sinh (κ * L) = -a := by
    have h := congrArg (edgeH2DerivTraceL hL) hrep
    rw [map_add, map_smul, map_smul, edgeH2DerivTraceL_w22Sinh, edgeH2DerivTraceL_w22CoshSub,
      sub_zero, smul_eq_mul, smul_eq_mul, hdL] at h
    change -a = (a / κ) * (κ * Real.cosh (κ * L)) + b * (κ * Real.sinh (κ * L)) at h
    rw [← mul_assoc (a / κ) κ, div_mul_cancel₀ _ hκ] at h
    linarith
  let β : ℝ := b * Real.cosh (κ * (L / 2)) + (a / κ) * Real.sinh (κ * (L / 2))
  have h2a : κ * L = 2 * (κ * (L / 2)) := by ring
  have hcosh2 := real_cosh_two_mul (κ * (L / 2))
  have hsinh2 := real_sinh_two_mul (κ * (L / 2))
  have hsq := Real.cosh_sq_sub_sinh_sq (κ * (L / 2))
  rw [← h2a] at hcosh2 hsinh2
  refine ⟨β, sub_eq_zero.mp (eq_zero_of_edgeSecondDerivL2_eq_smul_of_traces_eq_zero (c₀ := κ ^ 2)
    hL ?_ ?_ ?_)⟩
  · rw [map_sub, map_smul, hode, edgeSecondDerivL2_w22CoshSub, map_sub, map_smul,
      edgeH2ToH1_w22CoshSub, map_sub, map_smul, smul_sub, smul_comm _ (κ ^ 2)]
  · rw [map_sub, map_smul, edgeH2ToH1_w22CoshSub, map_sub, map_smul, edgeTrace0_w1pCoshSub,
      smul_eq_mul]
    change b - β * Real.cosh (κ * (L / 2)) = 0
    dsimp [β]
    linear_combination -1 / 2 * h1 + b / 2 * hcosh2 - b / 2 * hsq + a / (2 * κ) * hsinh2
  · rw [map_sub, map_smul, edgeH2DerivTrace0_w22CoshSub, smul_eq_mul]
    change a - β * -(κ * Real.sinh (κ * (L / 2))) = 0
    dsimp [β]
    have hκ_cancel :
        a / κ * Real.sinh (κ * (L / 2)) * (κ * Real.sinh (κ * (L / 2))) =
          a * Real.sinh (κ * (L / 2)) ^ 2 := by
      field_simp [hκ]
    have hmul' : (b * Real.cosh (κ * (L / 2)) + a / κ * Real.sinh (κ * (L / 2))) *
        (κ * Real.sinh (κ * (L / 2))) =
        b * κ * (Real.sinh (κ * (L / 2)) * Real.cosh (κ * (L / 2))) +
          a * Real.sinh (κ * (L / 2)) ^ 2 := by
      rw [add_mul, hκ_cancel]; ring
    rw [mul_neg, sub_neg_eq_add, hmul']
    linear_combination 1 / 2 * h2 - a / 2 * hcosh2 - a / 2 * hsq - b * κ / 2 * hsinh2

/-- **Exact classification of negative symmetric eigenfunctions** (`θ < 0`): every nonzero symmetric
eigenfunction of `tadpoleStdOperator` with `lam < 0` has `κ = √(-lam)`, `lam = -(κ ^ 2)`,
`sin((κ / √(-kMinus)) L₂) ≠ 0`, satisfies `tadpoleSymNegDispersion`, and is a nonzero scalar
multiple of `tadpoleStdSymNegMode`. -/
theorem tadpoleStdOperator_sym_neg_eigenpair {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus lam : ℝ} (hkM : kMinus < 0) (hlam : lam < 0)
    (ψ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain) (hψ : (ψ : TadpoleL2 L₁ L₂) ≠ 0)
    (hsym : tadpoleReflectL2 L₁ L₂ ψ.1 = ψ.1)
    (heig : tadpoleStdOperator hL₁ hL₂ kMinus ψ = lam • (ψ : TadpoleL2 L₁ L₂)) :
    let κ : ℝ := Real.sqrt (-lam)
    lam = -(κ ^ 2) ∧ Real.sin ((κ / Real.sqrt (-kMinus)) * L₂) ≠ 0 ∧
      tadpoleSymNegDispersion L₁ L₂ kMinus κ ∧
      ∃ c : ℝ, c ≠ 0 ∧
        (ψ : TadpoleL2 L₁ L₂) =
          c • tadpoleH2HatToL2 L₁ L₂ (tadpoleStdSymNegMode hL₁ hL₂ kMinus κ) := by
  let κ : ℝ := Real.sqrt (-lam)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hκ_sq : κ ^ 2 = -lam := Real.sq_sqrt (neg_pos.mpr hlam).le
  let s : ℝ := Real.sqrt (-kMinus)
  have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  have hs_sq : s ^ 2 = -kMinus := Real.sq_sqrt (neg_pos.mpr hkM).le
  let α : ℝ := κ / s
  have hα : 0 < α := div_pos hκ hs
  let ψ' : tadpoleOperatorDomainSubmodule hL₁ hL₂ kMinus :=
    ⟨ψ.1, le_of_eq (tadpoleStdOperator_domain hL₁ hL₂ kMinus) ψ.2⟩
  let U := tadpoleOperatorLift ψ'
  have hU_L2 : tadpoleH2HatToL2 L₁ L₂ U = ψ.1 := tadpoleH2HatToL2_tadpoleOperatorLift ψ'
  have hmemU : tadpoleH2HatToL2 L₁ L₂ U ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain :=
    (tadpoleStdOperator_domain hL₁ hL₂ kMinus).symm ▸ (hU_L2.symm ▸ ψ'.2)
  have hdom : ψ = ⟨tadpoleH2HatToL2 L₁ L₂ U, hmemU⟩ := Subtype.ext hU_L2.symm
  have heigU : tadpoleStdOperator hL₁ hL₂ kMinus ⟨tadpoleH2HatToL2 L₁ L₂ U, hmemU⟩ =
      lam • tadpoleH2HatToL2 L₁ L₂ U := by rw [← hdom, heig, hU_L2]
  have hode1 : edgeSecondDerivL2 L₁ U.1 = (κ ^ 2) • edgeValueL2 L₁ (edgeH2ToH1 L₁ U.1) := by
    have hf := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) heigU
    rw [tadpoleStdOperator_apply_of_lift_fst, WithLp.smul_fst, tadpoleH2HatToL2_fst,
      show lam = -(κ ^ 2) by linarith [hκ_sq]] at hf
    simpa [neg_smul] using congrArg Neg.neg hf
  have hode2 : edgeSecondDerivL2 L₂ U.2 = -(α ^ 2) • edgeValueL2 L₂ (edgeH2ToH1 L₂ U.2) := by
    have h2 := congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.snd) heigU
    rw [tadpoleStdOperator_apply_of_lift_snd, WithLp.smul_snd, tadpoleH2HatToL2_snd,
      show lam = -(κ ^ 2) by linarith [hκ_sq], ← smul_neg] at h2
    have h2' := congrArg ((-kMinus)⁻¹ • ·) h2
    rw [smul_smul, show (-kMinus)⁻¹ * kMinus = -1 by field_simp [hkM.ne], neg_one_smul, neg_neg,
      smul_smul] at h2'
    rw [h2']; congr 1; dsimp [α]; field_simp [hs.ne', hkM.ne]
    rw [hs_sq]
  have hsym1 : edgeReflectH1 L₁ (edgeH2ToH1 L₁ U.1) = edgeH2ToH1 L₁ U.1 := by
    apply ext_edgeValueL2
    rw [edgeValueL2_edgeReflectH1, ← tadpoleH2HatToL2_fst L₁ L₂ U, hU_L2]
    simpa [tadpoleReflectL2_fst] using congrArg (fun x : TadpoleL2 L₁ L₂ ↦ x.fst) hsym
  obtain ⟨β₁, hU1⟩ := sym_w22CoshSub_of_ode hL₁ hκ.ne' hode1 hsym1
  obtain ⟨h20, _, h12⟩ := mem_tadpoleH10Submodule_iff.mp (tadpoleOperatorLift_mem_tadpoleH10 ψ')
  rw [tadpoleH2HatToH1Hat_snd] at h20
  rw [tadpoleH2HatToH1Hat_fst, tadpoleH2HatToH1Hat_snd] at h12
  change edgeTrace0 hL₂ (edgeH2ToH1 L₂ U.2) = 0 at h20
  change edgeTraceL hL₁ (edgeH2ToH1 L₁ U.1) = edgeTraceL hL₂ (edgeH2ToH1 L₂ U.2) at h12
  have hU2 : U.2 = (edgeH2DerivTrace0 hL₂ U.2 / α) • w22Sin hL₂ α :=
    eq_smul_w22Sin_of_edgeTrace0_eq_zero hL₂ hα.ne' hode2 h20
  set β₂ : ℝ := edgeH2DerivTrace0 hL₂ U.2 / α
  have hhalf : L₁ - L₁ / 2 = L₁ / 2 := by ring
  have hmul : κ * (L₁ / 2) = κ * L₁ / 2 := by ring
  have hcont : β₁ * Real.cosh (κ * L₁ / 2) = β₂ * Real.sin (α * L₂) := by
    rw [hU1, hU2, map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22CoshSub,
      edgeH2ToH1_w22Sin, edgeTraceL_w1pCoshSub, edgeTraceL_w1pSin, hhalf, hmul,
      smul_eq_mul, smul_eq_mul] at h12
    exact h12
  have hflux : -2 * β₁ * κ * Real.sinh (κ * L₁ / 2) - kMinus * β₂ * α * Real.cos (α * L₂) = 0 := by
    have hf : edgeH2DerivTrace0 hL₁ U.1 - edgeH2DerivTraceL hL₁ U.1 -
        kMinus * edgeH2DerivTraceL hL₂ U.2 = 0 := tadpoleOperatorLift_kirchhoff ψ'
    rw [hU1, hU2, map_smul, map_smul, map_smul, edgeH2DerivTrace0_w22CoshSub,
      edgeH2DerivTraceL_w22CoshSub, edgeH2DerivTraceL_w22Sin, hhalf, hmul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at hf
    linarith
  have hcosh_ne : Real.cosh (κ * L₁ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hsin_ne : Real.sin (α * L₂) ≠ 0 := by
    intro hsin0
    have hβ₁ : β₁ = 0 :=
      (mul_eq_zero.mp (by rw [hsin0, mul_zero] at hcont; exact hcont)).resolve_right hcosh_ne
    rw [hβ₁, mul_zero, zero_mul, zero_mul, zero_sub, neg_eq_zero] at hflux
    have hcos_ne : Real.cos (α * L₂) ≠ 0 := by
      intro hcos0
      have hsc := Real.sin_sq_add_cos_sq (α * L₂)
      rw [hsin0, hcos0] at hsc; norm_num at hsc
    have hβ₂ : β₂ = 0 := by
      have h0 : (kMinus * α * Real.cos (α * L₂)) * β₂ = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero hkM.ne hα.ne') hcos_ne)
    exact hψ (by rw [← hU_L2]; exact tadpoleL2_ext (by simp [hU1, hβ₁]) (by simp [hU2, hβ₂]))
  have hβ₁_ne : β₁ ≠ 0 := by
    intro h0
    have hβ₂ : β₂ = 0 :=
      (mul_eq_zero.mp (by rw [h0, zero_mul] at hcont; exact hcont.symm)).resolve_right hsin_ne
    exact hψ (by rw [← hU_L2]; exact tadpoleL2_ext (by simp [hU1, h0]) (by simp [hU2, hβ₂]))
  have hβ₂_eq : β₂ = β₁ * (Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) := by
    field_simp [hsin_ne]; linarith
  have hdisp : tadpoleSymNegDispersion L₁ L₂ kMinus κ := by
    rw [tadpoleSymNegDispersion_def, Real.tanh_eq_sinh_div_cosh]
    have hks : -kMinus * α = s * κ := by dsimp [α]; field_simp [hs.ne']; rw [hs_sq]
    have h1 : β₁ * κ * (s * (Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) * Real.cos (α * L₂) -
        2 * Real.sinh (κ * L₁ / 2)) = 0 := by
      rw [hβ₂_eq] at hflux
      have h2 : -kMinus * (β₁ * (Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂))) * α *
          Real.cos (α * L₂) =
          β₁ * (s * κ) * (Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) * Real.cos (α * L₂) := by
        linear_combination β₁ * (Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) *
          Real.cos (α * L₂) * hks
      linarith
    have h2 : s * (Real.cosh (κ * L₁ / 2) / Real.sin (α * L₂)) * Real.cos (α * L₂) -
        2 * Real.sinh (κ * L₁ / 2) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hβ₁_ne hκ.ne')
    change s * (Real.cos (α * L₂) / Real.sin (α * L₂)) =
      2 * (Real.sinh (κ * L₁ / 2) / Real.cosh (κ * L₁ / 2))
    field_simp [hsin_ne, hcosh_ne] at h2 ⊢; linarith
  refine ⟨by linarith [hκ_sq], hsin_ne, hdisp, β₁, hβ₁_ne, ?_⟩
  rw [← hU_L2]
  refine tadpoleL2_ext ?_ ?_
  · rw [WithLp.smul_fst, tadpoleH2HatToL2_fst, tadpoleH2HatToL2_fst, hU1]
    simp [tadpoleStdSymNegMode_def, κ]
  · rw [WithLp.smul_snd, tadpoleH2HatToL2_snd, tadpoleH2HatToL2_snd, hU2, hβ₂_eq]
    simp [tadpoleStdSymNegMode_def, smul_smul, α, s, κ]

private lemma not_tadpoleAntisymEigval_and_symPosDispersion {L₁ L₂ kMinus : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (hkM : kMinus < 0) (j : ℕ) :
    ¬ tadpoleSymPosDispersion L₁ L₂ kMinus (Real.sqrt (tadpoleAntisymEigval L₁ j)) := by
  intro hdisp
  let ω := Real.sqrt (tadpoleAntisymEigval L₁ j)
  have hω_pos : 0 < ω := by
    dsimp [ω]; rw [tadpoleAntisymEigval_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hω_eq : ω = 2 * ((j + 1 : ℕ) : ℝ) * Real.pi / L₁ := by
    have hsq : ω ^ 2 = (2 * ((j + 1 : ℕ) : ℝ) * Real.pi / L₁) ^ 2 := by
      dsimp [ω]; rw [Real.sq_sqrt (by rw [tadpoleAntisymEigval_def]; positivity),
        tadpoleAntisymEigval_def]; ring
    have hpos2 : 0 < 2 * ((j + 1 : ℕ) : ℝ) * Real.pi / L₁ := by positivity
    nlinarith
  have harg : ω * L₁ / 2 = ((j + 1 : ℕ) : ℝ) * Real.pi := by
    rw [hω_eq]; field_simp [hL₁.ne']
  have htan0 : Real.tan (ω * L₁ / 2) = 0 := by
    rw [harg, Real.tan_eq_sin_div_cos, Real.sin_nat_mul_pi, zero_div]
  rw [tadpoleSymPosDispersion_def] at hdisp
  change 2 * Real.tan (ω * L₁ / 2) +
    Real.sqrt (-kMinus) * (Real.cosh ((ω / Real.sqrt (-kMinus)) * L₂) /
      Real.sinh ((ω / Real.sqrt (-kMinus)) * L₂)) = 0 at hdisp
  rw [htan0, mul_zero, zero_add] at hdisp
  have hs_pos : 0 < Real.sqrt (-kMinus) := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  have hcoth_pos : 0 < Real.cosh ((ω / Real.sqrt (-kMinus)) * L₂) /
      Real.sinh ((ω / Real.sqrt (-kMinus)) * L₂) :=
    div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (mul_pos (div_pos hω_pos hs_pos) hL₂))
  linarith [mul_pos hs_pos hcoth_pos]

/-- **Complete eigenpair classification for `tadpoleStdOperator`**: every nonzero eigenpair
`(ψ, lam)` with `kMinus < 0` has `lam ≠ 0`, and belongs to exactly one of three pure parity
branches:
1. positive antisymmetric (`lam = 4 (j + 1)² π² / L₁² > 0`),
2. positive symmetric (`lam = ω² > 0` solving `tadpoleSymPosDispersion`), or
3. negative symmetric (`lam = -κ² < 0` solving `tadpoleSymNegDispersion`). -/
theorem tadpoleStdOperator_eigenpair_classification {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus lam : ℝ} (hkM : kMinus < 0)
    (ψ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain) (hψ : (ψ : TadpoleL2 L₁ L₂) ≠ 0)
    (heig : tadpoleStdOperator hL₁ hL₂ kMinus ψ = lam • (ψ : TadpoleL2 L₁ L₂)) :
    lam ≠ 0 ∧
    ((0 < lam ∧ ∃ (j : ℕ) (c : ℝ), lam = tadpoleAntisymEigval L₁ j ∧ c ≠ 0 ∧
        (ψ : TadpoleL2 L₁ L₂) = c • tadpoleAntisymMode hL₁ L₂ j) ∨
     (0 < lam ∧ let ω : ℝ := Real.sqrt lam; lam = ω ^ 2 ∧ Real.cos (ω * L₁ / 2) ≠ 0 ∧
        tadpoleSymPosDispersion L₁ L₂ kMinus ω ∧ ∃ c : ℝ, c ≠ 0 ∧
        (ψ : TadpoleL2 L₁ L₂) = c • tadpoleH2HatToL2 L₁ L₂ (tadpoleSymPosMode hL₁ hL₂ kMinus ω)) ∨
     (lam < 0 ∧ let κ : ℝ := Real.sqrt (-lam); lam = -(κ ^ 2) ∧
        Real.sin ((κ / Real.sqrt (-kMinus)) * L₂) ≠ 0 ∧
        tadpoleSymNegDispersion L₁ L₂ kMinus κ ∧ ∃ c : ℝ, c ≠ 0 ∧
        (ψ : TadpoleL2 L₁ L₂) =
          c • tadpoleH2HatToL2 L₁ L₂ (tadpoleStdSymNegMode hL₁ hL₂ kMinus κ))) := by
  have hlam_ne : lam ≠ 0 := fun h0 ↦
    tadpoleStdOperator_ne_zero_of_ne_zero hL₁ hL₂ hkM.ne ψ hψ (by rw [heig, h0, zero_smul])
  refine ⟨hlam_ne, ?_⟩
  obtain ⟨ψA, ψS, hsum, hodd, hsym, heigA, heigS⟩ :=
    tadpoleStdOperator_eigenvector_parity_split hL₁ hL₂ kMinus lam ψ heig
  rcases lt_or_gt_of_ne hlam_ne with hneg | hpos
  · have hψA0 : (ψA : TadpoleL2 L₁ L₂) = 0 := by
      by_contra hne
      obtain ⟨j, _, hlam_j, -⟩ :=
        tadpoleStdOperator_antisym_eigenpair_iff hL₁ hL₂ kMinus ψA hne hodd heigA
      have hj_pos : 0 < tadpoleAntisymEigval L₁ j := by
        rw [tadpoleAntisymEigval_def]; positivity
      linarith
    have hψS_eq : (ψS : TadpoleL2 L₁ L₂) = (ψ : TadpoleL2 L₁ L₂) := by
      rw [← hsum, hψA0, zero_add]
    have hψS_ne : (ψS : TadpoleL2 L₁ L₂) ≠ 0 := hψS_eq.symm ▸ hψ
    obtain ⟨hlam_sq, hsin, hdisp, c, hc, hmode⟩ :=
      tadpoleStdOperator_sym_neg_eigenpair hL₁ hL₂ hkM hneg ψS hψS_ne hsym heigS
    right; right
    exact ⟨hneg, hlam_sq, hsin, hdisp, c, hc, hψS_eq ▸ hmode⟩
  · by_cases hψA0 : (ψA : TadpoleL2 L₁ L₂) = 0
    · have hψS_eq : (ψS : TadpoleL2 L₁ L₂) = (ψ : TadpoleL2 L₁ L₂) := by
        rw [← hsum, hψA0, zero_add]
      have hψS_ne : (ψS : TadpoleL2 L₁ L₂) ≠ 0 := hψS_eq.symm ▸ hψ
      obtain ⟨hcos, hdisp, c, hc, hmode⟩ :=
        tadpoleStdOperator_sym_pos_eigenpair hL₁ hL₂ hkM hpos ψS hψS_ne hsym heigS
      right; left
      exact ⟨hpos, (Real.sq_sqrt hpos.le).symm, hcos, hdisp, c, hc, hψS_eq ▸ hmode⟩
    · have hψS0 : (ψS : TadpoleL2 L₁ L₂) = 0 := by
        by_contra hne
        obtain ⟨j, _, hlam_j, -⟩ :=
          tadpoleStdOperator_antisym_eigenpair_iff hL₁ hL₂ kMinus ψA hψA0 hodd heigA
        obtain ⟨_, hdisp, -⟩ :=
          tadpoleStdOperator_sym_pos_eigenpair hL₁ hL₂ hkM hpos ψS hne hsym heigS
        rw [hlam_j] at hdisp
        exact not_tadpoleAntisymEigval_and_symPosDispersion hL₁ hL₂ hkM j hdisp
      have hψA_eq : (ψA : TadpoleL2 L₁ L₂) = (ψ : TadpoleL2 L₁ L₂) := by
        rw [← hsum, hψS0, add_zero]
      obtain ⟨j, c, hlam_j, hc, hmode⟩ :=
        tadpoleStdOperator_antisym_eigenpair_iff hL₁ hL₂ kMinus ψA hψA0 hodd heigA
      left
      exact ⟨hpos, j, c, hlam_j, hc, hψA_eq ▸ hmode⟩

/-- **Simplicity of all eigenvalues of `tadpoleStdOperator`** (`kMinus < 0`): for any `L₁ > 0`,
`L₂ > 0`, and `kMinus < 0`, every eigenspace is one-dimensional. -/
theorem tadpoleStdOperator_eigenvalue_simple {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus lam : ℝ} (hkM : kMinus < 0)
    (ψ₁ ψ₂ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain) (hψ₁ : (ψ₁ : TadpoleL2 L₁ L₂) ≠ 0)
    (h₁ : tadpoleStdOperator hL₁ hL₂ kMinus ψ₁ = lam • (ψ₁ : TadpoleL2 L₁ L₂))
    (h₂ : tadpoleStdOperator hL₁ hL₂ kMinus ψ₂ = lam • (ψ₂ : TadpoleL2 L₁ L₂)) :
    ∃ α : ℝ, (ψ₂ : TadpoleL2 L₁ L₂) = α • (ψ₁ : TadpoleL2 L₁ L₂) := by
  by_cases hψ₂ : (ψ₂ : TadpoleL2 L₁ L₂) = 0
  · exact ⟨0, by rw [hψ₂, zero_smul]⟩
  · obtain ⟨_, hc₁⟩ := tadpoleStdOperator_eigenpair_classification hL₁ hL₂ hkM ψ₁ hψ₁ h₁
    obtain ⟨_, hc₂⟩ := tadpoleStdOperator_eigenpair_classification hL₁ hL₂ hkM ψ₂ hψ₂ h₂
    rcases hc₁ with ⟨_, j₁, c₁, hlam₁, hc₁_ne, hmode₁⟩ |
        ⟨hpos₁, _, hcos₁, hdisp₁, c₁, hc₁_ne, hmode₁⟩ |
        ⟨hneg₁, _, _, _, c₁, hc₁_ne, hmode₁⟩ <;>
      rcases hc₂ with ⟨_, j₂, c₂, hlam₂, _, hmode₂⟩ |
        ⟨_, _, _, hdisp₂, c₂, _, hmode₂⟩ |
        ⟨hneg₂, _, _, _, c₂, _, hmode₂⟩
    · have hj : j₁ = j₂ := by
        have hsq : ((j₁ + 1 : ℕ) : ℝ) ^ 2 = ((j₂ + 1 : ℕ) : ℝ) ^ 2 := by
          have h := hlam₁.symm.trans hlam₂
          rw [tadpoleAntisymEigval_def, tadpoleAntisymEigval_def] at h
          field_simp [pow_ne_zero 2 hL₁.ne', pow_ne_zero 2 Real.pi_ne_zero] at h
          linarith
        have hnat : ((j₁ + 1 : ℕ) : ℝ) = ((j₂ + 1 : ℕ) : ℝ) := by nlinarith
        have hnat' : j₁ + 1 = j₂ + 1 := by exact_mod_cast hnat
        omega
      subst hj
      exact ⟨c₂ / c₁, by rw [hmode₂, hmode₁, smul_smul, div_mul_cancel₀ _ hc₁_ne]⟩
    · exfalso; rw [hlam₁] at hdisp₂
      exact not_tadpoleAntisymEigval_and_symPosDispersion hL₁ hL₂ hkM j₁ hdisp₂
    · exact absurd hneg₂ (not_lt.mpr (by rw [hlam₁, tadpoleAntisymEigval_def]; positivity))
    · exfalso; rw [hlam₂] at hdisp₁
      exact not_tadpoleAntisymEigval_and_symPosDispersion hL₁ hL₂ hkM j₂ hdisp₁
    · exact ⟨c₂ / c₁, by rw [hmode₂, hmode₁, smul_smul, div_mul_cancel₀ _ hc₁_ne]⟩
    · exact absurd hneg₂ (not_lt.mpr hpos₁.le)
    · exact absurd hneg₁ (not_lt.mpr (by rw [hlam₂, tadpoleAntisymEigval_def]; positivity))
    · exact absurd hneg₁ (by linarith)
    · exact ⟨c₂ / c₁, by rw [hmode₂, hmode₁, smul_smul, div_mul_cancel₀ _ hc₁_ne]⟩

/-! ### 10. Section 7.1: Refutation of positive-only completeness (`Proposition 7.3`,
  `L1443--1453`) -/

private lemma orthogonal_of_distinct_eigenvalues_tadpoleStdOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {kMinus lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂)
    (ψ₁ ψ₂ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain)
    (h₁ : tadpoleStdOperator hL₁ hL₂ kMinus ψ₁ = lam₁ • (ψ₁ : TadpoleL2 L₁ L₂))
    (h₂ : tadpoleStdOperator hL₁ hL₂ kMinus ψ₂ = lam₂ • (ψ₂ : TadpoleL2 L₁ L₂)) :
    ⟪(ψ₁ : TadpoleL2 L₁ L₂), (ψ₂ : TadpoleL2 L₁ L₂)⟫_ℝ = 0 := by
  have hsym := isFormalAdjoint_tadpoleStdOperator hL₁ hL₂ kMinus ψ₁ ψ₂
  rw [h₁, h₂, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
  exact (mul_eq_zero.mp (by linarith : (lam₁ - lam₂) * _ = 0)).resolve_left (sub_ne_zero.mpr hne)

/-- **General refutation of positive-only completeness in Proposition 7.3 (`\label{base_tad}`,
`L1443--1453`)**: for every `L₁ > 0`, `L₂ > 0`, and `kMinus < 0`, the orthogonal complement of the
span of all positive-eigenvalue eigenfunctions of `tadpoleStdOperator` is nontrivial, witnessed by
any negative symmetric eigenfunction. -/
theorem not_dense_span_pos_eigenvectors_tadpoleStdOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {kMinus : ℝ} (hkM : kMinus < 0) :
    let S_pos : Set (TadpoleL2 L₁ L₂) :=
      {φ | ∃ (hφ : φ ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain)
      (lam : ℝ), 0 < lam ∧ tadpoleStdOperator hL₁ hL₂ kMinus ⟨φ, hφ⟩ = lam • φ}
    (Submodule.span ℝ S_pos)ᗮ ≠ ⊥ := by
  intro S_pos hbot
  obtain ⟨κ, ψ, hspec⟩ := exists_infinite_sym_neg_eigenvalues_tadpoleStdOperator hL₁ hL₂ hkM
  obtain ⟨_, hκ0, _, _, _, hψ_ne, _, heig⟩ := hspec 0
  have horth : (ψ 0 : TadpoleL2 L₁ L₂) ∈ (Submodule.span ℝ S_pos)ᗮ := by
    rw [Submodule.mem_orthogonal]
    have hle : Submodule.span ℝ S_pos ≤
        LinearMap.ker (innerSL ℝ (ψ 0 : TadpoleL2 L₁ L₂)).toLinearMap := by
      rw [Submodule.span_le]; rintro φ ⟨hφ, lam, hlam, hAφ⟩
      change ⟪(ψ 0 : TadpoleL2 L₁ L₂), φ⟫_ℝ = 0
      exact orthogonal_of_distinct_eigenvalues_tadpoleStdOperator hL₁ hL₂ (by nlinarith)
        (ψ 0) ⟨φ, hφ⟩ heig hAφ
    intro u hu; have hu0 : ⟪(ψ 0 : TadpoleL2 L₁ L₂), u⟫_ℝ = 0 := hle hu; rwa [real_inner_comm]
  rw [hbot, Submodule.mem_bot] at horth; exact hψ_ne horth

/-- **Corollary (incompleteness of positive-eigenvalue systems in Proposition 7.3)**: for every
`L₁ > 0`, `L₂ > 0`, and `kMinus < 0`, no family of `λ > 0` eigenfunctions of `tadpoleStdOperator`
can form a `HilbertBasis` of `TadpoleL2 L₁ L₂`. -/
theorem not_hilbertBasis_pos_eigenvectors_tadpoleStdOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {kMinus : ℝ} (hkM : kMinus < 0) {ι : Type*}
    (b : HilbertBasis ι ℝ (TadpoleL2 L₁ L₂))
    (hb : ∀ i : ι, ∃ (h : b i ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain) (lam : ℝ),
      0 < lam ∧ tadpoleStdOperator hL₁ hL₂ kMinus ⟨b i, h⟩ = lam • b i) : False := by
  let S_pos : Set (TadpoleL2 L₁ L₂) := {φ | ∃ (hφ : φ ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain)
    (lam : ℝ), 0 < lam ∧ tadpoleStdOperator hL₁ hL₂ kMinus ⟨φ, hφ⟩ = lam • φ}
  have hsub : Submodule.span ℝ (Set.range b) ≤ Submodule.span ℝ S_pos := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span (hb i)
  have horth_b : (Submodule.span ℝ (Set.range b))ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp b.dense_span
  have horth_S : (Submodule.span ℝ S_pos)ᗮ = ⊥ :=
    le_bot_iff.mp ((Submodule.orthogonal_le hsub).trans horth_b.le)
  exact not_dense_span_pos_eigenvectors_tadpoleStdOperator hL₁ hL₂ hkM horth_S

/-- **Unconditional concrete witness refuting positive-only completeness** at `(L₁, L₂, kMinus) =
(1, 1, -1)`: there exist `κ₀ ∈ (0, π / 2)` solving `cos κ₀ / sin κ₀ = 2 tanh(κ₀ / 2)` and a
nonzero symmetric eigenfunction `ψ₀ ∈ D(A)` with negative eigenvalue `-(κ₀ ^ 2) < 0` orthogonal to
all `λ > 0` eigenfunctions of `tadpoleStdOperator`. -/
theorem counterexample_tadpoleStdOperator_sym_neg_one :
    ∃ (κ₀ : ℝ) (ψ₀ : (tadpoleStdOperator one_pos one_pos (-1)).domain),
      κ₀ ∈ Ioo 0 (Real.pi / 2) ∧
      Real.cos κ₀ / Real.sin κ₀ = 2 * Real.tanh (κ₀ / 2) ∧
      (ψ₀ : TadpoleL2 1 1) ≠ 0 ∧
      tadpoleReflectL2 1 1 (ψ₀ : TadpoleL2 1 1) = (ψ₀ : TadpoleL2 1 1) ∧
      tadpoleStdOperator one_pos one_pos (-1) ψ₀ = (-(κ₀ ^ 2)) • (ψ₀ : TadpoleL2 1 1) ∧
      (∀ (φ : (tadpoleStdOperator one_pos one_pos (-1)).domain) (lam : ℝ),
        0 < lam → tadpoleStdOperator one_pos one_pos (-1) φ = lam • (φ : TadpoleL2 1 1) →
        ⟪(ψ₀ : TadpoleL2 1 1), (φ : TadpoleL2 1 1)⟫_ℝ = 0) ∧
      (Submodule.span ℝ {φ : TadpoleL2 1 1 |
        ∃ (hφ : φ ∈ (tadpoleStdOperator one_pos one_pos (-1)).domain) (lam : ℝ),
          0 < lam ∧ tadpoleStdOperator one_pos one_pos (-1) ⟨φ, hφ⟩ = lam • φ})ᗮ ≠ ⊥ := by
  obtain ⟨κ, ψ, hspec⟩ := exists_infinite_sym_neg_eigenvalues_tadpoleStdOperator
    one_pos one_pos (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨hmem, hκ0, _, _, hdisp, hψ_ne, hsym, heig⟩ := hspec 0
  have hsqrt1 : Real.sqrt (-(-1 : ℝ)) = 1 := by norm_num
  rw [hsqrt1, div_one, mul_one, Nat.cast_zero, zero_mul, zero_add,
    show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring] at hmem
  rw [tadpoleSymNegDispersion_def, hsqrt1, one_mul, div_one, mul_one] at hdisp
  refine ⟨κ 0, ψ 0, hmem, hdisp, hψ_ne, hsym, heig, fun φ lam hlam hAφ ↦ ?_,
    not_dense_span_pos_eigenvectors_tadpoleStdOperator one_pos one_pos (by norm_num)⟩
  exact orthogonal_of_distinct_eigenvalues_tadpoleStdOperator one_pos one_pos
    (by nlinarith [hκ0]) (ψ 0) φ heig hAφ

/-! ### 11. Section 7.1: Repaired Proposition 7.3 complete eigenbasis -/

private lemma separableSpace_tadpoleL2 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    SeparableSpace (TadpoleL2 L₁ L₂) := by
  have hs : ∀ {L : ℝ}, 0 < L → SeparableSpace (EdgeL2 L) := fun {L} hL ↦ by
    let b := intervalSineHilbertBasis hL
    have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
    exact b.repr.symm.surjective.denseRange.separableSpace b.repr.symm.continuous
  have _ : SeparableSpace (EdgeL2 L₁) := hs hL₁
  have _ : SeparableSpace (EdgeL2 L₂) := hs hL₂
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (EdgeL2 L₁) (EdgeL2 L₂)).symm
  exact e.surjective.denseRange.separableSpace e.continuous

/-- **Repaired Proposition 7.3**: for every `L₁ > 0`, `L₂ > 0`, and
`kMinus < 0`, `TadpoleL2 L₁ L₂` admits an orthonormal `HilbertBasis ℕ ℝ` consisting of
eigenvectors of `tadpoleStdOperator hL₁ hL₂ kMinus` with nonzero eigenvalues. -/
theorem exists_hilbertBasis_tadpoleStdOperator {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hkM : kMinus < 0) :
    ∃ (b : HilbertBasis ℕ ℝ (TadpoleL2 L₁ L₂)) (lam : ℕ → ℝ),
      ∀ n : ℕ, ∃ h : b n ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain,
        tadpoleStdOperator hL₁ hL₂ kMinus ⟨b n, h⟩ = lam n • b n ∧ lam n ≠ 0 := by
  obtain ⟨R, hR, hcomp⟩ :=
    exists_isResolventAt_zero_isCompactOperator_tadpoleStdOperator hL₁ hL₂ hkM.ne
  have _ : SeparableSpace (TadpoleL2 L₁ L₂) := separableSpace_tadpoleL2 hL₁ hL₂
  obtain ⟨b, lam, hb⟩ := exists_hilbertBasis_nat_eigenvectors_of_isResolventAt
    (not_finiteDimensional_of_orthonormal_nat (orthonormal_tadpoleAntisymMode hL₁ L₂))
    (isFormalAdjoint_tadpoleStdOperator hL₁ hL₂ kMinus) hR hcomp
  refine ⟨b, lam, fun n ↦ ?_⟩
  obtain ⟨hmem, heig⟩ := hb n
  have hbn_ne : b n ≠ 0 := by
    intro h0; have hn := b.orthonormal.1 n; rw [h0, norm_zero] at hn; norm_num at hn
  have hlam_ne : lam n ≠ 0 := fun hlam0 ↦
    tadpoleStdOperator_ne_zero_of_ne_zero hL₁ hL₂ hkM.ne ⟨b n, hmem⟩ hbn_ne
      (by rw [heig, hlam0, zero_smul])
  exact ⟨hmem, heig, hlam_ne⟩

/-- **Classified repaired Proposition 7.3**: extends
`exists_hilbertBasis_tadpoleStdOperator` with simplicity of every eigenvalue and the full
three-branch characterization (positive antisymmetric, positive symmetric, or negative symmetric)
for every basis vector `b n`. -/
theorem exists_hilbertBasis_tadpoleStdOperator_classified {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {kMinus : ℝ} (hkM : kMinus < 0) :
    ∃ (b : HilbertBasis ℕ ℝ (TadpoleL2 L₁ L₂)) (lam : ℕ → ℝ), ∀ n : ℕ,
      (∃ h : b n ∈ (tadpoleStdOperator hL₁ hL₂ kMinus).domain,
        tadpoleStdOperator hL₁ hL₂ kMinus ⟨b n, h⟩ = lam n • b n) ∧
      lam n ≠ 0 ∧
      (∀ φ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain,
        tadpoleStdOperator hL₁ hL₂ kMinus φ = lam n • (φ : TadpoleL2 L₁ L₂) →
        ∃ α : ℝ, (φ : TadpoleL2 L₁ L₂) = α • b n) ∧
      ((0 < lam n ∧ ∃ (j : ℕ) (c : ℝ), lam n = tadpoleAntisymEigval L₁ j ∧ c ≠ 0 ∧
          b n = c • tadpoleAntisymMode hL₁ L₂ j) ∨
       (0 < lam n ∧ let ω : ℝ := Real.sqrt (lam n); lam n = ω ^ 2 ∧
          Real.cos (ω * L₁ / 2) ≠ 0 ∧ tadpoleSymPosDispersion L₁ L₂ kMinus ω ∧
          ∃ c : ℝ, c ≠ 0 ∧ b n = c • tadpoleH2HatToL2 L₁ L₂ (tadpoleSymPosMode hL₁ hL₂ kMinus ω)) ∨
       (lam n < 0 ∧ let κ : ℝ := Real.sqrt (-lam n); lam n = -(κ ^ 2) ∧
          Real.sin ((κ / Real.sqrt (-kMinus)) * L₂) ≠ 0 ∧
          tadpoleSymNegDispersion L₁ L₂ kMinus κ ∧ ∃ c : ℝ, c ≠ 0 ∧
          b n = c • tadpoleH2HatToL2 L₁ L₂ (tadpoleStdSymNegMode hL₁ hL₂ kMinus κ))) := by
  obtain ⟨b, lam, hb⟩ := exists_hilbertBasis_tadpoleStdOperator hL₁ hL₂ hkM
  refine ⟨b, lam, fun n ↦ ?_⟩
  obtain ⟨hmem, heig, hlam_ne⟩ := hb n
  have hbn_ne : b n ≠ 0 := by
    intro h0; have hn := b.orthonormal.1 n; rw [h0, norm_zero] at hn; norm_num at hn
  let ψ : (tadpoleStdOperator hL₁ hL₂ kMinus).domain := ⟨b n, hmem⟩
  exact ⟨⟨hmem, heig⟩, hlam_ne,
    fun φ hφ ↦ tadpoleStdOperator_eigenvalue_simple hL₁ hL₂ hkM ψ φ hbn_ne heig hφ,
    (tadpoleStdOperator_eigenpair_classification hL₁ hL₂ hkM ψ hbn_ne heig).2⟩

end Papers.arxiv_2407_06661
