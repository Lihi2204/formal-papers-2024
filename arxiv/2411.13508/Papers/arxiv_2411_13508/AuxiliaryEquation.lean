module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan P. Creedon, "Existence of All Wilton
   Ripples of the Kawahara Equation", arXiv:2411.13508 (arXiv:2411.13508v2),
   https://arxiv.org/abs/2411.13508, DOI: https://doi.org/10.1007/s00021-026-01014-9. Original
   paper copyright (c) 2026 Ryan P. Creedon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2411_13508.ClassicalBridge

/-!
# Kawahara Equation: Auxiliary Equation Solution and Quadratic Taylor Expansion

Lyapunov--Schmidt auxiliary-equation solution $u_r(a, b, c_r)$ on a local analytic neighborhood
around $(0, 0, 0)$ together with its first- and second-order Fréchet derivatives, quadratic Taylor
coefficients $u_r^{(2,0,0)}$, $u_r^{(1,1,0)}$, $u_r^{(0,2,0)}$, and cubic remainder estimates.
All results are proved under standard Lean axioms.

## Main declarations

- **Auxiliary solution**: `Papers.arxiv_2411_13508.auxParamCoordLin`,
  `Papers.arxiv_2411_13508.auxParamCoord`, `Papers.arxiv_2411_13508.auxOpen`,
  `Papers.arxiv_2411_13508.auxValOpen`, `Papers.arxiv_2411_13508.urAux`,
  `Papers.arxiv_2411_13508.ur`, `Papers.arxiv_2411_13508.analyticOnNhd_urAux`,
  `Papers.arxiv_2411_13508.analyticOnNhd_ur`,
  `Papers.arxiv_2411_13508.kawaharaAuxA_eq_zero_iff_eq_urAux`,
  `Papers.arxiv_2411_13508.kawaharaAuxG_eq_zero_iff_urAux`.
- **Taylor expansion of `ur`**: `Papers.arxiv_2411_13508.fderiv_ur_zero`,
  `Papers.arxiv_2411_13508.fderiv_fderiv_ur_zero_apply`,
  `Papers.arxiv_2411_13508.ur2Quad`,
  `Papers.arxiv_2411_13508.ur_eq_ur2Quad_add_taylorRemainder2`,
  `Papers.arxiv_2411_13508.isBigO_taylorRemainder2_ur`,
  `Papers.arxiv_2411_13508.isBigO_ur_sq`, `Papers.arxiv_2411_13508.ur200`,
  `Papers.arxiv_2411_13508.ur110`, `Papers.arxiv_2411_13508.ur020`,
  `Papers.arxiv_2411_13508.ur200_two`, `Papers.arxiv_2411_13508.ur110_two`,
  `Papers.arxiv_2411_13508.ur020_two`, `Papers.arxiv_2411_13508.ur200_ge_three`,
  `Papers.arxiv_2411_13508.ur110_ge_three`, `Papers.arxiv_2411_13508.ur020_ge_three`.

## Source correspondence

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`):
- Section 2.2 (`\label{Aeqn}`--`\label{ur_exp}`): `Papers.arxiv_2411_13508.urAux`,
  `Papers.arxiv_2411_13508.ur`, `Papers.arxiv_2411_13508.analyticOnNhd_urAux`,
  `Papers.arxiv_2411_13508.kawaharaAuxA_eq_zero_iff_eq_urAux`,
  `Papers.arxiv_2411_13508.fderiv_ur_zero`,
  `Papers.arxiv_2411_13508.isBigO_taylorRemainder2_ur`,
  `Papers.arxiv_2411_13508.isBigO_ur_sq`.
- Appendix (`\label{urlin1}`--`\label{u02_k}`): `Papers.arxiv_2411_13508.ur200`,
  `Papers.arxiv_2411_13508.ur110`, `Papers.arxiv_2411_13508.ur020`,
  `Papers.arxiv_2411_13508.ur200_two`, `Papers.arxiv_2411_13508.ur110_two`,
  `Papers.arxiv_2411_13508.ur020_two`, `Papers.arxiv_2411_13508.ur200_ge_three`,
  `Papers.arxiv_2411_13508.ur110_ge_three`, `Papers.arxiv_2411_13508.ur020_ge_three`.

## Formalization Notes

None affecting Section 2.2 or Appendix formulas (`\eqref{urlin1}`--`\eqref{u02_k}`).
-/

public section

noncomputable section

open Bifurcation Filter MeasureTheory Set Topology
open TauCeti (CircleSobolev)
open AddCircle (EvenCircleSobolev)
open scoped ContDiff Real Nat

namespace Papers.arxiv_2411_13508

local instance instFactTwoPiPosAux : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactHalfLtFourAux : Fact ((1 / 2 : ℝ) < 4) := ⟨by norm_num⟩

/-! ### 1. Auxiliary Equation Solution and Local Analytic Neighborhood -/

section AuxiliarySolution

/-- Linear combinations of `cosMode 4 1` and `cosMode 4 K` belong to the spatial kernel of
`kawaharaOp K` at `(baseSpeed K, 0)` when `2 ≤ K`. -/
theorem mem_ker_spatialFDeriv_pair {K : ℕ} (hK : 2 ≤ K) (a b : ℝ) :
    a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K ∈
      (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K)).ker := by
  rw [spatialFDeriv_kawaharaOp, mem_ker_shiftedLin_iff hK]
  exact ⟨a, b, rfl⟩

/-- Linear part of the coordinate map `(a, b, c_r) ↦ (c_r, a cos(x) + b cos(Kx))` from
`ℝ³` into `ℝ × ker(D_u F(c_0, 0))`. -/
@[expose] def auxParamCoordLin (K : ℕ) (hK : 2 ≤ K) :
    (ℝ × ℝ × ℝ) →L[ℝ]
      ℝ × (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K)).ker where
  toFun p :=
    (p.2.2, ⟨p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K,
      mem_ker_spatialFDeriv_pair hK p.1 p.2.1⟩)
  map_add' p q := by
    ext <;> simp [add_smul]; abel
  map_smul' r p := by
    ext <;> simp [smul_smul, smul_add]
  cont := by
    refine Continuous.prodMk (continuous_snd.comp continuous_snd) ?_
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.smul continuous_const).add
      ((continuous_fst.comp continuous_snd).smul continuous_const)

@[simp] theorem auxParamCoordLin_apply (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    auxParamCoordLin K hK p =
      (p.2.2, ⟨p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K,
        mem_ker_spatialFDeriv_pair hK p.1 p.2.1⟩) := rfl

/-- Affine coordinate map `(a, b, c_r) ↦ (c_0 + c_r, a cos(x) + b cos(Kx))` from
`ℝ³` into `ℝ × ker(D_u F(c_0, 0))`. -/
@[expose] def auxParamCoord (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    ℝ × (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K)).ker :=
  (baseSpeed K, 0) + auxParamCoordLin K hK p

/-- Definitional unfolding of `auxParamCoord`. -/
theorem auxParamCoord_def (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    auxParamCoord K hK p = (baseSpeed K, 0) + auxParamCoordLin K hK p := rfl

@[simp] theorem auxParamCoord_zero (K : ℕ) (hK : 2 ≤ K) :
    auxParamCoord K hK (0, 0, 0) = (baseSpeed K, 0) := by
  simp [auxParamCoord_def]

@[simp] theorem auxParamCoord_fst (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    (auxParamCoord K hK p).1 = baseSpeed K + p.2.2 := rfl

@[simp] theorem coe_auxParamCoord_snd (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    ((auxParamCoord K hK p).2 : EvenCircleSobolev 4) =
      p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K := by
  simp [auxParamCoord_def]

/-- Continuity of `auxParamCoord K hK`. -/
theorem continuous_auxParamCoord (K : ℕ) (hK : 2 ≤ K) :
    Continuous (auxParamCoord K hK) :=
  continuous_const.add (auxParamCoordLin K hK).continuous

/-- Real-analyticity of `auxParamCoord K hK` at every `p : ℝ × ℝ × ℝ`. -/
theorem analyticAt_auxParamCoord (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    AnalyticAt ℝ (auxParamCoord K hK) p :=
  analyticAt_const.add ((auxParamCoordLin K hK).analyticAt p)

private lemma auxLS_exists (K : ℕ) (hK : 2 ≤ K) :
    ∃ (U : Set (ℝ × (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K)).ker))
      (V : Set (kawaharaSplitting K hK).domCompl),
      IsOpen U ∧
      (baseSpeed K, (0 : (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K)).ker)) ∈ U ∧
      IsOpen V ∧ (0 : (kawaharaSplitting K hK).domCompl) ∈ V ∧
      AnalyticOnNhd ℝ ((kawaharaSplitting K hK).complementMap isOpen_univ
        (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
        ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
        WithTop.top_ne_zero) U ∧
      AnalyticOnNhd ℝ ((kawaharaSplitting K hK).reducedMap isOpen_univ
        (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
        ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
        WithTop.top_ne_zero) U ∧
      (∀ p ∈ U,
        (p.1, 0 + (p.2 : EvenCircleSobolev 4) +
          ((kawaharaSplitting K hK).complementMap isOpen_univ
            (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
            ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
            WithTop.top_ne_zero p : EvenCircleSobolev 4)) ∈ Set.univ ∧
        (kawaharaSplitting K hK).complementMap isOpen_univ
          (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
          ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
          WithTop.top_ne_zero p ∈ V) ∧
      ∀ p ∈ U, ∀ w ∈ V,
        ((kawaharaSplitting K hK).projRange
          (kawaharaOp K (p.1, 0 + (p.2 : EvenCircleSobolev 4) + (w : EvenCircleSobolev 4))) = 0 ↔
          w = (kawaharaSplitting K hK).complementMap isOpen_univ
            (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
            ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
            WithTop.top_ne_zero p) ∧
        (kawaharaOp K (p.1, 0 + (p.2 : EvenCircleSobolev 4) + (w : EvenCircleSobolev 4)) = 0 ↔
          w = (kawaharaSplitting K hK).complementMap isOpen_univ
            (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
            ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
            WithTop.top_ne_zero p ∧
          (kawaharaSplitting K hK).reducedMap isOpen_univ
            (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
            ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
            WithTop.top_ne_zero p = 0) :=
  (kawaharaSplitting K hK).exists_isOpen_analyticOnNhd_complementMap_reducedMap_of_analyticOnNhd
    isOpen_univ (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
    (analyticOnNhd_kawaharaOp K) (kawaharaOp_zero_snd K (baseSpeed K))

private def auxLSOpen (K : ℕ) (hK : 2 ≤ K) :
    Set (ℝ × (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K)).ker) :=
  (auxLS_exists K hK).choose

private def auxLSVOpen (K : ℕ) (hK : 2 ≤ K) :
    Set (kawaharaSplitting K hK).domCompl :=
  (auxLS_exists K hK).choose_spec.choose

private lemma auxLS_spec (K : ℕ) (hK : 2 ≤ K) :
    IsOpen (auxLSOpen K hK) ∧
      (baseSpeed K, (0 : (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K)).ker)) ∈
        auxLSOpen K hK ∧
      IsOpen (auxLSVOpen K hK) ∧
      (0 : (kawaharaSplitting K hK).domCompl) ∈ auxLSVOpen K hK ∧
      AnalyticOnNhd ℝ ((kawaharaSplitting K hK).complementMap isOpen_univ
        (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
        ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
        WithTop.top_ne_zero) (auxLSOpen K hK) ∧
      AnalyticOnNhd ℝ ((kawaharaSplitting K hK).reducedMap isOpen_univ
        (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
        ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
        WithTop.top_ne_zero) (auxLSOpen K hK) ∧
      (∀ p ∈ auxLSOpen K hK,
        (p.1, 0 + (p.2 : EvenCircleSobolev 4) +
          ((kawaharaSplitting K hK).complementMap isOpen_univ
            (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
            ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
            WithTop.top_ne_zero p : EvenCircleSobolev 4)) ∈ Set.univ ∧
        (kawaharaSplitting K hK).complementMap isOpen_univ
          (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
          ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
          WithTop.top_ne_zero p ∈ auxLSVOpen K hK) ∧
      ∀ p ∈ auxLSOpen K hK, ∀ w ∈ auxLSVOpen K hK,
        ((kawaharaSplitting K hK).projRange
          (kawaharaOp K (p.1, 0 + (p.2 : EvenCircleSobolev 4) + (w : EvenCircleSobolev 4))) = 0 ↔
          w = (kawaharaSplitting K hK).complementMap isOpen_univ
            (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
            ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
            WithTop.top_ne_zero p) ∧
        (kawaharaOp K (p.1, 0 + (p.2 : EvenCircleSobolev 4) + (w : EvenCircleSobolev 4)) = 0 ↔
          w = (kawaharaSplitting K hK).complementMap isOpen_univ
            (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
            ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
            WithTop.top_ne_zero p ∧
          (kawaharaSplitting K hK).reducedMap isOpen_univ
            (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
            ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
            WithTop.top_ne_zero p = 0) :=
  (auxLS_exists K hK).choose_spec.choose_spec

private def toDomCompl (K : ℕ) (hK : 2 ≤ K) :
    nullCompl K →L[ℝ] (kawaharaSplitting K hK).domCompl where
  toFun w := ⟨(w : EvenCircleSobolev 4), by
    rw [domCompl_kawaharaSplitting K hK]; exact w.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Continuous.subtype_mk continuous_subtype_val _

private def ofDomCompl (K : ℕ) (hK : 2 ≤ K) :
    (kawaharaSplitting K hK).domCompl →L[ℝ] nullCompl K where
  toFun w := ⟨(w : EvenCircleSobolev 4), by
    rw [← domCompl_kawaharaSplitting K hK]; exact w.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Continuous.subtype_mk continuous_subtype_val _

@[simp] private lemma coe_toDomCompl (K : ℕ) (hK : 2 ≤ K) (w : nullCompl K) :
    ((toDomCompl K hK w : _) : EvenCircleSobolev 4) = (w : EvenCircleSobolev 4) := rfl

@[simp] private lemma coe_ofDomCompl (K : ℕ) (hK : 2 ≤ K)
    (w : (kawaharaSplitting K hK).domCompl) :
    ((ofDomCompl K hK w : _) : EvenCircleSobolev 4) = (w : EvenCircleSobolev 4) := rfl

/-- Fixed open neighborhood `U_0 ⊆ ℝ³` of `(0, 0, 0)` on which the auxiliary solution `urAux` is
real-analytic and uniquely solves `kawaharaAuxA = 0` inside `auxValOpen K hK`. -/
def auxOpen (K : ℕ) (hK : 2 ≤ K) : Set (ℝ × ℝ × ℝ) :=
  auxParamCoord K hK ⁻¹' auxLSOpen K hK

/-- Fixed open neighborhood `V_0 ⊆ nullCompl K` of `0` for local uniqueness of `urAux`. -/
def auxValOpen (K : ℕ) (hK : 2 ≤ K) : Set (nullCompl K) :=
  toDomCompl K hK ⁻¹' auxLSVOpen K hK

/-- Openness of the parameter neighborhood `auxOpen K hK`. -/
theorem isOpen_auxOpen (K : ℕ) (hK : 2 ≤ K) : IsOpen (auxOpen K hK) :=
  (auxLS_spec K hK).1.preimage (continuous_auxParamCoord K hK)

/-- The origin `(0, 0, 0)` belongs to `auxOpen K hK`. -/
theorem zero_mem_auxOpen (K : ℕ) (hK : 2 ≤ K) : ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ auxOpen K hK := by
  simpa [auxOpen, auxParamCoord_zero] using (auxLS_spec K hK).2.1

/-- Filter neighborhood membership `auxOpen K hK ∈ 𝓝 (0, 0, 0)`. -/
theorem auxOpen_mem_nhds (K : ℕ) (hK : 2 ≤ K) : auxOpen K hK ∈ 𝓝 ((0, 0, 0) : ℝ × ℝ × ℝ) :=
  (isOpen_auxOpen K hK).mem_nhds (zero_mem_auxOpen K hK)

/-- Openness of the complement-value neighborhood `auxValOpen K hK`. -/
theorem isOpen_auxValOpen (K : ℕ) (hK : 2 ≤ K) : IsOpen (auxValOpen K hK) :=
  (auxLS_spec K hK).2.2.1.preimage (toDomCompl K hK).continuous

/-- Zero belongs to `auxValOpen K hK`. -/
theorem zero_mem_auxValOpen (K : ℕ) (hK : 2 ≤ K) : (0 : nullCompl K) ∈ auxValOpen K hK := by
  rw [auxValOpen, Set.mem_preimage, map_zero]
  exact (auxLS_spec K hK).2.2.2.1

/-- Implicit auxiliary-equation solution $u_r(a, b, c_r) \in \mathrm{nullCompl}\,K$. -/
def urAux (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) : nullCompl K :=
  ofDomCompl K hK ((kawaharaSplitting K hK).complementMap isOpen_univ
    (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
    ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
    WithTop.top_ne_zero (auxParamCoord K hK p))

/-- Ambient `EvenCircleSobolev 4` representative of `urAux K hK p`. -/
@[expose] def ur (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) : EvenCircleSobolev 4 :=
  (urAux K hK p : EvenCircleSobolev 4)

/-- Definitional unfolding of `ur`. -/
theorem ur_def (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    ur K hK p = (urAux K hK p : EvenCircleSobolev 4) := rfl

@[simp] theorem coe_urAux (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    (urAux K hK p : EvenCircleSobolev 4) = ur K hK p := rfl

@[simp] theorem urAux_zero (K : ℕ) (hK : 2 ≤ K) : urAux K hK (0, 0, 0) = 0 := by
  ext1; simp [urAux]

@[simp] theorem ur_zero (K : ℕ) (hK : 2 ≤ K) : ur K hK (0, 0, 0) = 0 := by
  simp [ur_def]

@[simp] theorem cosCoeffCLM_ur_one (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    EvenCircleSobolev.cosCoeffCLM 4 1 (ur K hK p) = 0 :=
  ((mem_nullCompl_iff_cosCoeff hK (ur K hK p)).mp (urAux K hK p).2).1

@[simp] theorem cosCoeffCLM_ur_K (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    EvenCircleSobolev.cosCoeffCLM 4 K (ur K hK p) = 0 :=
  ((mem_nullCompl_iff_cosCoeff hK (ur K hK p)).mp (urAux K hK p).2).2

@[simp] theorem projP_ur (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    projP 4 K (ur K hK p) = 0 :=
  (mem_nullCompl_iff K _).mp (urAux K hK p).2

@[simp] theorem projQ_ur (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    projQ 4 K (ur K hK p) = ur K hK p := by
  simp [projQ_apply]

/-- Real-analyticity of `urAux K hK` on `auxOpen K hK`. -/
theorem analyticOnNhd_urAux (K : ℕ) (hK : 2 ≤ K) :
    AnalyticOnNhd ℝ (urAux K hK) (auxOpen K hK) := by
  intro p hp
  have hψ := (auxLS_spec K hK).2.2.2.2.1 (auxParamCoord K hK p) hp
  exact ((ofDomCompl K hK).analyticAt _).comp (hψ.comp (analyticAt_auxParamCoord K hK p))

/-- Real-analyticity of `ur K hK` on `auxOpen K hK`. -/
theorem analyticOnNhd_ur (K : ℕ) (hK : 2 ≤ K) :
    AnalyticOnNhd ℝ (ur K hK) (auxOpen K hK) :=
  fun p hp ↦ ((nullCompl K).subtypeL.analyticAt _).comp (analyticOnNhd_urAux K hK p hp)

/-- Real-analyticity of `ur K hK` at `(0, 0, 0)`. -/
theorem analyticAt_ur (K : ℕ) (hK : 2 ≤ K) : AnalyticAt ℝ (ur K hK) (0, 0, 0) :=
  analyticOnNhd_ur K hK (0, 0, 0) (zero_mem_auxOpen K hK)

/-- On `auxOpen K hK`, `urAux K hK p` takes values in `auxValOpen K hK`. -/
theorem urAux_mem_auxValOpen (K : ℕ) (hK : 2 ≤ K) {p : ℝ × ℝ × ℝ} (hp : p ∈ auxOpen K hK) :
    urAux K hK p ∈ auxValOpen K hK := by
  have hmem := ((auxLS_spec K hK).2.2.2.2.2.2.1 (auxParamCoord K hK p) hp).2
  simpa [auxValOpen, urAux, toDomCompl, ofDomCompl] using hmem

/-- Local uniqueness and characterization of `urAux K hK p` as the solution of
`kawaharaAuxA K w p.1 p.2.1 p.2.2 = 0` inside `auxValOpen K hK`. -/
theorem kawaharaAuxA_eq_zero_iff_eq_urAux (K : ℕ) (hK : 2 ≤ K) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ auxOpen K hK) {w : nullCompl K} (hw : w ∈ auxValOpen K hK) :
    kawaharaAuxA K w p.1 p.2.1 p.2.2 = 0 ↔ w = urAux K hK p := by
  let S := kawaharaSplitting K hK
  have hLS := ((auxLS_spec K hK).2.2.2.2.2.2.2 (auxParamCoord K hK p) hp (toDomCompl K hK w) hw).1
  have heq : (kawaharaAuxA K w p.1 p.2.1 p.2.2 = 0) ↔
      S.projRange (kawaharaOp K ((auxParamCoord K hK p).1,
        0 + ((auxParamCoord K hK p).2 : EvenCircleSobolev 4) +
          ((toDomCompl K hK w : S.domCompl) : EvenCircleSobolev 4))) = 0 := by
    rw [kawaharaAuxA_eq_zero_iff_rangeEquationMap hK w p.1 p.2.1 p.2.2,
      S.rangeEquationMap_def, S.equivRange.symm.map_eq_zero_iff]
    simp [auxParamCoord, toDomCompl]
  rw [heq, hLS]
  constructor
  · intro h
    ext1
    exact congrArg (fun x : S.domCompl ↦ (x : EvenCircleSobolev 4)) h
  · intro h
    subst h
    exact Subtype.ext rfl

@[simp] theorem kawaharaAuxA_urAux (K : ℕ) (hK : 2 ≤ K) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ auxOpen K hK) : kawaharaAuxA K (urAux K hK p) p.1 p.2.1 p.2.2 = 0 :=
  (kawaharaAuxA_eq_zero_iff_eq_urAux K hK hp (urAux_mem_auxValOpen K hK hp)).mpr rfl

/-- Local reduction of `kawaharaAuxG = 0` to `w = urAux K hK p` and `kawaharaBifB = 0`. -/
theorem kawaharaAuxG_eq_zero_iff_urAux (K : ℕ) (hK : 2 ≤ K) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ auxOpen K hK) {w : nullCompl K} (hw : w ∈ auxValOpen K hK) :
    kawaharaAuxG K w p.1 p.2.1 p.2.2 = 0 ↔
      w = urAux K hK p ∧ kawaharaBifB K (urAux K hK p) p.1 p.2.1 p.2.2 = 0 := by
  rw [kawaharaAuxG_eq_zero_iff, kawaharaAuxA_eq_zero_iff_eq_urAux K hK hp hw]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩⟩

end AuxiliarySolution

/-! ### 2. First- and Second-Order Taylor Expansion of `ur` at `(0, 0, 0)` -/

section AuxiliaryTaylor

private lemma fderiv_comp_affine_clm {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : G → F} {x₀ : G} (hg : DifferentiableAt ℝ g x₀) (L : E →L[ℝ] G) :
    fderiv ℝ (fun p : E ↦ g (x₀ + L p)) 0 = (fderiv ℝ g x₀).comp L := by
  have hL : HasFDerivAt (fun p : E ↦ x₀ + L p) L 0 := L.hasFDerivAt.const_add x₀
  have hg' : HasFDerivAt g (fderiv ℝ g x₀) (x₀ + L 0) := by
    simpa [map_zero, add_zero] using hg.hasFDerivAt
  exact (hg'.comp (0 : E) hL).fderiv

private lemma fderiv_fderiv_comp_affine_clm {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : G → F} {x₀ : G} (hg : ContDiffAt ℝ 2 g x₀) (L : E →L[ℝ] G) (dp₁ dp₂ : E) :
    fderiv ℝ (fderiv ℝ (fun p : E ↦ g (x₀ + L p))) 0 dp₁ dp₂ =
      fderiv ℝ (fderiv ℝ g) x₀ (L dp₁) (L dp₂) := by
  have hcont : ContinuousAt (fun p : E ↦ x₀ + L p) 0 :=
    (continuous_const.add L.continuous).continuousAt
  have hev_diff : ∀ᶠ p in 𝓝 (0 : E), DifferentiableAt ℝ g (x₀ + L p) := by
    have hgd : ∀ᶠ y in 𝓝 (x₀ + L 0), ContDiffAt ℝ 1 g y := by
      simpa using (hg.of_le one_le_two).eventually (by simp)
    exact hcont.tendsto.eventually (hgd.mono fun _ hz ↦ hz.differentiableAt one_ne_zero)
  have hd1 : fderiv ℝ (fun p : E ↦ g (x₀ + L p)) =ᶠ[𝓝 (0 : E)]
      fun p ↦ (ContinuousLinearMap.compL ℝ E G F).flip L (fderiv ℝ g (x₀ + L p)) := by
    filter_upwards [hev_diff] with p hp
    have hL : HasFDerivAt (fun q : E ↦ x₀ + L q) L p := L.hasFDerivAt.const_add x₀
    exact (hp.hasFDerivAt.comp p hL).fderiv
  have hg' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x₀) (x₀ + L 0) := by
    simpa using ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hL0 : HasFDerivAt (fun p : E ↦ x₀ + L p) L 0 := L.hasFDerivAt.const_add x₀
  have hd2 : HasFDerivAt
      (fun p : E ↦ (ContinuousLinearMap.compL ℝ E G F).flip L (fderiv ℝ g (x₀ + L p)))
      (((ContinuousLinearMap.compL ℝ E G F).flip L).comp ((fderiv ℝ (fderiv ℝ g) x₀).comp L)) 0 :=
    ((ContinuousLinearMap.compL ℝ E G F).flip L).hasFDerivAt.comp (0 : E) (hg'.comp (0 : E) hL0)
  rw [hd1.fderiv_eq, hd2.fderiv]
  rfl

/-- First Fréchet derivative of `ur K hK` at `(0, 0, 0)` vanishes identically. -/
@[simp] theorem fderiv_ur_zero (K : ℕ) (hK : 2 ≤ K) :
    fderiv ℝ (ur K hK) (0, 0, 0) = 0 := by
  let S := kawaharaSplitting K hK
  let ψ := S.complementMap isOpen_univ
    (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
    ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
    WithTop.top_ne_zero
  have htriv : ∀ᶠ c : ℝ in 𝓝 (baseSpeed K), kawaharaOp K (c, 0) = 0 :=
    Eventually.of_forall (kawaharaOp_zero_snd K)
  have hψ0 : fderiv ℝ ψ (baseSpeed K, 0) = 0 :=
    S.fderiv_complementMap_zero isOpen_univ (Set.mem_univ _)
      ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn) le_top htriv
  have hψ_diff : DifferentiableAt ℝ ψ (baseSpeed K, 0) :=
    (S.contDiffAt_complementMap_base isOpen_univ (Set.mem_univ _)
      ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
      WithTop.top_ne_zero).differentiableAt WithTop.top_ne_zero
  have hur_eq : ur K hK =
      fun p ↦ S.domCompl.subtypeL (ψ ((baseSpeed K, 0) + auxParamCoordLin K hK p)) := rfl
  rw [hur_eq]
  change fderiv ℝ (fun p ↦ S.domCompl.subtypeL (ψ ((baseSpeed K, 0) + auxParamCoordLin K hK p)))
    0 = 0
  have hdiff_comp : DifferentiableAt ℝ
      (fun p ↦ ψ ((baseSpeed K, 0) + auxParamCoordLin K hK p)) 0 := by
    have hψ_diff' : DifferentiableAt ℝ ψ ((baseSpeed K, 0) + auxParamCoordLin K hK 0) := by
      rw [map_zero, add_zero]
      exact hψ_diff
    exact hψ_diff'.comp 0 (differentiableAt_const _ |>.add (auxParamCoordLin K hK).differentiableAt)
  have hcomp_fderiv : fderiv ℝ (fun p ↦ S.domCompl.subtypeL (ψ ((baseSpeed K, 0) +
      auxParamCoordLin K hK p))) 0 =
      S.domCompl.subtypeL.comp (fderiv ℝ (fun p ↦ ψ ((baseSpeed K, 0) +
        auxParamCoordLin K hK p)) 0) :=
    (S.domCompl.subtypeL.hasFDerivAt.comp 0 hdiff_comp.hasFDerivAt).fderiv
  rw [hcomp_fderiv, fderiv_comp_affine_clm hψ_diff (auxParamCoordLin K hK), hψ0]
  simp

/-- Second Fréchet derivative of `ur K hK` at `(0, 0, 0)`. -/
theorem fderiv_fderiv_ur_zero_apply (K : ℕ) (hK : 2 ≤ K) (dp₁ dp₂ : ℝ × ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (ur K hK)) (0, 0, 0) dp₁ dp₂ =
      -(2 : ℝ) • shiftedLinPseudoInv K hK (EvenCircleSobolev.inclusion (by norm_num)
        ((dp₁.1 • EvenCircleSobolev.cosMode 4 1 + dp₁.2.1 • EvenCircleSobolev.cosMode 4 K) *
         (dp₂.1 • EvenCircleSobolev.cosMode 4 1 + dp₂.2.1 • EvenCircleSobolev.cosMode 4 K))) := by
  let S := kawaharaSplitting K hK
  let ψ := S.complementMap isOpen_univ
    (Set.mem_univ (baseSpeed K, (0 : EvenCircleSobolev 4)))
    ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
    WithTop.top_ne_zero
  let g : (ℝ × ℝ × ℝ) → S.domCompl := fun p ↦ ψ ((baseSpeed K, 0) + auxParamCoordLin K hK p)
  have hψ_cd : ContDiffAt ℝ 2 ψ (baseSpeed K, 0) :=
    (S.contDiffAt_complementMap_base isOpen_univ (Set.mem_univ _)
      ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn)
      WithTop.top_ne_zero).of_le le_top
  have hg_cd : ContDiffAt ℝ 2 g 0 := by
    have hψ_cd' : ContDiffAt ℝ 2 ψ ((baseSpeed K, 0) + auxParamCoordLin K hK 0) := by
      rw [map_zero, add_zero]
      exact hψ_cd
    exact hψ_cd'.comp 0 (contDiffAt_const.add (auxParamCoordLin K hK).contDiff.contDiffAt)
  have hev_diff : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), DifferentiableAt ℝ g p :=
    (hg_cd.of_le one_le_two).eventually (by simp) |>.mono fun _ hz ↦
      hz.differentiableAt one_ne_zero
  have hd1 : fderiv ℝ (fun p ↦ S.domCompl.subtypeL (g p)) =ᶠ[𝓝 (0 : ℝ × ℝ × ℝ)]
      fun p ↦ S.domCompl.subtypeL.comp (fderiv ℝ g p) := by
    filter_upwards [hev_diff] with p hp
    exact (S.domCompl.subtypeL.hasFDerivAt.comp p hp.hasFDerivAt).fderiv
  have hg' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) 0 :=
    ((hg_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hur_eq : ur K hK = fun p ↦ S.domCompl.subtypeL (g p) := rfl
  have hclm : fderiv ℝ (fderiv ℝ (ur K hK)) (0, 0, 0) dp₁ dp₂ =
      (fderiv ℝ (fderiv ℝ g) 0 dp₁ dp₂ : EvenCircleSobolev 4) := by
    have hcomp : fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦
        (ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) S.domCompl (EvenCircleSobolev 4))
          S.domCompl.subtypeL (fderiv ℝ g p)) 0 =
        ((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) S.domCompl (EvenCircleSobolev 4))
          S.domCompl.subtypeL).comp (fderiv ℝ (fderiv ℝ g) 0) :=
      (((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) S.domCompl
        (EvenCircleSobolev 4)) S.domCompl.subtypeL).hasFDerivAt.comp (0 : ℝ × ℝ × ℝ) hg').fderiv
    rw [hur_eq]
    change fderiv ℝ (fderiv ℝ (fun p ↦ S.domCompl.subtypeL (g p))) 0 dp₁ dp₂ = _
    rw [hd1.fderiv_eq]
    change fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦
      (ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) S.domCompl (EvenCircleSobolev 4))
        S.domCompl.subtypeL (fderiv ℝ g p)) 0 dp₁ dp₂ = _
    rw [hcomp]
    rfl
  rw [hclm, show g = fun p ↦ ψ ((baseSpeed K, 0) + auxParamCoordLin K hK p) from rfl,
    fderiv_fderiv_comp_affine_clm hψ_cd (auxParamCoordLin K hK) dp₁ dp₂]
  have htriv : ∀ᶠ c : ℝ in 𝓝 (baseSpeed K), kawaharaOp K (c, 0) = 0 :=
    Eventually.of_forall (kawaharaOp_zero_snd K)
  have hψ2 := S.fderiv_fderiv_complementMap_apply_of_trivial isOpen_univ (Set.mem_univ _)
    ((analyticOnNhd_kawaharaOp K).contDiffOn isOpen_univ.uniqueDiffOn) le_top htriv
    (auxParamCoordLin K hK dp₁) (auxParamCoordLin K hK dp₂)
  rw [hψ2, Submodule.coe_neg,
    coe_equivRange_symm_projRange_kawaharaSplitting K hK,
    fderiv_fderiv_kawaharaOp]
  simp only [auxParamCoordLin_apply, map_add, map_smul, EvenCircleSobolev.inclusion_cosMode,
    shiftedLinPseudoInv_cosMode_one, shiftedLinPseudoInv_cosMode_K, smul_zero, add_zero, zero_add]
  module

/-- Explicit quadratic part $u_r^{(2)}(a, b)$ in the Taylor expansion of `ur K hK` at
`(0, 0, 0)`. -/
@[expose] def ur2Quad (K : ℕ) (hK : 2 ≤ K) (a b : ℝ) : EvenCircleSobolev 4 :=
  -shiftedLinPseudoInv K hK (EvenCircleSobolev.inclusion (by norm_num)
    ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K) ^ 2))

/-- Definitional unfolding of `ur2Quad`. -/
theorem ur2Quad_def (K : ℕ) (hK : 2 ≤ K) (a b : ℝ) :
    ur2Quad K hK a b = -shiftedLinPseudoInv K hK (EvenCircleSobolev.inclusion (by norm_num)
      ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K) ^ 2)) := rfl

private lemma half_fderiv_fderiv_ur_eq_ur2Quad (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (ur K hK)) (0, 0, 0) p p = ur2Quad K hK p.1 p.2.1 := by
  rw [fderiv_fderiv_ur_zero_apply K hK p p]
  simp only [neg_smul, smul_neg, smul_smul]
  norm_num [ur2Quad_def, sq]

/-- Exact Taylor expansion `ur K hK p = ur2Quad K hK p.1 p.2.1 + taylorRemainder2 (ur K hK) 0 p`. -/
theorem ur_eq_ur2Quad_add_taylorRemainder2 (K : ℕ) (hK : 2 ≤ K) (p : ℝ × ℝ × ℝ) :
    ur K hK p = ur2Quad K hK p.1 p.2.1 + ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) p := by
  have ht := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 (ur K hK) (0, 0, 0) p
  change ur K hK ((0 : ℝ × ℝ × ℝ) + p) = _ at ht
  rw [zero_add, ur_zero, fderiv_ur_zero, zero_add, zero_apply,
    zero_add, half_fderiv_fderiv_ur_eq_ur2Quad] at ht
  exact ht

/-- Cubic remainder bound `taylorRemainder2 (ur K hK) (0, 0, 0) =O[𝓝 0] (fun p ↦ ‖p‖ ^ 3)`. -/
theorem isBigO_taylorRemainder2_ur (K : ℕ) (hK : 2 ≤ K) :
    ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) =O[𝓝 (0 : ℝ × ℝ × ℝ)] (fun p ↦ ‖p‖ ^ 3) :=
  (analyticAt_ur K hK).isBigO_taylorRemainder2_norm

/-- Quadratic bound `ur K hK =O[𝓝 0] (fun p ↦ ‖p‖ ^ 2)`. -/
theorem isBigO_ur_sq (K : ℕ) (hK : 2 ≤ K) :
    ur K hK =O[𝓝 (0 : ℝ × ℝ × ℝ)] (fun p ↦ ‖p‖ ^ 2) := by
  have hquad : (fun p : ℝ × ℝ × ℝ ↦ ur2Quad K hK p.1 p.2.1) =O[𝓝 (0 : ℝ × ℝ × ℝ)]
      (fun p ↦ ‖p‖ ^ 2) := by
    have h12 : (fun p : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (ur K hK)) (0, 0, 0) p p) =
        fun p ↦ ur2Quad K hK p.1 p.2.1 := funext (half_fderiv_fderiv_ur_eq_ur2Quad K hK)
    rw [← h12]
    let B := fderiv ℝ (fderiv ℝ (ur K hK)) (0, 0, 0)
    refine Asymptotics.isBigO_iff.2 ⟨(1 / 2 : ℝ) * ‖B‖, Eventually.of_forall fun p ↦ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
    calc (1 / 2 : ℝ) * ‖B p p‖ ≤ (1 / 2 : ℝ) * (‖B p‖ * ‖p‖) :=
          mul_le_mul_of_nonneg_left ((B p).le_opNorm p) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (‖B‖ * ‖p‖ * ‖p‖) := by
          gcongr; exact B.le_opNorm p
      _ = (1 / 2 : ℝ) * ‖B‖ * ‖p‖ ^ 2 := by ring
  have hrem3 := isBigO_taylorRemainder2_ur K hK
  have hrem2 : ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) =O[𝓝 (0 : ℝ × ℝ × ℝ)]
      (fun p ↦ ‖p‖ ^ 2) := by
    refine hrem3.trans ?_
    refine Asymptotics.isBigO_iff.2 ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) zero_lt_one] with p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _), one_mul]
    nlinarith [norm_nonneg p]
  have hsum := hquad.add hrem2
  have heq : (fun p : ℝ × ℝ × ℝ ↦ ur2Quad K hK p.1 p.2.1 +
      ContDiff.taylorRemainder2 (ur K hK) (0, 0, 0) p) = ur K hK :=
    funext fun p ↦ (ur_eq_ur2Quad_add_taylorRemainder2 K hK p).symm
  rwa [heq] at hsum

/-- Quadratic Taylor coefficient $u_r^{(2,0,0)}$ of `ur K hK` multiplying $a^2$. -/
@[expose] def ur200 (K : ℕ) (hK : 2 ≤ K) : EvenCircleSobolev 4 :=
  -shiftedLinPseudoInv K hK ((1 / 2 : ℝ) • EvenCircleSobolev.cosMode 0 0 +
    (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 0 2)

/-- Mixed quadratic Taylor coefficient $u_r^{(1,1,0)}$ of `ur K hK` multiplying $ab$. -/
@[expose] def ur110 (K : ℕ) (hK : 2 ≤ K) : EvenCircleSobolev 4 :=
  -shiftedLinPseudoInv K hK (EvenCircleSobolev.cosMode 0 (K - 1) +
    EvenCircleSobolev.cosMode 0 (K + 1))

/-- Quadratic Taylor coefficient $u_r^{(0,2,0)}$ of `ur K hK` multiplying $b^2$. -/
@[expose] def ur020 (K : ℕ) (hK : 2 ≤ K) : EvenCircleSobolev 4 :=
  -shiftedLinPseudoInv K hK ((1 / 2 : ℝ) • EvenCircleSobolev.cosMode 0 0 +
    (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 0 (2 * K))

/-- Decomposition `ur2Quad K hK a b = a^2 • ur200 + (a * b) • ur110 + b^2 • ur020`. -/
theorem ur2Quad_eq (K : ℕ) (hK : 2 ≤ K) (a b : ℝ) :
    ur2Quad K hK a b = a ^ 2 • ur200 K hK + (a * b) • ur110 K hK + b ^ 2 • ur020 K hK := by
  have h1sq : (EvenCircleSobolev.cosMode 4 1 * EvenCircleSobolev.cosMode 4 1) =
      (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 4 0 +
        (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 4 2 := by
    rw [cosMode_mul_cosMode]; norm_num
  have h1K : (EvenCircleSobolev.cosMode 4 1 * EvenCircleSobolev.cosMode 4 K) =
      (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 4 (K - 1) +
        (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 4 (K + 1) := by
    rw [cosMode_mul_cosMode]
    have hnat : (((1 : ℕ) : ℤ) - (K : ℤ)).natAbs = K - 1 := by omega
    rw [hnat, add_comm 1 K]
  have hKsq : (EvenCircleSobolev.cosMode 4 K * EvenCircleSobolev.cosMode 4 K) =
      (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 4 0 +
        (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 4 (2 * K) := by
    rw [cosMode_mul_cosMode]
    simp [sub_self, two_mul]
  have hsq : (a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K) ^ 2 =
      a ^ 2 • ((1 / 2 : ℝ) • EvenCircleSobolev.cosMode 4 0 +
          (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 4 2) +
        (a * b) • (EvenCircleSobolev.cosMode 4 (K - 1) + EvenCircleSobolev.cosMode 4 (K + 1)) +
        b ^ 2 • ((1 / 2 : ℝ) • EvenCircleSobolev.cosMode 4 0 +
          (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 4 (2 * K)) := by
    rw [sq, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (EvenCircleSobolev.cosMode 4 K),
      h1sq, h1K, hKsq, ← sq a, ← sq b, mul_comm b a]
    module
  rw [ur2Quad_def, hsq]
  simp only [map_add, map_smul, EvenCircleSobolev.inclusion_cosMode, ur200, ur110, ur020]
  module

/-- Explicit evaluation of `ur200` at $K = 2$: `ur200 2 = -(5 / 8) • cosMode 4 0`. -/
theorem ur200_two : ur200 2 (le_refl 2) = -(5 / 8 : ℝ) • EvenCircleSobolev.cosMode 4 0 := by
  simp only [ur200, map_add, map_smul, shiftedLinPseudoInv_cosMode_K, smul_zero, add_zero,
    shiftedLinPseudoInv_cosMode_of_ne 2 (le_refl 2) (by norm_num : (0 : ℕ) ≠ 1) (by norm_num),
    shiftedLinSymbol_def]
  norm_num [smul_smul, neg_smul]

/-- Explicit evaluation of `ur110` at $K = 2$: `ur110 2 = -(1 / 8) • cosMode 4 3`. -/
theorem ur110_two : ur110 2 (le_refl 2) = -(1 / 8 : ℝ) • EvenCircleSobolev.cosMode 4 3 := by
  simp only [ur110, map_add, show (2 - 1 : ℕ) = 1 by rfl, show (2 + 1 : ℕ) = 3 by rfl,
    shiftedLinPseudoInv_cosMode_one, zero_add,
    shiftedLinPseudoInv_cosMode_of_ne 2 (le_refl 2) (by norm_num : (3 : ℕ) ≠ 1) (by norm_num),
    shiftedLinSymbol_def]
  norm_num [neg_smul]

/-- Explicit evaluation of `ur020` at $K = 2$:
`ur020 2 = -(5 / 8) • cosMode 4 0 - (1 / 72) • cosMode 4 4`. -/
theorem ur020_two :
    ur020 2 (le_refl 2) =
      -(5 / 8 : ℝ) • EvenCircleSobolev.cosMode 4 0 -
        (1 / 72 : ℝ) • EvenCircleSobolev.cosMode 4 4 := by
  simp only [ur020, map_add, map_smul, show (2 * 2 : ℕ) = 4 by rfl,
    shiftedLinPseudoInv_cosMode_of_ne 2 (le_refl 2) (by norm_num : (0 : ℕ) ≠ 1) (by norm_num),
    shiftedLinPseudoInv_cosMode_of_ne 2 (le_refl 2) (by norm_num : (4 : ℕ) ≠ 1) (by norm_num),
    shiftedLinSymbol_def]
  norm_num [smul_smul, neg_add_rev, sub_eq_add_neg, add_comm]

/-- Explicit cosine-mode formula for `ur200 K` when $K \ge 3$. -/
theorem ur200_ge_three {K : ℕ} (hK : 3 ≤ K) :
    ur200 K (by omega) =
      -(2 * baseSpeed K)⁻¹ • EvenCircleSobolev.cosMode 4 0 -
        (2 * shiftedLinSymbol K 2)⁻¹ • EvenCircleSobolev.cosMode 4 2 := by
  have hsym0 : shiftedLinSymbol K ((0 : ℕ) : ℤ) = baseSpeed K := by
    rw [shiftedLinSymbol_def, baseSpeed_eq]; simp
  simp only [ur200, map_add, map_smul,
    shiftedLinPseudoInv_cosMode_of_ne K (by omega) (by omega : (0 : ℕ) ≠ 1) (by omega),
    shiftedLinPseudoInv_cosMode_of_ne K (by omega) (by omega : (2 : ℕ) ≠ 1) (by omega),
    hsym0, smul_smul]
  norm_num [sub_eq_add_neg, mul_inv, mul_comm, neg_add_rev]
  ring_nf

/-- Explicit cosine-mode formula for `ur110 K` when $K \ge 3$. -/
theorem ur110_ge_three {K : ℕ} (hK : 3 ≤ K) :
    ur110 K (by omega) =
      -(shiftedLinSymbol K (K - 1))⁻¹ • EvenCircleSobolev.cosMode 4 (K - 1) -
        (shiftedLinSymbol K (K + 1))⁻¹ • EvenCircleSobolev.cosMode 4 (K + 1) := by
  have hKm : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
  have hKp : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by omega
  simp only [ur110, map_add,
    shiftedLinPseudoInv_cosMode_of_ne K (by omega) (by omega : K - 1 ≠ 1) (by omega),
    shiftedLinPseudoInv_cosMode_of_ne K (by omega) (by omega : K + 1 ≠ 1) (by omega)]
  rw [hKm, hKp]
  module

/-- Explicit cosine-mode formula for `ur020 K` when $K \ge 3$. -/
theorem ur020_ge_three {K : ℕ} (hK : 3 ≤ K) :
    ur020 K (by omega) =
      -(2 * baseSpeed K)⁻¹ • EvenCircleSobolev.cosMode 4 0 -
        (2 * shiftedLinSymbol K (2 * K))⁻¹ • EvenCircleSobolev.cosMode 4 (2 * K) := by
  have hsym0 : shiftedLinSymbol K ((0 : ℕ) : ℤ) = baseSpeed K := by
    rw [shiftedLinSymbol_def, baseSpeed_eq]; simp
  have h2K : ((2 * K : ℕ) : ℤ) = 2 * (K : ℤ) := by push_cast; ring
  simp only [ur020, map_add, map_smul,
    shiftedLinPseudoInv_cosMode_of_ne K (by omega) (by omega : (0 : ℕ) ≠ 1) (by omega),
    shiftedLinPseudoInv_cosMode_of_ne K (by omega) (by omega : 2 * K ≠ 1) (by omega),
    hsym0, h2K, smul_smul]
  norm_num [sub_eq_add_neg, mul_inv, mul_comm, neg_add_rev]
  ring_nf

end AuxiliaryTaylor

end Papers.arxiv_2411_13508

end
