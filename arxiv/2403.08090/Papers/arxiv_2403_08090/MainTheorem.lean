module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erlend Grong, Sylvie Vega-Molino,
   "Controllability on landmark manifolds for shapes and neural ODEs", arXiv:2403.08090,
   https://arxiv.org/abs/2403.08090, DOI: https://doi.org/10.1007/s00498-026-00435-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08090.HigherDim
public import Papers.arxiv_2403_08090.LowDim

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Main Controllability Theorem, 1D Sharpness, Proof-Step Counterexamples, and Witnesses

This module assembles the unified main result of Grong–Vega-Molino (`arXiv:2403.08090`, Section 1,
Theorem 1.1) across all dimensions `d ≥ 1` on `EuclideanSpace ℝ (Fin d)`, proves sharpness of the
order-preservation hypothesis in dimension one, formalizes compiling counterexamples to the four
proof-step discrepancies recorded in `README.md#formalization-notes`, and verifies intended-domain
non-vacuity on
concrete non-degenerate landmark configurations in dimensions `1`, `2`, and `3`.

## Main declarations

- **Dimension-one Euclidean bridge**: `Papers.arxiv_2403_08090.lineToReal`,
  `Papers.arxiv_2403_08090.polyOneX0`, `Papers.arxiv_2403_08090.polyOneX3`,
  `Papers.arxiv_2403_08090.vfOnePolyX0`, `Papers.arxiv_2403_08090.vfOnePolyX3`,
  `Papers.arxiv_2403_08090.isHomogeneous_polyOneX3`,
  `Papers.arxiv_2403_08090.alternatingFlow_dimOne_euclidean`.
- **Unified generators & Main Theorem**:
  `Papers.arxiv_2403_08090.mainPolyX`, `Papers.arxiv_2403_08090.mainPolyY`,
  `Papers.arxiv_2403_08090.mainVFX`, `Papers.arxiv_2403_08090.mainVFY`,
  `Papers.arxiv_2403_08090.isHomogeneous_mainPolyX`,
  `Papers.arxiv_2403_08090.isHomogeneous_mainPolyY`,
  `Papers.arxiv_2403_08090.mainVFX_const`,
  `Papers.arxiv_2403_08090.controllability_mainVF_of_one_lt`,
  `Papers.arxiv_2403_08090.flowOrbit_mainVF_of_one_lt`,
  `Papers.arxiv_2403_08090.alternatingFlow_mainVF_of_one_lt`,
  `Papers.arxiv_2403_08090.main_theorem_of_one_lt`,
  `Papers.arxiv_2403_08090.main_theorem_dimOne`,
  `Papers.arxiv_2403_08090.landmarkManifoldIn`,
  `Papers.arxiv_2403_08090.controllability_mainVF_open`.
- **Dimension-one sharpness**:
  `Papers.arxiv_2403_08090.sameRelativeOrder_of_paperAlternatingFlow`,
  `Papers.arxiv_2403_08090.not_alternatingFlow_dimOne_of_not_sameRelativeOrder`,
  `Papers.arxiv_2403_08090.not_mem_horizontalOrbit_dimOne_of_not_sameRelativeOrder`.
- **Proof-step discrepancy witnesses (`README.md#formalization-notes`)**:
  `Papers.arxiv_2403_08090.erratum_dimTwo_holoBracket_ne`,
  `Papers.arxiv_2403_08090.erratum_dimTwo_mlieBracket_ne`,
  `Papers.arxiv_2403_08090.erratum_higherDim_deg1_d3_eq`,
  `Papers.arxiv_2403_08090.erratum_higherDim_deg1_d3_ne`,
  `Papers.arxiv_2403_08090.erratum_higherDim_ad3_coeff_ne`,
  `Papers.arxiv_2403_08090.erratum_higherDim_ad3_cancel_ne`,
  `Papers.arxiv_2403_08090.erratum_polynomials_proof_homogeneous_impossible`.
- **Intended-domain non-vacuity witnesses**:
  `Papers.arxiv_2403_08090.nonVacuity_dimOne_ordered_pair`,
  `Papers.arxiv_2403_08090.nonVacuity_dimOne_reversed_impossible`,
  `Papers.arxiv_2403_08090.nonVacuity_dimTwo_three_landmarks`,
  `Papers.arxiv_2403_08090.nonVacuity_dimThree_three_landmarks`.

## Source correspondence

- `main.tex` (`arXiv:2403.08090`, Section 1):
  - Theorem 1.1 (`\label{th:MAIN}`, lines 184–190) and generator table (lines 193–200):
    `mainPolyX`, `mainPolyY`, `mainVFX`, `mainVFY`, `main_theorem_of_one_lt`,
    `main_theorem_dimOne`, `alternatingFlow_mainVF_of_one_lt`.
  - Remark 2.3 (lines 249–253): `controllability_mainVF_of_one_lt`,
    `flowOrbit_mainVF_of_one_lt`.
  - Local open-subset remark (line 191): `landmarkManifoldIn`, `controllability_mainVF_open`.
  - Dimension-one order obstruction (lines 191, 299):
    `not_alternatingFlow_dimOne_of_not_sameRelativeOrder`,
    `not_mem_horizontalOrbit_dimOne_of_not_sameRelativeOrder`.

## Formalization Notes

All theorem and lemma statements in `arXiv:2403.08090` hold as stated. Compiling counterexamples
to four intermediate proof steps (`main.tex` lines 383, 463–464, 489, and 531/535) are proved in
section `ProofStepCounterexamples` below and summarized in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_08090

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold

section DimOneEuclideanBridge

/-- Canonical real-linear homeomorphism `EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ` projecting onto
coordinate `0`. -/
def lineToReal : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 ![r]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by apply PiLp.ext; intro i; fin_cases i; rfl
  right_inv _ := rfl
  continuous_toFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  continuous_invFun :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)

/-- Forward evaluation of `lineToReal`. -/
@[simp]
lemma lineToReal_apply (x : EuclideanSpace ℝ (Fin 1)) : lineToReal x = x 0 := rfl

/-- Inverse evaluation of `lineToReal` at coordinate `0`. -/
@[simp]
lemma lineToReal_symm_apply_zero (r : ℝ) : lineToReal.symm r 0 = r := rfl

/-- Constant polynomial generator `∂_x` on `ℝ¹`. -/
def polyOneX0 : Fin 1 → MvPolynomial (Fin 1) ℝ := polyCoordVF 1 0

/-- Homogeneous cubic polynomial generator `x^3 ∂_x` on `ℝ¹`. -/
def polyOneX3 : Fin 1 → MvPolynomial (Fin 1) ℝ := polyCoordVF ((MvPolynomial.X 0) ^ 3) 0

/-- Smooth constant vector field `∂_x` on `EuclideanSpace ℝ (Fin 1)`. -/
def vfOnePolyX0 :
    Π x : EuclideanSpace ℝ (Fin 1), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x :=
  evalPolyVF 1 polyOneX0

/-- Smooth homogeneous cubic vector field `x^3 ∂_x` on `EuclideanSpace ℝ (Fin 1)`. -/
def vfOnePolyX3 :
    Π x : EuclideanSpace ℝ (Fin 1), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x :=
  evalPolyVF 1 polyOneX3

/-- Every component of `polyOneX0` is homogeneous of degree `0`. -/
lemma isHomogeneous_polyOneX0 (k : Fin 1) : (polyOneX0 k).IsHomogeneous 0 := by
  fin_cases k
  simpa [polyOneX0] using MvPolynomial.isHomogeneous_C (Fin 1) (1 : ℝ)

/-- Every component of `polyOneX3` is homogeneous of degree `3`. -/
lemma isHomogeneous_polyOneX3 (k : Fin 1) : (polyOneX3 k).IsHomogeneous 3 := by
  fin_cases k
  simpa [polyOneX3] using MvPolynomial.isHomogeneous_X_pow (R := ℝ) (0 : Fin 1) 3

/-- Transport of valid alternating flows along a `C^1`-related continuous linear equivalence
between real normed spaces. -/
private lemma paperAlternatingFlow_map_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    {X₁ Y₁ : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    {X₂ Y₂ : Π y : F, TangentSpace 𝓘(ℝ, F) y}
    (hX₂ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1 (T% X₂))
    (hY₂ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1 (T% Y₂))
    (hrelX : ∀ x : E, e (X₁ x) = X₂ (e x))
    (hrelY : ∀ x : E, e (Y₁ x) = Y₂ (e x)) :
    ∀ {l : ℕ} {s t : Fin l → ℝ} {x : E},
      PaperAlternatingFlowValid 𝓘(ℝ, E) X₁ Y₁ s t x →
      PaperAlternatingFlowValid 𝓘(ℝ, F) X₂ Y₂ s t (e x) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, F) X₂ Y₂ s t (e x) =
        e (evalPaperAlternatingFlow 𝓘(ℝ, E) X₁ Y₁ s t x) := by
  have he_md : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) e :=
    (e.contDiff (n := (∞ : ℕ∞ω))).contMDiff.mdifferentiable (by simp)
  have hmf : ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e x v = e v := fun x v ↦
    DFunLike.congr_fun e.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv v
  have hdomX : ∀ {τ : ℝ} {x : E}, (τ, x) ∈ TauCeti.flowDomain X₁ →
      (τ, e x) ∈ TauCeti.flowDomain X₂ := fun {τ x} h ↦ by
    rw [TauCeti.mem_flowDomain] at h ⊢
    exact he_md.maximalIntegralCurveInterval_subset (fun y ↦ by rw [hmf]; exact hrelX y) x h
  have hdomY : ∀ {τ : ℝ} {x : E}, (τ, x) ∈ TauCeti.flowDomain Y₁ →
      (τ, e x) ∈ TauCeti.flowDomain Y₂ := fun {τ x} h ↦ by
    rw [TauCeti.mem_flowDomain] at h ⊢
    exact he_md.maximalIntegralCurveInterval_subset (fun y ↦ by rw [hmf]; exact hrelY y) x h
  have hflowX : ∀ {τ : ℝ} {x : E}, (τ, x) ∈ TauCeti.flowDomain X₁ →
      TauCeti.flowOf X₂ τ (e x) = e (TauCeti.flowOf X₁ τ x) := fun h ↦
    (he_md.apply_flowOf hX₂ (fun y ↦ by rw [hmf]; exact hrelX y) h).symm
  have hflowY : ∀ {τ : ℝ} {x : E}, (τ, x) ∈ TauCeti.flowDomain Y₁ →
      TauCeti.flowOf Y₂ τ (e x) = e (TauCeti.flowOf Y₁ τ x) := fun h ↦
    (he_md.apply_flowOf hY₂ (fun y ↦ by rw [hmf]; exact hrelY y) h).symm
  intro l
  induction l with
  | zero => intro _ _ _ _; exact ⟨trivial, rfl⟩
  | succ l ih =>
    rintro s t x ⟨hval, ht_dom, hs_dom⟩
    obtain ⟨hval', heq'⟩ := ih hval
    have ht' : (t 0, evalPaperAlternatingFlow 𝓘(ℝ, F) X₂ Y₂ (Fin.tail s) (Fin.tail t) (e x)) ∈
        TauCeti.flowDomain Y₂ := heq'.symm ▸ hdomY ht_dom
    have hYeq : TauCeti.flowOf Y₂ (t 0)
        (evalPaperAlternatingFlow 𝓘(ℝ, F) X₂ Y₂ (Fin.tail s) (Fin.tail t) (e x)) =
        e (TauCeti.flowOf Y₁ (t 0)
          (evalPaperAlternatingFlow 𝓘(ℝ, E) X₁ Y₁ (Fin.tail s) (Fin.tail t) x)) := by
      rw [heq']; exact hflowY ht_dom
    have hs' : (s 0, TauCeti.flowOf Y₂ (t 0)
        (evalPaperAlternatingFlow 𝓘(ℝ, F) X₂ Y₂ (Fin.tail s) (Fin.tail t) (e x))) ∈
        TauCeti.flowDomain X₂ := hYeq.symm ▸ hdomX hs_dom
    refine ⟨⟨hval', ht', hs'⟩, ?_⟩
    simp only [evalPaperAlternatingFlow_succ]
    rw [hYeq]
    exact hflowX hs_dom

/-- **Simultaneous 1D Alternating-Flow Steering on `EuclideanSpace ℝ (Fin 1)`**:
Any two injective `n`-tuples `x, y : Fin n → EuclideanSpace ℝ (Fin 1)` with the same relative order
are steered simultaneously by a valid nonempty alternating composition of flows of `∂_x` and
`x^3 ∂_x`. -/
theorem alternatingFlow_dimOne_euclidean {n : ℕ}
    {x y : Fin n → EuclideanSpace ℝ (Fin 1)}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hord : SameRelativeOrder (fun i ↦ x i 0) (fun i ↦ y i 0)) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ, ∀ i : Fin n,
      PaperAlternatingFlowValid 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) vfOnePolyX0 vfOnePolyX3 s t (x i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) vfOnePolyX0 vfOnePolyX3 s t (x i) =
        y i := by
  have hx' : Function.Injective (fun i ↦ x i 0) := lineToReal.injective.comp hx
  have hy' : Function.Injective (fun i ↦ y i 0) := lineToReal.injective.comp hy
  obtain ⟨l, hl, s, t, hsteer⟩ := alternatingFlow_dimOne_sameRelativeOrder hx' hy' hord
  have hrel0 : ∀ r : ℝ, lineToReal.symm (vfOneX₀ r) = vfOnePolyX0 (lineToReal.symm r) := fun r ↦ by
    apply PiLp.ext; intro k; fin_cases k
    change (lineToReal.symm 1).ofLp 0 = MvPolynomial.eval _ (polyOneX0 0)
    simp [polyOneX0]
  have hrel3 : ∀ r : ℝ, lineToReal.symm (vfOneX₃ r) = vfOnePolyX3 (lineToReal.symm r) := fun r ↦ by
    apply PiLp.ext; intro k; fin_cases k
    change (lineToReal.symm (r ^ 3)).ofLp 0 = MvPolynomial.eval _ (polyOneX3 0)
    simp [polyOneX3]
  refine ⟨l, hl, s, t, fun i ↦ ?_⟩
  obtain ⟨hval, heq⟩ := hsteer i
  obtain ⟨hval', heq'⟩ := paperAlternatingFlow_map_cle lineToReal.symm
    ((contMDiff_evalPolyVF 1 polyOneX0).of_le (by simp))
    ((contMDiff_evalPolyVF 1 polyOneX3).of_le (by simp)) hrel0 hrel3 hval
  have hxi : lineToReal.symm (x i 0) = x i := lineToReal.symm_apply_apply (x i)
  have hyi : lineToReal.symm (y i 0) = y i := lineToReal.symm_apply_apply (y i)
  rw [hxi] at hval' heq'
  exact ⟨hval', heq'.trans (by rw [heq, hyi])⟩

end DimOneEuclideanBridge

section UnifiedMainTheorem

/-- Constant polynomial generator `X = ∂_{x^1}` on `ℝ^d` (`d ≥ 1`). -/
def mainPolyX (d : ℕ) (hd : 1 ≤ d) : Fin d → MvPolynomial (Fin d) ℝ :=
  polyCoordVF 1 ⟨0, hd⟩

/-- Homogeneous cubic polynomial generator `Y` on `ℝ^d` (`d ≥ 1`), matching `x^3 ∂_x` (`d = 1`),
`-y(3x^2 - y^2) ∂_x + x(x^2 - 3y^2) ∂_y` (`d = 2`), and `‖x‖² ∑_j x^j ∂_{j+1}` (`d ≥ 3`). -/
def mainPolyY : (d : ℕ) → 1 ≤ d → (Fin d → MvPolynomial (Fin d) ℝ)
  | 0, hd => (Nat.not_succ_le_zero 0 hd).elim
  | 1, _ => polyOneX3
  | 2, _ => polyTwoX13
  | d + 3, _ => polyHigherY (d + 3) (Nat.le_add_left 3 d)

/-- Smooth constant vector field `X = ∂_{x^1}` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
def mainVFX (d : ℕ) (hd : 1 ≤ d) :
    Π x : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  evalPolyVF d (mainPolyX d hd)

/-- Smooth homogeneous cubic vector field `Y` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
def mainVFY (d : ℕ) (hd : 1 ≤ d) :
    Π x : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  evalPolyVF d (mainPolyY d hd)

/-- Every component of `mainPolyX d hd` is homogeneous of degree `0`. -/
lemma isHomogeneous_mainPolyX (d : ℕ) (hd : 1 ≤ d) (k : Fin d) :
    (mainPolyX d hd k).IsHomogeneous 0 := by
  rw [mainPolyX, polyCoordVF_apply]
  split_ifs
  · simpa using MvPolynomial.isHomogeneous_C (Fin d) (1 : ℝ)
  · exact MvPolynomial.isHomogeneous_zero _ _ 0

/-- Every component of `mainPolyY d hd` is homogeneous of degree `3`. -/
lemma isHomogeneous_mainPolyY : ∀ (d : ℕ) (hd : 1 ≤ d) (k : Fin d),
    (mainPolyY d hd k).IsHomogeneous 3
  | 0, hd, _ => (Nat.not_succ_le_zero 0 hd).elim
  | 1, _, k => isHomogeneous_polyOneX3 k
  | 2, _, k => isHomogeneous_polyTwoX13 k
  | d + 3, _, k => isHomogeneous_polyHigherY (d + 3) (Nat.le_add_left 3 d) k

/-- `mainVFX d hd` equals the standard constant coordinate field `coordPartial ⟨0, hd⟩`. -/
lemma mainVFX_eq_coordPartial (d : ℕ) (hd : 1 ≤ d) :
    mainVFX d hd = coordPartial ⟨0, hd⟩ := by
  funext x; apply PiLp.ext; intro k
  rw [mainVFX, evalPolyVF_apply, mainPolyX, polyCoordVF_apply, coordPartial_apply]
  split_ifs <;> simp

/-- `mainVFX d hd` is a constant vector field on `EuclideanSpace ℝ (Fin d)`. -/
lemma mainVFX_const (d : ℕ) (hd : 1 ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    mainVFX d hd x = mainVFX d hd y := by
  rw [mainVFX_eq_coordPartial]; rfl

/-- Smoothness (`C^∞`) of `mainVFX d hd`. -/
lemma contMDiff_mainVFX (d : ℕ) (hd : 1 ≤ d) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).tangent ∞
      (T% (mainVFX d hd)) :=
  contMDiff_evalPolyVF d (mainPolyX d hd)

/-- Smoothness (`C^∞`) of `mainVFY d hd`. -/
lemma contMDiff_mainVFY (d : ℕ) (hd : 1 ≤ d) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).tangent ∞
      (T% (mainVFY d hd)) :=
  contMDiff_evalPolyVF d (mainPolyY d hd)

private lemma mainVFX_two_eq : mainVFX 2 (by omega) = vfTwoX0 0 := by
  rw [mainVFX, vfTwoX0_zero_eq_evalPolyVF]
  congr 1; funext k; fin_cases k <;> simp [mainPolyX, polyTwoX00_apply]

private lemma mainVFY_two_eq : mainVFY 2 (by omega) = vfTwoX1 3 := by
  rw [vfTwoX1_three_eq_evalPolyVF]; rfl

/-- **Bracket-Generating Family for All `d > 1`**:
For every `d > 1` and every `n : ℕ`, `{ℓ (mainVFX d), ℓ (mainVFY d)}` is bracket-generating on
`LandmarkManifold n (EuclideanSpace ℝ (Fin d))`. -/
theorem isBracketGeneratingFamily_mainVF_of_one_lt (n : ℕ) {d : ℕ} (hd : 1 < d) :
    Manifold.IsBracketGeneratingFamily 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      {liftVectorField n (mainVFX d (by omega)), liftVectorField n (mainVFY d (by omega))} := by
  match d, hd with
  | 2, _ =>
    rw [mainVFX_two_eq, mainVFY_two_eq]
    exact isBracketGeneratingFamily_dimTwo n
  | d + 3, _ =>
    exact isBracketGeneratingFamily_higherDim n (d + 3) (Nat.le_add_left 3 d)

/-- **Complete Horizontal Controllability for All `d > 1`**:
For every `d > 1` and every `n : ℕ`, the horizontal orbit of `span {ℓ X, ℓ Y}` on `LM^n(ℝ^d)` is
the entire landmark manifold. -/
theorem controllability_mainVF_of_one_lt (n : ℕ) {d : ℕ} (hd : 1 < d)
    (q : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d)))) :
    Manifold.horizontalOrbit 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      (liftDistribution n {mainVFX d (by omega), mainVFY d (by omega)}) q = Set.univ := by
  match d, hd with
  | 2, _ =>
    rw [mainVFX_two_eq, mainVFY_two_eq]
    exact controllability_dimTwo n q
  | d + 3, _ =>
    exact controllability_higherDim n (d + 3) (Nat.le_add_left 3 d) q

/-- **Global Flow-Orbit Accessibility for All `d > 1`**:
For every `d > 1` and every `n : ℕ`, the flow orbit of `{ℓ X, ℓ Y}` on `LM^n(ℝ^d)` is the entire
landmark manifold. -/
theorem flowOrbit_mainVF_of_one_lt (n : ℕ) {d : ℕ} (hd : 1 < d)
    (q : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d)))) :
    Manifold.flowOrbit 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      {liftVectorField n (mainVFX d (by omega)), liftVectorField n (mainVFY d (by omega))} q =
      Set.univ := by
  match d, hd with
  | 2, _ =>
    rw [mainVFX_two_eq, mainVFY_two_eq]
    exact flowOrbit_dimTwo n q
  | d + 3, _ =>
    exact flowOrbit_higherDim n (d + 3) (Nat.le_add_left 3 d) q

/-- **Explicit Simultaneous Alternating-Flow Steering for All `d > 1`**:
For any `d > 1`, any `n : ℕ`, and any two configurations of `n` pairwise distinct points
`x, y : Fin n → EuclideanSpace ℝ (Fin d)`, there exist `l ≥ 1` and `s, t : Fin l → ℝ` such that
`e^{s_0 X} ∘ e^{t_0 Y} ∘ ⋯ ∘ e^{s_{l-1} X} ∘ e^{t_{l-1} Y}(x_i) = y_i` holds simultaneously for
every `i : Fin n`, with `X = mainVFX d` and `Y = mainVFY d`. -/
theorem alternatingFlow_mainVF_of_one_lt {d : ℕ} (hd : 1 < d) {n : ℕ}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ, ∀ i : Fin n,
      PaperAlternatingFlowValid 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (mainVFX d (by omega)) (mainVFY d (by omega)) s t (x i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (mainVFX d (by omega)) (mainVFY d (by omega)) s t (x i) = y i := by
  match d, hd with
  | 2, _ =>
    rw [mainVFX_two_eq, mainVFY_two_eq]
    exact alternatingFlow_dimTwo hx hy
  | d + 3, _ =>
    exact alternatingFlow_higherDim (Nat.le_add_left 3 d) hx hy

/-- **Main Exact Universal Interpolation Theorem (`d > 1`)**:
For any dimension `d > 1`, there exist a constant vector field `X = evalPolyVF d P_X` and a
homogeneous cubic polynomial vector field `Y = evalPolyVF d P_Y` on `ℝ^d` such that for every
`n : ℕ` (in particular every `n ≥ 1`) and any two `n`-tuples `x, y` of distinct points in `ℝ^d`,
there exist `l ≥ 1` and times `s, t : Fin l → ℝ` steering every `x_i` to `y_i` simultaneously
along the valid alternating flow `e^{s_0 X} ∘ e^{t_0 Y} ∘ ⋯ ∘ e^{s_{l-1} X} ∘ e^{t_{l-1} Y}`. -/
theorem main_theorem_of_one_lt {d : ℕ} (hd : 1 < d) :
    ∃ (P_X P_Y : Fin d → MvPolynomial (Fin d) ℝ),
      (∀ x y : EuclideanSpace ℝ (Fin d), evalPolyVF d P_X x = evalPolyVF d P_X y) ∧
      (∀ k : Fin d, (P_X k).IsHomogeneous 0) ∧
      (∀ k : Fin d, (P_Y k).IsHomogeneous 3) ∧
      (∀ (n : ℕ) (x y : Fin n → EuclideanSpace ℝ (Fin d)),
        Function.Injective x → Function.Injective y →
        ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ, ∀ i : Fin n,
          PaperAlternatingFlowValid 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
            (evalPolyVF d P_X) (evalPolyVF d P_Y) s t (x i) ∧
          evalPaperAlternatingFlow 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
            (evalPolyVF d P_X) (evalPolyVF d P_Y) s t (x i) = y i) :=
  ⟨mainPolyX d (by omega), mainPolyY d (by omega), mainVFX_const d (by omega),
    isHomogeneous_mainPolyX d (by omega), isHomogeneous_mainPolyY d (by omega),
    fun _ _ _ hx hy ↦ alternatingFlow_mainVF_of_one_lt hd hx hy⟩

/-- **Main Exact Universal Interpolation Theorem (`d = 1`)**:
In dimension one (`EuclideanSpace ℝ (Fin 1)`), there exist a constant vector field
`X = evalPolyVF 1 P_X` and a homogeneous cubic polynomial vector field `Y = evalPolyVF 1 P_Y` such
that for every `n : ℕ` and any two `n`-tuples `x, y` of distinct points with the same relative
order, there exist `l ≥ 1` and times `s, t : Fin l → ℝ` steering every `x_i` to `y_i`
simultaneously along the valid alternating flow composition. -/
theorem main_theorem_dimOne :
    ∃ (P_X P_Y : Fin 1 → MvPolynomial (Fin 1) ℝ),
      (∀ x y : EuclideanSpace ℝ (Fin 1), evalPolyVF 1 P_X x = evalPolyVF 1 P_X y) ∧
      (∀ k : Fin 1, (P_X k).IsHomogeneous 0) ∧
      (∀ k : Fin 1, (P_Y k).IsHomogeneous 3) ∧
      (∀ (n : ℕ) (x y : Fin n → EuclideanSpace ℝ (Fin 1)),
        Function.Injective x → Function.Injective y →
        SameRelativeOrder (fun i ↦ x i 0) (fun i ↦ y i 0) →
        ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ, ∀ i : Fin n,
          PaperAlternatingFlowValid 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
            (evalPolyVF 1 P_X) (evalPolyVF 1 P_Y) s t (x i) ∧
          evalPaperAlternatingFlow 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
            (evalPolyVF 1 P_X) (evalPolyVF 1 P_Y) s t (x i) = y i) :=
  ⟨polyOneX0, polyOneX3, mainVFX_const 1 le_rfl, isHomogeneous_polyOneX0,
    isHomogeneous_polyOneX3, fun _ _ _ hx hy hord ↦ alternatingFlow_dimOne_euclidean hx hy hord⟩

/-- Open `n`-landmark submanifold `LM^n(Ω)` inside an open subset `Ω ⊆ ℝ^d`. -/
def landmarkManifoldIn (n : ℕ) {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    TopologicalSpace.Opens (Fin n → EuclideanSpace ℝ (Fin d)) :=
  ⟨(LandmarkManifold n (EuclideanSpace ℝ (Fin d))).1 ∩ ⋂ i : Fin n, (fun x ↦ x i) ⁻¹' Ω.1,
    (LandmarkManifold n (EuclideanSpace ℝ (Fin d))).isOpen.inter
      (isOpen_iInter_of_finite fun i ↦ Ω.isOpen.preimage (continuous_apply i))⟩

/-- Inclusion of `landmarkManifoldIn n Ω` into `LandmarkManifold n (ℝ^d)`. -/
lemma landmarkManifoldIn_le (n : ℕ) {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    landmarkManifoldIn n Ω ≤ LandmarkManifold n (EuclideanSpace ℝ (Fin d)) :=
  fun _ hx ↦ hx.1

/-- Restriction of a smooth vector field from an open submanifold `V ⊆ F` to a smaller open
submanifold `U ≤ V` commutes with `VectorField.mlieBracket`. -/
private lemma mlieBracket_restrict_opens {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {U V : TopologicalSpace.Opens F} (hUV : U ≤ V)
    {X Y : Π q : ↥V, TangentSpace 𝓘(ℝ, F) q}
    (hX : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1 (T% X))
    (hY : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1 (T% Y)) :
    VectorField.mlieBracket 𝓘(ℝ, F)
        (fun p : ↥U ↦ (X ⟨p.1, hUV p.2⟩ : TangentSpace 𝓘(ℝ, F) p))
        (fun p : ↥U ↦ (Y ⟨p.1, hUV p.2⟩ : TangentSpace 𝓘(ℝ, F) p)) =
      fun p : ↥U ↦ VectorField.mlieBracket 𝓘(ℝ, F) X Y ⟨p.1, hUV p.2⟩ := by
  let ι : ↥U → ↥V := fun p ↦ ⟨p.1, hUV p.2⟩
  have h2le : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]; simp
  have : IsManifold 𝓘(ℝ, F) (minSmoothness ℝ 2) ↥U := IsManifold.of_le (n := ∞) h2le
  have : IsManifold 𝓘(ℝ, F) (minSmoothness ℝ 2) ↥V := IsManifold.of_le (n := ∞) h2le
  have hι_chart (p : ↥U) : writtenInExtChartAt 𝓘(ℝ, F) 𝓘(ℝ, F) p ι =ᶠ[𝓝 p.1] id := by
    filter_upwards [U.isOpen.mem_nhds p.2] with y hy
    change (chartAt F (ι p)) (ι ((chartAt F p).symm y)) = y
    have hmem : y ∈ (chartAt F p).target := by
      rw [TopologicalSpace.Opens.chartAt_eq]
      exact ⟨trivial, by simpa [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe] using hy⟩
    exact (chartAt F p).right_inv hmem
  have hι_cd : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ ι := fun p ↦ by
    rw [contMDiffAt_iff]
    refine ⟨(continuous_subtype_val.subtype_mk _).continuousAt, ?_⟩
    have hpt : extChartAt 𝓘(ℝ, F) p p = p.1 := rfl
    rw [hpt, modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
    exact contDiffAt_id.congr_of_eventuallyEq (hι_chart p)
  have hι_mf (p : ↥U) (v : TangentSpace 𝓘(ℝ, F) p) :
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ι p v = v := by
    have hhas : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F) ι p (ContinuousLinearMap.id ℝ F) := by
      refine ⟨(continuous_subtype_val.subtype_mk _).continuousAt, ?_⟩
      have hpt : extChartAt 𝓘(ℝ, F) p p = p.1 := rfl
      rw [hpt, modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ]
      exact (hasFDerivAt_id p.1).congr_of_eventuallyEq (hι_chart p)
    exact DFunLike.congr_fun hhas.mfderiv v
  have hres_md (Z : Π q : ↥V, TangentSpace 𝓘(ℝ, F) q)
      (hZ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1 (T% Z)) :
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1
        (T% (fun p : ↥U ↦ show TangentSpace 𝓘(ℝ, F) p from Z (ι p))) := by
    intro p
    have hZ_at := (Bundle.contMDiffAt_totalSpace_iff.mp (hZ (ι p))).2.comp p
      (hι_cd.contMDiffAt.of_le (by simp))
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, hZ_at.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)⟩
    change fderivWithin ℝ ((chartAt F p) ∘ (chartAt F q).symm) (Set.range 𝓘(ℝ, F))
        ((chartAt F q) q) (Z (ι q)) =
      fderivWithin ℝ ((chartAt F (ι p)) ∘ (chartAt F (ι q)).symm) (Set.range 𝓘(ℝ, F))
        ((chartAt F (ι q)) (ι q)) (Z (ι q))
    have hqU : (chartAt F q) q ∈ U.1 := q.2
    have h1 : ((chartAt F p) ∘ (chartAt F q).symm) =ᶠ[𝓝 q.1] id := by
      filter_upwards [U.isOpen.mem_nhds hqU] with y hy
      have hmem : y ∈ (chartAt F q).target := by
        rw [TopologicalSpace.Opens.chartAt_eq]
        exact ⟨trivial, by simpa [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe] using hy⟩
      exact (chartAt F q).right_inv hmem
    have h2 : ((chartAt F (ι p)) ∘ (chartAt F (ι q)).symm) =ᶠ[𝓝 q.1] id := by
      filter_upwards [V.isOpen.mem_nhds (hUV hqU)] with y hy
      have hmem : y ∈ (chartAt F (ι q)).target := by
        rw [TopologicalSpace.Opens.chartAt_eq]
        exact ⟨trivial, by simpa [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe] using hy⟩
      exact (chartAt F (ι q)).right_inv hmem
    change fderivWithin ℝ _ (Set.range 𝓘(ℝ, F)) q.1 _ = fderivWithin ℝ _ (Set.range 𝓘(ℝ, F)) q.1 _
    rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, fderivWithin_univ,
      h1.fderiv_eq, h2.fderiv_eq]
  funext p
  have hrel := TauCeti.mfderiv_mlieBracket_of_eventually_related
    hι_cd.contMDiffAt h2le
    ((hres_md X hX).mdifferentiable one_ne_zero p)
    ((hres_md Y hY).mdifferentiable one_ne_zero p)
    (hX.mdifferentiable one_ne_zero (ι p))
    (hY.mdifferentiable one_ne_zero (ι p))
    (Eventually.of_forall fun q ↦ hι_mf q _)
    (Eventually.of_forall fun q ↦ hι_mf q _)
  rwa [hι_mf] at hrel

/-- **Local Open-Subset Controllability (`d > 1`)**:
For any `d > 1`, any open subset `Ω ⊆ ℝ^d`, any `n : ℕ`, and any base configuration
`q ∈ LM^n(Ω)`, both the flow orbit and the horizontal orbit of `{ℓ (mainVFX d), ℓ (mainVFY d)}`
on `LM^n(Ω)` equal `connectedComponent q` (and hence all of `LM^n(Ω)` whenever `LM^n(Ω)` is
connected). -/
theorem controllability_mainVF_open (n : ℕ) {d : ℕ} (hd : 1 < d)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (q : ↥(landmarkManifoldIn n Ω)) :
    Manifold.flowOrbit 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      {liftVectorFieldOn (landmarkManifoldIn n Ω) (mainVFX d (by omega)),
       liftVectorFieldOn (landmarkManifoldIn n Ω) (mainVFY d (by omega))} q =
      connectedComponent q ∧
    Manifold.horizontalOrbit 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      (liftDistributionOn (landmarkManifoldIn n Ω)
        {mainVFX d (by omega), mainVFY d (by omega)}) q =
      connectedComponent q := by
  let U := landmarkManifoldIn n Ω
  let V := LandmarkManifold n (EuclideanSpace ℝ (Fin d))
  have hUV : U ≤ V := landmarkManifoldIn_le n Ω
  let ℱV : Set (Π p : ↥V, TangentSpace 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) p) :=
    {liftVectorField n (mainVFX d (by omega)), liftVectorField n (mainVFY d (by omega))}
  let ℱU : Set (Π p : ↥U, TangentSpace 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) p) :=
    {liftVectorFieldOn U (mainVFX d (by omega)), liftVectorFieldOn U (mainVFY d (by omega))}
  have hℱV_sm : ∀ W ∈ ℱV, ContMDiff 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)).tangent ∞ (T% W) := by
    rintro _ (rfl | rfl)
    · exact contMDiff_liftVectorField (contMDiff_mainVFX d (by omega))
    · exact contMDiff_liftVectorField (contMDiff_mainVFY d (by omega))
  have hℱU_sm : ∀ W ∈ ℱU, ContMDiff 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)).tangent ∞ (T% W) := by
    rintro _ (rfl | rfl)
    · exact contMDiff_liftVectorFieldOn U (contMDiff_mainVFX d (by omega))
    · exact contMDiff_liftVectorFieldOn U (contMDiff_mainVFY d (by omega))
  have hres : ∀ W, Manifold.InBracketClosure 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) ℱV W →
      Manifold.InBracketClosure 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) ℱU
        (fun p : ↥U ↦ W ⟨p.1, hUV p.2⟩) := by
    intro W hW
    induction hW with
    | of_mem h =>
      rcases h with rfl | rfl
      · exact .of_mem (mem_insert _ _)
      · exact .of_mem (mem_insert_of_mem _ (mem_singleton _))
    | zero => exact .zero
    | add _ _ ih1 ih2 => exact ih1.add ih2
    | smul c _ ih => exact ih.smul c
    | @bracket W₁ W₂ hW₁ hW₂ ih1 ih2 =>
      rw [← mlieBracket_restrict_opens hUV
        ((hW₁.contMDiff hℱV_sm).of_le (by simp)) ((hW₂.contMDiff hℱV_sm).of_le (by simp))]
      exact ih1.bracket ih2
  have hgenU : Manifold.IsBracketGeneratingFamily 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) ℱU := by
    intro p
    rw [eq_top_iff]
    intro v _
    let pV : ↥V := ⟨p.1, hUV p.2⟩
    let vV : TangentSpace 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) pV := v
    have hvV : vV ∈ Submodule.span ℝ {w | ∃ W,
        Manifold.InBracketClosure 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) ℱV W ∧
          W pV = w} := by
      rw [isBracketGeneratingFamily_mainVF_of_one_lt n hd pV]
      trivial
    have hsub : Submodule.span ℝ {w : Fin n → EuclideanSpace ℝ (Fin d) | ∃ W,
        Manifold.InBracketClosure 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) ℱV W ∧
          W pV = w} ≤
        Submodule.span ℝ {w : Fin n → EuclideanSpace ℝ (Fin d) | ∃ W,
        Manifold.InBracketClosure 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) ℱU W ∧ W p = w} := by
      rw [Submodule.span_le]
      rintro w ⟨W, hW, rfl⟩
      exact Submodule.subset_span ⟨fun r : ↥U ↦ W ⟨r.1, hUV r.2⟩, hres W hW, rfl⟩
    exact hsub hvV
  have hflow := Manifold.flowOrbit_eq_connectedComponent hℱU_sm hgenU q
  have hspan : ∀ p : ↥U,
      Submodule.span ℝ {v | ∃ W ∈ ℱU, W p = v} =
        liftDistributionOn U {mainVFX d (by omega), mainVFY d (by omega)} p := by
    intro p; congr 1; ext v
    simp only [ℱU, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨W, hW | hW, rfl⟩
      · exact ⟨mainVFX d (by omega), Or.inl rfl, by rw [hW]⟩
      · exact ⟨mainVFY d (by omega), Or.inr rfl, by rw [hW]⟩
    · rintro ⟨Z, hZ | hZ, rfl⟩
      · exact ⟨liftVectorFieldOn U (mainVFX d (by omega)), Or.inl rfl, by rw [hZ]⟩
      · exact ⟨liftVectorFieldOn U (mainVFY d (by omega)), Or.inr rfl, by rw [hZ]⟩
  exact ⟨hflow, (Manifold.horizontalOrbit_eq_flowOrbit_of_span hℱU_sm hspan hgenU q).trans hflow⟩

end UnifiedMainTheorem

section DimOneSharpness

/-- Every maximal flow step of a `C^1` vector field on `ℝ` is strictly order-preserving on its
domain, because distinct integral curves cannot cross by uniqueness of ODE solutions. -/
private lemma flowOf_strictMono_real {X : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x}
    (hX : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1 (T% X)) {τ a b : ℝ}
    (ha : (τ, a) ∈ TauCeti.flowDomain X) (hb : (τ, b) ∈ TauCeti.flowDomain X) (hab : a < b) :
    TauCeti.flowOf X τ a < TauCeti.flowOf X τ b := by
  have ha0 : (0 : ℝ) ∈ maximalIntegralCurveInterval X a :=
    TauCeti.mem_flowDomain.mp (TauCeti.mem_flowDomain_zero_of_mem ha)
  have hb0 : (0 : ℝ) ∈ maximalIntegralCurveInterval X b :=
    TauCeti.mem_flowDomain.mp (TauCeti.mem_flowDomain_zero_of_mem hb)
  have hsub_a : Set.uIcc 0 τ ⊆ maximalIntegralCurveInterval X a :=
    ordConnected_maximalIntegralCurveInterval.uIcc_subset ha0 (TauCeti.mem_flowDomain.mp ha)
  have hsub_b : Set.uIcc 0 τ ⊆ maximalIntegralCurveInterval X b :=
    ordConnected_maximalIntegralCurveInterval.uIcc_subset hb0 (TauCeti.mem_flowDomain.mp hb)
  let f : ℝ → ℝ := fun u ↦ TauCeti.flowOf X u b - TauCeti.flowOf X u a
  have hf_cont : ContinuousOn f (Set.uIcc 0 τ) := fun u hu ↦
    ((TauCeti.mdifferentiableAt_flowOf hX (TauCeti.mem_flowDomain.mpr (hsub_b hu))).continuousAt.sub
      (TauCeti.mdifferentiableAt_flowOf hX
        (TauCeti.mem_flowDomain.mpr (hsub_a hu))).continuousAt).continuousWithinAt
  have h0_not : (0 : ℝ) ∉ f '' Set.uIcc 0 τ := by
    rintro ⟨u, hu, hfu⟩
    have heq : TauCeti.flowOf X u b = TauCeti.flowOf X u a := sub_eq_zero.mp hfu
    have hba : b = a := by
      calc b = TauCeti.flowOf X (-u) (TauCeti.flowOf X u b) :=
            (TauCeti.flowOf_neg_flowOf hX (TauCeti.mem_flowDomain.mpr (hsub_b hu))).symm
        _ = TauCeti.flowOf X (-u) (TauCeti.flowOf X u a) := by rw [heq]
        _ = a := TauCeti.flowOf_neg_flowOf hX (TauCeti.mem_flowDomain.mpr (hsub_a hu))
    exact hab.ne' hba
  have hf0 : 0 < f 0 := by
    simp only [f, TauCeti.flowOf_zero]; exact sub_pos.mpr hab
  have hconn : IsConnected (f '' Set.uIcc 0 τ) :=
    IsConnected.image (show IsConnected (Set.uIcc 0 τ) from ⟨nonempty_uIcc, isPreconnected_uIcc⟩)
      f hf_cont
  by_contra hnot
  have hft : f τ ≤ 0 := sub_nonpos.mpr (not_lt.mp hnot)
  exact h0_not (hconn.isPreconnected.Icc_subset
    (mem_image_of_mem f right_mem_uIcc) (mem_image_of_mem f left_mem_uIcc) ⟨hft, hf0.le⟩)

/-- Any valid alternating flow of two `C^1` vector fields on `ℝ` is strictly order-preserving. -/
private lemma evalPaperAlternatingFlow_strictMono_real
    {X Y : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x}
    (hX : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1 (T% X))
    (hY : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1 (T% Y)) :
    ∀ {l : ℕ} {s t : Fin l → ℝ} {a b : ℝ},
      PaperAlternatingFlowValid 𝓘(ℝ, ℝ) X Y s t a →
      PaperAlternatingFlowValid 𝓘(ℝ, ℝ) X Y s t b →
      a < b →
      evalPaperAlternatingFlow 𝓘(ℝ, ℝ) X Y s t a <
        evalPaperAlternatingFlow 𝓘(ℝ, ℝ) X Y s t b
  | 0, _, _, _, _, _, _, hab => hab
  | _ + 1, _, _, _, _, ⟨hva, hta, hsa⟩, ⟨hvb, htb, hsb⟩, hab =>
      flowOf_strictMono_real hX hsa hsb
        (flowOf_strictMono_real hY hta htb
          (evalPaperAlternatingFlow_strictMono_real hX hY hva hvb hab))

/-- **Order Preservation of 1D Alternating Flows**:
If a valid alternating flow of any two `C^1` vector fields on `ℝ` maps `x i` to `y i` for every
`i : Fin n`, then `x` and `y` necessarily have the same relative order. -/
theorem sameRelativeOrder_of_paperAlternatingFlow {n : ℕ}
    {X Y : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x}
    (hX : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1 (T% X))
    (hY : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1 (T% Y))
    {x y : Fin n → ℝ} {l : ℕ} {s t : Fin l → ℝ}
    (h : ∀ i : Fin n,
      PaperAlternatingFlowValid 𝓘(ℝ, ℝ) X Y s t (x i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, ℝ) X Y s t (x i) = y i) :
    SameRelativeOrder x y := by
  intro i j
  constructor
  · intro hij
    rw [← (h i).2, ← (h j).2]
    exact evalPaperAlternatingFlow_strictMono_real hX hY (h i).1 (h j).1 hij
  · intro hij
    rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
    · exact hlt
    · exfalso; exact hij.ne (by rw [← (h i).2, ← (h j).2, heq])
    · exfalso
      have hgt' : y j < y i := by
        rw [← (h j).2, ← (h i).2]
        exact evalPaperAlternatingFlow_strictMono_real hX hY (h j).1 (h i).1 hgt
      exact hij.asymm hgt'

/-- **Sharpness in Dimension One (Alternating Flows)**:
If two `n`-tuples `x, y : Fin n → ℝ` do not have the same relative order, then no alternating flow
of any two `C^1` vector fields on `ℝ` can steer `x` simultaneously to `y`. -/
theorem not_alternatingFlow_dimOne_of_not_sameRelativeOrder {n : ℕ}
    {X Y : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x}
    (hX : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1 (T% X))
    (hY : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1 (T% Y))
    {x y : Fin n → ℝ} (hord : ¬ SameRelativeOrder x y) :
    ¬ ∃ l : ℕ, ∃ s t : Fin l → ℝ, ∀ i : Fin n,
      PaperAlternatingFlowValid 𝓘(ℝ, ℝ) X Y s t (x i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, ℝ) X Y s t (x i) = y i := by
  rintro ⟨_, _, _, h⟩
  exact hord (sameRelativeOrder_of_paperAlternatingFlow hX hY h)

/-- **Sharpness in Dimension One (Horizontal Curves)**:
If two 1D landmark configurations do not have the same relative order, then no horizontal curve of
any tangent distribution on `LandmarkManifold n ℝ` can connect them. -/
theorem not_mem_horizontalOrbit_dimOne_of_not_sameRelativeOrder {n : ℕ}
    (D : Π p : ↥(LandmarkManifold n ℝ), Submodule ℝ (TangentSpace 𝓘(ℝ, Fin n → ℝ) p))
    {x y : ↥(LandmarkManifold n ℝ)} (hord : ¬ SameRelativeOrder x.1 y.1) :
    y ∉ Manifold.horizontalOrbit 𝓘(ℝ, Fin n → ℝ) D x := fun hy ↦
  hord (mem_connectedComponent_landmarkManifold_real_iff.mp
    (Manifold.horizontalOrbit_subset_connectedComponent D x hy))

end DimOneSharpness

section ProofStepCounterexamples

/-- Disproof of the intermediate coefficient `-1` in `[iz ∂, iz^3 ∂] = -2 z^3 ∂`:
evaluating at `z = 1` gives `-2 ≠ -1`. -/
theorem erratum_dimTwo_holoBracket_ne :
    holoBracket (fun z : ℂ ↦ Complex.I * z) (fun z : ℂ ↦ Complex.I * z ^ 3) 1 ≠ -(1 : ℂ) ^ 3 := by
  rw [holoBracket_iz_iz3]
  norm_num

/-- Manifold-bracket form of the dimension-two coefficient discrepancy:
`[X_{1,1}, X_{1,3}] ≠ (-1) • X_{0,3}` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem erratum_dimTwo_mlieBracket_ne :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (vfTwoX1 1) (vfTwoX1 3) ≠
      (-1 : ℝ) • vfTwoX0 3 := by
  intro heq
  have h1 : Differentiable ℂ (scrF (vfTwoX1 1)) := by
    rw [vfTwoX1_def, scrF.apply_symm_apply]
    exact fun z ↦ ((hasDerivAt_pow 1 z).const_mul Complex.I).differentiableAt
  have h3 : Differentiable ℂ (scrF (vfTwoX1 3)) := by
    rw [vfTwoX1_def, scrF.apply_symm_apply]
    exact fun z ↦ ((hasDerivAt_pow 3 z).const_mul Complex.I).differentiableAt
  have hscr := scrF_mlieBracket h1 h3
  rw [heq, map_smul, vfTwoX1_def, vfTwoX1_def, vfTwoX0_def,
    scrF.apply_symm_apply, scrF.apply_symm_apply, scrF.apply_symm_apply] at hscr
  have happ := congrFun hscr 1
  have hpow1 : (fun z : ℂ ↦ Complex.I * z ^ 1) = fun z ↦ Complex.I * z :=
    funext fun z ↦ by simp
  rw [hpow1, holoBracket_iz_iz3] at happ
  change (-2 : ℂ) * 1 ^ 3 = (-1 : ℝ) • (1 : ℂ) ^ 3 at happ
  rw [Complex.real_smul] at happ
  norm_num at happ

/-- Exact degree-one bracket in dimension `d = 3` (`j = 0`, where `j + 3 ≡ j mod 3`):
`[x^1 ∂_1 + x^0 ∂_2, x^2 ∂_1 + x^0 ∂_0] = (x^0 - x^2) ∂_1 - x^0 ∂_2`, exhibiting the additional
`-x^0 ∂_2` term absent when `d ≥ 4`. -/
theorem erratum_higherDim_deg1_d3_eq :
    polyBracket 3
        (polyCoordVF (MvPolynomial.X 1) 1 + polyCoordVF (MvPolynomial.X 0) 2)
        (polyCoordVF (MvPolynomial.X 2) 1 + polyCoordVF (MvPolynomial.X 0) 0) =
      polyCoordVF (MvPolynomial.X 0 - MvPolynomial.X 2) 1 -
        polyCoordVF (MvPolynomial.X 0) 2 := by
  funext k
  fin_cases k <;> simp [polyBracket_apply, Fin.sum_univ_three, polyCoordVF_apply]

/-- Disproof of the `d = 3` case of `[x^{j+1} ∂_{j+1} + x^j ∂_{j+2}, x^{j+2} ∂_{j+1} + x^j ∂_{j+3}]
= (x^j - x^{j+2}) ∂_{j+1}` on `EuclideanSpace ℝ (Fin 3)` (evaluated at `e_0`). -/
theorem erratum_higherDim_deg1_d3_ne :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (evalPolyVF 3 (polyCoordVF (MvPolynomial.X 1) 1 + polyCoordVF (MvPolynomial.X 0) 2))
        (evalPolyVF 3 (polyCoordVF (MvPolynomial.X 2) 1 + polyCoordVF (MvPolynomial.X 0) 0)) ≠
      evalPolyVF 3 (polyCoordVF (MvPolynomial.X 0 - MvPolynomial.X 2) 1) := by
  intro heq
  rw [mlieBracket_evalPolyVF, erratum_higherDim_deg1_d3_eq] at heq
  have hpt := congrArg
    (fun V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x ↦
      WithLp.ofLp (V (EuclideanSpace.single 0 1)) 2) heq
  simp [evalPolyVF_apply, polyCoordVF_apply, EuclideanSpace.single] at hpt

/-- Disproof of the `-16` coefficient in `ad(x^{j+1} ∂_j)^3(Y)` for every `d ≥ 3` and `j : Fin d`:
the exact coefficient on `(x^{j+1})^2 x^j ∂_j` is `-18`. -/
theorem erratum_higherDim_ad3_coeff_ne (d : ℕ) (hd : 3 ≤ d) (j : Fin d) :
    polyBracket d (polyCoordVF (MvPolynomial.X (cycSucc (by omega) j)) j)
        (polyBracket d (polyCoordVF (MvPolynomial.X (cycSucc (by omega) j)) j)
          (polyBracket d (polyCoordVF (MvPolynomial.X (cycSucc (by omega) j)) j)
            (polyHigherY d hd))) ≠
      (6 : ℝ) • polyCoordVF ((MvPolynomial.X (cycSucc (by omega) j)) ^ 3) (cycSucc (by omega) j) -
        (16 : ℝ) • polyCoordVF ((MvPolynomial.X (cycSucc (by omega) j)) ^ 2 *
          MvPolynomial.X j) j := by
  intro heq
  rw [polyBracket_ad3_higherY d hd j] at heq
  have hne : cycSucc (by omega) j ≠ j := cycSucc_ne_self (by omega) j
  have hcomp := congrArg (fun P : Fin d → MvPolynomial (Fin d) ℝ ↦
    MvPolynomial.eval (fun _ : Fin d ↦ (1 : ℝ)) (P j)) heq
  simp [polyCoordVF_apply, hne.symm] at hcomp

/-- Disproof of the `+8` cancellation coefficient in `ad(x^{j+1} ∂_j)^3(Y) + 8 [(x^{j+1})^2 ∂_j,
(x^j)^2 ∂_j] = 6 (x^{j+1})^3 ∂_{j+1}` for every `d ≥ 3` and `j : Fin d` (exact coefficient `+9`). -/
theorem erratum_higherDim_ad3_cancel_ne (d : ℕ) (hd : 3 ≤ d) (j : Fin d) :
    polyBracket d (polyCoordVF (MvPolynomial.X (cycSucc (by omega) j)) j)
        (polyBracket d (polyCoordVF (MvPolynomial.X (cycSucc (by omega) j)) j)
          (polyBracket d (polyCoordVF (MvPolynomial.X (cycSucc (by omega) j)) j)
            (polyHigherY d hd))) +
      (8 : ℝ) • polyBracket d (polyCoordVF ((MvPolynomial.X (cycSucc (by omega) j)) ^ 2) j)
        (polyCoordVF ((MvPolynomial.X j) ^ 2) j) ≠
      (6 : ℝ) • polyCoordVF ((MvPolynomial.X (cycSucc (by omega) j)) ^ 3)
        (cycSucc (by omega) j) := by
  intro heq
  rw [polyBracket_ad3_higherY d hd j] at heq
  have hne : cycSucc (by omega) j ≠ j := cycSucc_ne_self (by omega) j
  have hcomp := congrArg (fun P : Fin d → MvPolynomial (Fin d) ℝ ↦
    MvPolynomial.eval (fun _ : Fin d ↦ (1 : ℝ)) (P j)) heq
  simp [polyBracket_apply, polyCoordVF_apply, hne, hne.symm] at hcomp
  norm_num at hcomp

/-- Disproof of the homogeneity claim in the separating-polynomial construction on `LM^2(ℝ^2)`:
for the collinear distinct landmarks `x_0 = (1, 0)` and `x_1 = (2, 0)`, no homogeneous polynomial
`p` of degree `1` vanishes at `x_1` while remaining nonzero at `x_0`. -/
theorem erratum_polynomials_proof_homogeneous_impossible :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 1, (2 : ℝ) • EuclideanSpace.single 0 1]
    Function.Injective x ∧
    ∀ p : MvPolynomial (Fin 2) ℝ, p.IsHomogeneous 1 →
      MvPolynomial.eval (fun r ↦ x 1 r) p = 0 →
      MvPolynomial.eval (fun r ↦ x 0 r) p = 0 := by
  intro x
  refine ⟨?_, fun p hp h1 ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      simp [x, EuclideanSpace.single] at h0
    · exfalso
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      simp [x, EuclideanSpace.single] at h0
    · rfl
  · have hscale : ∀ r : Fin 2, x 1 r = 2 * x 0 r := fun r ↦ by
      fin_cases r <;> simp [x, EuclideanSpace.single]
    have hev : MvPolynomial.eval (fun r ↦ x 1 r) p =
        2 * MvPolynomial.eval (fun r ↦ x 0 r) p := by
      rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hdeg : (m.sum fun _ e ↦ e) = 1 := by
        simpa [Finsupp.weight_apply] using hp (MvPolynomial.mem_support_iff.mp hm)
      simp only [MvPolynomial.eval_monomial, hscale, mul_pow, Finsupp.prod]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum : ∑ i ∈ m.support, m i = 1 := hdeg
      rw [hsum, pow_one]; ring
    rw [hev] at h1
    linarith

end ProofStepCounterexamples

section NonVacuityWitnesses

/-- Intended-domain non-vacuity in dimension one (`n = 2`, ordered pair `(0, 1) → (2, 5)`):
the hypotheses of `main_theorem_dimOne` are jointly satisfied and yield a valid alternating flow
steering `(0, 1)` to `(2, 5)`. -/
theorem nonVacuity_dimOne_ordered_pair :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![2], WithLp.toLp 2 ![5]]
    Function.Injective x ∧ Function.Injective y ∧
    SameRelativeOrder (fun i ↦ x i 0) (fun i ↦ y i 0) ∧
    ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ, ∀ i : Fin 2,
      PaperAlternatingFlowValid 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) vfOnePolyX0 vfOnePolyX3 s t (x i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) vfOnePolyX0 vfOnePolyX3 s t (x i) =
        y i := by
  intro x y
  have hx : Function.Injective x := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
      simp [x] at h0
  have hy : Function.Injective y := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
      simp [y] at h0
  have hord : SameRelativeOrder (fun i ↦ x i 0) (fun i ↦ y i 0) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [x, y] <;> norm_num
  exact ⟨hx, hy, hord, alternatingFlow_dimOne_euclidean hx hy hord⟩

/-- Negative sharpness witness in dimension one: the reversed pair `((0, 1) → (1, 0))` cannot be
steered by any alternating flow of `vfOneX₀` and `vfOneX₃`. -/
theorem nonVacuity_dimOne_reversed_impossible :
    let x : Fin 2 → ℝ := ![0, 1]
    let y : Fin 2 → ℝ := ![1, 0]
    ¬ ∃ l : ℕ, ∃ s t : Fin l → ℝ, ∀ i : Fin 2,
      PaperAlternatingFlowValid 𝓘(ℝ, ℝ) vfOneX₀ vfOneX₃ s t (x i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, ℝ) vfOneX₀ vfOneX₃ s t (x i) = y i := by
  intro x y
  refine not_alternatingFlow_dimOne_of_not_sameRelativeOrder
    ((contMDiff_vfOneMonomial 0).of_le (by simp))
    ((contMDiff_vfOneMonomial 3).of_le (by simp)) ?_
  intro hord
  have h01 := (hord 0 1).mp (by simp [x] : x 0 < x 1)
  simp [y] at h01; norm_num at h01

/-- Intended-domain non-vacuity in dimension two (`n = 3` non-collinear landmarks in `ℝ²`):
distinct configurations `(0, e_0, e_1)` and `(e_1, -e_0, 2 e_0)` are steered simultaneously by
valid alternating flows of `mainVFX 2` and `mainVFY 2`. -/
theorem nonVacuity_dimTwo_three_landmarks :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let y : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 1 1, (-1 : ℝ) • EuclideanSpace.single 0 1,
        (2 : ℝ) • EuclideanSpace.single 0 1]
    Function.Injective x ∧ Function.Injective y ∧
    ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ, ∀ i : Fin 3,
      PaperAlternatingFlowValid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (mainVFX 2 (by omega)) (mainVFY 2 (by omega)) s t (x i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (mainVFX 2 (by omega)) (mainVFY 2 (by omega)) s t (x i) = y i := by
  intro x y
  have hx : Function.Injective x := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
      simp [x, EuclideanSpace.single] at h0 h1
  have hy : Function.Injective y := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num [y, EuclideanSpace.single] at h0
  exact ⟨hx, hy, alternatingFlow_mainVF_of_one_lt (d := 2) (by omega) hx hy⟩

/-- Intended-domain non-vacuity in dimension three (`n = 3` linearly independent basis landmarks
permuted cyclically in `ℝ³`): `(e_0, e_1, e_2)` is steered simultaneously to `(e_1, e_2, e_0)` by
valid alternating flows of `mainVFX 3` and `mainVFY 3`. -/
theorem nonVacuity_dimThree_three_landmarks :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
    let y : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1, EuclideanSpace.single 0 1]
    Function.Injective x ∧ Function.Injective y ∧
    ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ, ∀ i : Fin 3,
      PaperAlternatingFlowValid 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (mainVFX 3 (by omega)) (mainVFY 3 (by omega)) s t (x i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (mainVFX 3 (by omega)) (mainVFY 3 (by omega)) s t (x i) = y i := by
  intro x y
  have hx : Function.Injective x := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hij
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hij
      simp [x, EuclideanSpace.single] at h0 h1
  have hy : Function.Injective y := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hij
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hij
      simp [y, EuclideanSpace.single] at h0 h1
  exact ⟨hx, hy, alternatingFlow_mainVF_of_one_lt (d := 3) (by omega) hx hy⟩

end NonVacuityWitnesses

end Papers.arxiv_2403_08090
