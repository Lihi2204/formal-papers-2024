module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, "Berwald m-Kropina spaces of
   arbitrary signature: Metrizability and Ricci-flatness", arXiv:2407.00094,
   https://arxiv.org/abs/2407.00094, DOI: https://doi.org/10.1063/5.0227285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.BerwaldRicci
public import PaperLib.Geometry.Finsler.AlphaBetaBerwald
public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.ConformalMetric
public import PaperLib.Geometry.PseudoRiemannian.FlatCoordinates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# Example 21: FLRW-Type Cosmological $m$-Kropina Spacetime

This module formalizes Example 21 (`\begin{ex}\label{example}`) of Sjors Heefer, *Berwald
$m$-Kropina spaces of arbitrary signature: Metrizability and Ricci-flatness* (`arXiv:2407.00094v3`),
under standard Lean axioms.

Given a smooth positive scale factor $a : \mathbb{R} \to \mathbb{R}$, a constant $c > 0$, and an
exponent $m \in \mathbb{R}$ with $m \neq 0$ and $m \neq -1$, we construct on
$M = \mathrm{Fin}\,4 \to \mathbb{R}$ with coordinates $(t, x, y, z)$:
1. The FLRW-type Lorentzian metric $g = -\mathrm{d}t^2 + a(t)^2(\mathrm{d}x^2 + \mathrm{d}y^2 +
   \mathrm{d}z^2)$ and prove `IsLorentzianMetric 3`.
2. The nowhere-null (timelike) $1$-form $b = c\,a(t)^{1/m}\,\mathrm{d}t$ and the $m$-Kropina
   Finsler metric $F = \alpha^{1+m} \beta^{-m}$ on its maximal conic domain.
3. The coordinate transformation $\Phi(t, x, y, z) = (\int_0^t c^{-m} a(s)^{-1}\,\mathrm{d}s,
   c^{-m} x, c^{-m} y, c^{-m} z)$ from Eq. (34) as a global $C^\infty$ diffeomorphism onto its
   open image, establishing the repaired pullback identity (Eq. (35) with exponent
   $(\mathrm{d}\tilde t)^{-m}$).
4. The globally metrizable, flat Berwald structure and vanishing affine and Finsler-Ricci tensors
   of $F$ via the conformally rescaled flat metric $\tilde a = (c^{-m} / a(t))^2 g = \Phi^*\eta$
   and $\tilde a$-parallel $1$-form $\tilde b = \Phi^*(\mathrm{d}\tilde t)$.
5. A concrete counterexample refuting the printed exponent $(\mathrm{d}\tilde t)^m$ in Eq. (35)
   (both mismatch with $F$ on the conic domain and failure of positive $1$-homogeneity for all
   $m \neq 0$).
-/

public section

open Bundle CovariantDerivative FiberBundle FinslerGeometry Manifold MeasureTheory Module Set
open TauCeti.Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2407_00094

/-! ### 1. FLRW and Minkowski 4D Lorentzian Metrics -/

section Metrics

/-- Coordinate projection `q ↦ q i` on `Fin 4 → ℝ` as a continuous linear functional. -/
def coordProj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) i

/-- Pointwise evaluation formula for `coordProj4`. -/
@[simp, grind =]
theorem coordProj4_apply (i : Fin 4) (q : Fin 4 → ℝ) : coordProj4 i q = q i := by rfl


/-- The continuous symmetric bilinear form
`-(u 0 * v 0) + a(q 0)^2 * (u 1 * v 1 + u 2 * v 2 + u 3 * v 3)` on `Fin 4 → ℝ`. -/
def flrwBilin (a : ℝ → ℝ) (q : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  -((coordProj4 0).smulRight (coordProj4 0)) +
    a (q 0) ^ 2 • ((coordProj4 1).smulRight (coordProj4 1) +
      (coordProj4 2).smulRight (coordProj4 2) +
      (coordProj4 3).smulRight (coordProj4 3))

/-- Definitional expansion of `flrwBilin`. -/
theorem flrwBilin_def (a : ℝ → ℝ) (q : Fin 4 → ℝ) :
    flrwBilin a q = -((coordProj4 0).smulRight (coordProj4 0)) +
      a (q 0) ^ 2 • ((coordProj4 1).smulRight (coordProj4 1) +
        (coordProj4 2).smulRight (coordProj4 2) +
        (coordProj4 3).smulRight (coordProj4 3)) := by rfl

/-- Pointwise evaluation formula for `flrwBilin`. -/
@[simp, grind =]
theorem flrwBilin_apply (a : ℝ → ℝ) (q u v : Fin 4 → ℝ) :
    flrwBilin a q u v =
      -(u 0 * v 0) + a (q 0) ^ 2 * (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) := by
  simp only [flrwBilin, add_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, coordProj4_apply]

/-- Symmetry of `flrwBilin a q`. -/
theorem flrwBilin_isSymm (a : ℝ → ℝ) (q : Fin 4 → ℝ) : (flrwBilin a q).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, flrwBilin_apply]; ring⟩

/-- Nondegeneracy of `flrwBilin a q` whenever `a (q 0) ≠ 0`. -/
theorem flrwBilin_nondegenerate {a : ℝ → ℝ} {q : Fin 4 → ℝ} (ha : a (q 0) ≠ 0) :
    (flrwBilin a q).toBilinForm.Nondegenerate := by
  have hsq : a (q 0) ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hsep : ∀ u : Fin 4 → ℝ, (∀ v, flrwBilin a q u v = 0) → u = 0 := by
    intro u hu
    have h0 : -u 0 = 0 := by simpa [flrwBilin_apply] using hu (Pi.single 0 1)
    have h1 : a (q 0) ^ 2 * u 1 = 0 := by simpa [flrwBilin_apply] using hu (Pi.single 1 1)
    have h2 : a (q 0) ^ 2 * u 2 = 0 := by simpa [flrwBilin_apply] using hu (Pi.single 2 1)
    have h3 : a (q 0) ^ 2 * u 3 = 0 := by simpa [flrwBilin_apply] using hu (Pi.single 3 1)
    ext i
    fin_cases i
    · exact neg_eq_zero.mp h0
    · exact (mul_eq_zero.mp h1).resolve_left hsq
    · exact (mul_eq_zero.mp h2).resolve_left hsq
    · exact (mul_eq_zero.mp h3).resolve_left hsq
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [← ContinuousLinearMap.toBilinForm_apply, (flrwBilin_isSymm a q).eq]; exact hv u⟩

/-- The smooth 4D FLRW-type Lorentzian metric
`-dt² + a(t)² (dx² + dy² + dz²)` on `Fin 4 → ℝ`. -/
def flrwMetric (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := Fin 4 → ℝ) where
  toContMDiffSection :=
    ⟨fun q ↦ flrwBilin a q, by
      refine (TauCeti.Manifold.contMDiff_hom_iff
        (V := TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
        (W := fun y ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ)
        (fun q ↦ (flrwBilin a q : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q →L[ℝ]
          (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q →L[ℝ] ℝ)))).2 fun s hs ↦ ?_
      refine (TauCeti.Manifold.contMDiff_hom_iff
        (V := TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
        (W := Bundle.Trivial (Fin 4 → ℝ) ℝ)
        (fun q ↦ (flrwBilin a q (s q) :
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q →L[ℝ] Bundle.Trivial (Fin 4 → ℝ) ℝ q))).2
        fun t ht ↦ ?_
      have hs' : ContDiff ℝ ∞ s := contMDiff_vectorSpace_iff_contDiff.mp hs
      have ht' : ContDiff ℝ ∞ t := contMDiff_vectorSpace_iff_contDiff.mp ht
      have hval : ContDiff ℝ ∞ (fun q ↦ flrwBilin a q (s q) (t q)) := by
        have hval_eq : (fun q ↦ flrwBilin a q (s q) (t q)) =
            fun q ↦ -(s q 0 * t q 0) +
              a (q 0) ^ 2 * (s q 1 * t q 1 + s q 2 * t q 2 + s q 3 * t q 3) :=
          funext fun q ↦ flrwBilin_apply a q (s q) (t q)
        rw [hval_eq]
        have ha0 : ContDiff ℝ ∞ (fun q : Fin 4 → ℝ ↦ a (q 0)) := ha.comp (coordProj4 0).contDiff
        have hsc (i : Fin 4) : ContDiff ℝ ∞ (fun q : Fin 4 → ℝ ↦ s q i) :=
          (coordProj4 i).contDiff.comp hs'
        have htc (i : Fin 4) : ContDiff ℝ ∞ (fun q : Fin 4 → ℝ ↦ t q i) :=
          (coordProj4 i).contDiff.comp ht'
        fun_prop
      intro q
      rw [contMDiffAt_section_iff]
      simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      exact (contMDiff_iff_contDiff.mpr hval) q⟩
  symm q := flrwBilin_isSymm a q
  nondegenerate q := flrwBilin_nondegenerate (ha_pos (q 0)).ne'

/-- Pointwise evaluation formula for `flrwMetric`. -/
@[simp, grind =]
theorem flrwMetric_apply (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (q : Fin 4 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q) :
    flrwMetric a ha ha_pos q u v =
      -(u 0 * v 0) + a (q 0) ^ 2 * (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) :=
  flrwBilin_apply a q u v

/-- `flrwMetric a ha ha_pos` is a Lorentzian metric of signature `(3, 1)` on `Fin 4 → ℝ`. -/
theorem isLorentzianMetric_flrwMetric (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t) :
    IsLorentzianMetric 3 (flrwMetric a ha ha_pos) := by
  let g := flrwMetric a ha ha_pos
  refine isLorentzianMetric_of_signature_eq (x₀ := (0 : Fin 4 → ℝ)) ?_
  let v : Fin 4 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (0 : Fin 4 → ℝ) := fun i ↦ Pi.single i 1
  let w : Fin 4 → ℝ := ![-1, a 0 ^ 2, a 0 ^ 2, a 0 ^ 2]
  have hval (u₁ u₂ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (0 : Fin 4 → ℝ)) :
      (g (0 : Fin 4 → ℝ)).toBilinForm u₁ u₂ = flrwBilin a 0 u₁ u₂ := rfl
  have hv_orth : (g (0 : Fin 4 → ℝ)).toBilinForm.iIsOrtho v := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    rw [hval]
    fin_cases i <;> fin_cases j <;> simp_all [v, flrwBilin_apply]
  have hv_self : ∀ i, (g (0 : Fin 4 → ℝ)).toBilinForm (v i) (v i) = w i := fun i ↦ by
    rw [hval]
    fin_cases i <;> simp [v, w, flrwBilin_apply]
  have ha0 : 0 < a 0 ^ 2 := sq_pos_of_pos (ha_pos 0)
  have hv_ne : ∀ i, (g (0 : Fin 4 → ℝ)).toBilinForm (v i) (v i) ≠ 0 := fun i ↦ by
    rw [hv_self i]
    fin_cases i
    · norm_num [w]
    · exact ha0.ne'
    · exact ha0.ne'
    · exact ha0.ne'
  have hli : LinearIndependent ℝ v :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho hv_orth hv_ne
  have hcard : Fintype.card (Fin 4) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (0 : Fin 4 → ℝ)) := by
    change Fintype.card (Fin 4) = Module.finrank ℝ (Fin 4 → ℝ)
    rw [Module.finrank_pi, Fintype.card_fin]
  let B : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (0 : Fin 4 → ℝ)) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ⇑B = v := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  let equiv : QuadraticMap.IsometryEquiv
      (g (0 : Fin 4 → ℝ)).toBilinForm.toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ w) :=
    { toLinearEquiv := B.equivFun
      map_app' := fun x ↦ by
        rw [LinearMap.BilinMap.toQuadraticMap_apply, QuadraticMap.weightedSumSquares_apply]
        change ∑ i, w i • (B.repr x i * B.repr x i) = _
        simp only [smul_eq_mul]
        conv_rhs =>
          rw [← B.sum_repr x]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · rw [hB, hv_self i]; ring
        · intro j _ hji
          have h0 : (g (0 : Fin 4 → ℝ)).toBilinForm (B j) (B i) = 0 := by
            rw [hB]; exact hv_orth hji
          rw [h0, mul_zero, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi }
  have hpos_set : {i : Fin 4 | 0 < w i}.toFinset = {1, 2, 3} := by
    ext i; fin_cases i <;> simp [w, ha0]
  have hneg_set : {i : Fin 4 | w i < 0}.toFinset = {0} := by
    ext i; fin_cases i <;> simp [w, ha0.le]
  have hpos : sigPos (g (0 : Fin 4 → ℝ)).toBilinForm.toQuadraticMap = 3 := by
    rw [QuadraticMap.Equivalent.sigPos_eq ⟨equiv⟩, QuadraticForm.sigPos_weightedSumSquares,
      Set.ncard_eq_toFinset_card', hpos_set]
    decide
  have hneg : sigNeg (g (0 : Fin 4 → ℝ)).toBilinForm.toQuadraticMap = 1 := by
    rw [QuadraticMap.Equivalent.sigNeg_eq ⟨equiv⟩, QuadraticForm.sigNeg_weightedSumSquares,
      Set.ncard_eq_toFinset_card', hneg_set]
    decide
  refine Prod.ext ?_ ?_
  · rw [g.signature_fst]; exact hpos
  · rw [g.signature_snd]; exact hneg

/-- The standard 4D Minkowski metric `-dt² + dx² + dy² + dz²` on `Fin 4 → ℝ`. -/
def minkowski4Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := Fin 4 → ℝ) :=
  flrwMetric (fun _ ↦ 1) contDiff_const (fun _ ↦ zero_lt_one)

/-- Pointwise evaluation formula for `minkowski4Metric`. -/
@[simp, grind =]
theorem minkowski4Metric_apply (q : Fin 4 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q) :
    minkowski4Metric q u v = -(u 0 * v 0) + (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) := by
  simp [minkowski4Metric, flrwMetric_apply]

/-- `minkowski4Metric` is a Lorentzian metric of signature `(3, 1)` on `Fin 4 → ℝ`. -/
theorem isLorentzianMetric_minkowski4Metric : IsLorentzianMetric 3 minkowski4Metric :=
  isLorentzianMetric_flrwMetric (fun _ ↦ 1) contDiff_const (fun _ ↦ zero_lt_one)

end Metrics

/-! ### 2. Nowhere-Null 1-Form and FLRW $m$-Kropina Metric -/

section MKropina

/-- The smooth `1`-form `b_q(y) = c * a(q 0)^(1/m) * y 0` from Example 21. -/
def flrwOneForm (a : ℝ → ℝ) (c m : ℝ) (q : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q →L[ℝ] ℝ :=
  (c * a (q 0) ^ (1 / m)) • coordProj4 0

/-- Definitional expansion of `flrwOneForm`. -/
theorem flrwOneForm_def (a : ℝ → ℝ) (c m : ℝ) (q : Fin 4 → ℝ) :
    flrwOneForm a c m q = (c * a (q 0) ^ (1 / m)) • coordProj4 0 := by rfl

/-- Pointwise evaluation formula for `flrwOneForm`. -/
@[simp, grind =]
theorem flrwOneForm_apply (a : ℝ → ℝ) (c m : ℝ) (q : Fin 4 → ℝ)
    (y : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q) :
    flrwOneForm a c m q y = c * a (q 0) ^ (1 / m) * y 0 := by rfl

/-- The constant coordinate `1`-form `dt̃` on `Fin 4 → ℝ`. -/
def minkowskiDt (q : Fin 4 → ℝ) : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q →L[ℝ] ℝ :=
  coordProj4 0

/-- Definitional expansion of `minkowskiDt`. -/
theorem minkowskiDt_def (q : Fin 4 → ℝ) : minkowskiDt q = coordProj4 0 := by rfl

/-- Pointwise evaluation formula for `minkowskiDt`. -/
@[simp, grind =]
theorem minkowskiDt_apply (q : Fin 4 → ℝ) (y : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q) :
    minkowskiDt q y = y 0 := by rfl

private theorem contMDiff_oneForm_scale {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] ℝ)) ∞
      (fun y : Fin 4 → ℝ ↦ TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z →L[ℝ] ℝ) y (φ y • coordProj4 0)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (V := TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (W := Bundle.Trivial (Fin 4 → ℝ) ℝ)
    (fun y ↦ (φ y • coordProj4 0 :
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] Bundle.Trivial (Fin 4 → ℝ) ℝ y))).2 fun s hs ↦ ?_
  have hs' : ContDiff ℝ ∞ s := contMDiff_vectorSpace_iff_contDiff.mp hs
  have hval : ContDiff ℝ ∞ (fun q : Fin 4 → ℝ ↦ φ q * s q 0) :=
    hφ.mul ((coordProj4 0).contDiff.comp hs')
  intro q
  rw [contMDiffAt_section_iff]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
  exact (contMDiff_iff_contDiff.mpr hval) q

/-- Smoothness of `flrwOneForm a c m` as a section of the cotangent bundle. -/
theorem contMDiff_flrwOneForm {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (c m : ℝ) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] ℝ)) ∞
      (fun y : Fin 4 → ℝ ↦ TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z →L[ℝ] ℝ) y (flrwOneForm a c m y)) := by
  have hφ : ContDiff ℝ ∞ (fun q : Fin 4 → ℝ ↦ c * a (q 0) ^ (1 / m)) := by
    refine contDiff_const.mul (contDiff_iff_contDiffAt.2 fun q ↦ ?_)
    exact (Real.contDiffAt_rpow_const_of_ne (ha_pos (q 0)).ne').comp q
      (ha.comp (coordProj4 0).contDiff).contDiffAt
  exact contMDiff_oneForm_scale hφ

/-- `flrwOneForm a c m q` is nowhere vanishing whenever `a > 0` and `c > 0`. -/
theorem flrwOneForm_ne_zero {a : ℝ → ℝ} (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ)
    (q : Fin 4 → ℝ) : flrwOneForm a c m q ≠ 0 := by
  intro h
  have hval := congrArg
    (fun L : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q →L[ℝ] ℝ ↦ L (Pi.single 0 (1 : ℝ))) h
  change c * a (q 0) ^ (1 / m) * (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 0 = 0 at hval
  simp only [Pi.single_eq_same, mul_one] at hval
  have hpos : 0 < c * a (q 0) ^ (1 / m) := mul_pos hc (Real.rpow_pos_of_pos (ha_pos (q 0)) _)
  linarith

/-- Explicit musical sharp of `flrwOneForm a c m` with respect to `flrwMetric a ha ha_pos`. -/
theorem flrwMetric_sharp_flrwOneForm (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (c m : ℝ) (q : Fin 4 → ℝ) :
    (flrwMetric a ha ha_pos).sharp q (flrwOneForm a c m q) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm
        (Pi.single 0 (-(c * a (q 0) ^ (1 / m)))) := by
  symm
  rw [(flrwMetric a ha ha_pos).eq_sharp_iff]
  intro w
  change flrwBilin a q (Pi.single 0 (-(c * a (q 0) ^ (1 / m))))
      (NormedSpace.fromTangentSpace q w) =
    c * a (q 0) ^ (1 / m) * (NormedSpace.fromTangentSpace q w) 0
  rw [flrwBilin_apply]
  simp

/-- Squared dual norm `covectorNormSqManifold` of `flrwOneForm a c m` for `flrwMetric`. -/
theorem covectorNormSqManifold_flrwOneForm (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) (c m : ℝ) (q : Fin 4 → ℝ) :
    covectorNormSqManifold (flrwMetric a ha ha_pos) (flrwOneForm a c m) q =
      -(c * a (q 0) ^ (1 / m)) ^ 2 := by
  rw [covectorNormSqManifold_eq_eval, flrwMetric_sharp_flrwOneForm]
  change c * a (q 0) ^ (1 / m) * (Pi.single 0 (-(c * a (q 0) ^ (1 / m))) : Fin 4 → ℝ) 0 = _
  simp only [Pi.single_eq_same]
  ring

/-- `flrwOneForm a c m` is nowhere null (in fact everywhere timelike) for `flrwMetric`. -/
theorem covectorNormSqManifold_flrwOneForm_ne_zero (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) (q : Fin 4 → ℝ) :
    covectorNormSqManifold (flrwMetric a ha ha_pos) (flrwOneForm a c m) q ≠ 0 := by
  rw [covectorNormSqManifold_flrwOneForm]
  have hpos : 0 < c * a (q 0) ^ (1 / m) := mul_pos hc (Real.rpow_pos_of_pos (ha_pos (q 0)) _)
  exact neg_ne_zero.mpr (pow_ne_zero 2 hpos.ne')

/-- The cosmological FLRW-type `m`-Kropina metric of Example 21 (Eq. (33)). -/
def flrwMKropinaMetric (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (c m : ℝ) : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) → ℝ :=
  mKropinaMetric (flrwMetric a ha ha_pos) (flrwOneForm a c m) m

/-- Definitional expansion of `flrwMKropinaMetric`. -/
theorem flrwMKropinaMetric_def (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (c m : ℝ) :
    flrwMKropinaMetric a ha ha_pos c m =
      mKropinaMetric (flrwMetric a ha ha_pos) (flrwOneForm a c m) m := by rfl

/-- Pointwise evaluation formula for `flrwMKropinaMetric`. -/
@[simp, grind =]
theorem flrwMKropinaMetric_apply (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (c m : ℝ) (p : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)) :
    flrwMKropinaMetric a ha ha_pos c m p =
      Real.sqrt |-(p.snd 0 * p.snd 0) +
        a (p.proj 0) ^ 2 * (p.snd 1 * p.snd 1 + p.snd 2 * p.snd 2 + p.snd 3 * p.snd 3)| ^
          (1 + m) *
        (c * a (p.proj 0) ^ (1 / m) * p.snd 0) ^ (-m) := by
  simp only [flrwMKropinaMetric, mKropinaMetric_apply, manifoldAlpha_apply, manifoldBeta_apply,
    flrwMetric_apply, flrwOneForm_apply]

/-- The flat Minkowski / constant-`1`-form `m`-Kropina metric
`√|-dt̃² + dx̃² + dỹ² + dz̃²|^(1+m) * (dt̃)^(-m)` (repaired Eq. (35)). -/
def minkowskiConstantMKropina (m : ℝ) :
    TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) → ℝ :=
  mKropinaMetric minkowski4Metric minkowskiDt m

/-- Definitional expansion of `minkowskiConstantMKropina`. -/
theorem minkowskiConstantMKropina_def (m : ℝ) :
    minkowskiConstantMKropina m = mKropinaMetric minkowski4Metric minkowskiDt m := by rfl

/-- Pointwise evaluation formula for `minkowskiConstantMKropina`. -/
@[simp, grind =]
theorem minkowskiConstantMKropina_apply (m : ℝ)
    (p : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)) :
    minkowskiConstantMKropina m p =
      Real.sqrt |-(p.snd 0 * p.snd 0) +
        (p.snd 1 * p.snd 1 + p.snd 2 * p.snd 2 + p.snd 3 * p.snd 3)| ^ (1 + m) *
        (p.snd 0) ^ (-m) := by
  simp only [minkowskiConstantMKropina, mKropinaMetric_apply, manifoldAlpha_apply,
    manifoldBeta_apply, minkowski4Metric_apply, minkowskiDt_apply]

/-- For every `m ≠ -1`, `c > 0`, and smooth `a > 0`, `flrwMKropinaMetric` is a smooth
pseudo-Finsler metric on its maximal conic domain `mKropinaConicDomain`. -/
theorem isManifoldFinslerMetric_flrwMKropinaMetric (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c m : ℝ} (hc : 0 < c) (hm : m ≠ -1) :
    IsManifoldFinslerMetric 𝓘(ℝ, Fin 4 → ℝ)
      (mKropinaConicDomain (flrwMetric a ha ha_pos) (flrwOneForm a c m) m)
      (flrwMKropinaMetric a ha ha_pos c m) :=
  isManifoldFinslerMetric_mKropinaMetric (flrwMetric a ha ha_pos)
    (contMDiff_flrwOneForm ha ha_pos c m) hm (flrwOneForm_ne_zero ha_pos hc m)
    (fun q ↦ Or.inr (covectorNormSqManifold_flrwOneForm_ne_zero a ha ha_pos hc m q))

/-- Every future-pointing purely timelike tangent vector `⟨q, Pi.single 0 r⟩` (`r > 0`) lies in
the maximal conic domain of `flrwMKropinaMetric`. -/
theorem mem_mKropinaConicDomain_flrw_single_zero (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) (q : Fin 4 → ℝ) {r : ℝ} (hr : 0 < r) :
    (⟨q, Pi.single 0 r⟩ : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)) ∈
      mKropinaConicDomain (flrwMetric a ha ha_pos) (flrwOneForm a c m) m := by
  rw [mKropinaConicDomain_def]
  have hlam : 0 < c * a (q 0) ^ (1 / m) := mul_pos hc (Real.rpow_pos_of_pos (ha_pos (q 0)) _)
  refine ⟨?_, ?_, ?_⟩
  · change flrwBilin a q (Pi.single 0 r) (Pi.single 0 r) ≠ 0
    rw [flrwBilin_apply]
    simp [hr.ne']
  · change 0 < c * a (q 0) ^ (1 / m) * (Pi.single 0 r : Fin 4 → ℝ) 0
    simp only [Pi.single_eq_same]
    exact mul_pos hlam hr
  · rw [mKropinaDetFactor_apply, covectorNormSqManifold_flrwOneForm]
    change (1 - m) * (c * a (q 0) ^ (1 / m) * (Pi.single 0 r : Fin 4 → ℝ) 0) ^ 2 +
      m * flrwBilin a q (Pi.single 0 r) (Pi.single 0 r) * -(c * a (q 0) ^ (1 / m)) ^ 2 ≠ 0
    rw [flrwBilin_apply]
    simp only [Pi.single_apply, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
    have halg : (1 - m) * (c * a (q 0) ^ (1 / m) * r) ^ 2 +
        m * (-(r * r) + a (q 0) ^ 2 * (0 * 0 + 0 * 0 + 0 * 0)) *
          -(c * a (q 0) ^ (1 / m)) ^ 2 = (c * a (q 0) ^ (1 / m) * r) ^ 2 := by ring
    rw [halg]
    exact pow_ne_zero 2 (mul_pos hlam hr).ne'

end MKropina

/-! ### 3. Coordinate Transformation (Eq. (34)) and Repaired Pullback Identity (Eq. (35)) -/

section CoordinateChange

/-- The rescaled conformal-time coordinate `t̃(t) = ∫ s in 0..t, c^(-m) / a(s)` from Eq. (34). -/
def flrwTimeCoord (a : ℝ → ℝ) (c m : ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, c ^ (-m) / a s

/-- Definitional expansion of `flrwTimeCoord`. -/
theorem flrwTimeCoord_def (a : ℝ → ℝ) (c m : ℝ) :
    flrwTimeCoord a c m = fun t ↦ ∫ s in (0 : ℝ)..t, c ^ (-m) / a s := by rfl

/-- Derivative of `flrwTimeCoord a c m`: `d/dt t̃(t) = c^(-m) / a(t)`. -/
theorem hasDerivAt_flrwTimeCoord {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (c m t : ℝ) : HasDerivAt (flrwTimeCoord a c m) (c ^ (-m) / a t) t := by
  have hcont : Continuous (fun s ↦ c ^ (-m) / a s) :=
    continuous_const.div ha.continuous fun s ↦ (ha_pos s).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Smoothness of `flrwTimeCoord a c m`. -/
theorem contDiff_flrwTimeCoord {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (c m : ℝ) : ContDiff ℝ ∞ (flrwTimeCoord a c m) := by
  have hdiff : Differentiable ℝ (flrwTimeCoord a c m) :=
    fun t ↦ (hasDerivAt_flrwTimeCoord ha ha_pos c m t).differentiableAt
  have hderiv : deriv (flrwTimeCoord a c m) = fun t ↦ c ^ (-m) / a t :=
    funext fun t ↦ (hasDerivAt_flrwTimeCoord ha ha_pos c m t).deriv
  have hsmooth_deriv : ContDiff ℝ ∞ (deriv (flrwTimeCoord a c m)) := by
    rw [hderiv]
    exact contDiff_const.div ha fun t ↦ (ha_pos t).ne'
  exact contDiff_infty_iff_deriv.mpr ⟨hdiff, hsmooth_deriv⟩

/-- Strict monotonicity of `flrwTimeCoord a c m` whenever `a > 0` and `c > 0`. -/
theorem strictMono_flrwTimeCoord {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c : ℝ} (hc : 0 < c) (m : ℝ) : StrictMono (flrwTimeCoord a c m) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_flrwTimeCoord ha ha_pos c m t).deriv]
  exact div_pos (Real.rpow_pos_of_pos hc (-m)) (ha_pos t)

/-- The explicit coordinate transformation `Φ` of Eq. (34):
`Φ(t, x, y, z) = (∫ s in 0..t, c^(-m)/a(s), c^(-m) * x, c^(-m) * y, c^(-m) * z)`. -/
def flrwCoordChange (a : ℝ → ℝ) (c m : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ if i = 0 then flrwTimeCoord a c m (q 0) else c ^ (-m) * q i

/-- Definitional expansion of `flrwCoordChange`. -/
theorem flrwCoordChange_def (a : ℝ → ℝ) (c m : ℝ) :
    flrwCoordChange a c m =
      fun q i ↦ if i = 0 then flrwTimeCoord a c m (q 0) else c ^ (-m) * q i := by rfl

/-- Pointwise evaluation formula for `flrwCoordChange`. -/
@[simp, grind =]
theorem flrwCoordChange_apply (a : ℝ → ℝ) (c m : ℝ) (q : Fin 4 → ℝ) (i : Fin 4) :
    flrwCoordChange a c m q i =
      if i = 0 then flrwTimeCoord a c m (q 0) else c ^ (-m) * q i := by rfl

private def diag4CLM (d0 d1 : ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ if i = 0 then d0 • coordProj4 0 else d1 • coordProj4 i

private lemma diag4CLM_apply (d0 d1 : ℝ) (y : Fin 4 → ℝ) (i : Fin 4) :
    diag4CLM d0 d1 y i = if i = 0 then d0 * y 0 else d1 * y i := by
  by_cases hi : i = 0
  · subst hi; simp [diag4CLM]
  · simp [diag4CLM, hi]

/-- The Jacobian continuous linear equivalence `dΦ_q` at `q : Fin 4 → ℝ`. -/
def flrwCoordChangeDerivEquiv (a : ℝ → ℝ) (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c)
    (m : ℝ) (q : Fin 4 → ℝ) : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  have hcm : c ^ (-m) ≠ 0 := (Real.rpow_pos_of_pos hc (-m)).ne'
  have ha0 : a (q 0) ≠ 0 := (ha_pos (q 0)).ne'
  ContinuousLinearEquiv.equivOfInverse
    (diag4CLM (c ^ (-m) / a (q 0)) (c ^ (-m)))
    (diag4CLM (a (q 0) / c ^ (-m)) (c ^ (-m))⁻¹)
    (fun y ↦ by
      ext i
      by_cases hi : i = 0
      · subst hi; simp only [diag4CLM_apply, ↓reduceIte]; field_simp [hcm, ha0]
      · simp only [diag4CLM_apply, hi, ↓reduceIte]; field_simp [hcm])
    (fun y ↦ by
      ext i
      by_cases hi : i = 0
      · subst hi; simp only [diag4CLM_apply, ↓reduceIte]; field_simp [hcm, ha0]
      · simp only [diag4CLM_apply, hi, ↓reduceIte]; field_simp [hcm])

/-- Pointwise evaluation formula for `flrwCoordChangeDerivEquiv`. -/
@[simp, grind =]
theorem flrwCoordChangeDerivEquiv_apply (a : ℝ → ℝ) (ha_pos : ∀ t, 0 < a t) {c : ℝ}
    (hc : 0 < c) (m : ℝ) (q y : Fin 4 → ℝ) (i : Fin 4) :
    flrwCoordChangeDerivEquiv a ha_pos hc m q y i =
      if i = 0 then (c ^ (-m) / a (q 0)) * y 0 else c ^ (-m) * y i :=
  diag4CLM_apply (c ^ (-m) / a (q 0)) (c ^ (-m)) y i

/-- Explicit Fréchet derivative of `flrwCoordChange a c m` at every point `q`. -/
theorem hasFDerivAt_flrwCoordChange {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c : ℝ} (hc : 0 < c) (m : ℝ) (q : Fin 4 → ℝ) :
    HasFDerivAt (flrwCoordChange a c m)
      (flrwCoordChangeDerivEquiv a ha_pos hc m q : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) q := by
  change HasFDerivAt
    (fun x i ↦ if i = 0 then flrwTimeCoord a c m (x 0) else c ^ (-m) * x i)
    (ContinuousLinearMap.pi fun i ↦
      if i = 0 then (c ^ (-m) / a (q 0)) • coordProj4 0 else c ^ (-m) • coordProj4 i) q
  rw [hasFDerivAt_pi]
  intro i
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    exact (hasDerivAt_flrwTimeCoord ha ha_pos c m (q 0)).comp_hasFDerivAt q
      (coordProj4 0).hasFDerivAt
  · simp only [hi, ↓reduceIte]
    exact ((coordProj4 i).hasFDerivAt.const_mul (c ^ (-m))).congr_fderiv (by ext y; simp)

/-- Formula for `fderiv ℝ (flrwCoordChange a c m) q y i`. -/
theorem fderiv_flrwCoordChange_apply {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c : ℝ} (hc : 0 < c) (m : ℝ) (q y : Fin 4 → ℝ) (i : Fin 4) :
    fderiv ℝ (flrwCoordChange a c m) q y i =
      if i = 0 then (c ^ (-m) / a (q 0)) * y 0 else c ^ (-m) * y i := by
  rw [(hasFDerivAt_flrwCoordChange ha ha_pos hc m q).fderiv]
  exact flrwCoordChangeDerivEquiv_apply a ha_pos hc m q y i

/-- Smoothness of `flrwCoordChange a c m`. -/
theorem contDiff_flrwCoordChange {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (c m : ℝ) : ContDiff ℝ ∞ (flrwCoordChange a c m) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = 0
  · subst hi
    change ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ flrwTimeCoord a c m (coordProj4 0 x))
    exact (contDiff_flrwTimeCoord ha ha_pos c m).comp (coordProj4 0).contDiff
  · have hfn : (fun x : Fin 4 → ℝ ↦ flrwCoordChange a c m x i) =
        fun x ↦ c ^ (-m) * coordProj4 i x := funext fun x ↦ by simp [hi]
    rw [hfn]
    exact contDiff_const.mul (coordProj4 i).contDiff

/-- Global injectivity of `flrwCoordChange a c m`. -/
theorem injective_flrwCoordChange {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c : ℝ} (hc : 0 < c) (m : ℝ) : Function.Injective (flrwCoordChange a c m) := by
  intro q₁ q₂ h
  ext i
  have hi := congrFun h i
  by_cases h0 : i = 0
  · subst h0
    simp only [flrwCoordChange_apply, ↓reduceIte] at hi
    exact (strictMono_flrwTimeCoord ha ha_pos hc m).injective hi
  · simp only [flrwCoordChange_apply, h0, ↓reduceIte] at hi
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos hc (-m)).ne' hi

/-- Global open chart `OpenPartialHomeomorph (Fin 4 → ℝ) (Fin 4 → ℝ)` defined by
`flrwCoordChange a c m`, with `source = Set.univ` and open `target = Set.range Φ`. -/
def flrwCoordChangeChart {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c : ℝ} (hc : 0 < c) (m : ℝ) : OpenPartialHomeomorph (Fin 4 → ℝ) (Fin 4 → ℝ) :=
  let Φ := flrwCoordChange a c m
  have hstrict (q : Fin 4 → ℝ) : HasStrictFDerivAt Φ
      (flrwCoordChangeDerivEquiv a ha_pos hc m q : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) q :=
    (contDiff_flrwCoordChange ha ha_pos c m).contDiffAt.hasStrictFDerivAt
      (hasFDerivAt_flrwCoordChange ha ha_pos hc m q) (by simp)
  have hopen : IsOpen (Set.range Φ) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, rfl⟩
    let loc := (hstrict q).toOpenPartialHomeomorph Φ
    have hmem : Φ q ∈ loc.target := by
      simpa [loc] using loc.map_source (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _)
    refine Filter.mem_of_superset (loc.open_target.mem_nhds hmem) ?_
    rintro y hy
    exact ⟨loc.symm y, by simpa [loc] using loc.right_inv hy⟩
  have hcont_inv : ContinuousOn (Function.invFun Φ) (Set.range Φ) := by
    rintro _ ⟨q, rfl⟩
    let loc := (hstrict q).toOpenPartialHomeomorph Φ
    have hmem : Φ q ∈ loc.target := by
      simpa [loc] using loc.map_source (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _)
    have heq : Function.invFun Φ =ᶠ[𝓝 (Φ q)] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds hmem] with y hy
      have hright : Φ (loc.symm y) = y := by simpa [loc] using loc.right_inv hy
      exact (Function.leftInverse_invFun (injective_flrwCoordChange ha ha_pos hc m) (loc.symm y)
        ▸ congrArg (Function.invFun Φ) hright.symm)
    exact ((loc.continuousOn_symm.continuousAt (loc.open_target.mem_nhds hmem)).congr
      heq.symm).continuousWithinAt
  { toFun := Φ
    invFun := Function.invFun Φ
    source := Set.univ
    target := Set.range Φ
    map_source' := fun q _ ↦ ⟨q, rfl⟩
    map_target' := fun _ _ ↦ trivial
    left_inv' := fun q _ ↦
      Function.leftInverse_invFun (injective_flrwCoordChange ha ha_pos hc m) q
    right_inv' := fun _ ⟨q, hq⟩ ↦ by
      rw [← hq, Function.leftInverse_invFun (injective_flrwCoordChange ha ha_pos hc m)]
    open_source := isOpen_univ
    open_target := hopen
    continuousOn_toFun := (contDiff_flrwCoordChange ha ha_pos c m).continuous.continuousOn
    continuousOn_invFun := hcont_inv }

/-- The forward map of `flrwCoordChangeChart` is `flrwCoordChange`. -/
theorem flrwCoordChangeChart_toFun {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c : ℝ} (hc : 0 < c) (m : ℝ) :
    ⇑(flrwCoordChangeChart ha ha_pos hc m) = flrwCoordChange a c m := by rfl

/-- Pointwise evaluation formula for `flrwCoordChangeChart`. -/
@[simp]
theorem flrwCoordChangeChart_apply {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c : ℝ} (hc : 0 < c) (m : ℝ) (q : Fin 4 → ℝ) :
    flrwCoordChangeChart ha ha_pos hc m q = flrwCoordChange a c m q := by rfl

/-- The source of `flrwCoordChangeChart` is `Set.univ`. -/
@[simp]
theorem flrwCoordChangeChart_source {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c : ℝ} (hc : 0 < c) (m : ℝ) :
    (flrwCoordChangeChart ha ha_pos hc m).source = Set.univ := by rfl

/-- The target of `flrwCoordChangeChart` is `Set.range (flrwCoordChange a c m)`. -/
@[simp]
theorem flrwCoordChangeChart_target {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c : ℝ} (hc : 0 < c) (m : ℝ) :
    (flrwCoordChangeChart ha ha_pos hc m).target = Set.range (flrwCoordChange a c m) := by rfl

/-- Smoothness of the inverse of `flrwCoordChangeChart` on its open target. -/
theorem contMDiffOn_symm_flrwCoordChangeChart {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) :
    ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (flrwCoordChangeChart ha ha_pos hc m).symm
      (flrwCoordChangeChart ha ha_pos hc m).target := by
  rw [contMDiffOn_iff_contDiffOn]
  intro y hy
  rw [flrwCoordChangeChart_target] at hy
  rcases hy with ⟨q, rfl⟩
  let Φ := flrwCoordChange a c m
  have hf_at : ContDiffAt ℝ ∞ Φ q := (contDiff_flrwCoordChange ha ha_pos c m).contDiffAt
  have hf'_at : HasFDerivAt Φ
      (flrwCoordChangeDerivEquiv a ha_pos hc m q : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) q :=
    hasFDerivAt_flrwCoordChange ha ha_pos hc m q
  have hstrict : HasStrictFDerivAt Φ
      (flrwCoordChangeDerivEquiv a ha_pos hc m q : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) q :=
    hf_at.hasStrictFDerivAt hf'_at (by simp)
  have hloc_smooth : ContDiffAt ℝ ∞ (hf_at.localInverse hf'_at (by simp)) (Φ q) :=
    hf_at.to_localInverse hf'_at (by simp)
  let loc := hstrict.toOpenPartialHomeomorph Φ
  have hmem : Φ q ∈ loc.target := by
    simpa [loc] using loc.map_source (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _)
  have heq : (flrwCoordChangeChart ha ha_pos hc m).symm =ᶠ[𝓝 (Φ q)]
      hf_at.localInverse hf'_at (by simp) := by
    filter_upwards [loc.open_target.mem_nhds hmem] with z hz
    have hright : Φ (loc.symm z) = z := by simpa [loc] using loc.right_inv hz
    change Function.invFun Φ z = loc.symm z
    conv_lhs => rw [← hright]
    exact Function.leftInverse_invFun (injective_flrwCoordChange ha ha_pos hc m) (loc.symm z)
  exact (hloc_smooth.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Conformal pullback of `minkowski4Metric` under `flrwCoordChange a c m`:
`η(dΦ_q u, dΦ_q v) = (c^(-m) / a(q 0))^2 * g_q(u, v)`. -/
theorem minkowski4Metric_pullback_flrwCoordChange {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) (q u v : Fin 4 → ℝ) :
    minkowski4Metric (flrwCoordChange a c m q)
      (fderiv ℝ (flrwCoordChange a c m) q u :
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (flrwCoordChange a c m q))
      (fderiv ℝ (flrwCoordChange a c m) q v :
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (flrwCoordChange a c m q)) =
      (c ^ (-m) / a (q 0)) ^ 2 *
        flrwMetric a ha ha_pos q
          (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q) := by
  have ha0 : a (q 0) ≠ 0 := (ha_pos (q 0)).ne'
  change flrwBilin (fun _ ↦ 1) (flrwCoordChange a c m q)
      (fderiv ℝ (flrwCoordChange a c m) q u) (fderiv ℝ (flrwCoordChange a c m) q v) =
    (c ^ (-m) / a (q 0)) ^ 2 * flrwBilin a q u v
  simp only [flrwBilin_apply, one_pow, one_mul, fderiv_flrwCoordChange_apply ha ha_pos hc m,
    ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide]
  field_simp [ha0]

/-- **Repaired Eq. (35) of Example 21**: under the coordinate transformation `Φ` of Eq. (34),
for every `q : Fin 4 → ℝ` and every tangent vector `y` with `0 < y 0` (in particular, everywhere
on the maximal conic domain), `flrwMKropinaMetric` pulls back from the flat constant-`1`-form
`m`-Kropina metric `minkowskiConstantMKropina m` with exponent `(dt̃)^(-m)`. -/
theorem flrwMKropinaMetric_eq_pullback_minkowskiConstantMKropina
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c : ℝ} (hc : 0 < c) {m : ℝ} (hm0 : m ≠ 0) (q : Fin 4 → ℝ) {y : Fin 4 → ℝ} (hy : 0 < y 0) :
    flrwMKropinaMetric a ha ha_pos c m ⟨q, y⟩ =
      minkowskiConstantMKropina m
        ⟨flrwCoordChange a c m q, fderiv ℝ (flrwCoordChange a c m) q y⟩ := by
  set lam : ℝ := c ^ (-m) / a (q 0)
  have hlam : 0 < lam := div_pos (Real.rpow_pos_of_pos hc (-m)) (ha_pos (q 0))
  have ha0 : 0 < a (q 0) := ha_pos (q 0)
  have hα_pull : manifoldAlpha minkowski4Metric
      ⟨flrwCoordChange a c m q, fderiv ℝ (flrwCoordChange a c m) q y⟩ =
      lam * manifoldAlpha (flrwMetric a ha ha_pos) ⟨q, y⟩ := by
    rw [manifoldAlpha_apply, manifoldAlpha_apply,
      minkowski4Metric_pullback_flrwCoordChange ha ha_pos hc m q y y,
      abs_mul, abs_of_nonneg (sq_nonneg lam), Real.sqrt_mul (sq_nonneg lam),
      Real.sqrt_sq hlam.le]
  have hβ_pull : manifoldBeta minkowskiDt
      ⟨flrwCoordChange a c m q, fderiv ℝ (flrwCoordChange a c m) q y⟩ = lam * y 0 := by
    rw [manifoldBeta_apply, minkowskiDt_apply]
    change fderiv ℝ (flrwCoordChange a c m) q y 0 = lam * y 0
    simp [fderiv_flrwCoordChange_apply ha ha_pos hc m, lam]
  have hβ_flrw : manifoldBeta (flrwOneForm a c m) ⟨q, y⟩ ^ (-m) = lam * (y 0) ^ (-m) := by
    rw [manifoldBeta_apply, flrwOneForm_apply]
    change (c * a (q 0) ^ (1 / m) * y 0) ^ (-m) = lam * y 0 ^ (-m)
    rw [Real.mul_rpow (mul_pos hc (Real.rpow_pos_of_pos ha0 _)).le hy.le,
      Real.mul_rpow hc.le (Real.rpow_nonneg ha0.le _),
      ← Real.rpow_mul ha0.le, show (1 / m) * (-m) = -1 by field_simp [hm0],
      Real.rpow_neg_one, show c ^ (-m) * (a (q 0))⁻¹ = lam by simp only [lam, div_eq_mul_inv]]
  rw [minkowskiConstantMKropina, mKropinaMetric_apply, hα_pull, hβ_pull,
    Real.mul_rpow hlam.le (manifoldAlpha_nonneg _ _), Real.mul_rpow hlam.le hy.le]
  rw [flrwMKropinaMetric, mKropinaMetric_apply, hβ_flrw]
  have hlam_pow : lam ^ (1 + m) * lam ^ (-m) = lam := by
    rw [← Real.rpow_add hlam, add_neg_cancel_right, Real.rpow_one]
  calc
    manifoldAlpha (flrwMetric a ha ha_pos) ⟨q, y⟩ ^ (1 + m) * (lam * y 0 ^ (-m)) =
        (lam ^ (1 + m) * lam ^ (-m)) *
          (manifoldAlpha (flrwMetric a ha ha_pos) ⟨q, y⟩ ^ (1 + m) * y 0 ^ (-m)) := by
      rw [hlam_pow]; ring
    _ = lam ^ (1 + m) * manifoldAlpha (flrwMetric a ha ha_pos) ⟨q, y⟩ ^ (1 + m) *
          (lam ^ (-m) * y 0 ^ (-m)) := by ring

end CoordinateChange

/-! ### 4. Berwald, Globally Metrizable, Flat, and Ricci-Flat Structure -/

section BerwaldAndRicciFlat

/-- The conformally rescaled flat Lorentzian metric `ã = (c^(-m) / a(t))^2 * g = Φ^* η`. -/
def flrwRescaledMetric (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c : ℝ} (hc : 0 < c) (m : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := Fin 4 → ℝ) :=
  (flrwMetric a ha ha_pos).rescale (fun q ↦ (c ^ (-m) / a (q 0)) ^ 2)
    (contMDiff_iff_contDiff.mpr
      (((contDiff_const.div (ha.comp (coordProj4 0).contDiff)
        fun q ↦ (ha_pos (q 0)).ne')).pow 2))
    (fun q ↦ (sq_pos_of_pos (div_pos (Real.rpow_pos_of_pos hc (-m)) (ha_pos (q 0)))).ne')

/-- The rescaled `1`-form `b̃ = Φ^*(dt̃) = (c^(-m) / a(t)) dt`. -/
def flrwRescaledOneForm (a : ℝ → ℝ) (c m : ℝ) (q : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q →L[ℝ] ℝ :=
  (c ^ (-m) / a (q 0)) • coordProj4 0

/-- Pointwise evaluation formula for `flrwRescaledOneForm`. -/
@[simp, grind =]
theorem flrwRescaledOneForm_apply (a : ℝ → ℝ) (c m : ℝ) (q : Fin 4 → ℝ)
    (y : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q) :
    flrwRescaledOneForm a c m q y = (c ^ (-m) / a (q 0)) * y 0 := by rfl

private theorem contMDiff_flrwRescaledOneForm {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) (c m : ℝ) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] ℝ)) ∞
      (fun y : Fin 4 → ℝ ↦ TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z →L[ℝ] ℝ) y (flrwRescaledOneForm a c m y)) :=
  contMDiff_oneForm_scale (contDiff_const.div (ha.comp (coordProj4 0).contDiff)
    fun q ↦ (ha_pos (q 0)).ne')

private lemma mfderiv_model_apply (f : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) f x u =
      (fderiv ℝ f x (NormedSpace.fromTangentSpace x u) : Fin 4 → ℝ) :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (f x) ↦ L u)
    (mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x))

private lemma fderiv_flrwCoordChange_comp_symm {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) {z : Fin 4 → ℝ}
    (hz : z ∈ (flrwCoordChangeChart ha ha_pos hc m).target)
    (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z) :
    fderiv ℝ (flrwCoordChange a c m) ((flrwCoordChangeChart ha ha_pos hc m).symm z)
      (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
        (flrwCoordChangeChart ha ha_pos hc m).symm z u) = u := by
  let ch := flrwCoordChangeChart ha ha_pos hc m
  rw [mfderiv_model_apply]
  have hch_at : DifferentiableAt ℝ (flrwCoordChange a c m) (ch.symm z) :=
    (hasFDerivAt_flrwCoordChange ha ha_pos hc m (ch.symm z)).differentiableAt
  have hsymm_at : DifferentiableAt ℝ ch.symm z :=
    ((contMDiffOn_iff_contDiffOn.mp
      (contMDiffOn_symm_flrwCoordChangeChart ha ha_pos hc m)).contDiffAt
      (ch.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hright : (flrwCoordChange a c m) ∘ ch.symm =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (ch.open_target.mem_nhds hz) fun w hw ↦ by
      simpa [ch, Function.comp, flrwCoordChangeChart_apply] using ch.right_inv hw
  have hid : fderiv ℝ ((flrwCoordChange a c m) ∘ ch.symm) z =
      ContinuousLinearMap.id ℝ (Fin 4 → ℝ) := by
    rw [hright.fderiv_eq, fderiv_id]
  have hchain := fderiv_comp z hch_at hsymm_at
  rw [hid] at hchain
  exact congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) ↦ L (NormedSpace.fromTangentSpace z u))
    hchain.symm

private lemma fderiv_symm_comp_flrwCoordChange {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) (q u : Fin 4 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      (flrwCoordChangeChart ha ha_pos hc m).symm (flrwCoordChangeChart ha ha_pos hc m q)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (flrwCoordChangeChart ha ha_pos hc m q)).symm
        (fderiv ℝ (flrwCoordChange a c m) q u)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u := by
  let ch := flrwCoordChangeChart ha ha_pos hc m
  rw [mfderiv_model_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hsrc : ∀ w : Fin 4 → ℝ, w ∈ ch.source := fun w ↦ by
    rw [flrwCoordChangeChart_source]; exact Set.mem_univ w
  have hch_at : DifferentiableAt ℝ ch q := by
    rw [show ⇑ch = flrwCoordChange a c m from flrwCoordChangeChart_toFun ha ha_pos hc m]
    exact (hasFDerivAt_flrwCoordChange ha ha_pos hc m q).differentiableAt
  have hsymm_at : DifferentiableAt ℝ ch.symm (ch q) :=
    ((contMDiffOn_iff_contDiffOn.mp
      (contMDiffOn_symm_flrwCoordChangeChart ha ha_pos hc m)).contDiffAt
      (ch.open_target.mem_nhds (ch.map_source (hsrc q)))).differentiableAt (by simp)
  have hleft : ch.symm ∘ ch =ᶠ[𝓝 q] id :=
    Filter.Eventually.of_forall fun w ↦ ch.left_inv (hsrc w)
  have hid : fderiv ℝ (ch.symm ∘ ch) q = ContinuousLinearMap.id ℝ (Fin 4 → ℝ) := by
    rw [hleft.fderiv_eq, fderiv_id]
  have hchain := fderiv_comp q hsymm_at hch_at
  rw [hid,
    show ⇑ch = flrwCoordChange a c m from flrwCoordChangeChart_toFun ha ha_pos hc m] at hchain
  exact congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) ↦ L u) hchain.symm

private theorem flrwRescaledMetric_const_in_chart {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) :
    ∀ z ∈ (flrwCoordChangeChart ha ha_pos hc m).target, ∀ u v : Fin 4 → ℝ,
      flrwRescaledMetric a ha ha_pos hc m ((flrwCoordChangeChart ha ha_pos hc m).symm z)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (flrwCoordChangeChart ha ha_pos hc m).symm z u)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (flrwCoordChangeChart ha ha_pos hc m).symm z v) =
        minkowski4Metric 0 u v := by
  intro z hz u v
  let ch := flrwCoordChangeChart ha ha_pos hc m
  have hpull := minkowski4Metric_pullback_flrwCoordChange ha ha_pos hc m (ch.symm z)
    (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ch.symm z u)
    (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ch.symm z v)
  rw [fderiv_flrwCoordChange_comp_symm ha ha_pos hc m hz u,
    fderiv_flrwCoordChange_comp_symm ha ha_pos hc m hz v] at hpull
  rw [flrwRescaledMetric, ContMDiffNondegenerateMetric.rescale_apply, ← hpull]
  rfl

/-- The Levi-Civita connection of the rescaled metric `flrwRescaledMetric` is globally flat. -/
theorem flrwRescaledMetric_curvatureTensor_eq_zero {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) (q : Fin 4 → ℝ) :
    let gTilde := flrwRescaledMetric a ha ha_pos hc m
    let _ : ContMDiffCovariantDerivative gTilde.leviCivitaConnection ∞ :=
      gTilde.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    gTilde.leviCivitaConnection.curvatureTensor q = 0 := by
  intro gTilde
  let _ : ContMDiffCovariantDerivative gTilde.leviCivitaConnection ∞ :=
    gTilde.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hc_src : ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (flrwCoordChangeChart ha ha_pos hc m) (flrwCoordChangeChart ha ha_pos hc m).source := by
    rw [flrwCoordChangeChart_toFun]
    exact (contMDiff_iff_contDiff.mpr (contDiff_flrwCoordChange ha ha_pos c m)).contMDiffOn
  have hq : q ∈ (flrwCoordChangeChart ha ha_pos hc m).source := by
    rw [flrwCoordChangeChart_source]; exact Set.mem_univ q
  exact gTilde.curvatureTensor_eq_zero_of_const_chart
    gTilde.isLeviCivitaConnection_leviCivitaConnection hc_src
    (contMDiffOn_symm_flrwCoordChangeChart ha ha_pos hc m)
    (minkowski4Metric 0) (flrwRescaledMetric_const_in_chart ha ha_pos hc m) hq

/-- The Levi-Civita connection of `flrwRescaledMetric` is affinely Ricci-flat. -/
theorem flrwRescaledMetric_ricciTensor_eq_zero {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) (q : Fin 4 → ℝ) :
    let gTilde := flrwRescaledMetric a ha ha_pos hc m
    let _ : ContMDiffCovariantDerivative gTilde.leviCivitaConnection ∞ :=
      gTilde.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    gTilde.leviCivitaConnection.ricciTensor q = 0 := by
  intro gTilde
  let _ : ContMDiffCovariantDerivative gTilde.leviCivitaConnection ∞ :=
    gTilde.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  exact gTilde.leviCivitaConnection.ricciTensor_eq_zero_of_curvatureTensor_eq_zero q
    (flrwRescaledMetric_curvatureTensor_eq_zero ha ha_pos hc m q)

/-- The rescaled `1`-form `flrwRescaledOneForm` is globally parallel for the Levi-Civita
connection of `flrwRescaledMetric`. -/
theorem flrwRescaledOneForm_isParallel {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) (q : Fin 4 → ℝ) :
    let gTilde := flrwRescaledMetric a ha ha_pos hc m
    gTilde.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
      (flrwRescaledOneForm a c m) q = 0 := by
  intro gTilde
  let ch := flrwCoordChangeChart ha ha_pos hc m
  let cov := gTilde.leviCivitaConnection
  let bTilde := flrwRescaledOneForm a c m
  have hsrc : ∀ w : Fin 4 → ℝ, w ∈ ch.source := fun w ↦ by
    rw [flrwCoordChangeChart_source]; exact Set.mem_univ w
  have hc_src : ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ ch ch.source := by
    rw [show ⇑ch = flrwCoordChange a c m from flrwCoordChangeChart_toFun ha ha_pos hc m]
    exact (contMDiff_iff_contDiff.mpr (contDiff_flrwCoordChange ha ha_pos c m)).contMDiffOn
  have hc_tgt : ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ ch.symm ch.target :=
    contMDiffOn_symm_flrwCoordChangeChart ha ha_pos hc m
  obtain ⟨hX_smooth, hX_val, -, hX_cov⟩ :=
    gTilde.covariantDerivative_coordVectorField_eq_zero_of_const_chart
      gTilde.isLeviCivitaConnection_leviCivitaConnection hc_src hc_tgt
      (minkowski4Metric 0) (flrwRescaledMetric_const_in_chart ha ha_pos hc m)
  let X : (Fin 4 → ℝ) → Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y :=
    fun u ↦ VectorField.mpullback 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ch (fun _ ↦ u)
  have hsurj (ξ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q) : ∃ u : Fin 4 → ℝ, X u q = ξ := by
    let u : Fin 4 → ℝ := fderiv ℝ (flrwCoordChange a c m) q (NormedSpace.fromTangentSpace q ξ)
    refine ⟨u, ?_⟩
    have hval : X u q =
        mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ch.symm (ch q)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ch q)).symm u) :=
      hX_val q (hsrc q) u
    have h1 :=
      fderiv_symm_comp_flrwCoordChange ha ha_pos hc m q (NormedSpace.fromTangentSpace q ξ)
    have h1' : (NormedSpace.fromTangentSpace (𝕜 := ℝ) q) (X u q) =
        NormedSpace.fromTangentSpace q ξ := by
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ch.symm (ch q))) (X u q) = _
      rw [hval, h1]
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    exact (NormedSpace.fromTangentSpace q).injective h1'
  have hb_const (v : Fin 4 → ℝ) (y : Fin 4 → ℝ) : bTilde y (X v y) = v 0 := by
    have hval : X v y = mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ch.symm (ch y)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ch y)).symm v) :=
      hX_val y (hsrc y) v
    let w : Fin 4 → ℝ := NormedSpace.fromTangentSpace y (X v y)
    have hcomp := fderiv_flrwCoordChange_comp_symm ha ha_pos hc m (ch.map_source (hsrc y))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ch y)).symm v)
    have hleft : ch.symm (ch y) = y := ch.left_inv (hsrc y)
    rw [hleft] at hcomp
    have h0 : fderiv ℝ (flrwCoordChange a c m) y w 0 = v 0 := by
      have hc0 := congrFun hcomp 0
      change fderiv ℝ (flrwCoordChange a c m) y
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ch.symm (ch y)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ch y)).symm v)) 0 = v 0 at hc0
      rw [← hval] at hc0
      exact hc0
    rw [fderiv_flrwCoordChange_apply ha ha_pos hc m] at h0
    simp only [↓reduceIte] at h0
    exact h0
  have hb_diff : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ)
      (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z →L[ℝ] ℝ) y (bTilde y)) q :=
    (contMDiff_flrwRescaledOneForm ha ha_pos c m q).mdifferentiableAt (by simp)
  ext ξ η
  obtain ⟨u, rfl⟩ := hsurj ξ
  obtain ⟨v, rfl⟩ := hsurj η
  have hXv_diff : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent
      (fun y ↦ TotalSpace.mk' (Fin 4 → ℝ) y (X v y)) q :=
    ((hX_smooth v).contMDiffAt (ch.open_source.mem_nhds (hsrc q))).mdifferentiableAt (by simp)
  rw [CovariantDerivative.hom_apply cov (CovariantDerivative.trivial ℝ) hb_diff hXv_diff (X u q),
    CovariantDerivative.trivial_apply, hX_cov q (hsrc q) u v, map_zero, sub_zero]
  have hfn : (fun y ↦ bTilde y (X v y)) = fun _ ↦ v 0 := funext (hb_const v)
  rw [hfn, mvfderiv, (hasMFDerivAt_const (I := 𝓘(ℝ, Fin 4 → ℝ)) (I' := 𝓘(ℝ, ℝ)) (v 0) q).mfderiv]
  rfl

private theorem modelNonlinearConn_congr_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₀ F₁ : E → E → ℝ} {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    (heq : ∀ p ∈ Ω, F₀ p.1 p.2 = F₁ p.1 p.2) {z y : E} (hzy : (z, y) ∈ Ω) :
    modelNonlinearConn F₀ z y = modelNonlinearConn F₁ z y := by
  have hhalf (p : E × E) (hp : p ∈ Ω) : halfSq (F₀ p.1) =ᶠ[𝓝 p.2] halfSq (F₁ p.1) := by
    have hopen_sec : IsOpen {w : E | (p.1, w) ∈ Ω} :=
      hΩ.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hopen_sec.mem_nhds hp] with w hw
    simp only [halfSq_apply, heq (p.1, w) hw]
  have hspray : modelGeodesicSpray F₀ z =ᶠ[𝓝 y] modelGeodesicSpray F₁ z := by
    have hopen_y : IsOpen {w : E | (z, w) ∈ Ω} :=
      hΩ.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hopen_y.mem_nhds hzy] with w hw
    have hft : fundamentalTensor (F₀ z) w = fundamentalTensor (F₁ z) w := by
      rw [fundamentalTensor_def, fundamentalTensor_def,
        PaperLib.LorentzFinsler.fundamentalTensor_def,
        PaperLib.LorentzFinsler.fundamentalTensor_def]
      exact (hhalf (z, w) hw).fderiv.fderiv_eq
    have hopen_z : IsOpen {z' : E | (z', w) ∈ Ω} :=
      hΩ.preimage (continuous_id.prodMk continuous_const)
    have h1 : (fun z' ↦ halfSq (F₀ z') w) =ᶠ[𝓝 z] (fun z' ↦ halfSq (F₁ z') w) := by
      filter_upwards [hopen_z.mem_nhds hw] with z' hz'
      simp only [halfSq_apply, heq (z', w) hz']
    have h2 : (fun z' ↦ fderiv ℝ (halfSq (F₀ z')) w) =ᶠ[𝓝 z]
        (fun z' ↦ fderiv ℝ (halfSq (F₁ z')) w) := by
      filter_upwards [hopen_z.mem_nhds hw] with z' hz'
      exact (hhalf (z', w) hz').fderiv_eq
    rw [modelGeodesicSpray_def, modelGeodesicSpray_def, hft, h1.fderiv_eq, h2.fderiv_eq]
  rw [modelNonlinearConn_def, modelNonlinearConn_def, hspray.fderiv_eq]

private theorem flrw_mKropina_eq_rescaled {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) {m : ℝ} (hm0 : m ≠ 0)
    {p : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)} (hp : 0 < p.snd 0) :
    flrwMKropinaMetric a ha ha_pos c m p =
      mKropinaMetric (flrwRescaledMetric a ha ha_pos hc m) (flrwRescaledOneForm a c m) m p := by
  rcases p with ⟨q, y⟩
  let y' : Fin 4 → ℝ := NormedSpace.fromTangentSpace q y
  have hy' : 0 < y' 0 := hp
  have h1 := flrwMKropinaMetric_eq_pullback_minkowskiConstantMKropina ha ha_pos hc hm0 q hy'
  change flrwMKropinaMetric a ha ha_pos c m ⟨q, y'⟩ =
    mKropinaMetric (flrwRescaledMetric a ha ha_pos hc m) (flrwRescaledOneForm a c m) m ⟨q, y'⟩
  rw [h1, minkowskiConstantMKropina, mKropinaMetric_apply, mKropinaMetric_apply]
  have hα : manifoldAlpha minkowski4Metric
      ⟨flrwCoordChange a c m q, fderiv ℝ (flrwCoordChange a c m) q y'⟩ =
      manifoldAlpha (flrwRescaledMetric a ha ha_pos hc m) ⟨q, y'⟩ := by
    rw [manifoldAlpha_apply, manifoldAlpha_apply,
      minkowski4Metric_pullback_flrwCoordChange ha ha_pos hc m q y' y']
    change Real.sqrt |(c ^ (-m) / a (q 0)) ^ 2 * flrwMetric a ha ha_pos q y y| =
      Real.sqrt |(flrwRescaledMetric a ha ha_pos hc m) q y y|
    dsimp only [flrwRescaledMetric]
    rw [ContMDiffNondegenerateMetric.rescale_apply]
  have hβ : manifoldBeta minkowskiDt
      ⟨flrwCoordChange a c m q, fderiv ℝ (flrwCoordChange a c m) q y'⟩ =
      manifoldBeta (flrwRescaledOneForm a c m) ⟨q, y'⟩ := by
    rw [manifoldBeta_apply, manifoldBeta_apply]
    change fderiv ℝ (flrwCoordChange a c m) q y' 0 = c ^ (-m) / a (q 0) * y' 0
    simp [fderiv_flrwCoordChange_apply ha ha_pos hc m]
  rw [hα, hβ]

private lemma covectorNormSqManifold_flrwRescaled {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) (q : Fin 4 → ℝ) :
    covectorNormSqManifold (flrwRescaledMetric a ha ha_pos hc m)
      (flrwRescaledOneForm a c m) q = -1 := by
  set lam : ℝ := c ^ (-m) / a (q 0)
  have hlam : 0 < lam := div_pos (Real.rpow_pos_of_pos hc (-m)) (ha_pos (q 0))
  have hsharp : (flrwRescaledMetric a ha ha_pos hc m).sharp q (flrwRescaledOneForm a c m q) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm (Pi.single 0 (-lam⁻¹)) := by
    symm
    rw [(flrwRescaledMetric a ha ha_pos hc m).eq_sharp_iff]
    intro w
    rw [flrwRescaledMetric, ContMDiffNondegenerateMetric.rescale_apply]
    change lam ^ 2 * flrwBilin a q (Pi.single 0 (-lam⁻¹)) (NormedSpace.fromTangentSpace q w) =
      lam * (NormedSpace.fromTangentSpace q w) 0
    rw [flrwBilin_apply]
    simp only [Pi.single_apply, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, zero_mul, add_zero,
      mul_zero, neg_mul, neg_neg]
    field_simp [hlam.ne']
  rw [covectorNormSqManifold_eq_eval, hsharp]
  change lam * (Pi.single 0 (-lam⁻¹) : Fin 4 → ℝ) 0 = -1
  simp only [Pi.single_eq_same]
  field_simp [hlam.ne']

private theorem mKropinaConicDomain_flrw_eq_rescaled {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c : ℝ} (hc : 0 < c) (m : ℝ) :
    mKropinaConicDomain (flrwMetric a ha ha_pos) (flrwOneForm a c m) m =
      mKropinaConicDomain (flrwRescaledMetric a ha ha_pos hc m) (flrwRescaledOneForm a c m) m := by
  ext ⟨q, y⟩
  set lam : ℝ := c ^ (-m) / a (q 0)
  set mu : ℝ := c * a (q 0) ^ (1 / m)
  have hlam : 0 < lam := div_pos (Real.rpow_pos_of_pos hc (-m)) (ha_pos (q 0))
  have hmu : 0 < mu := mul_pos hc (Real.rpow_pos_of_pos (ha_pos (q 0)) _)
  rw [mKropinaConicDomain_def, mKropinaConicDomain_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    mKropinaDetFactor_apply, mKropinaDetFactor_apply, covectorNormSqManifold_flrwOneForm,
    covectorNormSqManifold_flrwRescaled ha ha_pos hc m q]
  simp only [flrwRescaledMetric, ContMDiffNondegenerateMetric.rescale_apply, flrwOneForm_apply,
    flrwRescaledOneForm_apply]
  have h1 : lam ^ 2 * flrwMetric a ha ha_pos q y y ≠ 0 ↔ flrwMetric a ha ha_pos q y y ≠ 0 :=
    ⟨fun h h0 ↦ h (by rw [h0, mul_zero]), mul_ne_zero (pow_ne_zero 2 hlam.ne')⟩
  have h2 : 0 < lam * y 0 ↔ 0 < mu * y 0 :=
    ⟨fun h ↦ mul_pos hmu (pos_of_mul_pos_right h hlam.le),
      fun h ↦ mul_pos hlam (pos_of_mul_pos_right h hmu.le)⟩
  have hdet1 : (1 - m) * (mu * y 0) ^ 2 + m * flrwMetric a ha ha_pos q y y * -mu ^ 2 =
      mu ^ 2 * ((1 - m) * y 0 ^ 2 - m * flrwMetric a ha ha_pos q y y) := by ring
  have hdet2 : (1 - m) * (lam * y 0) ^ 2 +
      m * (lam ^ 2 * flrwMetric a ha ha_pos q y y) * -1 =
      lam ^ 2 * ((1 - m) * y 0 ^ 2 - m * flrwMetric a ha ha_pos q y y) := by ring
  change (flrwMetric a ha ha_pos q y y ≠ 0 ∧ 0 < mu * y 0 ∧
      (1 - m) * (mu * y 0) ^ 2 + m * flrwMetric a ha ha_pos q y y * -mu ^ 2 ≠ 0) ↔
    (lam ^ 2 * flrwMetric a ha ha_pos q y y ≠ 0 ∧ 0 < lam * y 0 ∧
      (1 - m) * (lam * y 0) ^ 2 + m * (lam ^ 2 * flrwMetric a ha ha_pos q y y) * -1 ≠ 0)
  rw [hdet1, hdet2]
  constructor
  · rintro ⟨hg, hb, hd⟩
    refine ⟨h1.mpr hg, h2.mpr hb, mul_ne_zero (pow_ne_zero 2 hlam.ne')
      fun h0 ↦ hd (by rw [h0, mul_zero])⟩
  · rintro ⟨hg, hb, hd⟩
    refine ⟨h1.mp hg, h2.mp hb, mul_ne_zero (pow_ne_zero 2 hmu.ne')
      fun h0 ↦ hd (by rw [h0, mul_zero])⟩

/-- The Levi-Civita connection of the flat rescaled metric `flrwRescaledMetric` is a Berwald
connection for `flrwMKropinaMetric`. -/
theorem flrwMKropinaMetric_isBerwaldConnection {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c m : ℝ} (hc : 0 < c) (hm0 : m ≠ 0) (hm_neg1 : m ≠ -1) :
    IsBerwaldConnection 𝓘(ℝ, Fin 4 → ℝ)
      (mKropinaConicDomain (flrwMetric a ha ha_pos) (flrwOneForm a c m) m)
      (flrwMKropinaMetric a ha ha_pos c m)
      (flrwRescaledMetric a ha ha_pos hc m).leviCivitaConnection := by
  let gTilde := flrwRescaledMetric a ha ha_pos hc m
  let bTilde := flrwRescaledOneForm a c m
  have hbTilde_smooth := contMDiff_flrwRescaledOneForm ha ha_pos c m
  have hbTilde_ne : ∀ q : Fin 4 → ℝ, bTilde q ≠ 0 := fun q h ↦ by
    have hval := congrArg
      (fun L : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q →L[ℝ] ℝ ↦ L (Pi.single 0 (1 : ℝ))) h
    change c ^ (-m) / a (q 0) * (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 0 = 0 at hval
    simp only [Pi.single_eq_same, mul_one] at hval
    exact (div_pos (Real.rpow_pos_of_pos hc (-m)) (ha_pos (q 0))).ne' hval
  have hnu_ne : ∀ q : Fin 4 → ℝ, m ≠ 1 ∨ covectorNormSqManifold gTilde bTilde q ≠ 0 := fun q ↦
    Or.inr (by rw [covectorNormSqManifold_flrwRescaled ha ha_pos hc m q]; norm_num)
  have hFTilde : IsManifoldFinslerMetric 𝓘(ℝ, Fin 4 → ℝ) (mKropinaConicDomain gTilde bTilde m)
      (mKropinaMetric gTilde bTilde m) :=
    isManifoldFinslerMetric_mKropinaMetric gTilde hbTilde_smooth hm_neg1 hbTilde_ne hnu_ne
  rw [isBerwaldConnection_iff]
  refine ⟨gTilde.isLeviCivitaConnection_leviCivitaConnection.torsion, fun x₀ z y hz hpA u ↦ ?_⟩
  have hpA' : (⟨(extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).symm z,
      (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).symm
        ((extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).symm z) y⟩ :
        TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)) ∈ mKropinaConicDomain gTilde bTilde m := by
    rwa [← mKropinaConicDomain_flrw_eq_rescaled ha ha_pos hc m]
  have hpA_parts := hpA'
  rw [mKropinaConicDomain_def, Set.mem_ofPred_eq] at hpA_parts
  have hsymm (w v : Fin 4 → ℝ) :
      (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).symm w v = v := by
    let e := trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀
    have hbase : w ∈ e.baseSet := by simp [e, TangentBundle.trivializationAt_baseSet]
    have heq := e.symm_apply_apply_mk hbase v
    rwa [trivializationAt_model_space_apply ⟨w, v⟩ x₀] at heq
  have hΩ_open : IsOpen {p : (Fin 4 → ℝ) × (Fin 4 → ℝ) | 0 < p.2 0} :=
    isOpen_Ioi.preimage ((coordProj4 0).continuous.comp continuous_snd)
  have hy0 : 0 < y 0 := by
    have hbpos : 0 < bTilde ((extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).symm z)
        ((trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).symm
          ((extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).symm z) y) := hpA_parts.2.1
    rw [flrwRescaledOneForm_apply, hsymm] at hbpos
    exact pos_of_mul_pos_right hbpos (div_pos (Real.rpow_pos_of_pos hc (-m)) (ha_pos _)).le
  have hcongr := modelNonlinearConn_congr_open hΩ_open
    (F₀ := inChartFinsler 𝓘(ℝ, Fin 4 → ℝ) (flrwMKropinaMetric a ha ha_pos c m) x₀)
    (F₁ := inChartFinsler 𝓘(ℝ, Fin 4 → ℝ) (mKropinaMetric gTilde bTilde m) x₀)
    (fun p hp ↦ by
      rw [inChartFinsler_apply, inChartFinsler_apply, hsymm]
      exact flrw_mKropina_eq_rescaled ha ha_pos hc hm0 hp)
    (z := z) (y := y) hy0
  rw [congrArg (fun L ↦ L u) hcongr]
  exact modelNonlinearConn_mKropinaMetric_of_isParallel
    gTilde.isLeviCivitaConnection_leviCivitaConnection
    hbTilde_smooth (flrwRescaledOneForm_isParallel ha ha_pos hc m) hFTilde
    (Module.finBasis ℝ (Fin 4 → ℝ)) x₀ (interior_subset hz) hpA' hpA_parts.1 hpA_parts.2.1 u

/-- `flrwMKropinaMetric` is a Berwald metric. -/
theorem flrwMKropinaMetric_isBerwaldMetric {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c m : ℝ} (hc : 0 < c) (hm0 : m ≠ 0) (hm_neg1 : m ≠ -1) :
    IsBerwaldMetric 𝓘(ℝ, Fin 4 → ℝ)
      (mKropinaConicDomain (flrwMetric a ha ha_pos) (flrwOneForm a c m) m)
      (flrwMKropinaMetric a ha ha_pos c m) := by
  let gTilde := flrwRescaledMetric a ha ha_pos hc m
  rw [isBerwaldMetric_iff]
  exact ⟨gTilde.leviCivitaConnection,
    gTilde.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl,
    flrwMKropinaMetric_isBerwaldConnection ha ha_pos hc hm0 hm_neg1⟩

/-- `flrwMKropinaMetric` is globally metrizable Berwald (metrized by the flat rescaled metric
`flrwRescaledMetric`). -/
theorem flrwMKropinaMetric_isMetrizableBerwald {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c m : ℝ} (hc : 0 < c) (hm0 : m ≠ 0) (hm_neg1 : m ≠ -1) :
    IsMetrizableBerwald 𝓘(ℝ, Fin 4 → ℝ)
      (mKropinaConicDomain (flrwMetric a ha ha_pos) (flrwOneForm a c m) m)
      (flrwMKropinaMetric a ha ha_pos c m) := by
  let gTilde := flrwRescaledMetric a ha ha_pos hc m
  rw [isMetrizableBerwald_iff]
  exact ⟨gTilde.leviCivitaConnection,
    gTilde.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl,
    flrwMKropinaMetric_isBerwaldConnection ha ha_pos hc hm0 hm_neg1,
    (isMetrizableConnection_iff).mpr ⟨gTilde, gTilde.isLeviCivitaConnection_leviCivitaConnection⟩⟩

/-- `flrwMKropinaMetric` is affinely Ricci-flat Berwald. -/
theorem flrwMKropinaMetric_isAffinelyRicciFlatBerwald {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c m : ℝ} (hc : 0 < c) (hm0 : m ≠ 0) (hm_neg1 : m ≠ -1) :
    IsAffinelyRicciFlatBerwald 𝓘(ℝ, Fin 4 → ℝ)
      (mKropinaConicDomain (flrwMetric a ha ha_pos) (flrwOneForm a c m) m)
      (flrwMKropinaMetric a ha ha_pos c m) := by
  let gTilde := flrwRescaledMetric a ha ha_pos hc m
  let _ : ContMDiffCovariantDerivative gTilde.leviCivitaConnection ∞ :=
    gTilde.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  rw [isAffinelyRicciFlatBerwald_iff]
  exact ⟨gTilde.leviCivitaConnection, inferInstance,
    flrwMKropinaMetric_isBerwaldConnection ha ha_pos hc hm0 hm_neg1,
    (isAffinelyRicciFlatConnection_iff).mpr
      (flrwRescaledMetric_ricciTensor_eq_zero ha ha_pos hc m)⟩

/-- The Finsler-Ricci tensor of `flrwMKropinaMetric` vanishes identically on its maximal conic
domain. -/
theorem flrwMKropinaMetric_finslerRicciTensor_eq_zero {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) {c m : ℝ} (hc : 0 < c) (hm0 : m ≠ 0) (hm_neg1 : m ≠ -1)
    {p : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)}
    (hp : p ∈ mKropinaConicDomain (flrwMetric a ha ha_pos) (flrwOneForm a c m) m)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p.proj) :
    finslerRicciTensor 𝓘(ℝ, Fin 4 → ℝ) (flrwMKropinaMetric a ha ha_pos c m) p.proj p.snd u v =
      0 := by
  let gTilde := flrwRescaledMetric a ha ha_pos hc m
  let _ : ContMDiffCovariantDerivative gTilde.leviCivitaConnection ∞ :=
    gTilde.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hF := isManifoldFinslerMetric_flrwMKropinaMetric a ha ha_pos hc hm_neg1
  have hB := flrwMKropinaMetric_isBerwaldConnection ha ha_pos hc hm0 hm_neg1
  have hloc : IsLocallyMetrizableConnection gTilde.leviCivitaConnection :=
    (isMetrizableConnection_iff.mpr
      ⟨gTilde, gTilde.isLeviCivitaConnection_leviCivitaConnection⟩).isLocallyMetrizableConnection
  exact (isAffinelyRicciFlatConnection_iff_finslerRicciTensor_eq_zero_of_locallyMetrizable
    hF.isConicSubbundle hB hloc).mp
    (isAffinelyRicciFlatConnection_iff.mpr
      (flrwRescaledMetric_ricciTensor_eq_zero ha ha_pos hc m)) p hp u v

end BerwaldAndRicciFlat

/-! ### 5. Counterexample to the Printed Positive Exponent in Eq. (35) -/

section Counterexample

/-- The printed right-hand side of Eq. (35) in Example 21 (line 694), with the erroneous positive
exponent `(dt̃)^m` in place of `(dt̃)^(-m)`. -/
def minkowskiPrintedMKropina (m : ℝ) (p : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)) : ℝ :=
  manifoldAlpha minkowski4Metric p ^ (1 + m) * manifoldBeta minkowskiDt p ^ m

/-- Definitional expansion of `minkowskiPrintedMKropina`. -/
theorem minkowskiPrintedMKropina_def (m : ℝ) :
    minkowskiPrintedMKropina m =
      fun p ↦ manifoldAlpha minkowski4Metric p ^ (1 + m) * manifoldBeta minkowskiDt p ^ m := by
  rfl

/-- Pointwise evaluation formula for `minkowskiPrintedMKropina`. -/
@[simp, grind =]
theorem minkowskiPrintedMKropina_apply (m : ℝ)
    (p : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)) :
    minkowskiPrintedMKropina m p =
      Real.sqrt |-(p.snd 0 * p.snd 0) +
        (p.snd 1 * p.snd 1 + p.snd 2 * p.snd 2 + p.snd 3 * p.snd 3)| ^ (1 + m) *
        (p.snd 0) ^ m := by
  simp only [minkowskiPrintedMKropina, manifoldAlpha_apply, manifoldBeta_apply,
    minkowski4Metric_apply, minkowskiDt_apply]

/-- Scaling law for `minkowskiPrintedMKropina m`: it is positively `(1 + 2 * m)`-homogeneous rather
than positively `1`-homogeneous. -/
theorem minkowskiPrintedMKropina_smul_pos (m : ℝ)
    {p : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)} (hp : 0 ≤ p.snd 0) {t : ℝ} (ht : 0 < t) :
    minkowskiPrintedMKropina m ⟨p.proj, t • p.snd⟩ =
      t ^ (1 + 2 * m) * minkowskiPrintedMKropina m p := by
  have hβ : 0 ≤ manifoldBeta minkowskiDt p := by rwa [manifoldBeta_apply, minkowskiDt_apply]
  rw [minkowskiPrintedMKropina, minkowskiPrintedMKropina,
    manifoldAlpha_smul minkowski4Metric ht.le, manifoldBeta_smul,
    Real.mul_rpow ht.le (manifoldAlpha_nonneg _ _),
    Real.mul_rpow ht.le hβ]
  have hexp : t ^ (1 + m) * t ^ m = t ^ (1 + 2 * m) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  calc
    t ^ (1 + m) * manifoldAlpha minkowski4Metric p ^ (1 + m) *
        (t ^ m * manifoldBeta minkowskiDt p ^ m) =
        (t ^ (1 + m) * t ^ m) *
          (manifoldAlpha minkowski4Metric p ^ (1 + m) * manifoldBeta minkowskiDt p ^ m) := by ring
    _ = t ^ (1 + 2 * m) *
          (manifoldAlpha minkowski4Metric p ^ (1 + m) * manifoldBeta minkowskiDt p ^ m) := by
      rw [hexp]

/-- **Counterexample to the printed exponent `(dt̃)^m` in Eq. (35) of Example 21**: for every
smooth positive scale factor `a`, constant `c > 0`, nonzero parameter `m ≠ 0`, and basepoint
`q : Fin 4 → ℝ`, there is an explicit tangent vector `y` in the maximal conic domain of
`flrwMKropinaMetric` at which the pullback of `minkowskiPrintedMKropina m` along `Φ` differs from
`flrwMKropinaMetric` (specifically `2 ≠ 2^(1 + 2m)`), and moreover `minkowskiPrintedMKropina m`
fails positive `1`-homogeneity at `ỹ = (1, 0, 0, 0)`. -/
theorem example14_printed_positive_exponent_counterexample
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {c m : ℝ} (hc : 0 < c) (hm0 : m ≠ 0) (q : Fin 4 → ℝ) :
    ∃ y : Fin 4 → ℝ,
      (⟨q, y⟩ : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)) ∈
        mKropinaConicDomain (flrwMetric a ha ha_pos) (flrwOneForm a c m) m ∧
      flrwMKropinaMetric a ha ha_pos c m ⟨q, y⟩ ≠
        minkowskiPrintedMKropina m
          ⟨flrwCoordChange a c m q, fderiv ℝ (flrwCoordChange a c m) q y⟩ ∧
      minkowskiPrintedMKropina m
          ⟨flrwCoordChange a c m q, (2 : ℝ) • Pi.single 0 1⟩ ≠
        2 * minkowskiPrintedMKropina m ⟨flrwCoordChange a c m q, Pi.single 0 1⟩ := by
  let r : ℝ := 2 * c ^ m * a (q 0)
  have hr : 0 < r := mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hc m)) (ha_pos (q 0))
  refine ⟨Pi.single 0 r, mem_mKropinaConicDomain_flrw_single_zero a ha ha_pos hc m q hr, ?_, ?_⟩
  · have hdΦ : fderiv ℝ (flrwCoordChange a c m) q (Pi.single 0 r) = Pi.single 0 2 := by
      ext i
      rw [fderiv_flrwCoordChange_apply ha ha_pos hc m]
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte, Pi.single_eq_same, r]
        have hc_inv : c ^ (-m) * c ^ m = 1 := by
          rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
        have ha0 : a (q 0) ≠ 0 := (ha_pos (q 0)).ne'
        calc
          c ^ (-m) / a (q 0) * (2 * c ^ m * a (q 0)) =
              2 * (c ^ (-m) * c ^ m) * (a (q 0) / a (q 0)) := by ring
          _ = 2 := by rw [hc_inv, div_self ha0]; ring
      · simp [hi]
    have htrue : flrwMKropinaMetric a ha ha_pos c m ⟨q, Pi.single 0 r⟩ = 2 := by
      rw [flrwMKropinaMetric_eq_pullback_minkowskiConstantMKropina ha ha_pos hc hm0 q
        (by simpa using hr), hdΦ, minkowskiConstantMKropina_apply]
      change Real.sqrt |-((Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 0 *
        (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 0) +
        ((Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 1 * (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 1 +
          (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 2 * (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 2 +
          (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 3 * (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 3)| ^ (1 + m) *
        ((Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 0) ^ (-m) = 2
      simp only [Pi.single_apply, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, mul_zero, add_zero]
      have hsq : Real.sqrt |-(2 * 2 : ℝ)| = 2 := by
        rw [show |-(2 * 2 : ℝ)| = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq, ← Real.rpow_add two_pos, add_neg_cancel_right, Real.rpow_one]
    have hprinted : minkowskiPrintedMKropina m
        ⟨flrwCoordChange a c m q, fderiv ℝ (flrwCoordChange a c m) q (Pi.single 0 r)⟩ =
        (2 : ℝ) ^ (1 + 2 * m) := by
      rw [hdΦ, minkowskiPrintedMKropina_apply]
      change Real.sqrt |-((Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 0 *
        (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 0) +
        ((Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 1 * (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 1 +
          (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 2 * (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 2 +
          (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 3 * (Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 3)| ^ (1 + m) *
        ((Pi.single 0 (2 : ℝ) : Fin 4 → ℝ) 0) ^ m = (2 : ℝ) ^ (1 + 2 * m)
      simp only [Pi.single_apply, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, mul_zero, add_zero]
      have hsq : Real.sqrt |-(2 * 2 : ℝ)| = 2 := by
        rw [show |-(2 * 2 : ℝ)| = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq, ← Real.rpow_add two_pos]
      congr 1; ring
    rw [htrue, hprinted]
    intro heq
    have h2 : (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (1 + 2 * m) := by simpa using heq
    have hexp := (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective h2
    exact hm0 (by linarith)
  · let p₁ : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) :=
      ⟨flrwCoordChange a c m q, Pi.single 0 (1 : ℝ)⟩
    have h1 : minkowskiPrintedMKropina m p₁ = 1 := by
      rw [minkowskiPrintedMKropina_apply]
      change Real.sqrt |-((Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 0 *
        (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 0) +
        ((Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 1 * (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 1 +
          (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 2 * (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 2 +
          (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 3 * (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 3)| ^ (1 + m) *
        ((Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 0) ^ m = 1
      simp
    have hsmul := minkowskiPrintedMKropina_smul_pos m (p := p₁)
      (show 0 ≤ (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 0 by simp) two_pos
    rw [h1, mul_one] at hsmul
    change minkowskiPrintedMKropina m ⟨p₁.proj, (2 : ℝ) • p₁.snd⟩ ≠
      2 * minkowskiPrintedMKropina m p₁
    rw [hsmul, h1, mul_one]
    intro heq
    have h2 : (2 : ℝ) ^ (1 + 2 * m) = (2 : ℝ) ^ (1 : ℝ) := by simpa using heq
    have hexp := (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective h2
    exact hm0 (by linarith)

/-- Non-vacuity witness for Example 21 with exponential de Sitter scale factor `a(t) = exp t`,
`c = 1`, and `m = 1`: all geometric conclusions (Lorentzian signature, nowhere-null `1`-form,
smooth conic Finsler structure, metrizable flat Berwald structure, affine and Finsler-Ricci
flatness, repaired pullback identity, and printed-exponent refutation) hold simultaneously. -/
theorem example14_deSitter_witness :
    IsLorentzianMetric 3 (flrwMetric Real.exp Real.contDiff_exp Real.exp_pos) ∧
    (∀ q, covectorNormSqManifold (flrwMetric Real.exp Real.contDiff_exp Real.exp_pos)
      (flrwOneForm Real.exp 1 1) q ≠ 0) ∧
    IsManifoldFinslerMetric 𝓘(ℝ, Fin 4 → ℝ)
      (mKropinaConicDomain (flrwMetric Real.exp Real.contDiff_exp Real.exp_pos)
        (flrwOneForm Real.exp 1 1) 1)
      (flrwMKropinaMetric Real.exp Real.contDiff_exp Real.exp_pos 1 1) ∧
    IsMetrizableBerwald 𝓘(ℝ, Fin 4 → ℝ)
      (mKropinaConicDomain (flrwMetric Real.exp Real.contDiff_exp Real.exp_pos)
        (flrwOneForm Real.exp 1 1) 1)
      (flrwMKropinaMetric Real.exp Real.contDiff_exp Real.exp_pos 1 1) ∧
    IsAffinelyRicciFlatBerwald 𝓘(ℝ, Fin 4 → ℝ)
      (mKropinaConicDomain (flrwMetric Real.exp Real.contDiff_exp Real.exp_pos)
        (flrwOneForm Real.exp 1 1) 1)
      (flrwMKropinaMetric Real.exp Real.contDiff_exp Real.exp_pos 1 1) ∧
    (∃ y : Fin 4 → ℝ,
      (⟨0, y⟩ : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)) ∈
        mKropinaConicDomain (flrwMetric Real.exp Real.contDiff_exp Real.exp_pos)
          (flrwOneForm Real.exp 1 1) 1 ∧
      flrwMKropinaMetric Real.exp Real.contDiff_exp Real.exp_pos 1 1 ⟨0, y⟩ ≠
        minkowskiPrintedMKropina 1
          ⟨flrwCoordChange Real.exp 1 1 0, fderiv ℝ (flrwCoordChange Real.exp 1 1) 0 y⟩) := by
  obtain ⟨y, hy_dom, hne, -⟩ :=
    example14_printed_positive_exponent_counterexample Real.contDiff_exp Real.exp_pos
      zero_lt_one one_ne_zero 0
  exact ⟨isLorentzianMetric_flrwMetric Real.exp Real.contDiff_exp Real.exp_pos,
    covectorNormSqManifold_flrwOneForm_ne_zero Real.exp Real.contDiff_exp Real.exp_pos
      zero_lt_one 1,
    isManifoldFinslerMetric_flrwMKropinaMetric Real.exp Real.contDiff_exp Real.exp_pos
      zero_lt_one (by norm_num),
    flrwMKropinaMetric_isMetrizableBerwald Real.contDiff_exp Real.exp_pos
      zero_lt_one one_ne_zero (by norm_num),
    flrwMKropinaMetric_isAffinelyRicciFlatBerwald Real.contDiff_exp Real.exp_pos
      zero_lt_one one_ne_zero (by norm_num),
    ⟨y, hy_dom, hne⟩⟩

end Counterexample

end Papers.arxiv_2407_00094

end
