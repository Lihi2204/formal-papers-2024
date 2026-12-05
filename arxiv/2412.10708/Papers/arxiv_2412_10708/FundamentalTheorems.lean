module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nozomi Nakatsuyama, Masatomo Takahashi,
   "Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space", arXiv:2412.10708,
   https://arxiv.org/abs/2412.10708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10708.LightconeFrame

import PaperLib.Analysis.ODE.ParametricLinear
import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 1.2 (Part 2): Existence, Congruence, Uniqueness, Reflection, Adapted & Circle Frames

This module completes Section 1.2 of Nakatsuyama–Takahashi, *Bertrand lightcone framed curves in
the Lorentz-Minkowski 3-space* (`arXiv:2412.10708`):

1. **Congruence and uniqueness**: `IsCongruent` (equivalence relation `refl`, `symm`, `trans`),
   `isLightconeFramedCurve_mulVec_add`, and the fundamental uniqueness theorem (`uniqueness`)
   characterizing congruence on an open interval by equality of `(κ₁, κ₂, κ₃, α, β)`.
2. **Existence**: `existence`, constructing a lightcone framed curve `(γ, lp, lm)` on any open
   interval realizing arbitrary smooth `(κ₁, κ₂, κ₃, α, β)` via the linear propagator for
   `M' = M K(κ₁, κᵀ, κˢ)`.
3. **Reflection**: `IsLightconeFramedCurve.reflection` swapping `(lp, lm)` to `(lm, lp)` with
   curvatures `(-κ₁, -κ₃, -κ₂, β, α)`.
4. **Rescaling and adapted frames**: `rescaled_isLightconeFramedCurve`, `kappa1_rescaled`,
   `kappa2_rescaled`, `kappa3_rescaled`, `alphaCoeff_rescaled`, `betaCoeff_rescaled`,
   `IsAdaptedFrame`, and `exists_adaptedFrame`.
5. **Lightcone circle frames**: `IsLightconeCircleFrame`, smooth angle lift
   `exists_theta_of_isLightconeCircleFrame`, and `curvatures_of_lightconeCircleFrame`.

## Source correspondence

- Section 1.2: `existence`, `IsCongruent`, `uniqueness`, `IsLightconeFramedCurve.reflection`,
  `kappa1_rescaled`, `kappa2_rescaled`, `kappa3_rescaled`, `alphaCoeff_rescaled`,
  `betaCoeff_rescaled`, `IsAdaptedFrame`, `exists_adaptedFrame`, `IsLightconeCircleFrame`,
  `exists_theta_of_isLightconeCircleFrame`, `curvatures_of_lightconeCircleFrame`.

## Formalization Notes

- In Section 1.2, the rescaled curvature formula displays `(-c'(t) + c(t) κ₁(t)) / c(t)^2`; the
  true derivative calculation gives `(-c'(t) + c(t) κ₁(t)) / c(t)` (`kappa1_rescaled`).
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2412_10708

noncomputable section

/-! ### 1. Congruence and Uniqueness -/

/-- Congruence of lightcone framed curves under `SO(1, 2) ⋉ ℝ³₁`. -/
def IsCongruent (I : Set ℝ) (γ₁ lp₁ lm₁ γ₂ lp₂ lm₂ : ℝ → Fin 3 → ℝ) : Prop :=
  ∃ A ∈ SO12, ∃ a : Fin 3 → ℝ,
    ∀ t ∈ I, γ₂ t = A *ᵥ γ₁ t + a ∧ lp₂ t = A *ᵥ lp₁ t ∧ lm₂ t = A *ᵥ lm₁ t

theorem isCongruent_def (I : Set ℝ) (γ₁ lp₁ lm₁ γ₂ lp₂ lm₂ : ℝ → Fin 3 → ℝ) :
    IsCongruent I γ₁ lp₁ lm₁ γ₂ lp₂ lm₂ =
      (∃ A ∈ SO12, ∃ a : Fin 3 → ℝ,
        ∀ t ∈ I, γ₂ t = A *ᵥ γ₁ t + a ∧ lp₂ t = A *ᵥ lp₁ t ∧ lm₂ t = A *ᵥ lm₁ t) := rfl

theorem isCongruent_iff {I : Set ℝ} {γ₁ lp₁ lm₁ γ₂ lp₂ lm₂ : ℝ → Fin 3 → ℝ} :
    IsCongruent I γ₁ lp₁ lm₁ γ₂ lp₂ lm₂ ↔
      ∃ A ∈ SO12, ∃ a : Fin 3 → ℝ,
        ∀ t ∈ I, γ₂ t = A *ᵥ γ₁ t + a ∧ lp₂ t = A *ᵥ lp₁ t ∧ lm₂ t = A *ᵥ lm₁ t := Iff.rfl

namespace IsCongruent

theorem refl (I : Set ℝ) (γ lp lm : ℝ → Fin 3 → ℝ) : IsCongruent I γ lp lm γ lp lm :=
  ⟨1, SO12.one_mem, 0, fun _ _ ↦ by simp⟩

theorem symm {I : Set ℝ} {γ₁ lp₁ lm₁ γ₂ lp₂ lm₂ : ℝ → Fin 3 → ℝ}
    (h : IsCongruent I γ₁ lp₁ lm₁ γ₂ lp₂ lm₂) :
    IsCongruent I γ₂ lp₂ lm₂ γ₁ lp₁ lm₁ := by
  obtain ⟨A, hA, a, ha⟩ := h
  refine ⟨A⁻¹, SO12.inv_mem hA, -(A⁻¹ *ᵥ a), fun t ht ↦ ?_⟩
  obtain ⟨hγ, hlp, hlm⟩ := ha t ht
  have hinv : A⁻¹ * A = 1 := by rw [SO12.inv_eq hA, O12.left_inv_eq hA.1]
  refine ⟨?_, ?_, ?_⟩
  · calc γ₁ t = (A⁻¹ * A) *ᵥ γ₁ t := by rw [hinv, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ γ₁ t) := by rw [← Matrix.mulVec_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ γ₁ t + a) + -(A⁻¹ *ᵥ a) := by rw [Matrix.mulVec_add]; abel
      _ = A⁻¹ *ᵥ γ₂ t + -(A⁻¹ *ᵥ a) := by rw [← hγ]
  · calc lp₁ t = (A⁻¹ * A) *ᵥ lp₁ t := by rw [hinv, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ lp₁ t) := by rw [← Matrix.mulVec_mulVec]
      _ = A⁻¹ *ᵥ lp₂ t := by rw [hlp]
  · calc lm₁ t = (A⁻¹ * A) *ᵥ lm₁ t := by rw [hinv, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ lm₁ t) := by rw [← Matrix.mulVec_mulVec]
      _ = A⁻¹ *ᵥ lm₂ t := by rw [hlm]

theorem trans {I : Set ℝ} {γ₁ lp₁ lm₁ γ₂ lp₂ lm₂ γ₃ lp₃ lm₃ : ℝ → Fin 3 → ℝ}
    (h12 : IsCongruent I γ₁ lp₁ lm₁ γ₂ lp₂ lm₂)
    (h23 : IsCongruent I γ₂ lp₂ lm₂ γ₃ lp₃ lm₃) :
    IsCongruent I γ₁ lp₁ lm₁ γ₃ lp₃ lm₃ := by
  obtain ⟨A, hA, a, ha⟩ := h12
  obtain ⟨B, hB, b, hb⟩ := h23
  refine ⟨B * A, SO12.mul_mem hB hA, B *ᵥ a + b, fun t ht ↦ ?_⟩
  obtain ⟨hγ1, hlp1, hlm1⟩ := ha t ht
  obtain ⟨hγ2, hlp2, hlm2⟩ := hb t ht
  refine ⟨?_, ?_, ?_⟩
  · rw [hγ2, hγ1, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  · rw [hlp2, hlp1, Matrix.mulVec_mulVec]
  · rw [hlm2, hlm1, Matrix.mulVec_mulVec]

end IsCongruent

theorem isLightconeFramedCurve_mulVec_add {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12)
    (a : Fin 3 → ℝ) :
    IsLightconeFramedCurve I (fun t ↦ A *ᵥ γ t + a) (fun t ↦ A *ᵥ lp t) (fun t ↦ A *ᵥ lm t) := by
  have hmulVec : ∀ {g : ℝ → Fin 3 → ℝ}, ContDiffOn ℝ ∞ g I →
      ContDiffOn ℝ ∞ (fun t ↦ A *ᵥ g t) I := fun {g} hg ↦ by
    rw [contDiffOn_pi]
    intro i
    change ContDiffOn ℝ ∞ (fun t ↦ ∑ j : Fin 3, A i j * g t j) I
    exact ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ((contDiffOn_pi.mp hg) j)
  obtain ⟨α, β, hα, hβ, hγ⟩ := h.2.2.2.2
  refine ⟨(hmulVec h.1).add contDiffOn_const, hmulVec h.2.1, hmulVec h.2.2.1,
    fun t ht ↦ SO12.prod_mulVec_mem_Delta4 hA (h.2.2.2.1 t ht),
    α, β, hα, hβ, fun t ht ↦ ?_⟩
  rw [hasDerivAt_pi]
  intro i
  have hdi := hasDerivAt_pi.mp (hγ t ht)
  have hs : HasDerivAt (fun s ↦ ∑ j : Fin 3, A i j * γ s j + a i)
      (∑ j : Fin 3, A i j * (α t • lp t + β t • lm t) j) t :=
    (HasDerivAt.fun_sum fun j _ ↦ (hdi j).const_mul (A i j)).add_const (a i)
  refine hs.congr_deriv ?_
  change ∑ j : Fin 3, A i j * (α t * lp t j + β t * lm t j) =
    α t * ∑ j : Fin 3, A i j * lp t j + β t * ∑ j : Fin 3, A i j * lm t j
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem deriv_mulVec_of_isOpen {I : Set ℝ} (hI : IsOpen I) {f : ℝ → Fin 3 → ℝ}
    (hf : DifferentiableOn ℝ f I) (A : Matrix (Fin 3) (Fin 3) ℝ) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ A *ᵥ f s) t = A *ᵥ deriv f t := by
  have hdf := ((hf t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hd : HasDerivAt (fun s ↦ A *ᵥ f s) (A *ᵥ deriv f t) t := by
    rw [hasDerivAt_pi]
    intro i
    change HasDerivAt (fun s ↦ ∑ j : Fin 3, A i j * f s j) (∑ j : Fin 3, A i j * deriv f t j) t
    exact HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pi.mp hdf) j).const_mul (A i j)
  exact hd.deriv

/-- **Uniqueness theorem for lightcone framed curves**: two lightcone framed curves on an open
interval `I` are congruent if and only if their curvatures `(κ₁, κ₂, κ₃, α, β)` coincide on `I`. -/
theorem uniqueness {I : Set ℝ} (hI : IsOpenInterval I)
    {γ₁ lp₁ lm₁ γ₂ lp₂ lm₂ : ℝ → Fin 3 → ℝ}
    (h₁ : IsLightconeFramedCurve I γ₁ lp₁ lm₁)
    (h₂ : IsLightconeFramedCurve I γ₂ lp₂ lm₂) :
    IsCongruent I γ₁ lp₁ lm₁ γ₂ lp₂ lm₂ ↔
      ∀ t ∈ I, kappa1 lp₁ lm₁ t = kappa1 lp₂ lm₂ t ∧
        kappa2 lp₁ lm₁ t = kappa2 lp₂ lm₂ t ∧
        kappa3 lp₁ lm₁ t = kappa3 lp₂ lm₂ t ∧
        alphaCoeff γ₁ lm₁ t = alphaCoeff γ₂ lm₂ t ∧
        betaCoeff γ₁ lp₁ t = betaCoeff γ₂ lp₂ t := by
  constructor
  · rintro ⟨A, hA, a, ha⟩ t ht
    have hγeq : (fun s ↦ γ₂ s) =ᶠ[𝓝 t] fun s ↦ A *ᵥ γ₁ s + a :=
      Filter.eventually_of_mem (hI.isOpen.mem_nhds ht) fun s hs ↦ (ha s hs).1
    have hlpeq : (fun s ↦ lp₂ s) =ᶠ[𝓝 t] fun s ↦ A *ᵥ lp₁ s :=
      Filter.eventually_of_mem (hI.isOpen.mem_nhds ht) fun s hs ↦ (ha s hs).2.1
    have hlmeq : (fun s ↦ lm₂ s) =ᶠ[𝓝 t] fun s ↦ A *ᵥ lm₁ s :=
      Filter.eventually_of_mem (hI.isOpen.mem_nhds ht) fun s hs ↦ (ha s hs).2.2
    have hdγ : deriv γ₂ t = A *ᵥ deriv γ₁ t := by
      rw [hγeq.deriv_eq]
      have hd1 : deriv (fun s ↦ A *ᵥ γ₁ s + a) t = deriv (fun s ↦ A *ᵥ γ₁ s) t :=
        deriv_add_const a
      rw [hd1, deriv_mulVec_of_isOpen hI.isOpen (h₁.1.differentiableOn (by simp)) A ht]
    have hdlp : deriv lp₂ t = A *ᵥ deriv lp₁ t := by
      rw [hlpeq.deriv_eq, deriv_mulVec_of_isOpen hI.isOpen (h₁.2.1.differentiableOn (by simp)) A ht]
    have hdlm : deriv lm₂ t = A *ᵥ deriv lm₁ t := by
      rw [hlmeq.deriv_eq,
        deriv_mulVec_of_isOpen hI.isOpen (h₁.2.2.1.differentiableOn (by simp)) A ht]
    have hn : nVec lp₂ lm₂ t = A *ᵥ nVec lp₁ lm₁ t := by
      rw [nVec_def, nVec_def, (ha t ht).2.1, (ha t ht).2.2, ← SO12.minkowskiCross_mulVec hA,
        Matrix.mulVec_smul]
    simp only [kappa1_def, kappa2_def, kappa3_def, alphaCoeff_def, betaCoeff_def,
      hdγ, hdlp, hdlm, hn, (ha t ht).2.1, (ha t ht).2.2, SO12.minkowskiInner_mulVec hA,
      and_self]
  · intro hcurv
    let M₁ := frameMat lp₁ lm₁
    let M₂ := frameMat lp₂ lm₂
    let P : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ M₂ t * ZMat * (M₁ t)ᵀ * ZMat
    have hP_const : ∀ t ∈ I, ∀ i j : Fin 3, HasDerivAt (fun s ↦ P s i j) 0 t :=
        fun t ht i j ↦ by
      have hm1 := frameMat_hasDerivAt hI.isOpen h₁ ht
      have hm2 := frameMat_hasDerivAt hI.isOpen h₂ ht
      obtain ⟨hk1, hk2, hk3, _, _⟩ := hcurv t ht
      have hK_eq : frenetMat (kappa1 lp₂ lm₂ t) (kappaT lp₂ lm₂ t) (kappaS lp₂ lm₂ t) =
          frenetMat (kappa1 lp₁ lm₁ t) (kappaT lp₁ lm₁ t) (kappaS lp₁ lm₁ t) := by
        simp [kappaT_def, kappaS_def, hk1, hk2, hk3]
      set K := frenetMat (kappa1 lp₁ lm₁ t) (kappaT lp₁ lm₁ t) (kappaS lp₁ lm₁ t)
      have hP_entry : (fun s ↦ P s i j) =
          fun s ↦ ∑ a, ∑ b, ∑ c, M₂ s i a * ZMat a b * M₁ s c b * ZMat c j := by
        ext s
        simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
        ring
      have hsum : HasDerivAt (fun s ↦ ∑ a, ∑ b, ∑ c,
          M₂ s i a * ZMat a b * M₁ s c b * ZMat c j)
          (∑ a, ∑ b, ∑ c, ((M₂ t * K) i a * ZMat a b * M₁ t c b * ZMat c j +
            M₂ t i a * ZMat a b * (M₁ t * K) c b * ZMat c j)) t := by
        refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
          HasDerivAt.fun_sum fun c _ ↦ ?_
        have h1 : HasDerivAt (fun s ↦ M₂ s i a * ZMat a b) ((M₂ t * K) i a * ZMat a b) t := by
          simpa only [K, ← hK_eq] using (hm2 i a).mul_const (ZMat a b)
        have h2 := (h1.mul (hm1 c b)).mul_const (ZMat c j)
        refine h2.congr_deriv ?_
        ring
      rw [hP_entry]
      refine hsum.congr_deriv ?_
      have hmat : M₂ t * (K * ZMat + ZMat * Kᵀ) * (M₁ t)ᵀ * ZMat = 0 := by
        have hk : K * ZMat + ZMat * Kᵀ = 0 := ZMat_frenetMat_skew _ _ _
        rw [hk, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      have h0ij := congrFun (congrFun hmat i) j
      simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
        Fin.sum_univ_three] at h0ij ⊢
      rw [← h0ij]
      ring
    obtain ⟨t₀, ht₀⟩ := hI.nonempty
    let A := P t₀
    have hA_SO12 : A ∈ SO12 := by
      have hM2 := frameMat_mem_SO12 (h₂.2.2.2.1 t₀ ht₀)
      have hM1 := frameMat_mem_SO12 (h₁.2.2.2.1 t₀ ht₀)
      have hAP : A = M₂ t₀ * (M₁ t₀)⁻¹ := by
        rw [SO12.inv_eq hM1, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [hAP]
      exact SO12.mul_mem hM2 (SO12.inv_mem hM1)
    have hM2_eq : ∀ t ∈ I, M₂ t = A * M₁ t := fun t ht ↦ by
      have hPeq : P t = A := by
        ext i j
        exact hI.eq_const_of_hasDerivAt_zero (fun s hs ↦ hP_const s hs i j) ht ht₀
      have hM1 := frameMat_mem_SO12 (h₁.2.2.2.1 t ht)
      calc M₂ t = (M₂ t * (M₁ t)⁻¹) * M₁ t := by
            rw [Matrix.mul_assoc, SO12.inv_eq hM1, O12.left_inv_eq hM1.1, Matrix.mul_one]
        _ = P t * M₁ t := by
            rw [SO12.inv_eq hM1, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = A * M₁ t := by rw [hPeq]
    have hframe : ∀ t ∈ I, lp₂ t = A *ᵥ lp₁ t ∧ lm₂ t = A *ᵥ lm₁ t := fun t ht ↦ by
      have hM := hM2_eq t ht
      have ⟨hT1, hS1, _⟩ := frameMat_mulVec_basis lp₁ lm₁ t
      have ⟨hT2, hS2, _⟩ := frameMat_mulVec_basis lp₂ lm₂ t
      have hT : nT lp₂ lm₂ t = A *ᵥ nT lp₁ lm₁ t := by
        rw [← hT2]
        change M₂ t *ᵥ ![1, 0, 0] = A *ᵥ nT lp₁ lm₁ t
        rw [hM, ← Matrix.mulVec_mulVec, hT1]
      have hS : nS lp₂ lm₂ t = A *ᵥ nS lp₁ lm₁ t := by
        rw [← hS2]
        change M₂ t *ᵥ ![0, 1, 0] = A *ᵥ nS lp₁ lm₁ t
        rw [hM, ← Matrix.mulVec_mulVec, hS1]
      refine ⟨?_, ?_⟩
      · rw [← nT_add_nS lp₂ lm₂ t, ← nT_add_nS lp₁ lm₁ t, hT, hS, Matrix.mulVec_add]
      · rw [← nT_sub_nS lp₂ lm₂ t, ← nT_sub_nS lp₁ lm₁ t, hT, hS, Matrix.mulVec_sub]
    have hdiff_const : ∀ t ∈ I, HasDerivAt (fun s ↦ γ₂ s - A *ᵥ γ₁ s) 0 t := fun t ht ↦ by
      have hd1 := alphaCoeff_eq_of_isLightconeFramedCurve h₁ t ht
      have hd2 := alphaCoeff_eq_of_isLightconeFramedCurve h₂ t ht
      have hdA : HasDerivAt (fun s ↦ A *ᵥ γ₁ s)
          (A *ᵥ (alphaCoeff γ₁ lm₁ t • lp₁ t + betaCoeff γ₁ lp₁ t • lm₁ t)) t := by
        rw [hasDerivAt_pi]
        intro i
        change HasDerivAt (fun s ↦ ∑ j : Fin 3, A i j * γ₁ s j)
          (∑ j : Fin 3, A i j * (alphaCoeff γ₁ lm₁ t • lp₁ t + betaCoeff γ₁ lp₁ t • lm₁ t) j) t
        exact HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pi.mp hd1) j).const_mul (A i j)
      refine (hd2.sub hdA).congr_deriv ?_
      obtain ⟨_, _, _, hα, hβ⟩ := hcurv t ht
      obtain ⟨hlp, hlm⟩ := hframe t ht
      rw [← hα, ← hβ, hlp, hlm, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        sub_self]
    refine ⟨A, hA_SO12, γ₂ t₀ - A *ᵥ γ₁ t₀, fun t ht ↦ ?_⟩
    have hγ := hI.eq_const_of_hasDerivAt_zero hdiff_const ht ht₀
    refine ⟨?_, (hframe t ht).1, (hframe t ht).2⟩
    calc γ₂ t = (γ₂ t - A *ᵥ γ₁ t) + A *ᵥ γ₁ t := (sub_add_cancel _ _).symm
      _ = (γ₂ t₀ - A *ᵥ γ₁ t₀) + A *ᵥ γ₁ t := by rw [hγ]
      _ = A *ᵥ γ₁ t + (γ₂ t₀ - A *ᵥ γ₁ t₀) := add_comm _ _

/-! ### 2. Existence Theorem via Linear Propagator -/

section ExistencePropagator

open scoped Matrix.Norms.Operator

private def entryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := by
    refine Metric.continuous_iff.mpr fun A ε hε ↦ ⟨ε, hε, fun B hB ↦ ?_⟩
    rw [dist_eq_norm] at hB ⊢
    have hle : ‖(B - A) i j‖ ≤ ‖B - A‖ := by
      have h1 : ‖(B - A) i j‖₊ ≤ ∑ k, ‖(B - A) i k‖₊ :=
        Finset.single_le_sum (f := fun k ↦ ‖(B - A) i k‖₊) (fun _ _ ↦ bot_le)
          (Finset.mem_univ j)
      have h2 : ∑ k, ‖(B - A) i k‖₊ ≤ Finset.univ.sup fun r ↦ ∑ k, ‖(B - A) r k‖₊ :=
        Finset.le_sup (f := fun r ↦ ∑ k, ‖(B - A) r k‖₊) (Finset.mem_univ i)
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast h1.trans h2
    exact lt_of_le_of_lt hle hB

private def basisMatrix (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0

private theorem contDiffOn_matrix_of_entries {m : WithTop ℕ∞} {s : Set ℝ}
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j : Fin 3, ContDiffOn ℝ m (fun t ↦ A t i j) s) :
    ContDiffOn ℝ m A s := by
  have h1 : ContDiffOn ℝ m (fun t ↦ ∑ i : Fin 3, ∑ j : Fin 3, A t i j • basisMatrix i j) s :=
    ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hA i j).smul contDiffOn_const
  have h2 : A = fun t ↦ ∑ i : Fin 3, ∑ j : Fin 3, A t i j • basisMatrix i j := by
    ext t a b
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_three, basisMatrix]
  rwa [h2]

private theorem contDiffOn_linearPropagator_extendIcc_nat {a b : ℝ} (hab : a ≤ b)
    {KT : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hKT : ContDiffOn ℝ ∞ KT (Set.Icc a b)) (t₀ : ℝ) :
    ∀ m : ℕ, ContDiffOn ℝ m
      (fun t ↦ TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) t t₀) (Set.Icc a b) := by
  intro m
  induction m with
  | zero =>
      change ContDiffOn ℝ 0 _ (Set.Icc a b)
      rw [contDiffOn_zero]
      have hc := TauCeti.continuous_extendIcc_of_continuousOn hab hKT.continuousOn
      exact (TauCeti.continuous_linearPropagator hc).comp
        (continuous_id.prodMk continuous_const) |>.continuousOn
  | succ m ih =>
      by_cases hlt : a < b
      · have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hu]
        have hc := TauCeti.continuous_extendIcc_of_continuousOn hab hKT.continuousOn
        have hderiv : ∀ t ∈ Set.Icc a b,
            HasDerivWithinAt
              (fun s ↦ TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) s t₀)
              (KT t * TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) t t₀)
              (Set.Icc a b) t := fun t ht ↦ by
          have hd : HasDerivAt
              (fun s ↦ TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) s t₀)
              (TauCeti.extendIcc a b hab KT t *
                TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) t t₀) t :=
            TauCeti.hasDerivAt_linearPropagator_left hc t t₀
          rw [TauCeti.extendIcc_of_mem hab KT ht] at hd
          exact hd.hasDerivWithinAt
        refine ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
        have heq : ∀ t ∈ Set.Icc a b,
            derivWithin (fun s ↦ TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) s t₀)
              (Set.Icc a b) t =
              KT t * TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) t t₀ :=
          fun t ht ↦ (hderiv t ht).derivWithin (hu t ht)
        have hKT_op : ContDiffOn ℝ (m : ℕ∞) KT (Set.Icc a b) := hKT.of_le (by simp)
        exact (hKT_op.mul ih).congr heq
      · have heq_ab : a = b := le_antisymm hab (not_lt.mp hlt)
        subst heq_ab
        rw [Set.Icc_self]
        exact contDiffOn_const.congr fun t ht ↦ by
          simp only [Set.mem_singleton_iff] at ht
          subst ht
          rfl

private def propGlobal (KT : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t₀ t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.linearPropagator (TauCeti.extendIcc (min t₀ t) (max t₀ t) min_le_max KT) t t₀

private theorem propGlobal_eq_extendIcc {I : Set ℝ} (hI : IsOpenInterval I)
    {KT : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hKT : ContinuousOn KT I)
    {a b t₀ t : ℝ} (hab : a ≤ b) (haI : a ∈ I) (hbI : b ∈ I)
    (ht₀ : t₀ ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    propGlobal KT t₀ t =
      TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) t t₀ := by
  by_cases heq : t = t₀
  · subst heq
    have htI : t ∈ I := hI.Icc_subset haI hbI ht
    have hsub : Set.Icc (min t t) (max t t) ⊆ I := by
      simpa using hI.Icc_subset htI htI
    have hc1 := TauCeti.continuous_extendIcc_of_continuousOn (min_le_max (a := t) (b := t))
      (hKT.mono hsub)
    have hc2 := TauCeti.continuous_extendIcc_of_continuousOn hab (hKT.mono (hI.Icc_subset haI hbI))
    rw [propGlobal, TauCeti.linearPropagator_self hc1, TauCeti.linearPropagator_self hc2]
  · set u := min t₀ t
    set v := max t₀ t
    have huv : u < v := by
      rcases lt_or_gt_of_ne heq with h | h <;> simp [u, v, h]
    have hsub : Set.Icc u v ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (le_min ht₀.1 ht.1) (max_le ht₀.2 ht.2)
    have hIcc_I : Set.Icc a b ⊆ I := hI.Icc_subset haI hbI
    have hc1 := TauCeti.continuous_extendIcc_of_continuousOn huv.le
      (hKT.mono (hsub.trans hIcc_I))
    have hc2 := TauCeti.continuous_extendIcc_of_continuousOn hab (hKT.mono hIcc_I)
    let W : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
      TauCeti.linearPropagator (TauCeti.extendIcc u v huv.le KT) t s *
        TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) s t₀
    have hW : ∀ s ∈ Set.Icc u v, HasDerivWithinAt W 0 (Set.Icc u v) s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun σ ↦ TauCeti.linearPropagator (TauCeti.extendIcc u v huv.le KT) t σ)
          (-(TauCeti.linearPropagator (TauCeti.extendIcc u v huv.le KT) t s *
            TauCeti.extendIcc u v huv.le KT s)) s :=
        TauCeti.hasDerivAt_linearPropagator_right hc1 t s
      have hd2 : HasDerivAt (fun σ ↦ TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) σ t₀)
          (TauCeti.extendIcc a b hab KT s *
            TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) s t₀) s :=
        TauCeti.hasDerivAt_linearPropagator_left hc2 s t₀
      rw [TauCeti.extendIcc_of_mem huv.le KT hs] at hd1
      rw [TauCeti.extendIcc_of_mem hab KT (hsub hs)] at hd2
      refine ((hd1.mul hd2).hasDerivWithinAt).congr_deriv ?_
      simp [Matrix.mul_assoc]
    have hW_const := (convex_Icc u v).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hW s hs).differentiableWithinAt) (fun s hs ↦ by
        exact ((hW s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc huv s hs)).trans (by
          ext x
          simp
          rfl))
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    simpa [W, propGlobal, TauCeti.linearPropagator_self hc1, TauCeti.linearPropagator_self hc2]
      using hW_const.symm

private theorem propGlobal_props {I : Set ℝ} (hI : IsOpenInterval I)
    {KT : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hKT : ContDiffOn ℝ ∞ KT I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    (∀ t ∈ I, (propGlobal KT t₀ t).det = Real.exp (∫ s in t₀..t, (KT s).trace)) ∧
      (∀ t ∈ I, ∀ i j : Fin 3,
        HasDerivAt (fun s ↦ propGlobal KT t₀ s i j) ((KT t * propGlobal KT t₀ t) i j) t) ∧
      (∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun t ↦ propGlobal KT t₀ t i j) I) ∧
      propGlobal KT t₀ t₀ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    set a := min t₀ t
    set b := max t₀ t
    have haI : a ∈ I := by rcases le_total t₀ t with h | h <;> simp [a, h, ht₀, ht]
    have hbI : b ∈ I := by rcases le_total t₀ t with h | h <;> simp [b, h, ht₀, ht]
    have hc := TauCeti.continuous_extendIcc_of_continuousOn min_le_max
      (hKT.continuousOn.mono (hI.Icc_subset haI hbI))
    rw [propGlobal, TauCeti.det_linearPropagator_matrix hc t t₀]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_Icc : s ∈ Set.Icc a b :=
      Set.uIcc_subset_Icc ⟨min_le_left _ _, le_max_left _ _⟩
        ⟨min_le_right _ _, le_max_right _ _⟩ hs
    rw [TauCeti.extendIcc_of_mem min_le_max KT hs_Icc]
  · intro t ht i j
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI.isOpen t ht
    have ht1 : t - r / 2 ∈ I := hr_sub (by simp [abs_of_pos hr_pos]; linarith)
    have ht2 : t + r / 2 ∈ I := hr_sub (by simp [abs_of_pos hr_pos]; linarith)
    set a := min t₀ (t - r / 2)
    set b := max t₀ (t + r / 2)
    have haI : a ∈ I := by rcases le_total t₀ (t - r / 2) with h | h <;> simp [a, h, ht₀, ht1]
    have hbI : b ∈ I := by rcases le_total t₀ (t + r / 2) with h | h <;> simp [b, h, ht₀, ht2]
    have hab : a ≤ b := (min_le_right _ _).trans (le_trans (by linarith) (le_max_right _ _))
    have hc := TauCeti.continuous_extendIcc_of_continuousOn hab
      (hKT.continuousOn.mono (hI.Icc_subset haI hbI))
    have ht_Icc : t ∈ Set.Icc a b := ⟨(min_le_right _ _).trans (by linarith),
      le_trans (by linarith) (le_max_right _ _)⟩
    have ht₀_Icc : t₀ ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    have hd := (entryCLM i j).hasFDerivAt.comp_hasDerivAt t
      (TauCeti.hasDerivAt_linearPropagator_left hc t t₀)
    rw [TauCeti.extendIcc_of_mem hab KT ht_Icc, ← propGlobal_eq_extendIcc hI hKT.continuousOn
      hab haI hbI ht₀_Icc ht_Icc] at hd
    refine hd.congr_of_eventuallyEq (Filter.eventually_of_mem
      (Metric.ball_mem_nhds t (half_pos hr_pos)) fun s hs ↦ ?_)
    have hs_dist : |s - t| < r / 2 := by simpa [Real.dist_eq] using hs
    have hs_Icc : s ∈ Set.Icc a b := by
      rcases abs_lt.mp hs_dist with ⟨h1, h2⟩
      exact ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
    exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j)
      (propGlobal_eq_extendIcc hI hKT.continuousOn hab haI hbI ht₀_Icc hs_Icc)
  · intro i j
    rw [contDiffOn_infty]
    intro m t ht
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI.isOpen t ht
    have ht1 : t - r / 2 ∈ I := hr_sub (by simp [abs_of_pos hr_pos]; linarith)
    have ht2 : t + r / 2 ∈ I := hr_sub (by simp [abs_of_pos hr_pos]; linarith)
    set a := min t₀ (t - r / 2)
    set b := max t₀ (t + r / 2)
    have haI : a ∈ I := by rcases le_total t₀ (t - r / 2) with h | h <;> simp [a, h, ht₀, ht1]
    have hbI : b ∈ I := by rcases le_total t₀ (t + r / 2) with h | h <;> simp [b, h, ht₀, ht2]
    have hab : a ≤ b := (min_le_right _ _).trans (le_trans (by linarith) (le_max_right _ _))
    have ht₀_Icc : t₀ ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    have hcd := (entryCLM i j).contDiff.comp_contDiffOn
      (contDiffOn_linearPropagator_extendIcc_nat hab (hKT.mono (hI.Icc_subset haI hbI)) t₀ m)
    have hnhds : Set.Icc a b ∈ 𝓝 t :=
      Icc_mem_nhds ((min_le_right _ _).trans_lt (by linarith))
        (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    have h_at : ContDiffAt ℝ m
        (fun s ↦ TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) s t₀ i j) t :=
      hcd.contDiffAt hnhds
    have heq : (fun s ↦ propGlobal KT t₀ s i j) =ᶠ[𝓝 t]
        fun s ↦ TauCeti.linearPropagator (TauCeti.extendIcc a b hab KT) s t₀ i j := by
      filter_upwards [Metric.ball_mem_nhds t (half_pos hr_pos)] with s hs
      have hs_dist : |s - t| < r / 2 := by simpa [Real.dist_eq] using hs
      have hs_Icc : s ∈ Set.Icc a b := by
        rcases abs_lt.mp hs_dist with ⟨h1, h2⟩
        exact ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
      exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j)
        (propGlobal_eq_extendIcc hI hKT.continuousOn hab haI hbI ht₀_Icc hs_Icc)
    exact (h_at.congr_of_eventuallyEq heq).contDiffWithinAt
  · have hsub : Set.Icc (min t₀ t₀) (max t₀ t₀) ⊆ I := by simpa using hI.Icc_subset ht₀ ht₀
    have hc := TauCeti.continuous_extendIcc_of_continuousOn (min_le_max (a := t₀) (b := t₀))
      (hKT.continuousOn.mono hsub)
    simpa [propGlobal] using TauCeti.linearPropagator_self hc t₀

end ExistencePropagator

/-- **Existence theorem for lightcone framed curves**: for any smooth functions
`(κ₁, κ₂, κ₃, α, β)` on a nonempty open interval `I`, there exists a lightcone framed curve
`(γ, lp, lm)` on `I` realizing `(κ₁, κ₂, κ₃, α, β)`. -/
theorem existence {I : Set ℝ} (hI : IsOpenInterval I) {k1 k2 k3 α β : ℝ → ℝ}
    (hk1 : ContDiffOn ℝ ∞ k1 I) (hk2 : ContDiffOn ℝ ∞ k2 I)
    (hk3 : ContDiffOn ℝ ∞ k3 I) (hα : ContDiffOn ℝ ∞ α I)
    (hβ : ContDiffOn ℝ ∞ β I) :
    ∃ γ lp lm : ℝ → Fin 3 → ℝ,
      IsLightconeFramedCurve I γ lp lm ∧
      ∀ t ∈ I, kappa1 lp lm t = k1 t ∧ kappa2 lp lm t = k2 t ∧ kappa3 lp lm t = k3 t ∧
        alphaCoeff γ lm t = α t ∧ betaCoeff γ lp t = β t := by
  let _inst1 := Matrix.linftyOpNormedAddCommGroup (α := ℝ) (m := Fin 3) (n := Fin 3)
  let _inst2 := Matrix.linftyOpNormedSpace (R := ℝ) (α := ℝ) (m := Fin 3) (n := Fin 3)
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  let K : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ frenetMat (k1 t) (k2 t + k3 t) (k2 t - k3 t)
  let KT : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ (K t)ᵀ
  have hKT : ContDiffOn ℝ ∞ KT I := by
    refine contDiffOn_matrix_of_entries fun i j ↦ ?_
    rw [show (fun t ↦ KT t i j) = fun t ↦ (K t)ᵀ i j by rfl]
    simp only [K, frenetMat_def]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
    · exact contDiffOn_const
    · exact hk1
    · exact hk2.add hk3
    · exact hk1
    · exact contDiffOn_const
    · exact (hk2.sub hk3).neg
    · exact hk2.add hk3
    · exact hk2.sub hk3
    · exact contDiffOn_const
  have hprops := propGlobal_props hI hKT ht₀
  let Y := propGlobal KT t₀
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ (Y t)ᵀ
  have hM_cd : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun t ↦ M t i j) I :=
    fun i j ↦ hprops.2.2.1 j i
  have hM_deriv : ∀ t ∈ I, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ M s i j) ((M t * K t) i j) t := fun t ht i j ↦ by
    have hd := hprops.2.1 t ht j i
    refine hd.congr_deriv ?_
    change (KT t * Y t) j i = (M t * K t) i j
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, KT]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hM_det : ∀ t ∈ I, (M t).det = 1 := fun t ht ↦ by
    rw [Matrix.det_transpose, hprops.1 t ht]
    have htr : ∀ s, (KT s).trace = 0 := fun s ↦ by
      simp [KT, K, Matrix.trace_transpose, trace_frenetMat]
    simp [htr]
  have hM_SO12 : ∀ t ∈ I, M t ∈ SO12 := fun t ht ↦ by
    refine ⟨?_, hM_det t ht⟩
    let S : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ M s * ZMat * (M s)ᵀ
    have hS_deriv : ∀ s ∈ I, ∀ i j : Fin 3, HasDerivAt (fun τ ↦ S τ i j) 0 s := fun s hs i j ↦ by
      have hS_entry : (fun τ ↦ S τ i j) =
          fun τ ↦ ∑ a, ∑ b, M τ i a * ZMat a b * M τ j b := by
        ext τ
        simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hS_entry]
      have hd : HasDerivAt (fun τ ↦ ∑ a, ∑ b, M τ i a * ZMat a b * M τ j b)
          (∑ a, ∑ b, ((M s * K s) i a * ZMat a b * M s j b +
            M s i a * ZMat a b * (M s * K s) j b)) s := by
        refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
        exact ((hM_deriv s hs i a).mul_const (ZMat a b)).mul (hM_deriv s hs j b)
      refine hd.congr_deriv ?_
      have hmat : M s * (K s * ZMat + ZMat * (K s)ᵀ) * (M s)ᵀ = 0 := by
        have hk : K s * ZMat + ZMat * (K s)ᵀ = 0 := ZMat_frenetMat_skew _ _ _
        rw [hk, Matrix.mul_zero, Matrix.zero_mul]
      have h0ij := congrFun (congrFun hmat i) j
      simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
        Fin.sum_univ_three] at h0ij ⊢
      rw [← h0ij]
      ring
    have hS_eq : S t = S t₀ := by
      ext i j
      exact hI.eq_const_of_hasDerivAt_zero (fun s hs ↦ hS_deriv s hs i j) ht ht₀
    have hYt₀ : Y t₀ = 1 := hprops.2.2.2
    have hSt₀ : S t₀ = ZMat := by
      simp [S, M, hYt₀]
    rw [hSt₀] at hS_eq
    have hleft : (ZMat * M t * ZMat) * (M t)ᵀ = 1 := by
      calc (ZMat * M t * ZMat) * (M t)ᵀ = ZMat * S t := by simp only [S, Matrix.mul_assoc]
        _ = ZMat * ZMat := by rw [hS_eq]
        _ = 1 := ZMat_mul_self
    have hright : (M t)ᵀ * (ZMat * M t * ZMat) = 1 := mul_eq_one_comm.mp hleft
    rw [O12.mem_iff]
    calc (M t)ᵀ * ZMat * M t = ((M t)ᵀ * ZMat * M t) * (ZMat * ZMat) := by
          rw [ZMat_mul_self, Matrix.mul_one]
      _ = ((M t)ᵀ * (ZMat * M t * ZMat)) * ZMat := by simp only [Matrix.mul_assoc]
      _ = 1 * ZMat := by rw [hright]
      _ = ZMat := Matrix.one_mul ZMat
  let e0 : Fin 3 → ℝ := ![1, 0, 0]
  let e1 : Fin 3 → ℝ := ![0, 1, 0]
  let e2 : Fin 3 → ℝ := ![0, 0, 1]
  let lp : ℝ → Fin 3 → ℝ := fun t ↦ M t *ᵥ (e0 + e1)
  let lm : ℝ → Fin 3 → ℝ := fun t ↦ M t *ᵥ (e0 - e1)
  let γ : ℝ → Fin 3 → ℝ := fun t ↦ ∫ s in t₀..t, (α s • lp s + β s • lm s)
  have hlp_cd : ContDiffOn ℝ ∞ lp I := contDiffOn_pi.mpr fun i ↦ by
    change ContDiffOn ℝ ∞ (fun t ↦ ∑ j : Fin 3, M t i j * (e0 + e1) j) I
    exact ContDiffOn.sum fun j _ ↦ (hM_cd i j).mul contDiffOn_const
  have hlm_cd : ContDiffOn ℝ ∞ lm I := contDiffOn_pi.mpr fun i ↦ by
    change ContDiffOn ℝ ∞ (fun t ↦ ∑ j : Fin 3, M t i j * (e0 - e1) j) I
    exact ContDiffOn.sum fun j _ ↦ (hM_cd i j).mul contDiffOn_const
  have hγ_deriv : ∀ t ∈ I, HasDerivAt γ (α t • lp t + β t • lm t) t := fun t ht ↦
    hI.hasDerivAt_intervalIntegral
      ((hα.smul hlp_cd).add (hβ.smul hlm_cd)).continuousOn ht₀ ht
  have hγ_cd : ContDiffOn ℝ ∞ γ I :=
    hI.contDiffOn_intervalIntegral ((hα.smul hlp_cd).add (hβ.smul hlm_cd)) ht₀
  have hDelta : ∀ t ∈ I, (lp t, lm t) ∈ Delta4 := fun t ht ↦ by
    have h0 : (e0 + e1, e0 - e1) ∈ Delta4 := by
      refine ⟨⟨fun hz ↦ by have := congr_fun hz 0; norm_num [e0, e1] at this, ?_⟩,
        ⟨fun hz ↦ by have := congr_fun hz 0; norm_num [e0, e1] at this, ?_⟩, ?_⟩
      · simp [e0, e1, minkowskiInner_apply]
      · simp [e0, e1, minkowskiInner_apply]
      · simp [e0, e1, minkowskiInner_apply]; norm_num
    exact SO12.prod_mulVec_mem_Delta4 (hM_SO12 t ht) h0
  have hn : ∀ t ∈ I, nVec lp lm t = M t *ᵥ e2 := fun t ht ↦ by
    have hc : minkowskiCross (e0 + e1) (e0 - e1) = (-2 : ℝ) • e2 := by
      ext i
      fin_cases i
      · simp [e0, e1, e2]
      · simp [e0, e1, e2]
      · simp [e0, e1, e2]; norm_num
    rw [nVec_def]
    dsimp only [lp, lm]
    rw [← SO12.minkowskiCross_mulVec (hM_SO12 t ht), hc, Matrix.mulVec_smul, smul_smul]
    norm_num
  refine ⟨γ, lp, lm, ⟨hγ_cd, hlp_cd, hlm_cd, hDelta, α, β, hα, hβ, hγ_deriv⟩, fun t ht ↦ ?_⟩
  have hdlp : HasDerivAt lp (k1 t • lp t + (2 * k3 t) • nVec lp lm t) t := by
    rw [hn t ht, hasDerivAt_pi]
    intro i
    have hd : HasDerivAt (fun s ↦ ∑ j, M s i j * (e0 + e1) j)
        (∑ j, (M t * K t) i j * (e0 + e1) j) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hM_deriv t ht i j).mul_const ((e0 + e1) j)
    refine hd.congr_deriv ?_
    change ∑ j : Fin 3, (M t * K t) i j * (e0 + e1) j =
      (k1 t • (M t *ᵥ (e0 + e1)) + (2 * k3 t) • (M t *ᵥ e2)) i
    rw [Fin.sum_univ_three, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0, e1, e2, K, frenetMat_def]
    ring
  have hdlm : HasDerivAt lm ((-k1 t) • lm t + (2 * k2 t) • nVec lp lm t) t := by
    rw [hn t ht, hasDerivAt_pi]
    intro i
    have hd : HasDerivAt (fun s ↦ ∑ j, M s i j * (e0 - e1) j)
        (∑ j, (M t * K t) i j * (e0 - e1) j) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hM_deriv t ht i j).mul_const ((e0 - e1) j)
    refine hd.congr_deriv ?_
    change ∑ j : Fin 3, (M t * K t) i j * (e0 - e1) j =
      ((-k1 t) • (M t *ᵥ (e0 - e1)) + (2 * k2 t) • (M t *ᵥ e2)) i
    rw [Fin.sum_univ_three, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0, e1, e2, K, frenetMat_def]
    ring
  obtain ⟨ek1, ek2, ek3⟩ := eq_kappa_of_hasDerivAt (hDelta t ht) hdlp hdlm
  obtain ⟨eα, eβ⟩ := eq_alpha_beta_of_hasDerivAt (hDelta t ht) (hγ_deriv t ht)
  exact ⟨ek1.symm, ek2.symm, ek3.symm, eα.symm, eβ.symm⟩

/-! ### 3. Reflection, Rescaling, Adapted Frames, and Lightcone Circle Frames -/

/-- **Reflection proposition**: swapping `(lp, lm)` to `(lm, lp)` yields a lightcone framed curve
with curvature `(-κ₁, -κ₃, -κ₂, β, α)`. -/
theorem IsLightconeFramedCurve.reflection {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) : IsLightconeFramedCurve I γ lm lp := by
  obtain ⟨α, β, hα, hβ, hγ⟩ := h.2.2.2.2
  refine ⟨h.1, h.2.2.1, h.2.1, fun t ht ↦ ?_, β, α, hβ, hα, fun t ht ↦ ?_⟩
  · have h4 := h.2.2.2.1 t ht
    exact ⟨h4.2.1, h4.1, (minkowskiInner_comm _ _).trans h4.2.2⟩
  · simpa only [add_comm] using hγ t ht

theorem nT_reflection (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : nT lm lp t = nT lp lm t := by
  simp [nT_def, add_comm]

theorem nS_reflection (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : nS lm lp t = -nS lp lm t := by
  ext i
  simp [nS_def]
  ring

theorem nVec_reflection (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : nVec lm lp t = -nVec lp lm t := by
  simp [nVec_def, minkowskiCross_antisymm (lm t) (lp t)]

theorem kappa1_reflection {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    kappa1 lm lp t = -kappa1 lp lm t := by
  have hrel := lightcone_deriv_inner_rels hI h.2.1 h.2.2.1 h.2.2.2.1 ht
  rw [kappa1_def, kappa1_def, minkowskiInner_comm (deriv lm t) (lp t)]
  linarith [hrel.2.2]

theorem kappa2_reflection (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    kappa2 lm lp t = -kappa3 lp lm t := by
  rw [kappa2_def, kappa3_def, nVec_reflection, minkowskiInner_neg_right]; ring

theorem kappa3_reflection (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    kappa3 lm lp t = -kappa2 lp lm t := by
  rw [kappa3_def, kappa2_def, nVec_reflection, minkowskiInner_neg_right]; ring

theorem alphaCoeff_reflection (γ lp : ℝ → Fin 3 → ℝ) (t : ℝ) :
    alphaCoeff γ lp t = betaCoeff γ lp t := rfl

theorem betaCoeff_reflection (γ lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    betaCoeff γ lm t = alphaCoeff γ lm t := rfl

/-- Frame rescaling `ℓ̄^+ = c⁻¹ ℓ^+`, `ℓ̄^- = c ℓ^-` preserves `IsLightconeFramedCurve`. -/
theorem rescaled_isLightconeFramedCurve {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c I)
    (hc0 : ∀ t ∈ I, c t ≠ 0) :
    IsLightconeFramedCurve I γ (fun t ↦ (c t)⁻¹ • lp t) (fun t ↦ c t • lm t) := by
  have hinv : ContDiffOn ℝ ∞ (fun t ↦ (c t)⁻¹) I := hc.inv hc0
  obtain ⟨α, β, hα, hβ, hγ⟩ := h.2.2.2.2
  refine ⟨h.1, hinv.smul h.2.1, hc.smul h.2.2.1, fun t ht ↦ ?_,
    fun t ↦ c t * α t, fun t ↦ (c t)⁻¹ * β t, hc.mul hα, hinv.mul hβ, fun t ht ↦ ?_⟩
  · have h4 := h.2.2.2.1 t ht
    refine ⟨⟨smul_ne_zero (inv_ne_zero (hc0 t ht)) h4.1.1, ?_⟩,
      ⟨smul_ne_zero (hc0 t ht) h4.2.1.1, ?_⟩, ?_⟩
    · rw [minkowskiInner_smul_left, minkowskiInner_smul_right, h4.1.2, mul_zero, mul_zero]
    · rw [minkowskiInner_smul_left, minkowskiInner_smul_right, h4.2.1.2, mul_zero, mul_zero]
    · rw [minkowskiInner_smul_left, minkowskiInner_smul_right, h4.2.2]
      field_simp [hc0 t ht]
  · refine (hγ t ht).congr_deriv ?_
    rw [smul_smul, smul_smul, mul_assoc (c t) (α t), mul_comm (α t), ← mul_assoc (c t),
      mul_inv_cancel₀ (hc0 t ht), one_mul, mul_assoc (c t)⁻¹ (β t), mul_comm (β t),
      ← mul_assoc (c t)⁻¹, inv_mul_cancel₀ (hc0 t ht), one_mul]

theorem nVec_rescaled (lp lm : ℝ → Fin 3 → ℝ) {c : ℝ → ℝ} {t : ℝ} (hc : c t ≠ 0) :
    nVec (fun s ↦ (c s)⁻¹ • lp s) (fun s ↦ c s • lm s) t = nVec lp lm t := by
  simp only [nVec_def, minkowskiCross_smul_left, minkowskiCross_smul_right, smul_smul]
  congr 1
  field_simp [hc]

theorem kappa1_rescaled {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c I)
    (hc0 : ∀ t ∈ I, c t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    kappa1 (fun s ↦ (c s)⁻¹ • lp s) (fun s ↦ c s • lm s) t =
      (-deriv c t + c t * kappa1 lp lm t) / c t := by
  have hdc : HasDerivAt c (deriv c t) t :=
    ((hc.differentiableOn (by simp) t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hd_inv : HasDerivAt (fun s ↦ (c s)⁻¹) (-deriv c t / c t ^ 2) t :=
    hdc.inv (hc0 t ht)
  have hdlp := hasDerivAt_lp hI h ht
  have hd_prod : HasDerivAt (fun s ↦ (c s)⁻¹ • lp s)
      ((c t)⁻¹ • (kappa1 lp lm t • lp t + (2 * kappa3 lp lm t) • nVec lp lm t) +
        (-deriv c t / c t ^ 2) • lp t) t :=
    hd_inv.smul hdlp
  have h4 := h.2.2.2.1 t ht
  have h1 : minkowskiInner (lp t) (lm t) = -2 := h4.2.2
  have hn : minkowskiInner (nVec lp lm t) (lm t) = 0 := by
    rw [minkowskiInner_comm]; exact minkowskiInner_lm_nVec lp lm t
  rw [kappa1_def, hd_prod.deriv, minkowskiInner_smul_right, minkowskiInner_add_left,
    minkowskiInner_smul_left, minkowskiInner_add_left, minkowskiInner_smul_left,
    minkowskiInner_smul_left, minkowskiInner_smul_left, h1, hn]
  field_simp [hc0 t ht]
  ring

theorem kappa2_rescaled {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c I)
    (hc0 : ∀ t ∈ I, c t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    kappa2 (fun s ↦ (c s)⁻¹ • lp s) (fun s ↦ c s • lm s) t = c t * kappa2 lp lm t := by
  have hdc : HasDerivAt c (deriv c t) t :=
    ((hc.differentiableOn (by simp) t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hdlm := hasDerivAt_lm hI h ht
  have hd_prod : HasDerivAt (fun s ↦ c s • lm s)
      (c t • ((-kappa1 lp lm t) • lm t + (2 * kappa2 lp lm t) • nVec lp lm t) +
        deriv c t • lm t) t :=
    hdc.smul hdlm
  rw [kappa2_def, nVec_rescaled lp lm (hc0 t ht), hd_prod.deriv, minkowskiInner_add_left,
    minkowskiInner_smul_left, minkowskiInner_add_left, minkowskiInner_smul_left,
    minkowskiInner_smul_left, minkowskiInner_smul_left, minkowskiInner_lm_nVec,
    minkowskiInner_nVec_self (h.2.2.2.1 t ht)]
  ring

theorem kappa3_rescaled {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c I)
    (hc0 : ∀ t ∈ I, c t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    kappa3 (fun s ↦ (c s)⁻¹ • lp s) (fun s ↦ c s • lm s) t = kappa3 lp lm t / c t := by
  have hdc : HasDerivAt c (deriv c t) t :=
    ((hc.differentiableOn (by simp) t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hd_inv : HasDerivAt (fun s ↦ (c s)⁻¹) (-deriv c t / c t ^ 2) t := hdc.inv (hc0 t ht)
  have hd_prod : HasDerivAt (fun s ↦ (c s)⁻¹ • lp s)
      ((c t)⁻¹ • (kappa1 lp lm t • lp t + (2 * kappa3 lp lm t) • nVec lp lm t) +
        (-deriv c t / c t ^ 2) • lp t) t :=
    hd_inv.smul (hasDerivAt_lp hI h ht)
  rw [kappa3_def, nVec_rescaled lp lm (hc0 t ht), hd_prod.deriv, minkowskiInner_add_left,
    minkowskiInner_smul_left, minkowskiInner_add_left, minkowskiInner_smul_left,
    minkowskiInner_smul_left, minkowskiInner_smul_left, minkowskiInner_lp_nVec,
    minkowskiInner_nVec_self (h.2.2.2.1 t ht)]
  ring

theorem alphaCoeff_rescaled (γ lm : ℝ → Fin 3 → ℝ) (c : ℝ → ℝ) (t : ℝ) :
    alphaCoeff γ (fun s ↦ c s • lm s) t = c t * alphaCoeff γ lm t := by
  rw [alphaCoeff_def, alphaCoeff_def, minkowskiInner_smul_right]; ring

theorem betaCoeff_rescaled (γ lp : ℝ → Fin 3 → ℝ) (c : ℝ → ℝ) (t : ℝ) :
    betaCoeff γ (fun s ↦ (c s)⁻¹ • lp s) t = betaCoeff γ lp t / c t := by
  rw [betaCoeff_def, betaCoeff_def, minkowskiInner_smul_right, div_eq_inv_mul]; ring

/-- Adapted lightcone frame condition `κ₁(t) = 0` on `I`. -/
def IsAdaptedFrame (I : Set ℝ) (lp lm : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t ∈ I, kappa1 lp lm t = 0

/-- Existence of an adapted lightcone frame via `c(t) = exp (∫_{t₀}^t κ₁(s) ds)`. -/
theorem exists_adaptedFrame {I : Set ℝ} (hI : IsOpenInterval I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) :
    ∃ lpBar lmBar : ℝ → Fin 3 → ℝ,
      IsLightconeFramedCurve I γ lpBar lmBar ∧
      (∀ t ∈ I, nVec lpBar lmBar t = nVec lp lm t) ∧
      IsAdaptedFrame I lpBar lmBar := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  let F : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, kappa1 lp lm s
  let c : ℝ → ℝ := fun t ↦ Real.exp (F t)
  have hF_cd : ContDiffOn ℝ ∞ F I :=
    hI.contDiffOn_intervalIntegral (contDiffOn_kappa1 hI.isOpen h) ht₀
  have hc_cd : ContDiffOn ℝ ∞ c I := Real.contDiff_exp.comp_contDiffOn hF_cd
  have hc0 : ∀ t ∈ I, c t ≠ 0 := fun t _ ↦ Real.exp_ne_zero _
  refine ⟨fun t ↦ (c t)⁻¹ • lp t, fun t ↦ c t • lm t,
    rescaled_isLightconeFramedCurve h hc_cd hc0,
    fun t ht ↦ nVec_rescaled lp lm (hc0 t ht), fun t ht ↦ ?_⟩
  have hdF := hI.hasDerivAt_intervalIntegral (contDiffOn_kappa1 hI.isOpen h).continuousOn ht₀ ht
  have hdc : deriv c t = c t * kappa1 lp lm t := by
    simpa [c, mul_comm] using (hdF.exp).deriv
  rw [kappa1_rescaled hI.isOpen h hc_cd hc0 ht, hdc]
  ring

/-- Lightcone circle frame condition: `ℓ^+(t), ℓ^-(t) ∈ S¹_+` and `(ℓ^+(t), ℓ^-(t)) ∈ Δ₄`. -/
def IsLightconeCircleFrame (I : Set ℝ) (lp lm : ℝ → Fin 3 → ℝ) : Prop :=
  (∀ t ∈ I, lp t ∈ S1Plus ∧ lm t ∈ S1Plus) ∧ (∀ t ∈ I, (lp t, lm t) ∈ Delta4)

theorem isLightconeCircleFrame_def (I : Set ℝ) (lp lm : ℝ → Fin 3 → ℝ) :
    IsLightconeCircleFrame I lp lm =
      ((∀ t ∈ I, lp t ∈ S1Plus ∧ lm t ∈ S1Plus) ∧ (∀ t ∈ I, (lp t, lm t) ∈ Delta4)) := rfl

private theorem smooth_angle_lift {I : Set ℝ} (hI : IsOpenInterval I) {x y : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x I) (hy : ContDiffOn ℝ ∞ y I)
    (hxy : ∀ t ∈ I, x t ^ 2 + y t ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧
      ∀ t ∈ I, x t = Real.cos (θ t) ∧ y t = Real.sin (θ t) := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  let dθ : ℝ → ℝ := fun t ↦ x t * deriv y t - y t * deriv x t
  have hdx_cd : ContDiffOn ℝ ∞ (deriv x) I := hx.deriv_of_isOpen hI.isOpen le_rfl
  have hdy_cd : ContDiffOn ℝ ∞ (deriv y) I := hy.deriv_of_isOpen hI.isOpen le_rfl
  have hdθ_cd : ContDiffOn ℝ ∞ dθ I := (hx.mul hdy_cd).sub (hy.mul hdx_cd)
  let θ₀ : ℝ := if 0 ≤ y t₀ then Real.arccos (x t₀) else -Real.arccos (x t₀)
  have hx0_le : -1 ≤ x t₀ := by nlinarith [hxy t₀ ht₀, sq_nonneg (y t₀)]
  have hx0_ge : x t₀ ≤ 1 := by nlinarith [hxy t₀ ht₀, sq_nonneg (y t₀)]
  have hcos0 : Real.cos θ₀ = x t₀ := by
    by_cases hy0 : 0 ≤ y t₀ <;> simp [θ₀, hy0, Real.cos_arccos hx0_le hx0_ge]
  have hsin0 : Real.sin θ₀ = y t₀ := by
    have hsq : Real.sin (Real.arccos (x t₀)) ^ 2 = y t₀ ^ 2 := by
      rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith [hxy t₀ ht₀])]
      linarith [hxy t₀ ht₀]
    have hnn : 0 ≤ Real.sin (Real.arccos (x t₀)) := by
      rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
    by_cases hy0 : 0 ≤ y t₀
    · simp only [θ₀, hy0, ↓reduceIte]; nlinarith
    · simp only [θ₀, hy0, ↓reduceIte, Real.sin_neg]; nlinarith [not_le.mp hy0]
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in t₀..t, dθ s
  have hθ_cd : ContDiffOn ℝ ∞ θ I :=
    contDiffOn_const.add (hI.contDiffOn_intervalIntegral hdθ_cd ht₀)
  have hθ_deriv : ∀ t ∈ I, HasDerivAt θ (dθ t) t := fun t ht ↦
    (hI.hasDerivAt_intervalIntegral hdθ_cd.continuousOn ht₀ ht).const_add θ₀
  have horth : ∀ t ∈ I, x t * deriv x t + y t * deriv y t = 0 := fun t ht ↦ by
    have hdx := ((hx.differentiableOn (by simp) t ht).differentiableAt
      (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hdy := ((hy.differentiableOn (by simp) t ht).differentiableAt
      (hI.isOpen.mem_nhds ht)).hasDerivAt
    have h0 : HasDerivAt (fun s ↦ x s ^ 2 + y s ^ 2) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI.isOpen.mem_nhds ht) fun s hs ↦ hxy s hs)
    have hd := ((hdx.pow 2).add (hdy.pow 2)).unique h0
    norm_num at hd
    linarith
  let u : ℝ → ℝ := fun t ↦ x t * Real.cos (θ t) + y t * Real.sin (θ t)
  let v : ℝ → ℝ := fun t ↦ -(x t * Real.sin (θ t)) + y t * Real.cos (θ t)
  have hu_deriv : ∀ t ∈ I, HasDerivAt u 0 t := fun t ht ↦ by
    have hdx := ((hx.differentiableOn (by simp) t ht).differentiableAt
      (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hdy := ((hy.differentiableOn (by simp) t ht).differentiableAt
      (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hdθ := hθ_deriv t ht
    have hdu := (hdx.mul hdθ.cos).add (hdy.mul hdθ.sin)
    refine hdu.congr_deriv ?_
    have h1 : deriv x t + y t * dθ t = 0 := by
      have hsq := hxy t ht; have ho := horth t ht
      dsimp only [dθ]; linear_combination x t * ho - deriv x t * hsq
    have h2 : deriv y t - x t * dθ t = 0 := by
      have hsq := hxy t ht; have ho := horth t ht
      dsimp only [dθ]; linear_combination y t * ho - deriv y t * hsq
    linear_combination Real.cos (θ t) * h1 + Real.sin (θ t) * h2
  have hv_deriv : ∀ t ∈ I, HasDerivAt v 0 t := fun t ht ↦ by
    have hdx := ((hx.differentiableOn (by simp) t ht).differentiableAt
      (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hdy := ((hy.differentiableOn (by simp) t ht).differentiableAt
      (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hdθ := hθ_deriv t ht
    have hdv := ((hdx.mul hdθ.sin).fun_neg).add (hdy.mul hdθ.cos)
    refine hdv.congr_deriv ?_
    have h1 : deriv x t + y t * dθ t = 0 := by
      have hsq := hxy t ht; have ho := horth t ht
      dsimp only [dθ]; linear_combination x t * ho - deriv x t * hsq
    have h2 : deriv y t - x t * dθ t = 0 := by
      have hsq := hxy t ht; have ho := horth t ht
      dsimp only [dθ]; linear_combination y t * ho - deriv y t * hsq
    linear_combination -Real.sin (θ t) * h1 + Real.cos (θ t) * h2
  have hu0 : u t₀ = 1 := by
    simp [u, θ, hcos0, hsin0]; linarith [hxy t₀ ht₀]
  have hv0 : v t₀ = 0 := by
    simp [v, θ, hcos0, hsin0]; ring
  refine ⟨θ, hθ_cd, fun t ht ↦ ?_⟩
  have hut : u t = 1 := (hI.eq_const_of_hasDerivAt_zero hu_deriv ht ht₀).trans hu0
  have hvt : v t = 0 := (hI.eq_const_of_hasDerivAt_zero hv_deriv ht ht₀).trans hv0
  have hcs := Real.cos_sq_add_sin_sq (θ t)
  refine ⟨?_, ?_⟩
  · linear_combination Real.cos (θ t) * hut - Real.sin (θ t) * hvt - x t * hcs
  · linear_combination Real.sin (θ t) * hut + Real.cos (θ t) * hvt - y t * hcs

/-- Every lightcone circle frame on an open interval `I` is parametrized by a smooth angle `θ`. -/
theorem exists_theta_of_isLightconeCircleFrame {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hc : IsLightconeCircleFrame I lp lm) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧
      ∀ t ∈ I, lp t = ![1, Real.cos (θ t), Real.sin (θ t)] ∧
        lm t = ![1, -Real.cos (θ t), -Real.sin (θ t)] := by
  have hx : ContDiffOn ℝ ∞ (fun t ↦ lp t 1) I := (contDiffOn_pi.mp h.2.1) 1
  have hy : ContDiffOn ℝ ∞ (fun t ↦ lp t 2) I := (contDiffOn_pi.mp h.2.1) 2
  have hxy : ∀ t ∈ I, lp t 1 ^ 2 + lp t 2 ^ 2 = 1 :=
    fun t ht ↦ (mem_S1Plus_iff_sq.mp (hc.1 t ht).1).2
  obtain ⟨θ, hθ_cd, hθ⟩ := smooth_angle_lift hI hx hy hxy
  refine ⟨θ, hθ_cd, fun t ht ↦ ?_⟩
  obtain ⟨hlp0, hlp_sq⟩ := mem_S1Plus_iff_sq.mp (hc.1 t ht).1
  obtain ⟨hlm0, hlm_sq⟩ := mem_S1Plus_iff_sq.mp (hc.1 t ht).2
  have h4 : minkowskiInner (lp t) (lm t) = -2 := (hc.2 t ht).2.2
  rw [minkowskiInner_apply, hlp0, hlm0] at h4
  have hsum_sq : (lp t 1 + lm t 1) ^ 2 + (lp t 2 + lm t 2) ^ 2 = 0 := by linarith
  have hm1 : lm t 1 = -lp t 1 := by
    nlinarith [sq_nonneg (lp t 1 + lm t 1), sq_nonneg (lp t 2 + lm t 2)]
  have hm2 : lm t 2 = -lp t 2 := by
    nlinarith [sq_nonneg (lp t 1 + lm t 1), sq_nonneg (lp t 2 + lm t 2)]
  obtain ⟨hc1, hs2⟩ := hθ t ht
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp [hlp0, hc1, hs2]
  · ext i; fin_cases i <;> simp [hlm0, hm1, hm2, hc1, hs2]

/-- Curvatures of a lightcone circle frame `ℓ^± = (1, ±cos θ, ±sin θ)` are
`(0, -θ'/2, θ'/2, α, β)`. -/
theorem curvatures_of_lightconeCircleFrame {I : Set ℝ} (hI : IsOpen I)
    {lp lm : ℝ → Fin 3 → ℝ} {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ I)
    (hlp : ∀ t ∈ I, lp t = ![1, Real.cos (θ t), Real.sin (θ t)])
    (hlm : ∀ t ∈ I, lm t = ![1, -Real.cos (θ t), -Real.sin (θ t)]) :
    ∀ t ∈ I, nVec lp lm t = ![0, -Real.sin (θ t), Real.cos (θ t)] ∧
      kappa1 lp lm t = 0 ∧ kappa2 lp lm t = -(deriv θ t) / 2 ∧
      kappa3 lp lm t = deriv θ t / 2 := by
  intro t ht
  have hdθ : HasDerivAt θ (deriv θ t) t :=
    ((hθ.differentiableOn (by simp) t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hnp : nVec lp lm t = ![0, -Real.sin (θ t), Real.cos (θ t)] := by
    rw [nVec_def, hlp t ht, hlm t ht]
    ext i; fin_cases i <;> simp <;> ring
  have hdlp : HasDerivAt lp (deriv θ t • ![0, -Real.sin (θ t), Real.cos (θ t)]) t := by
    have h1 : HasDerivAt (fun s ↦ ![1, Real.cos (θ s), Real.sin (θ s)])
        (deriv θ t • ![0, -Real.sin (θ t), Real.cos (θ t)]) t := by
      rw [hasDerivAt_pi]
      intro i
      match i with
      | 0 => simpa using hasDerivAt_const t (1 : ℝ)
      | 1 => exact (hdθ.cos).congr_deriv (by simp; ring)
      | 2 => exact (hdθ.sin).congr_deriv (by simp; ring)
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds ht) hlp)
  have hdlm : HasDerivAt lm ((-deriv θ t) • ![0, -Real.sin (θ t), Real.cos (θ t)]) t := by
    have h1 : HasDerivAt (fun s ↦ ![1, -Real.cos (θ s), -Real.sin (θ s)])
        ((-deriv θ t) • ![0, -Real.sin (θ t), Real.cos (θ t)]) t := by
      rw [hasDerivAt_pi]
      intro i
      match i with
      | 0 => simpa using hasDerivAt_const t (1 : ℝ)
      | 1 => exact (hdθ.cos.fun_neg).congr_deriv (by simp; ring)
      | 2 => exact (hdθ.sin.fun_neg).congr_deriv (by simp; ring)
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds ht) hlm)
  have h4 : (lp t, lm t) ∈ Delta4 := by
    rw [hlp t ht, hlm t ht]
    refine ⟨⟨fun hz ↦ by have := congr_fun hz 0; norm_num at this, ?_⟩,
      ⟨fun hz ↦ by have := congr_fun hz 0; norm_num at this, ?_⟩, ?_⟩ <;>
      simp [minkowskiInner_apply] <;> nlinarith [Real.cos_sq_add_sin_sq (θ t)]
  rw [← hnp] at hdlp hdlm
  have hk := eq_kappa_of_hasDerivAt h4 (k1 := 0) (k2 := -(deriv θ t) / 2) (k3 := deriv θ t / 2)
    (by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hdlp)
    (by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hdlm)
  exact ⟨hnp, hk.1.symm, hk.2.1.symm, hk.2.2.symm⟩

end

end Papers.arxiv_2412_10708
