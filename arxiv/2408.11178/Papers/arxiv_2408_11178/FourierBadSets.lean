module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11178.NetworkDynamics
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Probability.Moments.SubGaussian

/-!
# Torus $C^4$ Fourier Decay, Bad-Set Concentration, and the Four-Contraction Circle System

Establishes sharp $C^4$ Fourier coefficient decay on $\mathbb{T}^2$, Hoeffding exponential
concentration and typical-orbit visit frequency bounds for mean-field bad sets, and the concrete
four-contraction circle dynamics and sinusoidal coupling of Example 1.2.

## Main declarations

* **Fourier decay on $\mathbb{T}^2$**: `torusLift`, `toUnitAddTorus2`, `torusFourierCoeff`,
  `torusC4Norm`, `IsTorusC4`, `IsTorusC4.lipschitz_snd`, `IsTorusC4.decay_multiIndex`,
  `IsTorusC4.decay_sup`, `IsTorusC4.hasSum_torusFourierSeries_uniform`,
  `IsTorusC4.hasSum_torusFourierSeries`.
* **Bad sets and visit frequency**: `badSet`, `measureReal_badSet_le`, `limsup_visitFreq_badSet_le`,
  `fourierCos`, `fourierSin`.
* **Four-contraction circle system**: `circleSin`, `exampleContraction`, `exampleCoupling`,
  `exampleContraction_haar_stationary`, `integral_exampleCoupling_haarAddCircle`,
  `isTorusC4_exampleCoupling`, `exists_not_isTorusC4`.

## Source correspondence

Formalizes Sections 1.1–1.2 and 2.1.1–2.1.2 of
`reduction_CMP_f2.tex`:
* `eg:intro_star_dynamics`, `eq:f_omega`, `eq:h_omega`: `circleSin`, `exampleContraction`,
  `exampleCoupling`, `exampleContraction_haar_stationary`, `integral_exampleCoupling_haarAddCircle`.
* `cor:decayFouriercoeff`, `prop:sizebadset`, `lemma:RDSvisitfreq`: `IsTorusC4.decay_multiIndex`,
  `IsTorusC4.decay_sup`, `IsTorusC4.hasSum_torusFourierSeries`, `measureReal_badSet_le`,
  `limsup_visitFreq_badSet_le`.
-/

public section

open scoped Real NNReal Topology

namespace Papers.arxiv_2408_11178

open MeasureTheory Filter Complex UnitAddTorus

/-! ## Section 1: Fourier Decay on $\mathbb{T}^2$ -/

section FourierDecay

/-- Lift of a real-valued function on `UnitAddCircle × UnitAddCircle` to `Fin 2 → ℝ`. -/
def torusLift (f : UnitAddCircle × UnitAddCircle → ℝ) : (Fin 2 → ℝ) → ℝ := fun x ↦ f (x 0, x 1)

theorem torusLift_def (f : UnitAddCircle × UnitAddCircle → ℝ) :
    torusLift f = fun x : Fin 2 → ℝ ↦ f ((x 0 : UnitAddCircle), (x 1 : UnitAddCircle)) := by rfl

@[simp, grind =]
theorem torusLift_apply (f : UnitAddCircle × UnitAddCircle → ℝ) (x : Fin 2 → ℝ) :
    torusLift f x = f ((x 0 : UnitAddCircle), (x 1 : UnitAddCircle)) := by rfl

/-- Complex-valued viewing of `f : UnitAddCircle × UnitAddCircle → ℝ` on `UnitAddTorus (Fin 2)`. -/
def toUnitAddTorus2 (f : UnitAddCircle × UnitAddCircle → ℝ) : UnitAddTorus (Fin 2) → ℂ :=
  fun z ↦ (f (z 0, z 1) : ℂ)

theorem toUnitAddTorus2_def (f : UnitAddCircle × UnitAddCircle → ℝ) :
    toUnitAddTorus2 f = fun z : UnitAddTorus (Fin 2) ↦ (f (z 0, z 1) : ℂ) := by rfl

@[simp, grind =]
theorem toUnitAddTorus2_apply (f : UnitAddCircle × UnitAddCircle → ℝ) (z : UnitAddTorus (Fin 2)) :
    toUnitAddTorus2 f z = (f (z 0, z 1) : ℂ) := by rfl

/-- The `(n₁, n₂)`-th Fourier coefficient of `f : UnitAddCircle × UnitAddCircle → ℝ`. -/
noncomputable def torusFourierCoeff (f : UnitAddCircle × UnitAddCircle → ℝ) (n₁ n₂ : ℤ) : ℂ :=
  mFourierCoeff (toUnitAddTorus2 f) ![n₁, n₂]

theorem torusFourierCoeff_def (f : UnitAddCircle × UnitAddCircle → ℝ) (n₁ n₂ : ℤ) :
    torusFourierCoeff f n₁ n₂ = mFourierCoeff (toUnitAddTorus2 f) ![n₁, n₂] := by rfl

/-- The `C⁴` norm of `f : UnitAddCircle × UnitAddCircle → ℝ`. -/
noncomputable def torusC4Norm (f : UnitAddCircle × UnitAddCircle → ℝ) : ℝ :=
  sSup (Set.range fun p : {j : ℕ // j ≤ 4} × (Fin 2 → ℝ) ↦
    ‖iteratedFDeriv ℝ p.1.1 (torusLift f) p.2‖)

theorem torusC4Norm_def (f : UnitAddCircle × UnitAddCircle → ℝ) :
    torusC4Norm f = sSup (Set.range fun p : {j : ℕ // j ≤ 4} × (Fin 2 → ℝ) ↦
      ‖iteratedFDeriv ℝ p.1.1 (torusLift f) p.2‖) := by rfl

/-- A function `f : UnitAddCircle × UnitAddCircle → ℝ` is `C⁴` on `𝕋²` if its lift is `C⁴`. -/
def IsTorusC4 (f : UnitAddCircle × UnitAddCircle → ℝ) : Prop := ContDiff ℝ 4 (torusLift f)

theorem isTorusC4_def (f : UnitAddCircle × UnitAddCircle → ℝ) :
    IsTorusC4 f ↔ ContDiff ℝ 4 (torusLift f) := Iff.rfl

@[simp, grind =]
theorem isTorusC4_iff {f : UnitAddCircle × UnitAddCircle → ℝ} :
    IsTorusC4 f ↔ ContDiff ℝ 4 (torusLift f) := Iff.rfl

/-- Any two points on `UnitAddCircle` admit real lifts realizing their circle distance. -/
private lemma exists_coe_sub_abs_eq_dist (x y : UnitAddCircle) :
    ∃ a b : ℝ, (a : UnitAddCircle) = x ∧ (b : UnitAddCircle) = y ∧ |a - b| = dist x y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b', rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨a, b' + round (a - b'), rfl, ?_, ?_⟩
  · have h0 : ((round (a - b') : ℝ) : UnitAddCircle) = 0 := by simp
    rw [QuotientAddGroup.mk_add, h0, add_zero]
  · rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, sub_add_eq_sub_sub]

variable {f : UnitAddCircle × UnitAddCircle → ℝ}

private lemma lift_toUnitAddTorus2_eq :
    (fun x : Fin 2 → ℝ ↦ toUnitAddTorus2 f fun i ↦ (x i : UnitAddCircle)) =
      Complex.ofRealLI ∘ torusLift f := by rfl

private lemma IsTorusC4.contDiff_toUnitAddTorus2 (hf : IsTorusC4 f) :
    ContDiff ℝ 4 (fun x : Fin 2 → ℝ ↦ toUnitAddTorus2 f fun i ↦ (x i : UnitAddCircle)) := by
  rw [lift_toUnitAddTorus2_eq]; exact Complex.ofRealCLM.contDiff.comp hf

private lemma IsTorusC4.norm_iteratedFDeriv_toUnitAddTorus2 (hf : IsTorusC4 f) {j : ℕ}
    (hj : j ≤ 4) (x : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ j
        (fun y : Fin 2 → ℝ ↦ toUnitAddTorus2 f fun i ↦ (y i : UnitAddCircle)) x‖ =
      ‖iteratedFDeriv ℝ j (torusLift f) x‖ := by
  rw [lift_toUnitAddTorus2_eq]
  exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast hj)

/-- All iterated derivatives of order at most `4` of a `C⁴` function on `𝕋²` are bounded. -/
theorem IsTorusC4.bddAbove_iteratedFDeriv (hf : IsTorusC4 f) :
    BddAbove (Set.range fun p : {j : ℕ // j ≤ 4} × (Fin 2 → ℝ) ↦
      ‖iteratedFDeriv ℝ p.1.1 (torusLift f) p.2‖) := by
  have hcomp := hf.contDiff_toUnitAddTorus2
  have hbound : ∀ j : Fin 5, ∃ M : ℝ, ∀ x : Fin 2 → ℝ,
      ‖iteratedFDeriv ℝ j.1 (torusLift f) x‖ ≤ M := fun j ↦ by
    have hj4 : j.1 ≤ 4 := Nat.lt_succ_iff.mp j.2
    obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_forall_norm_iteratedFDeriv_le (toUnitAddTorus2 f)
      (hcomp.continuous_iteratedFDeriv (by exact_mod_cast hj4))
    exact ⟨M, fun x ↦ by rw [← hf.norm_iteratedFDeriv_toUnitAddTorus2 hj4 x]; exact hM x⟩
  choose M hM using hbound
  refine ⟨∑ j : Fin 5, |M j|, ?_⟩
  rintro _ ⟨⟨⟨j, hj⟩, x⟩, rfl⟩
  let jf : Fin 5 := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hM jf x).trans <| (le_abs_self (M jf)).trans <|
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (M k)) (Finset.mem_univ jf)

/-- A `C⁴` function on `𝕋²` satisfies `TauCeti.UnitAddTorus.DerivBound 4 (torusC4Norm f)`. -/
theorem IsTorusC4.derivBound_four (hf : IsTorusC4 f) :
    TauCeti.UnitAddTorus.DerivBound 4 (torusC4Norm f) (toUnitAddTorus2 f) := by
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj x
  rw [hf.norm_iteratedFDeriv_toUnitAddTorus2 hj x, torusC4Norm_def]
  exact le_csSup hf.bddAbove_iteratedFDeriv ⟨(⟨j, hj⟩, x), rfl⟩

theorem IsTorusC4.torusC4Norm_nonneg (hf : IsTorusC4 f) : 0 ≤ torusC4Norm f :=
  hf.derivBound_four.nonneg

/-- Pointwise bound `|f (x, y)| ≤ torusC4Norm f` for a `C⁴` function on `𝕋²`. -/
theorem IsTorusC4.abs_le_torusC4Norm (hf : IsTorusC4 f) (x y : UnitAddCircle) :
    |f (x, y)| ≤ torusC4Norm f := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h0 := hf.derivBound_four.norm_iteratedFDeriv_le (Nat.zero_le 4) ![a, b]
  rw [hf.norm_iteratedFDeriv_toUnitAddTorus2 (Nat.zero_le 4) ![a, b], norm_iteratedFDeriv_zero,
    torusLift_apply] at h0
  simpa [Real.norm_eq_abs] using h0

/-- A `C⁴` function on `𝕋²` is Lipschitz in its second coordinate with constant `torusC4Norm f`. -/
theorem IsTorusC4.lipschitz_snd (hf : IsTorusC4 f) (x y₁ y₂ : UnitAddCircle) :
    |f (x, y₁) - f (x, y₂)| ≤ torusC4Norm f * dist y₁ y₂ := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b₁, b₂, hb₁, hb₂, hdist⟩ := exists_coe_sub_abs_eq_dist y₁ y₂
  let e₁ : Fin 2 → ℝ := Pi.single 1 1
  let γ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![a, 0] + t • e₁
  let g : ℝ → ℝ := fun t ↦ torusLift f (γ t)
  have hγ_eq : ∀ t : ℝ, γ t = ![a, t] := fun t ↦ by
    ext i; fin_cases i
    · change a + t * (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0 = a; simp
    · change 0 + t * (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 1 = t; simp
  have hγ : ∀ t : ℝ, HasDerivAt γ e₁ t := fun t ↦ by
    simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const e₁).const_add ![a, 0]
  have hg : ∀ t : ℝ, HasDerivAt g (fderiv ℝ (torusLift f) (γ t) e₁) t := fun t ↦
    ((hf.differentiable (by decide)) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hderiv_le : ∀ t : ℝ, ‖fderiv ℝ (torusLift f) (γ t) e₁‖ ≤ torusC4Norm f := fun t ↦ by
    have h1 := hf.derivBound_four.norm_iteratedFDeriv_le (show 1 ≤ 4 by decide) (γ t)
    rw [hf.norm_iteratedFDeriv_toUnitAddTorus2 (show 1 ≤ 4 by decide) (γ t),
      norm_iteratedFDeriv_one] at h1
    calc ‖fderiv ℝ (torusLift f) (γ t) e₁‖
        ≤ ‖fderiv ℝ (torusLift f) (γ t)‖ * ‖e₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (torusLift f) (γ t)‖ := by simp [e₁, Pi.norm_single]
      _ ≤ torusC4Norm f := h1
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hg t).hasDerivWithinAt) (fun t _ ↦ hderiv_le t) convex_univ
    (Set.mem_univ b₂) (Set.mem_univ b₁)
  have hg1 : g b₁ = f ((a : UnitAddCircle), y₁) := by simp [g, hγ_eq, hb₁]
  have hg2 : g b₂ = f ((a : UnitAddCircle), y₂) := by simp [g, hγ_eq, hb₂]
  rwa [hg1, hg2, Real.norm_eq_abs, Real.norm_eq_abs, hdist] at hmvt

/-- Multi-index Fourier coefficient decay bound for `C⁴` functions on `𝕋²`
(`cor:decayFouriercoeff`). -/
theorem IsTorusC4.decay_multiIndex (hf : IsTorusC4 f) (n₁ n₂ : ℤ) {m₁ m₂ : ℕ} (hm : m₁ + m₂ ≤ 4) :
    (2 * Real.pi) ^ (m₁ + m₂) * |(n₁ : ℝ)| ^ m₁ * |(n₂ : ℝ)| ^ m₂ *
        ‖torusFourierCoeff f n₁ n₂‖ ≤ torusC4Norm f := by
  let k : ℕ := m₁ + m₂
  let v : Fin k → Fin 2 → ℝ := fun l ↦ if l.val < m₁ then Pi.single 0 1 else Pi.single 1 1
  have hcomp : ContDiff ℝ k
      (fun x : Fin 2 → ℝ ↦ toUnitAddTorus2 f fun i ↦ (x i : UnitAddCircle)) :=
    hf.contDiff_toUnitAddTorus2.of_le (by exact_mod_cast hm)
  obtain ⟨g, -, hg⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq_iteratedFDeriv
    (toUnitAddTorus2 f) (hcomp.continuous_iteratedFDeriv le_rfl) v
  have hcoeff := TauCeti.UnitAddTorus.mFourierCoeff_eq_prod_smul_of_iteratedFDeriv
    hcomp v hg ![n₁, n₂]
  have hgM : ∀ z : UnitAddTorus (Fin 2), ‖g z‖ ≤ torusC4Norm f := fun z ↦ by
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    rw [hg]
    refine (ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ k (fun y : Fin 2 → ℝ ↦ toUnitAddTorus2 f fun i ↦ (y i : UnitAddCircle)) x)
      v).trans ?_
    have hv : ∏ l : Fin k, ‖v l‖ = 1 :=
      Finset.prod_eq_one fun l _ ↦ by dsimp only [v]; split_ifs <;> simp [Pi.norm_single]
    rw [hv, mul_one]
    exact hf.derivBound_four.norm_iteratedFDeriv_le hm x
  have hle := TauCeti.UnitAddTorus.norm_mFourierCoeff_le hgM ![n₁, n₂]
  rw [hcoeff, norm_smul, norm_prod] at hle
  have hfactor : ∀ l : Fin k,
      ‖2 * (Real.pi : ℂ) * I * ∑ i : Fin 2, (![n₁, n₂] i : ℂ) * (v l i : ℂ)‖ =
        if l.val < m₁ then 2 * Real.pi * |(n₁ : ℝ)| else 2 * Real.pi * |(n₂ : ℝ)| := fun l ↦ by
    dsimp only [v]
    split_ifs with hl
    · have hs : ∑ i : Fin 2, (![n₁, n₂] i : ℂ) * ((Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) i : ℂ) =
          (n₁ : ℂ) := by simp [Fin.sum_univ_two]
      rw [hs]; simp [abs_of_pos Real.pi_pos]
    · have hs : ∑ i : Fin 2, (![n₁, n₂] i : ℂ) * ((Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) i : ℂ) =
          (n₂ : ℂ) := by simp [Fin.sum_univ_two]
      rw [hs]; simp [abs_of_pos Real.pi_pos]
  have hcard1 : (Finset.univ.filter fun l : Fin k ↦ l.val < m₁).card = m₁ := by
    refine (Finset.card_bij (t := Finset.range m₁) (fun (l : Fin k) _ ↦ l.val) (fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_range.mpr hl) (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ?_)).trans
      (Finset.card_range m₁)
    have ha' : a < m₁ := Finset.mem_range.mp ha
    exact ⟨⟨a, by omega⟩, by simp [ha'], rfl⟩
  have hcard2 : (Finset.univ.filter fun l : Fin k ↦ ¬ l.val < m₁).card = m₂ := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun l : Fin k ↦ l.val < m₁)
    rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot; omega
  have hprod :
      ∏ l : Fin k, ‖2 * (Real.pi : ℂ) * I * ∑ i : Fin 2, (![n₁, n₂] i : ℂ) * (v l i : ℂ)‖ =
        (2 * Real.pi) ^ (m₁ + m₂) * |(n₁ : ℝ)| ^ m₁ * |(n₂ : ℝ)| ^ m₂ := by
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard1, hcard2,
      mul_pow, mul_pow, pow_add]
    ring
  rwa [hprod] at hle

/-- Sharp sup-norm Fourier coefficient decay bound for `C⁴` functions on `𝕋²`
(`cor:decayFouriercoeff`). -/
theorem IsTorusC4.decay_sup (hf : IsTorusC4 f) (n₁ n₂ : ℤ) :
    (2 * Real.pi) ^ 4 * (max |(n₁ : ℝ)| |(n₂ : ℝ)|) ^ 4 * ‖torusFourierCoeff f n₁ n₂‖ ≤
      torusC4Norm f := by
  have h := TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le
    hf.contDiff_toUnitAddTorus2 (hf.derivBound_four.norm_iteratedFDeriv_le le_rfl) ![n₁, n₂]
  have hnorm : ‖(![n₁, n₂] : Fin 2 → ℤ)‖ = max |(n₁ : ℝ)| |(n₂ : ℝ)| := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; fin_cases i <;> simp [Int.norm_eq_abs]
    · exact max_le (by simpa [Int.norm_eq_abs] using norm_le_pi_norm (![n₁, n₂] : Fin 2 → ℤ) 0)
        (by simpa [Int.norm_eq_abs] using norm_le_pi_norm (![n₁, n₂] : Fin 2 → ℤ) 1)
  rwa [hnorm, mul_pow] at h

/-- Zero-mode Fourier coefficient bound `‖a_(0,0)‖ ≤ ‖f‖_{C⁴}`. -/
theorem IsTorusC4.norm_torusFourierCoeff_zero_zero_le (hf : IsTorusC4 f) :
    ‖torusFourierCoeff f 0 0‖ ≤ torusC4Norm f := by
  simpa using hf.decay_multiIndex 0 0 (m₁ := 0) (m₂ := 0) (by decide)

/-- Axis Fourier coefficient bound `‖a_(0,n₂)‖ ≤ ‖f‖_{C⁴} / ((2π)^4 n₂^4)` for `n₂ ≠ 0`. -/
theorem IsTorusC4.norm_torusFourierCoeff_zero_right_le (hf : IsTorusC4 f) {n₂ : ℤ} (hn₂ : n₂ ≠ 0) :
    ‖torusFourierCoeff f 0 n₂‖ ≤ torusC4Norm f / ((2 * Real.pi) ^ 4 * (n₂ : ℝ) ^ 4) := by
  have h := hf.decay_multiIndex 0 n₂ (m₁ := 0) (m₂ := 4) (by decide)
  have hne : (n₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₂
  rw [le_div_iff₀ (by positivity)]
  have habs : |(n₂ : ℝ)| ^ 4 = (n₂ : ℝ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  simpa [habs, mul_comm, mul_left_comm, mul_assoc] using h

/-- Axis Fourier coefficient bound `‖a_(n₁,0)‖ ≤ ‖f‖_{C⁴} / ((2π)^4 n₁^4)` for `n₁ ≠ 0`. -/
theorem IsTorusC4.norm_torusFourierCoeff_left_zero_le (hf : IsTorusC4 f) {n₁ : ℤ} (hn₁ : n₁ ≠ 0) :
    ‖torusFourierCoeff f n₁ 0‖ ≤ torusC4Norm f / ((2 * Real.pi) ^ 4 * (n₁ : ℝ) ^ 4) := by
  have h := hf.decay_multiIndex n₁ 0 (m₁ := 4) (m₂ := 0) (by decide)
  have hne : (n₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₁
  rw [le_div_iff₀ (by positivity)]
  have habs : |(n₁ : ℝ)| ^ 4 = (n₁ : ℝ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  simpa [habs, mul_comm, mul_left_comm, mul_assoc] using h

/-- Mixed Fourier coefficient bound `‖a_(n₁,n₂)‖ ≤ ‖f‖_{C⁴} / ((2π)^4 n₁^2 n₂^2)` for
`n₁ ≠ 0` and `n₂ ≠ 0`. -/
theorem IsTorusC4.norm_torusFourierCoeff_ne_zero_le (hf : IsTorusC4 f) {n₁ n₂ : ℤ} (hn₁ : n₁ ≠ 0)
    (hn₂ : n₂ ≠ 0) :
    ‖torusFourierCoeff f n₁ n₂‖ ≤
      torusC4Norm f / ((2 * Real.pi) ^ 4 * (n₁ : ℝ) ^ 2 * (n₂ : ℝ) ^ 2) := by
  have h := hf.decay_multiIndex n₁ n₂ (m₁ := 2) (m₂ := 2) (by decide)
  have h1 : (n₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₁
  have h2 : (n₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₂
  rw [le_div_iff₀ (by positivity)]
  simpa [sq_abs, mul_comm, mul_left_comm, mul_assoc] using h

private def prodIntEquivFin2 : ℤ × ℤ ≃ (Fin 2 → ℤ) where
  toFun p := ![p.1, p.2]
  invFun n := (n 0, n 1)
  left_inv _ := rfl
  right_inv n := by ext i; fin_cases i <;> rfl

/-- Absolute summability of the Fourier coefficients of a `C⁴` function on `𝕋²`. -/
theorem IsTorusC4.summable_norm_torusFourierCoeff (hf : IsTorusC4 f) :
    Summable fun p : ℤ × ℤ ↦ ‖torusFourierCoeff f p.1 p.2‖ :=
  prodIntEquivFin2.summable_iff.mpr <|
    TauCeti.UnitAddTorus.summable_norm_mFourierCoeff (show Fintype.card (Fin 2) < 4 by decide)
      hf.contDiff_toUnitAddTorus2

/-- A `C⁴` function on `𝕋²` induces a continuous complex-valued map on `UnitAddTorus (Fin 2)`. -/
theorem IsTorusC4.continuous_toUnitAddTorus2 (hf : IsTorusC4 f) : Continuous (toUnitAddTorus2 f) :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.mpr
    hf.contDiff_toUnitAddTorus2.continuous

/-- Uniform convergence of the Fourier series of a `C⁴` function on `𝕋²` in
`C(UnitAddTorus (Fin 2), ℂ)` (`cor:decayFouriercoeff`). -/
theorem IsTorusC4.hasSum_torusFourierSeries_uniform (hf : IsTorusC4 f) :
    HasSum (fun p : ℤ × ℤ ↦ torusFourierCoeff f p.1 p.2 • mFourier ![p.1, p.2])
      (⟨toUnitAddTorus2 f, hf.continuous_toUnitAddTorus2⟩ : C(UnitAddTorus (Fin 2), ℂ)) :=
  prodIntEquivFin2.hasSum_iff.mpr <|
    TauCeti.UnitAddTorus.hasSum_mFourier_series_of_contDiff
      (f := ⟨toUnitAddTorus2 f, hf.continuous_toUnitAddTorus2⟩)
      (show Fintype.card (Fin 2) < 4 by decide) hf.contDiff_toUnitAddTorus2

/-- Pointwise Fourier series convergence for a `C⁴` function on `𝕋²` (`cor:decayFouriercoeff`). -/
theorem IsTorusC4.hasSum_torusFourierSeries (hf : IsTorusC4 f) (x₁ x₂ : UnitAddCircle) :
    HasSum (fun p : ℤ × ℤ ↦ torusFourierCoeff f p.1 p.2 * fourier p.1 x₁ * fourier p.2 x₂)
      (f (x₁, x₂) : ℂ) := by
  have h := (ContinuousMap.evalCLM ℂ (![x₁, x₂] : UnitAddTorus (Fin 2))).hasSum
    hf.hasSum_torusFourierSeries_uniform
  refine h.congr_fun fun p ↦ ?_
  change torusFourierCoeff f p.1 p.2 * fourier p.1 x₁ * fourier p.2 x₂ =
    torusFourierCoeff f p.1 p.2 • mFourier ![p.1, p.2] ![x₁, x₂]
  rw [smul_eq_mul, mul_assoc]; congr 1; simp [mFourier, Fin.prod_univ_two]

end FourierDecay

/-! ## Section 2: Bad Sets, Hoeffding's Inequality, and Real Trigonometric Modes -/

section BadSets

variable {V : Type*}

/-- Configurations `x : V → UnitAddCircle` whose empirical average of `φ` over `S` deviates from
`∫ y, φ y ∂m` by strictly more than `ε`. -/
noncomputable def badSet (S : Finset V) (m : Measure UnitAddCircle) (ε : ℝ)
    (φ : UnitAddCircle → ℝ) : Set (V → UnitAddCircle) :=
  {x | ε < |(S.card : ℝ)⁻¹ * ∑ j ∈ S, φ (x j) - ∫ y, φ y ∂m|}

theorem badSet_def (S : Finset V) (m : Measure UnitAddCircle) (ε : ℝ) (φ : UnitAddCircle → ℝ) :
    badSet S m ε φ = {x | ε < |(S.card : ℝ)⁻¹ * ∑ j ∈ S, φ (x j) - ∫ y, φ y ∂m|} := by rfl

@[simp, grind =]
theorem mem_badSet {S : Finset V} {m : Measure UnitAddCircle} {ε : ℝ} {φ : UnitAddCircle → ℝ}
    {x : V → UnitAddCircle} :
    x ∈ badSet S m ε φ ↔ ε < |(S.card : ℝ)⁻¹ * ∑ j ∈ S, φ (x j) - ∫ y, φ y ∂m| := Iff.rfl

/-- Exponential product-measure upper bound for the bad set via Hoeffding's inequality
(`prop:sizebadset`). -/
theorem measureReal_badSet_le [Fintype V] {S : Finset V} (hS : S.Nonempty)
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m] (φ : C(UnitAddCircle, ℝ))
    (hφ : 0 < ‖φ‖) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : V ↦ m).real (badSet S m ε φ) ≤
      2 * Real.exp (-(S.card : ℝ) * 2⁻¹ * ‖φ‖⁻¹ ^ 2 * ε ^ 2) := by
  let P : Measure (V → UnitAddCircle) := Measure.pi fun _ : V ↦ m
  let μφ : ℝ := ∫ y, φ y ∂m
  let X : V → (V → UnitAddCircle) → ℝ := fun j x ↦ φ (x j) - μφ
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hindep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : V ↦ m) (X := fun _ y ↦ φ y - μφ)
      fun _ ↦ ((φ.continuous.sub continuous_const).measurable).aemeasurable
  have hsubG : ∀ j ∈ S, ProbabilityTheory.HasSubgaussianMGF (X j) (‖φ‖₊ ^ 2) P := fun j _ ↦ by
    have hmean : ∫ x : V → UnitAddCircle, φ (x j) ∂P = μφ :=
      MeasureTheory.integral_comp_eval (μ := fun _ : V ↦ m) φ.continuous.aestronglyMeasurable
    have hmem : ∀ᵐ x ∂P, φ (x j) ∈ Set.Icc (-‖φ‖) ‖φ‖ := ae_of_all P fun x ↦ by
      rw [Set.mem_Icc, ← abs_le]; simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm (x j)
    have hmeas : AEMeasurable (fun x : V → UnitAddCircle ↦ φ (x j)) P :=
      (φ.continuous.comp (continuous_apply j)).measurable.aemeasurable
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hmeas hmem
    have hc : (‖‖φ‖ - -‖φ‖‖₊ / 2) ^ 2 = ‖φ‖₊ ^ 2 := by
      ext
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
        sub_neg_eq_add]
      rw [← two_mul, abs_of_nonneg (by positivity), mul_div_cancel_left₀ _ two_ne_zero]
    rwa [hmean, hc] at hsg
  have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hindep hsubG
  have htail₁ := hsum.measure_ge_le (ε := (S.card : ℝ) * ε) (mul_nonneg hSpos.le hε)
  have htail₂ := hsum.neg.measure_ge_le (ε := (S.card : ℝ) * ε) (mul_nonneg hSpos.le hε)
  have hexp : -((S.card : ℝ) * ε) ^ 2 / (2 * (↑(∑ _j ∈ S, ‖φ‖₊ ^ 2) : ℝ)) =
      -(S.card : ℝ) * 2⁻¹ * ‖φ‖⁻¹ ^ 2 * ε ^ 2 := by
    have hS0 : (S.card : ℝ) ≠ 0 := hSpos.ne'
    have hφ0 : ‖φ‖ ≠ 0 := hφ.ne'
    simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
      coe_nnNorm]
    field_simp
  rw [hexp] at htail₁ htail₂
  have hsub : badSet S m ε φ ⊆
      {x | (S.card : ℝ) * ε ≤ ∑ j ∈ S, X j x} ∪ {x | (S.card : ℝ) * ε ≤ -(∑ j ∈ S, X j x)} := by
    intro x hx
    rw [mem_badSet] at hx
    have havg : (S.card : ℝ)⁻¹ * ∑ j ∈ S, φ (x j) - μφ = (S.card : ℝ)⁻¹ * ∑ j ∈ S, X j x := by
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hSpos.ne']
    rw [havg, abs_mul, abs_of_pos (inv_pos.mpr hSpos), inv_mul_eq_div, lt_div_iff₀' hSpos] at hx
    exact le_abs.mp hx.le
  calc P.real (badSet S m ε φ)
      ≤ P.real ({x | (S.card : ℝ) * ε ≤ ∑ j ∈ S, X j x} ∪
          {x | (S.card : ℝ) * ε ≤ -(∑ j ∈ S, X j x)}) := measureReal_mono hsub
    _ ≤ P.real {x | (S.card : ℝ) * ε ≤ ∑ j ∈ S, X j x} +
          P.real {x | (S.card : ℝ) * ε ≤ -(∑ j ∈ S, X j x)} := measureReal_union_le _ _
    _ ≤ Real.exp (-(S.card : ℝ) * 2⁻¹ * ‖φ‖⁻¹ ^ 2 * ε ^ 2) +
          Real.exp (-(S.card : ℝ) * 2⁻¹ * ‖φ‖⁻¹ ^ 2 * ε ^ 2) := add_le_add htail₁ htail₂
    _ = 2 * Real.exp (-(S.card : ℝ) * 2⁻¹ * ‖φ‖⁻¹ ^ 2 * ε ^ 2) := by ring

/-- Asymptotic upper visit frequency to a bad set along any `m^{\otimes V}`-typical orbit
(`lemma:RDSvisitfreq`). -/
theorem limsup_visitFreq_badSet_le [Fintype V] {S : Finset V} (hS : S.Nonempty)
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m] (φ : C(UnitAddCircle, ℝ))
    (hφ : 0 < ‖φ‖) {ε : ℝ} (hε : 0 < ε) {u : ℕ → V → UnitAddCircle}
    (hu : ∀ f : C(V → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (u t)) atTop
        (𝓝 (∫ x, f x ∂(Measure.pi fun _ : V ↦ m)))) :
    limsup (fun T ↦ visitFreq (badSet S m ε φ) u T) atTop ≤
      2 * Real.exp (-(S.card : ℝ) * 2⁻¹ * ‖φ‖⁻¹ ^ 2 * ε ^ 2) := by
  let P : Measure (V → UnitAddCircle) := Measure.pi fun _ : V ↦ m
  let g : (V → UnitAddCircle) → ℝ := fun x ↦ |(S.card : ℝ)⁻¹ * ∑ j ∈ S, φ (x j) - ∫ y, φ y ∂m|
  have hg_cont : Continuous g := by fun_prop
  have hstep : ∀ ε' ∈ Set.Ioo (0 : ℝ) ε,
      limsup (fun T ↦ visitFreq (badSet S m ε φ) u T) atTop ≤
        2 * Real.exp (-(S.card : ℝ) * 2⁻¹ * ‖φ‖⁻¹ ^ 2 * ε' ^ 2) := fun ε' hε' ↦ by
    have hdiff : 0 < ε - ε' := sub_pos.mpr hε'.2
    let ψ : C(V → UnitAddCircle, ℝ) :=
      ⟨fun x ↦ min 1 (max 0 ((g x - ε') / (ε - ε'))), by fun_prop⟩
    have hlow : ∀ x, (badSet S m ε φ).indicator (fun _ ↦ (1 : ℝ)) x ≤ ψ x := fun x ↦ by
      by_cases hx : x ∈ badSet S m ε φ
      · have hx' : ε < g x := mem_badSet.mp hx
        have hgt : 1 ≤ (g x - ε') / (ε - ε') := (one_le_div hdiff).mpr (by linarith)
        simp [hx, ψ, min_eq_left (le_max_of_le_right hgt)]
      · simp [hx, ψ]
    have hhigh : ∀ x, ψ x ≤ (badSet S m ε' φ).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ badSet S m ε' φ
      · simp [hx, ψ]
      · have hle : g x ≤ ε' := not_lt.mp (by simpa [mem_badSet] using hx)
        have hnp : (g x - ε') / (ε - ε') ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hdiff.le
        simp [hx, ψ, max_eq_left hnp]
    have hfreq : ∀ T : ℕ, visitFreq (badSet S m ε φ) u T ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ψ (u t) := fun T ↦ by
      rw [visitFreq_def]; gcongr with t; exact hlow (u t)
    have htend := hu ψ
    have hlim : limsup (fun T ↦ visitFreq (badSet S m ε φ) u T) atTop ≤ ∫ x, ψ x ∂P := by
      have hle := limsup_le_limsup (Eventually.of_forall hfreq)
        (isCoboundedUnder_le_of_le atTop (visitFreq_nonneg _ u)) htend.isBoundedUnder_le
      rwa [htend.limsup_eq] at hle
    have hmeas : MeasurableSet (badSet S m ε' φ) :=
      (isOpen_lt continuous_const hg_cont).measurableSet
    have hint_le : ∫ x, ψ x ∂P ≤ P.real (badSet S m ε' φ) :=
      (integral_mono (ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((integrable_const (1 : ℝ)).indicator hmeas) hhigh).trans_eq (integral_indicator_one hmeas)
    exact hlim.trans <| hint_le.trans <| measureReal_badSet_le hS φ hφ hε'.1.le
  have hcont : Continuous fun r : ℝ ↦ 2 * Real.exp (-(S.card : ℝ) * 2⁻¹ * ‖φ‖⁻¹ ^ 2 * r ^ 2) := by
    fun_prop
  exact ge_of_tendsto ((hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsLT hε) hstep)

/-- Continuous real cosine observable `u ↦ (fourier (k : ℤ) u).re = cos (2π k u)` on `𝕋`. -/
noncomputable def fourierCos (k : ℕ) : C(UnitAddCircle, ℝ) :=
  ⟨fun u ↦ (fourier (k : ℤ) u).re, by fun_prop⟩

/-- Continuous real sine observable `u ↦ (fourier (k : ℤ) u).im = sin (2π k u)` on `𝕋`. -/
noncomputable def fourierSin (k : ℕ) : C(UnitAddCircle, ℝ) :=
  ⟨fun u ↦ (fourier (k : ℤ) u).im, by fun_prop⟩

theorem fourierCos_def (k : ℕ) :
    fourierCos k = ⟨fun u ↦ (fourier (k : ℤ) u).re, by fun_prop⟩ := by rfl

theorem fourierSin_def (k : ℕ) :
    fourierSin k = ⟨fun u ↦ (fourier (k : ℤ) u).im, by fun_prop⟩ := by rfl

@[simp, grind =]
theorem fourierCos_apply (k : ℕ) (u : UnitAddCircle) :
    fourierCos k u = (fourier (k : ℤ) u).re := by rfl

@[simp, grind =]
theorem fourierSin_apply (k : ℕ) (u : UnitAddCircle) :
    fourierSin k u = (fourier (k : ℤ) u).im := by rfl

theorem norm_fourierCos_eq_one (k : ℕ) : ‖fourierCos k‖ = 1 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ zero_le_one]
    exact fun y ↦ (Complex.abs_re_le_norm _).trans_eq
      (by rw [fourier_apply]; exact Circle.norm_coe _)
  · simpa [fourierCos, fourier_eval_zero] using (fourierCos k).norm_coe_le_norm 0

theorem norm_fourierSin_eq_one {k : ℕ} (hk : 1 ≤ k) : ‖fourierSin k‖ = 1 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ zero_le_one]
    exact fun y ↦ (Complex.abs_im_le_norm _).trans_eq
      (by rw [fourier_apply]; exact Circle.norm_coe _)
  · let y₀ : UnitAddCircle := (((4 * (k : ℝ))⁻¹ : ℝ) : UnitAddCircle)
    have hne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hval : fourierSin k y₀ = 1 := by
      rw [fourierSin_apply, fourier_coe_apply]
      have harg : 2 * (Real.pi : ℂ) * I * ((k : ℤ) : ℂ) * (((4 * (k : ℝ))⁻¹ : ℝ) : ℂ) /
          (1 : ℝ) = ((Real.pi / 2 : ℝ) : ℂ) * I := by
        push_cast; field_simp [hne]; ring
      rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
    simpa [hval] using (fourierSin k).norm_coe_le_norm y₀

end BadSets

/-! ## Section 3: Four-Contraction Circle Example -/

section Example12

/-- The real sine observable `x ↦ sin (2π x)` on `UnitAddCircle`, defined as `(fourier 1 x).im`. -/
noncomputable def circleSin (x : UnitAddCircle) : ℝ := (fourier 1 x).im

theorem circleSin_def (x : UnitAddCircle) : circleSin x = (fourier 1 x).im := by rfl

@[simp, grind =]
theorem circleSin_coe (t : ℝ) : circleSin (t : UnitAddCircle) = Real.sin (2 * Real.pi * t) := by
  rw [circleSin_def, fourier_coe_apply]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (t : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_im]

@[simp, grind =]
theorem circleSin_zero : circleSin 0 = 0 := by
  rw [circleSin_def, fourier_eval_zero, Complex.one_im]

@[simp, grind =]
theorem circleSin_neg (x : UnitAddCircle) : circleSin (-x) = -circleSin x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    change circleSin ((-t : ℝ) : UnitAddCircle) = -circleSin (t : UnitAddCircle)
    rw [circleSin_coe, circleSin_coe, mul_neg, Real.sin_neg]

@[fun_prop]
theorem continuous_circleSin : Continuous circleSin :=
  Complex.continuous_im.comp (fourier 1).continuous

@[fun_prop]
theorem measurable_circleSin : Measurable circleSin :=
  continuous_circleSin.measurable

theorem abs_circleSin_le_one (x : UnitAddCircle) : |circleSin x| ≤ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circleSin_coe]; exact Real.abs_sin_le_one _

theorem abs_circleSin_sub_le (x y : UnitAddCircle) :
    |circleSin x - circleSin y| ≤ 2 * Real.pi * dist x y := by
  obtain ⟨a, b, rfl, rfl, hdist⟩ := exists_coe_sub_abs_eq_dist x y
  rw [circleSin_coe, circleSin_coe, ← hdist]
  calc |Real.sin (2 * Real.pi * a) - Real.sin (2 * Real.pi * b)|
      ≤ |2 * Real.pi * a - 2 * Real.pi * b| := Real.abs_sin_sub_sin_le _ _
    _ = 2 * Real.pi * |a - b| := by rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]

theorem integral_circleSin_haarAddCircle :
    ∫ x : UnitAddCircle, circleSin x ∂AddCircle.haarAddCircle = 0 := by
  have hneg : ∀ x : UnitAddCircle, circleSin (x + ((2⁻¹ : ℝ) : UnitAddCircle)) = -circleSin x := by
    intro x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← QuotientAddGroup.mk_add, circleSin_coe, circleSin_coe,
      show 2 * Real.pi * (t + 2⁻¹) = 2 * Real.pi * t + Real.pi by ring, Real.sin_add_pi]
  have hshift := integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
    circleSin ((2⁻¹ : ℝ) : UnitAddCircle)
  simp_rw [hneg] at hshift; rw [integral_neg] at hshift; linarith

/-- Family of four circle contractions `f_ω : 𝕋 → 𝕋` (`ω ∈ Fin 4`) (`eq:f_omega`). -/
noncomputable def exampleContraction (ω : Fin 4) (x : UnitAddCircle) : UnitAddCircle :=
  ((dist x 0 / 2 + (ω : ℝ) / 4 : ℝ) : UnitAddCircle)

theorem exampleContraction_def (ω : Fin 4) (x : UnitAddCircle) :
    exampleContraction ω x = ((dist x 0 / 2 + (ω : ℝ) / 4 : ℝ) : UnitAddCircle) := by rfl

/-- Piecewise formula for `exampleContraction` on `[0, 1/2]`. -/
theorem exampleContraction_coe_of_mem_Icc_left (ω : Fin 4) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    exampleContraction ω (t : UnitAddCircle) = ((t / 2 + (ω : ℝ) / 4 : ℝ) : UnitAddCircle) := by
  rw [exampleContraction_def, dist_zero_right]
  have hnorm : ‖(t : UnitAddCircle)‖ = t := by
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
      (by rw [abs_one, abs_of_nonneg ht.1]; exact ht.2), abs_of_nonneg ht.1]
  rw [hnorm]

/-- Piecewise formula for `exampleContraction` on `[1/2, 1]`. -/
theorem exampleContraction_coe_of_mem_Icc_right (ω : Fin 4) {t : ℝ}
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) :
    exampleContraction ω (t : UnitAddCircle) =
      (((1 - t) / 2 + (ω : ℝ) / 4 : ℝ) : UnitAddCircle) := by
  rw [exampleContraction_def, dist_zero_right]
  have hcoe : (t : UnitAddCircle) = ((t - 1 : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, sub_zero]
  have hnorm : ‖(t : UnitAddCircle)‖ = 1 - t := by
    rw [hcoe, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
      (by rw [abs_one, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]),
      abs_of_nonpos (by linarith [ht.2])]; ring
  rw [hnorm]

/-- Uniform contraction of `exampleContraction ω` with rate `1 / 2`. -/
theorem dist_exampleContraction_le (ω : Fin 4) (x y : UnitAddCircle) :
    dist (exampleContraction ω x) (exampleContraction ω y) ≤ (1 / 2 : ℝ) * dist x y := by
  rw [exampleContraction_def, exampleContraction_def, dist_eq_norm, ← QuotientAddGroup.mk_sub,
    show (dist x 0 / 2 + (ω : ℝ) / 4) - (dist y 0 / 2 + (ω : ℝ) / 4) =
      (dist x 0 - dist y 0) / 2 by ring]
  calc ‖(((dist x 0 - dist y 0) / 2 : ℝ) : UnitAddCircle)‖
      ≤ |(dist x 0 - dist y 0) / 2| := by
        rw [UnitAddCircle.norm_eq]; simpa using round_le ((dist x 0 - dist y 0) / 2) 0
    _ = (1 / 2 : ℝ) * |dist x 0 - dist y 0| := by rw [abs_div, abs_two]; ring
    _ ≤ (1 / 2 : ℝ) * dist x y := mul_le_mul_of_nonneg_left (abs_dist_sub_le x y 0) (by positivity)

theorem lipschitzWith_exampleContraction (ω : Fin 4) :
    LipschitzWith (1 / 2 : ℝ≥0) (exampleContraction ω) :=
  LipschitzWith.of_dist_le_mul (by simpa using dist_exampleContraction_le ω)

theorem continuous_exampleContraction (ω : Fin 4) : Continuous (exampleContraction ω) :=
  (lipschitzWith_exampleContraction ω).continuous

/-- Exact Haar stationarity of the iid uniform iteration of the four circle contractions
`exampleContraction` (`eg:intro_star_dynamics`). -/
theorem exampleContraction_haar_stationary {g : UnitAddCircle → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) :
    (4 : ℝ)⁻¹ * ∑ ω : Fin 4, ∫ x, g (exampleContraction ω x) ∂AddCircle.haarAddCircle =
      ∫ x, g x ∂AddCircle.haarAddCircle := by
  let G : ℝ → ℝ := fun t ↦ g (t : UnitAddCircle)
  have hg_vol : Integrable g (volume : Measure UnitAddCircle) := by
    rwa [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hG_Ioc : IntegrableOn G (Set.Ioc 0 1) volume := by
    have hcomp := (UnitAddCircle.measurePreserving_mk 0).integrable_comp_of_integrable hg_vol
    simpa only [IntegrableOn, Function.comp_def, zero_add] using hcomp
  have hG_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable G volume a b :=
    fun a b ha hab hb ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr <|
      hG_Ioc.mono_set fun t ht ↦ ⟨lt_of_le_of_lt ha ht.1, ht.2.trans hb⟩
  have hsingle : ∀ ω : Fin 4,
      ∫ x, g (exampleContraction ω x) ∂AddCircle.haarAddCircle =
        4 * ∫ u in ((ω : ℝ) / 4)..(((ω : ℝ) + 1) / 4), G u := fun ω ↦ by
    have hω0 : (0 : ℝ) ≤ (ω : ℝ) / 4 := by positivity
    have hω1 : ((ω : ℝ) + 1) / 4 ≤ 1 := by
      have : (ω : ℝ) + 1 ≤ 4 := by exact_mod_cast ω.isLt
      linarith
    have hsub : IntervalIntegrable G volume ((ω : ℝ) / 4) (((ω : ℝ) + 1) / 4) :=
      hG_int _ _ hω0 (by linarith) hω1
    have hintL : IntervalIntegrable (fun t : ℝ ↦ g (exampleContraction ω (t : UnitAddCircle)))
        volume (0 : ℝ) (1 / 2) := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ G ((1 / 2 : ℝ) * t + (ω : ℝ) / 4))
          volume (0 : ℝ) (1 / 2) := by
        convert (hsub.comp_add_right ((ω : ℝ) / 4)).comp_mul_left (c := (1 / 2 : ℝ)) using 1 <;>
          ring
      refine h1.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      rw [exampleContraction_coe_of_mem_Icc_left ω ⟨ht.1.le, ht.2⟩]; dsimp only [G]; ring_nf
    have hintR : IntervalIntegrable (fun t : ℝ ↦ g (exampleContraction ω (t : UnitAddCircle)))
        volume (1 / 2 : ℝ) 1 := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ G ((-1 / 2 : ℝ) * t + (1 / 2 + (ω : ℝ) / 4)))
          volume (1 / 2 : ℝ) 1 := by
        have h2 := (hsub.comp_add_right (1 / 2 + (ω : ℝ) / 4)).comp_mul_left (c := (-1 / 2 : ℝ))
        convert h2.symm using 1 <;> ring
      refine h1.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      rw [exampleContraction_coe_of_mem_Icc_right ω ⟨ht.1.le, ht.2⟩]; dsimp only [G]; ring_nf
    have hL : ∫ t in (0 : ℝ)..(1 / 2), g (exampleContraction ω (t : UnitAddCircle)) =
        2 * ∫ u in ((ω : ℝ) / 4)..(((ω : ℝ) + 1) / 4), G u := by
      have hc : ∫ t in (0 : ℝ)..(1 / 2), g (exampleContraction ω (t : UnitAddCircle)) =
          ∫ t in (0 : ℝ)..(1 / 2), G ((1 / 2 : ℝ) * t + (ω : ℝ) / 4) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
          rw [exampleContraction_coe_of_mem_Icc_left ω ht]; dsimp only [G]; ring_nf
      rw [hc, intervalIntegral.integral_comp_mul_add G (by norm_num : (1 / 2 : ℝ) ≠ 0) _]
      simp only [smul_eq_mul]; norm_num; congr 2; ring
    have hR : ∫ t in (1 / 2 : ℝ)..(1 : ℝ), g (exampleContraction ω (t : UnitAddCircle)) =
        2 * ∫ u in ((ω : ℝ) / 4)..(((ω : ℝ) + 1) / 4), G u := by
      have hc : ∫ t in (1 / 2 : ℝ)..(1 : ℝ), g (exampleContraction ω (t : UnitAddCircle)) =
          ∫ t in (1 / 2 : ℝ)..(1 : ℝ), G ((-1 / 2 : ℝ) * t + (1 / 2 + (ω : ℝ) / 4)) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
          rw [exampleContraction_coe_of_mem_Icc_right ω ht]; dsimp only [G]; ring_nf
      rw [hc, intervalIntegral.integral_comp_mul_add G (by norm_num : (-1 / 2 : ℝ) ≠ 0) _,
        intervalIntegral.integral_symm]
      simp only [smul_eq_mul]
      have hbd : ∫ u in ((-1 / 2 : ℝ) * 1 + (1 / 2 + (ω : ℝ) / 4))..
            ((-1 / 2 : ℝ) * (1 / 2) + (1 / 2 + (ω : ℝ) / 4)), G u =
          ∫ u in ((ω : ℝ) / 4)..(((ω : ℝ) + 1) / 4), G u := by congr 1 <;> ring
      rw [hbd]; norm_num
    have h1 : ∫ x, g (exampleContraction ω x) ∂AddCircle.haarAddCircle =
        ∫ t in (0 : ℝ)..(1 : ℝ), g (exampleContraction ω (t : UnitAddCircle)) := by
      rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
        ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hL, hR]; ring
  simp_rw [hsingle, ← Finset.mul_sum, ← mul_assoc]; norm_num
  rw [Fin.sum_univ_four]; simp only [Fin.coe_ofNat_eq_mod]; norm_num
  have h01 := intervalIntegral.integral_add_adjacent_intervals
    (hG_int 0 (1 / 4) (by norm_num) (by norm_num) (by norm_num))
    (hG_int (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
  have h02 := intervalIntegral.integral_add_adjacent_intervals
    (hG_int 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hG_int (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num))
  have h03 := intervalIntegral.integral_add_adjacent_intervals
    (hG_int 0 (3 / 4) (by norm_num) (by norm_num) (by norm_num))
    (hG_int (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num))
  have htot : ∫ u in (0 : ℝ)..(1 : ℝ), G u = ∫ x, g x ∂AddCircle.haarAddCircle := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  linarith

/-- Family of four pairwise coupling functions `h_ω(x, y) = sin 2πy - sin 2πx - ω / (18/5)`
(`ω ∈ Fin 4`) (`eq:h_omega`). -/
noncomputable def exampleCoupling (ω : Fin 4) (x y : UnitAddCircle) : ℝ :=
  circleSin y - circleSin x - (ω : ℝ) / (18 / 5)

theorem exampleCoupling_def (ω : Fin 4) (x y : UnitAddCircle) :
    exampleCoupling ω x y = circleSin y - circleSin x - (ω : ℝ) / (18 / 5) := by rfl

/-- Uniform sup-norm bound `|exampleCoupling ω x y| ≤ 17 / 6`. -/
theorem abs_exampleCoupling_le (ω : Fin 4) (x y : UnitAddCircle) :
    |exampleCoupling ω x y| ≤ 17 / 6 := by
  rw [exampleCoupling_def]
  have hω : (ω : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ ω.isLt
  have h3 : |(ω : ℝ) / (18 / 5)| ≤ 5 / 6 := by rw [abs_of_nonneg (by positivity)]; linarith
  calc |circleSin y - circleSin x - (ω : ℝ) / (18 / 5)|
      ≤ (|circleSin y| + |circleSin x|) + |(ω : ℝ) / (18 / 5)| :=
        (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ (1 + 1) + 5 / 6 := by linarith [abs_circleSin_le_one y, abs_circleSin_le_one x]
    _ = 17 / 6 := by norm_num

/-- Lipschitz bound in the second argument for `exampleCoupling`. -/
theorem abs_exampleCoupling_sub_le (ω : Fin 4) (x y₁ y₂ : UnitAddCircle) :
    |exampleCoupling ω x y₁ - exampleCoupling ω x y₂| ≤ 2 * Real.pi * dist y₁ y₂ := by
  have h : exampleCoupling ω x y₁ - exampleCoupling ω x y₂ = circleSin y₁ - circleSin y₂ := by
    simp only [exampleCoupling_def]; ring
  exact h ▸ abs_circleSin_sub_le y₁ y₂

/-- Haar space average of `exampleCoupling ω x ·` on `UnitAddCircle`. -/
theorem integral_exampleCoupling_haarAddCircle (ω : Fin 4) (x : UnitAddCircle) :
    ∫ y : UnitAddCircle, exampleCoupling ω x y ∂AddCircle.haarAddCircle =
      -circleSin x - (ω : ℝ) / (18 / 5) := by
  simp_rw [exampleCoupling_def]
  have hint : Integrable circleSin AddCircle.haarAddCircle :=
    continuous_circleSin.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint1 : Integrable (fun y : UnitAddCircle ↦ circleSin y - circleSin x)
      AddCircle.haarAddCircle := hint.sub (integrable_const _)
  rw [integral_sub hint1 (integrable_const _), integral_sub hint (integrable_const _),
    integral_circleSin_haarAddCircle, integral_const, integral_const]
  simp

/-- Each `exampleCoupling ω` is `C⁴` on `𝕋²` (positive nontrivial witness for `IsTorusC4`). -/
theorem isTorusC4_exampleCoupling (ω : Fin 4) :
    IsTorusC4 fun p : UnitAddCircle × UnitAddCircle ↦ exampleCoupling ω p.1 p.2 := by
  rw [isTorusC4_iff]
  have hlift : torusLift (fun p ↦ exampleCoupling ω p.1 p.2) =
      fun x : Fin 2 → ℝ ↦ Real.sin (2 * Real.pi * x 1) - Real.sin (2 * Real.pi * x 0) -
        (ω : ℝ) / (18 / 5) := by ext x; simp [torusLift_apply, exampleCoupling_def]
  rw [hlift]
  have h0 : ContDiff ℝ 4 fun x : Fin 2 → ℝ ↦ x 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have h1 : ContDiff ℝ 4 fun x : Fin 2 → ℝ ↦ x 1 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  exact (((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul h1)).sub
    ((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul h0))).sub contDiff_const

/-- Negative nontrivial witness for `IsTorusC4`: `p ↦ dist p.1 0` is not `C⁴` on `𝕋²`. -/
theorem exists_not_isTorusC4 : ∃ f : UnitAddCircle × UnitAddCircle → ℝ, ¬ IsTorusC4 f := by
  refine ⟨fun p ↦ dist p.1 0, fun hf ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ torusLift (fun p ↦ dist p.1 0) ![t, 0]) 0 := by
    have hγ : DifferentiableAt ℝ (fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) 0 := by
      have heq : (fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) = fun t ↦ t • Pi.single 0 (1 : ℝ) := by
        ext t i; fin_cases i <;> simp
      rw [heq]; exact differentiableAt_id.smul_const _
    exact ((hf.differentiable (by decide)) ![0, 0]).comp 0 hγ
  have heq : (fun t : ℝ ↦ torusLift (fun p ↦ dist p.1 0) ![t, 0]) =ᶠ[𝓝 0] abs := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    simp only [torusLift_apply, Matrix.cons_val_zero, dist_zero_right]
    exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using ht.le)
  exact not_differentiableAt_abs_zero (hdiff.congr_of_eventuallyEq heq.symm)

end Example12

end Papers.arxiv_2408_11178
