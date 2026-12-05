module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On the spectrum of
   $2\times 2$ Dirac operator with degenerate boundary conditions", arXiv:2402.10606,
   https://arxiv.org/abs/2402.10606. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10606.CharacteristicSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Main Spectral Coincidence Theorem and Degenerate Boundary Examples

Proves the reflection symmetry of the fundamental matrix $E(x, \lambda)$ under condition `(5)`
($p(\pi - x) = -p(x)$, $q(\pi - x) = q(x)$), derives the boundary relations `(13)`, reduces the
characteristic determinant $\Delta(\lambda)$ to $J_{12} + J_{34}$ under condition `(4)`,
establishes **Theorem 1** ($\sigma(\mathbb{L}) = \sigma(\mathbb{L}_0)$), and formalizes
**Remark 1** (matrices `(14)` and Cauchy boundary conditions at $b = 0$) and **Remark 2**
(matrix $\tilde{A}$ in `(15)`, $\tilde{\Delta}(\lambda) = s_1(\pi, \lambda) - s_2(\pi, \lambda)
\equiv 0$), together with non-vacuity witnesses and a counterexample + repair for the sign/column
erratum in `main.tex:229,231`.

## Main declarations

* `Papers.arxiv_2402_10606.IsSymmetricPotential`,
  `Papers.arxiv_2402_10606.IsSatisfyingCond4`: hypotheses `(5)` and `(4)` of Theorem 1.
* `Papers.arxiv_2402_10606.diracFundMatrix_reflect`,
  `Papers.arxiv_2402_10606.diracFundMatrix_boundary_reflect`: reflection symmetry of
  $E(x, \lambda)$ across $\pi/2$ and boundary identities `(13)`.
* `Papers.arxiv_2402_10606.charDet_eq_J0_of_cond4`: polynomial reduction
  $\Delta(\lambda) = J_{12} + J_{34}$.
* `Papers.arxiv_2402_10606.spectrum_diracOp_eq_unperturbed`: **Theorem 1**, proving
  $\sigma(\mathbb{L}) = \sigma(\mathbb{L}_0)$.
* `Papers.arxiv_2402_10606.remark1MatA`, `Papers.arxiv_2402_10606.remark1MatB`,
  `Papers.arxiv_2402_10606.remark2Mat`: boundary matrices `(14)` and `(15)` of Remarks 1 and 2.
* `Papers.arxiv_2402_10606.erratum_false_reflection_counterexample`: genuine-carrier
  counterexample to $e_{21}(t, \lambda) = e_{21}(\pi - t, \lambda)$ at `main.tex:231`.

## Source correspondence

* `main.tex` (`arXiv:2402.10606`), Section 2:
  Theorem 1 (`main.tex:152-160`), proof (`main.tex:162-309`), Remark 1 (`main.tex:315-330`),
  Remark 2 (`main.tex:331-357`).

## Formalization Notes

In `main.tex:229,231` (`arXiv:2402.10606`), after deriving system `(12)` for
$z_1(t, \lambda) = e_{21}(\pi - t, \lambda)$ and $z_2(t, \lambda) = e_{11}(\pi - t, \lambda)$,
the initial condition $(z_1(\pi/2, \lambda), z_2(\pi/2, \lambda)) = (0, 1)$ identifies $(z_1, z_2)$
with the second column $(e_{12}, e_{22})$ of $E(t, \lambda)$ rather than with $(e_{21}, e_{22})$.
Accordingly, `main.tex:229,231` has a typographical slip writing
$z_1(t, \lambda) = e_{21}(t, \lambda)$ and $e_{21}(t, \lambda) = e_{21}(\pi - t, \lambda)$
(counterexample in `erratum_false_reflection_counterexample`), whereas the corrected identities
$z_1(t, \lambda) = e_{12}(t, \lambda)$, $e_{22}(t, \lambda) = e_{11}(\pi - t, \lambda)$, and
$e_{12}(t, \lambda) = e_{21}(\pi - t, \lambda)$ (`diracFundMatrix_reflect`) still yield `(13)`.
-/

public section

namespace Papers.arxiv_2402_10606

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Hypotheses `(4)` and `(5)` of Theorem 1 -/

/-- Potential symmetry condition `(5)` (`main.tex:157-159`): $p(\pi - x) = -p(x)$ and
$q(\pi - x) = q(x)$ on $[0, \pi]$. -/
@[expose] def IsSymmetricPotential (p q : ℝ → ℂ) : Prop :=
  ∀ x ∈ Icc 0 Real.pi, p (Real.pi - x) = -p x ∧ q (Real.pi - x) = q x

theorem isSymmetricPotential_def (p q : ℝ → ℂ) :
    IsSymmetricPotential p q =
      (∀ x ∈ Icc 0 Real.pi, p (Real.pi - x) = -p x ∧ q (Real.pi - x) = q x) := rfl

theorem isSymmetricPotential_iff (p q : ℝ → ℂ) :
    IsSymmetricPotential p q ↔
      ∀ x ∈ Icc 0 Real.pi, p (Real.pi - x) = -p x ∧ q (Real.pi - x) = q x := Iff.rfl

theorem isSymmetricPotential_zero : IsSymmetricPotential 0 0 := fun _ _ ↦ by
  simp only [Pi.zero_apply, neg_zero, and_self]

/-- Boundary minor condition `(4)` (`main.tex:153-155`): $J_{14} = J_{23} = J_{13} + J_{24} = 0$. -/
@[expose] def IsSatisfyingCond4 (A : Matrix (Fin 2) (Fin 4) ℂ) : Prop :=
  boundaryMinor A 0 3 = 0 ∧ boundaryMinor A 1 2 = 0 ∧
    boundaryMinor A 0 2 + boundaryMinor A 1 3 = 0

theorem isSatisfyingCond4_def (A : Matrix (Fin 2) (Fin 4) ℂ) :
    IsSatisfyingCond4 A =
      (boundaryMinor A 0 3 = 0 ∧ boundaryMinor A 1 2 = 0 ∧
        boundaryMinor A 0 2 + boundaryMinor A 1 3 = 0) := rfl

theorem isSatisfyingCond4_iff (A : Matrix (Fin 2) (Fin 4) ℂ) :
    IsSatisfyingCond4 A ↔
      boundaryMinor A 0 3 = 0 ∧ boundaryMinor A 1 2 = 0 ∧
        boundaryMinor A 0 2 + boundaryMinor A 1 3 = 0 := Iff.rfl

theorem IsSatisfyingCond4.isDegenerateBC {A : Matrix (Fin 2) (Fin 4) ℂ} (h : IsSatisfyingCond4 A) :
    IsDegenerateBC A :=
  isDegenerateBC_of_minor_cond h.1 h.2.1 h.2.2

/-! ### 2. Reflection symmetry of $E(x, \lambda)$ and boundary relations `(13)` -/

private lemma isW11OnIcc_reflect {y : ℝ → ℂ} (hy : IsW11OnIcc y) :
    IsW11OnIcc (fun t ↦ y (Real.pi - t)) := by
  have hi0 : IntervalIntegrable (fun s ↦ deriv y (Real.pi - s)) volume 0 Real.pi := by
    have hcomp := hy.intervalIntegrable_deriv.comp_sub_left Real.pi
    simpa only [sub_zero, sub_self] using hcomp.symm
  have hi : IntervalIntegrable (fun s ↦ -deriv y (Real.pi - s)) volume 0 Real.pi := hi0.neg
  have hac : AbsolutelyContinuousOnInterval
      (fun t ↦ y Real.pi + ∫ s in 0..t, (-deriv y (Real.pi - s))) 0 Real.pi :=
    ((LipschitzWith.const (y Real.pi)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hi.absolutelyContinuousOnInterval_intervalIntegral'
        (uIcc_of_le Real.pi_pos.le ▸ left_mem_Icc.mpr Real.pi_pos.le))
  refine hac.congr fun t ht ↦ ?_
  rw [uIcc_of_le Real.pi_pos.le] at ht
  have ht' : Real.pi - t ∈ Icc 0 Real.pi := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hpi : Real.pi ∈ Icc 0 Real.pi := right_mem_Icc.mpr Real.pi_pos.le
  have hsub := hy.integral_deriv_eq_sub ht' hpi
  have hcomp : ∫ s in 0..t, deriv y (Real.pi - s) = ∫ s in (Real.pi - t)..Real.pi, deriv y s := by
    simpa only [sub_zero] using
      (intervalIntegral.integral_comp_sub_left (f := deriv y) (a := 0) (b := t) (d := Real.pi))
  dsimp only
  rw [intervalIntegral.integral_neg (f := fun s ↦ deriv y (Real.pi - s)), hcomp, hsub]
  ring

/-- Reflection symmetry of the fundamental matrix $E(x, \lambda)$ across $x = \pi/2$ under
potential symmetry `(5)`: $e_{11}(\pi - t, \lambda) = e_{22}(t, \lambda)$ and
$e_{21}(\pi - t, \lambda) = e_{12}(t, \lambda)$ for all $t \in [0, \pi]$. -/
theorem diracFundMatrix_reflect {p q : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hsym : IsSymmetricPotential p q) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    diracFundMatrix p q lam (Real.pi - t) 0 0 = diracFundMatrix p q lam t 1 1 ∧
    diracFundMatrix p q lam (Real.pi - t) 1 0 = diracFundMatrix p q lam t 0 1 ∧
    diracFundMatrix p q lam (Real.pi - t) 0 1 = diracFundMatrix p q lam t 1 0 ∧
    diracFundMatrix p q lam (Real.pi - t) 1 1 = diracFundMatrix p q lam t 0 0 := by
  let z₁ : ℝ → ℂ := fun s ↦ diracFundMatrix p q lam (Real.pi - s) 1 0
  let z₂ : ℝ → ℂ := fun s ↦ diracFundMatrix p q lam (Real.pi - s) 0 0
  have hz₁_w11 : IsW11OnIcc z₁ :=
    isW11OnIcc_reflect (y := fun r ↦ diracFundMatrix p q lam r 1 0)
      (isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 1 0)
  have hz₂_w11 : IsW11OnIcc z₂ :=
    isW11OnIcc_reflect (y := fun r ↦ diracFundMatrix p q lam r 0 0)
      (isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 0 0)
  have hz_ode : ∀ᵐ s ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt z₁ (q s * z₁ s - (lam + p s) * z₂ s) s ∧
      HasDerivAt z₂ ((lam - p s) * z₁ s - q s * z₂ s) s := by
    let P : ℝ → Prop := fun x ↦
      HasDerivAt (fun r ↦ diracFundMatrix p q lam r 0 0)
        (q x * diracFundMatrix p q lam x 0 0 - (lam + p x) * diracFundMatrix p q lam x 1 0) x ∧
      HasDerivAt (fun r ↦ diracFundMatrix p q lam r 1 0)
        ((lam - p x) * diracFundMatrix p q lam x 0 0 - q x * diracFundMatrix p q lam x 1 0) x
    have hae : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi), P x := by
      filter_upwards [ae_hasDerivAt_diracFundMatAt lam hp hq half_pi_mem_Icc] with x hx
      exact ⟨hx.1, hx.2.1⟩
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae
    let S := toMeasurable volume ({x | ¬P x} ∩ Ioo 0 Real.pi)
    have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
    have hS0 : volume S = 0 := (measure_toMeasurable _).trans hae
    have hadd0 : volume ((fun x : ℝ ↦ Real.pi + x) ⁻¹' S) = 0 := by
      rw [(measurePreserving_add_left volume Real.pi).measure_preimage hSm.nullMeasurableSet, hS0]
    have hpre : volume ((fun s : ℝ ↦ Real.pi - s) ⁻¹' ({x | ¬P x} ∩ Ioo 0 Real.pi)) = 0 := by
      refine measure_mono_null (Set.preimage_mono (subset_toMeasurable volume _)) ?_
      have heq_fn : (fun s : ℝ ↦ Real.pi - s) =
          (fun x : ℝ ↦ Real.pi + x) ∘ (fun s : ℝ ↦ (-1 : ℝ) * s) := by
        ext s; simp [sub_eq_add_neg]
      rw [heq_fn, Set.preimage_comp,
        Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)
          ((fun x : ℝ ↦ Real.pi + x) ⁻¹' S),
        hadd0, mul_zero]
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    have hsub_null :
        {s | ¬(HasDerivAt z₁ (q s * z₁ s - (lam + p s) * z₂ s) s ∧
          HasDerivAt z₂ ((lam - p s) * z₁ s - q s * z₂ s) s)} ∩ Ioo 0 Real.pi ⊆
        (fun s : ℝ ↦ Real.pi - s) ⁻¹' ({x | ¬P x} ∩ Ioo 0 Real.pi) := by
      intro s hs
      refine ⟨?_, ⟨by linarith [hs.2.2], by linarith [hs.2.1]⟩⟩
      intro hP
      apply hs.1
      dsimp only [P] at hP
      obtain ⟨h00, h10⟩ := hP
      obtain ⟨hp_sym, hq_sym⟩ := hsym s (Ioo_subset_Icc_self hs.2)
      have hsub : HasDerivAt (fun r : ℝ ↦ Real.pi - r) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub Real.pi
      have h10c := h10.scomp s hsub
      have h00c := h00.scomp s hsub
      constructor
      · refine (h10c.congr_deriv ?_).congr_of_eventuallyEq EventuallyEq.rfl
        dsimp only [z₁, z₂]
        rw [hp_sym, hq_sym]
        simp only [neg_smul, one_smul]
        ring
      · refine (h00c.congr_deriv ?_).congr_of_eventuallyEq EventuallyEq.rfl
        dsimp only [z₁, z₂]
        rw [hp_sym, hq_sym]
        simp only [neg_smul, one_smul]
        ring
    exact measure_mono_null hsub_null hpre
  have hzt₀ : (z₁ (Real.pi / 2), z₂ (Real.pi / 2)) = (0, 1) := by
    have hpi2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    simp only [z₁, z₂, hpi2, diracFundMatrix_half_pi lam hp hq, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hcol2_eq : EqOn (fun s ↦ (z₁ s, z₂ s))
      (fun s ↦ (diracFundMatrix p q lam s 0 1, diracFundMatrix p q lam s 1 1)) (Icc 0 Real.pi) := by
    have heq_z := eqOn_diracIVPSol_of_sol lam hp hq half_pi_mem_Icc hz₁_w11 hz₂_w11 hz_ode
    have heq_w := eqOn_diracIVPSol_of_sol lam hp hq half_pi_mem_Icc
      (isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 0 1)
      (isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 1 1)
      (by
        filter_upwards [ae_hasDerivAt_diracFundMatAt lam hp hq half_pi_mem_Icc] with s hs
        exact ⟨hs.2.2.1, hs.2.2.2⟩)
    have hwt₀ : (diracFundMatrix p q lam (Real.pi / 2) 0 1,
        diracFundMatrix p q lam (Real.pi / 2) 1 1) = (0, 1) := by
      simp only [diracFundMatrix_half_pi lam hp hq, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [diracFundMatrix_def] at hwt₀
    intro s hs
    have h1 := heq_z hs
    have h2 := heq_w hs
    rw [hzt₀] at h1
    rw [hwt₀] at h2
    dsimp only [diracFundMatrix_def]
    exact h1.trans h2.symm
  have ht' : Real.pi - t ∈ Icc 0 Real.pi := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrev : Real.pi - (Real.pi - t) = t := by ring
  have h1 := hcol2_eq ht
  have h2 := hcol2_eq ht'
  dsimp only [z₁, z₂] at h1 h2
  rw [hrev] at h2
  exact ⟨congrArg Prod.snd h1, congrArg Prod.fst h1,
    (congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩

/-- Boundary reflection identities `(13)` (`main.tex:234-236`): under `(5)`,
$e_{21}(\pi) = e_{12}(0)$, $e_{12}(\pi) = e_{21}(0)$, $e_{11}(\pi) = e_{22}(0)$, and
$e_{22}(\pi) = e_{11}(0)$. -/
theorem diracFundMatrix_boundary_reflect {p q : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hsym : IsSymmetricPotential p q) :
    diracFundMatrix p q lam Real.pi 1 0 = diracFundMatrix p q lam 0 0 1 ∧
    diracFundMatrix p q lam Real.pi 0 1 = diracFundMatrix p q lam 0 1 0 ∧
    diracFundMatrix p q lam Real.pi 0 0 = diracFundMatrix p q lam 0 1 1 ∧
    diracFundMatrix p q lam Real.pi 1 1 = diracFundMatrix p q lam 0 0 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 Real.pi := left_mem_Icc.mpr Real.pi_pos.le
  obtain ⟨h11, h21, h12, h22⟩ := diracFundMatrix_reflect lam hp hq hsym h0
  rw [sub_zero] at h11 h21 h12 h22
  exact ⟨h21, h12, h11, h22⟩

/-! ### 3. Polynomial reduction of $\Delta(\lambda)$ and Theorem 1 -/

/-- Under conditions `(4)` and `(5)`, the characteristic determinant reduces identically to
$\Delta(\lambda) = J_{12} + J_{34}$ (`main.tex:258-308`). -/
theorem charDet_eq_J0_of_cond4 {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (h4 : IsSatisfyingCond4 A) (hsym : IsSymmetricPotential p q) :
    charDet p q A lam = boundaryJ0 A := by
  obtain ⟨hb21, hb12, hb11, hb22⟩ := diracFundMatrix_boundary_reflect lam hp hq hsym
  have hwronsk :
      diracFundMatrix p q lam 0 0 0 * diracFundMatrix p q lam 0 1 1 -
        diracFundMatrix p q lam 0 0 1 * diracFundMatrix p q lam 0 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using
      det_diracFundMatrix lam hp hq (left_mem_Icc.mpr Real.pi_pos.le)
  rw [charDet_eq]
  simp only [boundaryForm_def]
  rw [hb21, hb12, hb11, hb22]
  obtain ⟨h14, h23, h1324⟩ := h4
  simp only [boundaryJ0_def, boundaryMinor_def] at h14 h23 h1324 ⊢
  set e11 := diracFundMatrix p q lam 0 0 0
  set e12 := diracFundMatrix p q lam 0 0 1
  set e21 := diracFundMatrix p q lam 0 1 0
  set e22 := diracFundMatrix p q lam 0 1 1
  linear_combination
    (A 0 0 * A 1 1 + A 0 2 * A 1 3 - A 1 0 * A 0 1 - A 1 2 * A 0 3) * hwronsk +
    (e11 ^ 2 - e12 ^ 2) * h14 +
    (e21 ^ 2 - e22 ^ 2) * h23 +
    (e11 * e21 - e22 * e12) * h1324

/-- **Theorem 1** (`main.tex:152-160`): under boundary minor condition `(4)` and potential
symmetry `(5)`, the spectrum of the Dirac operator `(1)–(2)` coincides with the spectrum of
the corresponding unperturbed operator `(3)`. -/
theorem spectrum_diracOp_eq_unperturbed {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (h4 : IsSatisfyingCond4 A) (hsym : IsSymmetricPotential p q) :
    (diracOp p q A).spectrum = (unperturbedDiracOp A).spectrum := by
  have hp0 : IntegrableOn (0 : ℝ → ℂ) (Ioo 0 Real.pi) := integrableOn_zero
  ext lam
  rw [mem_spectrum_iff_charDet_eq_zero hp hq,
    charDet_eq_J0_of_cond4 lam hp hq h4 hsym,
    ← charDet_eq_J0_of_cond4 lam hp0 hp0 h4 isSymmetricPotential_zero,
    ← mem_spectrum_iff_charDet_eq_zero hp0 hp0]
  rfl

/-- Under `(4)` and `(5)`, if $J_{12} + J_{34} \neq 0$, then $\sigma(\mathbb{L}) = \emptyset$. -/
theorem spectrum_diracOp_eq_empty_of_J0_ne_zero {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (h4 : IsSatisfyingCond4 A) (hsym : IsSymmetricPotential p q)
    (hJ0 : boundaryJ0 A ≠ 0) :
    (diracOp p q A).spectrum = ∅ := by
  ext lam
  rw [mem_spectrum_iff_charDet_eq_zero hp hq, charDet_eq_J0_of_cond4 lam hp hq h4 hsym]
  simp only [mem_empty_iff_false, iff_false]
  exact hJ0

/-- Under `(4)` and `(5)`, if $J_{12} + J_{34} = 0$, then $\sigma(\mathbb{L}) = \mathbb{C}$. -/
theorem spectrum_diracOp_eq_univ_of_J0_eq_zero {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (h4 : IsSatisfyingCond4 A) (hsym : IsSymmetricPotential p q)
    (hJ0 : boundaryJ0 A = 0) :
    (diracOp p q A).spectrum = Set.univ := by
  ext lam
  rw [mem_spectrum_iff_charDet_eq_zero hp hq, charDet_eq_J0_of_cond4 lam hp hq h4 hsym]
  simp only [hJ0, mem_univ]

/-! ### 4. Remark 1 and Remark 2 (`main.tex:315-357`) -/

/-- First family of boundary matrices in `(14)` (`main.tex:318-321`):
$\begin{pmatrix} 1 & 0 & 0 & b \\ 0 & 1 & b & 0 \end{pmatrix}$. -/
@[expose] def remark1MatA (b : ℂ) : Matrix (Fin 2) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 3 => b
    | 1, 1 => 1
    | 1, 2 => b
    | _, _ => 0

theorem remark1MatA_def (b : ℂ) :
    remark1MatA b = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, 3 => b
      | 1, 1 => 1
      | 1, 2 => b
      | _, _ => 0 := rfl

/-- Second family of boundary matrices in `(14)` (`main.tex:323-326`):
$\begin{pmatrix} 0 & b & 1 & 0 \\ b & 0 & 0 & 1 \end{pmatrix}$. -/
@[expose] def remark1MatB (b : ℂ) : Matrix (Fin 2) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => b
    | 0, 2 => 1
    | 1, 0 => b
    | 1, 3 => 1
    | _, _ => 0

theorem remark1MatB_def (b : ℂ) :
    remark1MatB b = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => b
      | 0, 2 => 1
      | 1, 0 => b
      | 1, 3 => 1
      | _, _ => 0 := rfl

/-- Boundary matrix $\tilde{A} = \begin{pmatrix} 1 & 0 & 0 & 1 \\ 0 & 1 & 1 & 0 \end{pmatrix}$
in `(15)` (`main.tex:334-337`). -/
@[expose] def remark2Mat : Matrix (Fin 2) (Fin 4) ℂ :=
  remark1MatA 1

theorem remark2Mat_def : remark2Mat = remark1MatA 1 := rfl

theorem linearIndependent_rows_remark1MatA (b : ℂ) :
    LinearIndependent ℂ (fun i : Fin 2 ↦ remark1MatA b i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    remark1MatA, Matrix.of_apply, mul_one, mul_zero, add_zero, zero_add] at h0 h1
  intro i
  match i with
  | 0 => exact h0
  | 1 => exact h1

theorem linearIndependent_rows_remark1MatB (b : ℂ) :
    LinearIndependent ℂ (fun i : Fin 2 ↦ remark1MatB b i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 2
  have h1 := congrFun hg 3
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    remark1MatB, Matrix.of_apply, mul_one, mul_zero, add_zero, zero_add] at h0 h1
  intro i
  match i with
  | 0 => exact h0
  | 1 => exact h1

theorem isSatisfyingCond4_remark1MatA (b : ℂ) : IsSatisfyingCond4 (remark1MatA b) := by
  simp only [IsSatisfyingCond4, boundaryMinor_def, remark1MatA, Matrix.of_apply]
  refine ⟨by ring, by ring, by ring⟩

theorem isSatisfyingCond4_remark1MatB (b : ℂ) : IsSatisfyingCond4 (remark1MatB b) := by
  simp only [IsSatisfyingCond4, boundaryMinor_def, remark1MatB, Matrix.of_apply]
  refine ⟨by ring, by ring, by ring⟩

theorem boundaryJ0_remark1MatA (b : ℂ) : boundaryJ0 (remark1MatA b) = 1 - b ^ 2 := by
  simp only [boundaryJ0_def, boundaryMinor_def, remark1MatA, Matrix.of_apply]
  ring

theorem boundaryJ0_remark1MatB (b : ℂ) : boundaryJ0 (remark1MatB b) = 1 - b ^ 2 := by
  simp only [boundaryJ0_def, boundaryMinor_def, remark1MatB, Matrix.of_apply]
  ring

/-- **Remark 1** (`main.tex:328`): for `remark1MatA b`, if $b^2 \neq 1$ the spectrum is empty,
while if $b^2 = 1$ the spectrum fills $\mathbb{C}$. -/
theorem spectrum_remark1MatA_of_sq_ne_one {p q : ℝ → ℂ} {b : ℂ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hsym : IsSymmetricPotential p q) (hb : b ^ 2 ≠ 1) :
    (diracOp p q (remark1MatA b)).spectrum = ∅ := by
  refine spectrum_diracOp_eq_empty_of_J0_ne_zero hp hq
    (isSatisfyingCond4_remark1MatA b) hsym ?_
  rw [boundaryJ0_remark1MatA]
  exact sub_ne_zero.mpr (Ne.symm hb)

theorem spectrum_remark1MatA_of_sq_eq_one {p q : ℝ → ℂ} {b : ℂ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hsym : IsSymmetricPotential p q) (hb : b ^ 2 = 1) :
    (diracOp p q (remark1MatA b)).spectrum = Set.univ := by
  refine spectrum_diracOp_eq_univ_of_J0_eq_zero hp hq
    (isSatisfyingCond4_remark1MatA b) hsym ?_
  rw [boundaryJ0_remark1MatA, hb, sub_self]

theorem spectrum_remark1MatB_of_sq_ne_one {p q : ℝ → ℂ} {b : ℂ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hsym : IsSymmetricPotential p q) (hb : b ^ 2 ≠ 1) :
    (diracOp p q (remark1MatB b)).spectrum = ∅ := by
  refine spectrum_diracOp_eq_empty_of_J0_ne_zero hp hq
    (isSatisfyingCond4_remark1MatB b) hsym ?_
  rw [boundaryJ0_remark1MatB]
  exact sub_ne_zero.mpr (Ne.symm hb)

theorem spectrum_remark1MatB_of_sq_eq_one {p q : ℝ → ℂ} {b : ℂ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hsym : IsSymmetricPotential p q) (hb : b ^ 2 = 1) :
    (diracOp p q (remark1MatB b)).spectrum = Set.univ := by
  refine spectrum_diracOp_eq_univ_of_J0_eq_zero hp hq
    (isSatisfyingCond4_remark1MatB b) hsym ?_
  rw [boundaryJ0_remark1MatB, hb, sub_self]

/-- **Remark 1 (Cauchy problem at $b = 0$)** (`main.tex:329-330`): at $b = 0$, `(14)` reduces
to the initial-value Cauchy boundary conditions $\mathbf{y}(0) = 0$, which has empty spectrum
for **every** potential $p, q \in L_1(0, \pi)$ without requiring symmetry `(5)`. -/
theorem spectrum_cauchyBC_eq_empty {p q : ℝ → ℂ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi)) :
    (diracOp p q (remark1MatA 0)).spectrum = ∅ := by
  ext lam
  rw [mem_spectrum_iff_charDet_eq_zero hp hq, ← charDetZero_eq_charDet (remark1MatA 0) lam hp hq,
    charDetZero_eq]
  simp only [boundaryForm_def, remark1MatA, Matrix.of_apply, one_mul, zero_mul, add_zero, zero_add,
    diracFundMatrixZero_zero lam hp hq, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, sub_zero,
    mem_empty_iff_false, iff_false]
  exact one_ne_zero

/-- **Remark 2** (`main.tex:351`): minor invariants of $\tilde{A}$ in `(15)`. -/
theorem remark2Mat_minors :
    boundaryMinor remark2Mat 0 3 = 0 ∧
    boundaryMinor remark2Mat 1 2 = 0 ∧
    boundaryJ0 remark2Mat = 0 ∧
    boundaryMinor remark2Mat 0 2 = 1 ∧
    boundaryMinor remark2Mat 1 3 = -1 := by
  simp only [remark2Mat, boundaryJ0_def, boundaryMinor_def, remark1MatA, Matrix.of_apply]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **Remark 2** (`main.tex:352-355`): writing $\tilde{E}(x, \lambda) =
\begin{pmatrix} c_1(x, \lambda) & -s_2(x, \lambda) \\ s_1(x, \lambda) & c_2(x, \lambda)
\end{pmatrix}$ with $\tilde{E}(0, \lambda) = I$, the characteristic determinant of `(1), (15)`
simplifies to $\tilde{\Delta}(\lambda) = s_1(\pi, \lambda) - s_2(\pi, \lambda)$. -/
theorem charDetZero_remark2Mat {p q : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi)) :
    charDetZero p q remark2Mat lam =
      diracFundMatrixZero p q lam Real.pi 1 0 -
        (-diracFundMatrixZero p q lam Real.pi 0 1) := by
  have hwronsk :
      diracFundMatrixZero p q lam Real.pi 0 0 * diracFundMatrixZero p q lam Real.pi 1 1 -
        diracFundMatrixZero p q lam Real.pi 0 1 * diracFundMatrixZero p q lam Real.pi 1 0 = 1 := by
    rw [diracFundMatrixZero_def]
    simpa only [Matrix.det_fin_two] using
      det_diracFundMatAt lam hp hq (left_mem_Icc.mpr Real.pi_pos.le)
        (right_mem_Icc.mpr Real.pi_pos.le)
  rw [charDetZero_eq]
  simp only [boundaryForm_def, remark2Mat, remark1MatA, Matrix.of_apply,
    diracFundMatrixZero_zero lam hp hq, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    one_mul, zero_mul, add_zero, zero_add]
  linear_combination -hwronsk

/-- **Remark 2** (`main.tex:356`): under `(5)`, every $\lambda \in \mathbb{C}$ is in the
spectrum of `(1), (15)`, so $\tilde{\Delta}(\lambda) \equiv 0$ and
$s_1(\pi, \lambda) = s_2(\pi, \lambda)$ for all $\lambda \in \mathbb{C}$. -/
theorem remark2Mat_spectrum_and_s1_eq_s2 {p q : ℝ → ℂ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hsym : IsSymmetricPotential p q) :
    (diracOp p q remark2Mat).spectrum = Set.univ ∧
      ∀ lam : ℂ,
        diracFundMatrixZero p q lam Real.pi 1 0 =
          -diracFundMatrixZero p q lam Real.pi 0 1 := by
  have hspec : (diracOp p q remark2Mat).spectrum = Set.univ :=
    spectrum_remark1MatA_of_sq_eq_one hp hq hsym (by norm_num)
  refine ⟨hspec, fun lam ↦ ?_⟩
  have hmem : lam ∈ (diracOp p q remark2Mat).spectrum := by rw [hspec]; exact mem_univ lam
  rw [mem_spectrum_iff_charDet_eq_zero hp hq,
    ← charDetZero_eq_charDet remark2Mat lam hp hq,
    charDetZero_remark2Mat lam hp hq] at hmem
  exact sub_eq_zero.mp hmem

/-! ### 5. Non-vacuity witness and source erratum counterexample -/

/-- Non-trivial potential $(p(x), q(x)) = (\cos x, \sin x)$ satisfying $p, q \in L_1(0, \pi)$
and condition `(5)`, demonstrating that Theorem 1, Remark 1, and Remark 2 are non-vacuous. -/
theorem trigPotential_nonvacuous :
    let p : ℝ → ℂ := fun x ↦ ↑(Real.cos x)
    let q : ℝ → ℂ := fun x ↦ ↑(Real.sin x)
    IntegrableOn p (Ioo 0 Real.pi) ∧
    IntegrableOn q (Ioo 0 Real.pi) ∧
    IsSymmetricPotential p q ∧
    p 0 ≠ 0 ∧
    q (Real.pi / 2) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp
      Real.continuous_cos).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact (Complex.continuous_ofReal.comp
      Real.continuous_sin).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · intro x _
    simp only [Real.cos_pi_sub, Complex.ofReal_neg, Real.sin_pi_sub, and_self]
  · simp only [Real.cos_zero, Complex.ofReal_one, ne_eq, one_ne_zero, not_false_eq_true]
  · simp only [Real.sin_pi_div_two, Complex.ofReal_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- Genuine-carrier counterexample to the intermediate claim
$e_{21}(t, \lambda) = e_{21}(\pi - t, \lambda)$ in `main.tex:231` (and $z_1 = e_{21}$ in
`main.tex:229`): for the symmetric potential $p = 0, q = 0$, spectral parameter $\lambda = 1$,
and $t = 0 \in [0, \pi]$, we have $e_{21}(0, 1) = -1 \neq 1 = e_{21}(\pi - 0, 1)$. -/
theorem erratum_false_reflection_counterexample :
    diracFundMatrix 0 0 1 0 1 0 ≠ diracFundMatrix 0 0 1 (Real.pi - 0) 1 0 := by
  have hp0 : IntegrableOn (0 : ℝ → ℂ) (Ioo 0 Real.pi) := integrableOn_zero
  let c₀ : ℝ → ℂ := fun x ↦ ↑(Real.cos (x - Real.pi / 2))
  let s₀ : ℝ → ℂ := fun x ↦ ↑(Real.sin (x - Real.pi / 2))
  have hc₀_deriv (x : ℝ) : HasDerivAt c₀ (-s₀ x) x := by
    have hsub : HasDerivAt (fun r : ℝ ↦ r - Real.pi / 2) 1 x :=
      (hasDerivAt_id x).sub_const (Real.pi / 2)
    refine (((Real.hasDerivAt_cos (x - Real.pi / 2)).comp x hsub).ofReal_comp).congr_deriv ?_
    dsimp only [s₀]
    simp only [mul_one, Complex.ofReal_neg]
  have hs₀_deriv (x : ℝ) : HasDerivAt s₀ (c₀ x) x := by
    have hsub : HasDerivAt (fun r : ℝ ↦ r - Real.pi / 2) 1 x :=
      (hasDerivAt_id x).sub_const (Real.pi / 2)
    refine (((Real.hasDerivAt_sin (x - Real.pi / 2)).comp x hsub).ofReal_comp).congr_deriv ?_
    dsimp only [c₀]
    simp only [mul_one]
  have hc₀_cont : Continuous c₀ :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.sub continuous_const))
  have hs₀_cont : Continuous s₀ :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_id.sub continuous_const))
  have hc₀_w11 : IsW11OnIcc c₀ := by
    have hi : IntervalIntegrable (fun s ↦ -s₀ s) volume 0 Real.pi :=
      hs₀_cont.neg.intervalIntegrable 0 Real.pi
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ c₀ 0 + ∫ s in 0..t, (-s₀ s)) 0 Real.pi :=
      ((LipschitzWith.const (c₀ 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (hi.absolutelyContinuousOnInterval_intervalIntegral'
          (uIcc_of_le Real.pi_pos.le ▸ left_mem_Icc.mpr Real.pi_pos.le))
    refine hac.congr fun t _ ↦ ?_
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hc₀_deriv s) (hs₀_cont.neg.intervalIntegrable 0 t)
    dsimp only
    rw [hint]
    ring
  have hs₀_w11 : IsW11OnIcc s₀ := by
    have hi : IntervalIntegrable c₀ volume 0 Real.pi :=
      hc₀_cont.intervalIntegrable 0 Real.pi
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ s₀ 0 + ∫ s in 0..t, c₀ s) 0 Real.pi :=
      ((LipschitzWith.const (s₀ 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (hi.absolutelyContinuousOnInterval_intervalIntegral'
          (uIcc_of_le Real.pi_pos.le ▸ left_mem_Icc.mpr Real.pi_pos.le))
    refine hac.congr fun t _ ↦ ?_
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hs₀_deriv s) (hc₀_cont.intervalIntegrable 0 t)
    dsimp only
    rw [hint]
    ring
  have hode : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt c₀ ((0 : ℝ → ℂ) x * c₀ x - (1 + (0 : ℝ → ℂ) x) * s₀ x) x ∧
      HasDerivAt s₀ ((1 - (0 : ℝ → ℂ) x) * c₀ x - (0 : ℝ → ℂ) x * s₀ x) x := by
    filter_upwards with x
    refine ⟨(hc₀_deriv x).congr_deriv ?_, (hs₀_deriv x).congr_deriv ?_⟩
    · simp only [Pi.zero_apply, zero_mul, add_zero, one_mul, zero_sub]
    · simp only [Pi.zero_apply, sub_zero, one_mul, zero_mul]
  have heq := eqOn_diracIVPSol_of_sol (1 : ℂ) hp0 hp0 half_pi_mem_Icc hc₀_w11 hs₀_w11 hode
  have ht₀ : (c₀ (Real.pi / 2), s₀ (Real.pi / 2)) = (1, 0) := by
    simp only [c₀, s₀, sub_self, Real.cos_zero, Complex.ofReal_one,
      Real.sin_zero, Complex.ofReal_zero]
  have hcol1 : ∀ x ∈ Icc 0 Real.pi, diracFundMatrix 0 0 1 x 1 0 = s₀ x := by
    intro x hx
    have h1 := heq hx
    rw [ht₀] at h1
    exact (congrArg Prod.snd h1).symm
  rw [hcol1 0 (left_mem_Icc.mpr Real.pi_pos.le),
    hcol1 (Real.pi - 0) ⟨by linarith [Real.pi_pos], by linarith⟩]
  have hs0 : s₀ 0 = -1 := by
    simp only [s₀, zero_sub, Real.sin_neg, Real.sin_pi_div_two, Complex.ofReal_neg,
      Complex.ofReal_one]
  have hspi : s₀ (Real.pi - 0) = 1 := by
    have harg : Real.pi - 0 - Real.pi / 2 = Real.pi / 2 := by ring
    simp only [s₀, harg, Real.sin_pi_div_two, Complex.ofReal_one]
  rw [hs0, hspi]
  norm_num

end Papers.arxiv_2402_10606
