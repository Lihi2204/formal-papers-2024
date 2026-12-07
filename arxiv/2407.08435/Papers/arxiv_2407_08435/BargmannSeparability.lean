module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v3, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08435.BargmannImages
public import Papers.arxiv_2407_08435.PhaseSpaceOperators
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Parseval
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Bargmann–Fock Space, Weyl Intertwining, and Separability (`arXiv:2407.08435`)

Formalization of:
* The Bargmann transform characterization `\eqref{Eq:TempDistBarg}` on tempered distributions
  $\mathcal{S}'(\mathbf{R}^d) \to \mathcal{A}_{0,\infty}'(\mathbf{C}^d)$.
* The Bargmann–Fock Hilbert space $A^2(\mathbf{C}^d)$ (`BargmannFockSpace d`), its reproducing
  kernel $K_z(w) = e^{\langle w, \overline{z}\rangle}$ (`\eqref{Eq:BargmannRepKernel}`, Remark 2.3),
  and the isometric isomorphism $\mathfrak{V}_d : L^2(\mathbf{R}^d) \xrightarrow{\sim}
  A^2(\mathbf{C}^d)$.
* The Weyl map $W_w$ (`\eqref{Eq:WeylMap}`) and Bargmann–Weyl intertwining identity
  `\eqref{Eq:BargTranslMod}`.
* Proposition 2.2: any complex Hilbert space $\mathcal{H}$ admitting
  a continuous injective $\mathbf{C}$-linear map into $\mathcal{H}_\flat'(\mathbf{R}^d)$ is
  separable.
* Proposition 1.2: any complex Hilbert space $\mathcal{H}$ admitting
  a continuous injective $\mathbf{C}$-linear map into $\mathcal{S}'(\mathbf{R}^d)$ is separable.

All results are proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
from P. K. Ratnakumar, J. Toft, and J. Vindas, *Non-isometric translation and modulation
invariant Hilbert spaces* (`arXiv:2407.08435v3`, Sections 1–3).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2407_08435

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal NNReal Real RealInnerProductSpace SchwartzMap

/-! ### Tempered distribution Bargmann transform (`\eqref{Eq:TempDistBarg}`) -/

/-- The Bargmann transform $\mathfrak{V}_d T$ of a tempered distribution
`T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)`, defined via the embedding
`temperedToPilipovicDualLM d : 𝓢'(ℝᵈ, ℂ) →ₗ[ℂ] ℋ_♭'(ℝᵈ)` (`\eqref{Eq:TempDistBarg}`). -/
def bargmannTransformTempered (d : ℕ) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (z : Fin d → ℂ) : ℂ :=
  bargmannTransformPilipovicDual d (temperedToPilipovicDualLM d T) z

theorem bargmannTransformTempered_def (d : ℕ) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (z : Fin d → ℂ) :
    bargmannTransformTempered d T z =
      bargmannTransformPilipovicDual d (temperedToPilipovicDualLM d T) z :=
  rfl

/-- Evaluation of `bargmannTransformTempered d T z` as the distributional pairing
`T (𝔄_d(z, ·))` (`\eqref{bargdistrform}`). -/
theorem bargmannTransformTempered_eq_pairing (d : ℕ) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (z : Fin d → ℂ) :
    bargmannTransformTempered d T z = T (bargmannKernelPilipovicFlat d z).1 := by
  rw [bargmannTransformTempered_def, bargmannTransformPilipovicDual_def,
    pilipovicDualPairing_temperedToPilipovicDualLM]

theorem differentiable_bargmannTransformTempered (d : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    Differentiable ℂ (bargmannTransformTempered d T) :=
  differentiable_bargmannTransformPilipovicDual d (temperedToPilipovicDualLM d T)

@[simp]
theorem bargmannTransformTempered_zero (d : ℕ) (z : Fin d → ℂ) :
    bargmannTransformTempered d 0 z = 0 := by
  simp [bargmannTransformTempered_def]

@[simp]
theorem bargmannTransformTempered_add (d : ℕ)
    (T₁ T₂ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z : Fin d → ℂ) :
    bargmannTransformTempered d (T₁ + T₂) z =
      bargmannTransformTempered d T₁ z + bargmannTransformTempered d T₂ z := by
  simp [bargmannTransformTempered_def]

@[simp]
theorem bargmannTransformTempered_smul (d : ℕ) (c : ℂ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z : Fin d → ℂ) :
    bargmannTransformTempered d (c • T) z = c * bargmannTransformTempered d T z := by
  simp [bargmannTransformTempered_def]

/-- Membership in the Bargmann–tempered space $\mathcal{A}_{0,\infty}'(\mathbf{C}^d)$
(`\eqref{Eq:TempDistBarg}`): entire functions `F : (Fin d → ℂ) → ℂ` satisfying
`‖F z‖ ≤ C * exp((1/2) * ∑ j, ‖z j‖^2) * (1 + ∑ j, ‖z j‖) ^ r` for some `C > 0` and `r : ℕ`. -/
def IsInBargmannTempered (d : ℕ) (F : (Fin d → ℂ) → ℂ) : Prop :=
  Differentiable ℂ F ∧
    ∃ C > 0, ∃ r : ℕ, ∀ z : Fin d → ℂ,
      ‖F z‖ ≤ C * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
        (1 + ∑ j : Fin d, ‖z j‖) ^ r

private theorem oneD_pow_pointwise_bound (M : ℕ) :
    ∃ C₁ > 0, ∃ r₁ : ℕ, ∀ (x : ℝ) (_ : 0 ≤ x) (k : ℕ),
      (1 + (k : ℝ)) ^ M * x ^ k / Real.sqrt (k.factorial) ≤
        C₁ * Real.exp ((1 / 2 : ℝ) * x ^ 2) * (1 + x) ^ r₁ := by
  let L : ℝ := Real.log (4 / 3)
  have hL : 0 < L := Real.log_pos (by norm_num)
  let Cpow : ℝ := 2 ^ (2 * M) * (1 + ((2 * M).factorial : ℝ) / L ^ (2 * M))
  have hCpow : 0 < Cpow := by positivity
  let Csq : ℝ := max (4 ^ (2 * M)) Cpow + 1
  have hCsq1 : 1 ≤ Csq := by
    dsimp only [Csq]
    have hnn : 0 ≤ max (4 ^ (2 * M)) Cpow := by positivity
    linarith
  have hCsq : 0 < Csq := by linarith
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.2 hCsq, 2 * M, fun x hx k ↦ ?_⟩
  have hfact_pos : 0 < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hsqrt_pos : 0 < Real.sqrt (k.factorial) := Real.sqrt_pos.2 hfact_pos
  rw [div_le_iff₀ hsqrt_pos]
  have hlhs_nn : 0 ≤ (1 + (k : ℝ)) ^ M * x ^ k := by positivity
  have hrhs_nn : 0 ≤ Real.sqrt Csq * Real.exp ((1 / 2 : ℝ) * x ^ 2) *
      (1 + x) ^ (2 * M) * Real.sqrt (k.factorial) := by positivity
  suffices hsq : ((1 + (k : ℝ)) ^ M * x ^ k) ^ 2 ≤
      (Real.sqrt Csq * Real.exp ((1 / 2 : ℝ) * x ^ 2) *
        (1 + x) ^ (2 * M) * Real.sqrt (k.factorial)) ^ 2 by
    nlinarith
  have hsq_lhs : ((1 + (k : ℝ)) ^ M * x ^ k) ^ 2 =
      (1 + (k : ℝ)) ^ (2 * M) * x ^ (k * 2) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm M 2]
  have hsq_rhs : (Real.sqrt Csq * Real.exp ((1 / 2 : ℝ) * x ^ 2) *
      (1 + x) ^ (2 * M) * Real.sqrt (k.factorial)) ^ 2 =
      Csq * Real.exp (x ^ 2) * (1 + x) ^ (4 * M) * (k.factorial : ℝ) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCsq.le, ← Real.exp_nat_mul,
      ← pow_mul, Real.sq_sqrt hfact_pos.le]
    have hexp_eq : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * x ^ 2) = x ^ 2 := by norm_num; ring
    have h4M : 2 * M * 2 = 4 * M := by omega
    rw [hexp_eq, h4M]
  rw [hsq_lhs, hsq_rhs]
  rcases le_or_gt (k : ℝ) (4 * x ^ 2) with hk | hk
  · have h1k : 1 + (k : ℝ) ≤ 4 * (1 + x) ^ 2 := by nlinarith
    have hk_pow : (1 + (k : ℝ)) ^ (2 * M) ≤ 4 ^ (2 * M) * (1 + x) ^ (4 * M) := by
      calc (1 + (k : ℝ)) ^ (2 * M) ≤ (4 * (1 + x) ^ 2) ^ (2 * M) :=
            pow_le_pow_left₀ (by positivity) h1k _
        _ = 4 ^ (2 * M) * (1 + x) ^ (4 * M) := by rw [mul_pow, ← pow_mul]; ring_nf
    have hpow_le : x ^ (k * 2) ≤ Real.exp (x ^ 2) * (k.factorial : ℝ) := by
      rw [mul_comm, pow_mul]
      exact (div_le_iff₀ hfact_pos).1 (Real.pow_div_factorial_le_exp (x ^ 2) (sq_nonneg x) k)
    have h4C : (4 : ℝ) ^ (2 * M) ≤ Csq := by
      dsimp only [Csq]; linarith [le_max_left ((4 : ℝ) ^ (2 * M)) Cpow]
    calc (1 + (k : ℝ)) ^ (2 * M) * x ^ (k * 2)
        ≤ (4 ^ (2 * M) * (1 + x) ^ (4 * M)) * (Real.exp (x ^ 2) * (k.factorial : ℝ)) :=
          mul_le_mul hk_pow hpow_le (pow_nonneg hx _) (by positivity)
      _ = 4 ^ (2 * M) * Real.exp (x ^ 2) * (1 + x) ^ (4 * M) * (k.factorial : ℝ) := by ring
      _ ≤ Csq * Real.exp (x ^ 2) * (1 + x) ^ (4 * M) * (k.factorial : ℝ) := by
          gcongr
  · have hx2_le : x ^ 2 ≤ (1 / 4 : ℝ) * (k : ℝ) := by linarith
    have hexp_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hpow_le : x ^ (k * 2) ≤ (3 / 4 : ℝ) ^ k * (k.factorial : ℝ) := by
      rw [mul_comm, pow_mul]
      have hkpow : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) := by
        rw [← Real.exp_nat_mul, mul_one]
        exact (div_le_iff₀ hfact_pos).1
          (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k)
      calc (x ^ 2) ^ k ≤ ((1 / 4 : ℝ) * (k : ℝ)) ^ k :=
            pow_le_pow_left₀ (sq_nonneg x) hx2_le k
        _ = (1 / 4 : ℝ) ^ k * (k : ℝ) ^ k := mul_pow _ _ _
        _ ≤ (1 / 4 : ℝ) ^ k * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hkpow (by positivity)
        _ = ((1 / 4 : ℝ) * Real.exp 1) ^ k * (k.factorial : ℝ) := by rw [mul_pow]; ring
        _ ≤ (3 / 4 : ℝ) ^ k * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by linarith) k) hfact_pos.le
    have hk_pow : (1 + (k : ℝ)) ^ (2 * M) ≤ Cpow * (4 / 3 : ℝ) ^ k := by
      have h1 : (1 + (k : ℝ)) ^ (2 * M) ≤ 2 ^ (2 * M) * (1 + (k : ℝ) ^ (2 * M)) := by
        rcases le_or_gt (k : ℝ) 1 with hk1 | hk1
        · have hle2 : 1 + (k : ℝ) ≤ 2 := by linarith
          calc (1 + (k : ℝ)) ^ (2 * M) ≤ 2 ^ (2 * M) :=
                pow_le_pow_left₀ (by positivity) hle2 _
            _ ≤ 2 ^ (2 * M) * (1 + (k : ℝ) ^ (2 * M)) := by
                nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 * M),
                  pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (2 * M)]
        · have hle2k : 1 + (k : ℝ) ≤ 2 * (k : ℝ) := by linarith
          calc (1 + (k : ℝ)) ^ (2 * M) ≤ (2 * (k : ℝ)) ^ (2 * M) :=
                pow_le_pow_left₀ (by positivity) hle2k _
            _ = 2 ^ (2 * M) * (k : ℝ) ^ (2 * M) := mul_pow _ _ _
            _ ≤ 2 ^ (2 * M) * (1 + (k : ℝ) ^ (2 * M)) := by
                nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 * M)]
      have h2 : (k : ℝ) ^ (2 * M) ≤ (((2 * M).factorial : ℝ) / L ^ (2 * M)) * (4 / 3 : ℝ) ^ k := by
        have htay := Real.pow_div_factorial_le_exp ((k : ℝ) * L) (by positivity) (2 * M)
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)] at htay
        have htay' : ((k : ℝ) * L) ^ (2 * M) ≤
            (4 / 3 : ℝ) ^ k * ((2 * M).factorial : ℝ) :=
          (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos _))).1 htay
        rw [mul_pow, ← le_div_iff₀ (pow_pos hL _)] at htay'
        exact htay'.trans_eq (by ring)
      have h43_ge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc (1 + (k : ℝ)) ^ (2 * M) ≤ 2 ^ (2 * M) * (1 + (k : ℝ) ^ (2 * M)) := h1
        _ ≤ 2 ^ (2 * M) * ((4 / 3 : ℝ) ^ k +
              (((2 * M).factorial : ℝ) / L ^ (2 * M)) * (4 / 3 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (add_le_add h43_ge1 h2) (by positivity)
        _ = Cpow * (4 / 3 : ℝ) ^ k := by dsimp only [Cpow]; ring
    have hcancel : (4 / 3 : ℝ) ^ k * (3 / 4 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have hCpow_le : Cpow ≤ Csq := by
      dsimp only [Csq]; linarith [le_max_right ((4 : ℝ) ^ (2 * M)) Cpow]
    have hexp_ge1 : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
    have h1x_ge1 : 1 ≤ (1 + x) ^ (4 * M) := one_le_pow₀ (by linarith)
    calc (1 + (k : ℝ)) ^ (2 * M) * x ^ (k * 2)
        ≤ (Cpow * (4 / 3 : ℝ) ^ k) * ((3 / 4 : ℝ) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul hk_pow hpow_le (pow_nonneg hx _) (by positivity)
      _ = Cpow * ((4 / 3 : ℝ) ^ k * (3 / 4 : ℝ) ^ k) * (k.factorial : ℝ) := by ring
      _ = Cpow * (k.factorial : ℝ) := by rw [hcancel, mul_one]
      _ ≤ (Csq * Real.exp (x ^ 2) * (1 + x) ^ (4 * M)) * (k.factorial : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hfact_pos.le
          have h1 : 1 ≤ Real.exp (x ^ 2) * (1 + x) ^ (4 * M) :=
            one_le_mul_of_one_le_of_one_le hexp_ge1 h1x_ge1
          nlinarith
      _ = Csq * Real.exp (x ^ 2) * (1 + x) ^ (4 * M) * (k.factorial : ℝ) := by ring

/-- Bargmann image characterization `\eqref{Eq:TempDistBarg}`: an entire function `F` lies in the
image of $\mathcal{S}'(\mathbf{R}^d)$ under $\mathfrak{V}_d$ if and only if
`F ∈ 𝒜_{0,\infty}'(ℂᵈ)`. -/
theorem bargmannTransform_mem_tempered_iff (d : ℕ) (F : (Fin d → ℂ) → ℂ) :
    (∃ T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ), bargmannTransformTempered d T = F) ↔
      IsInBargmannTempered d F := by
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨differentiable_bargmannTransformTempered d T, ?_⟩
    let T' : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ :=
      (UniformConvergenceCLM.ofFun (RingHom.id ℂ) ℂ
        {s : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ) | Finite s}).symm T
    obtain ⟨s, C₀, -, hs⟩ := Seminorm.bound_of_continuous
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
      ((normSeminorm ℂ ℂ).comp T'.toLinearMap) (continuous_norm.comp T'.continuous)
    choose Cp hCp Np hpp using fun p : ℕ × ℕ ↦
      SchwartzMap.exists_seminorm_hermitePiSchwartz_le d p.1 p.2
    let N : ℕ := s.sup Np
    let C₁ : ℝ := (C₀ : ℝ) * (∑ p ∈ s, Cp p) + 1
    have hsumCp : 0 ≤ ∑ p ∈ s, Cp p := Finset.sum_nonneg fun p _ ↦ (hCp p).le
    have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
    have hcoeff_bound : ∀ α : Fin d → ℕ,
        ‖(temperedToPilipovicDualLM d T).coeff α‖ ≤ C₁ * (1 + (multiAbs α : ℝ)) ^ N := by
      intro α
      rw [temperedToPilipovicDualLM_coeff]
      set W : ℝ := 1 + (multiAbs α : ℝ)
      have hW1 : 1 ≤ W := by linarith [Nat.cast_nonneg (α := ℝ) (multiAbs α)]
      have hsup_le : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
          (SchwartzMap.hermitePiSchwartz d α) ≤ (∑ p ∈ s, Cp p) * W ^ N :=
        Seminorm.finset_sup_apply_le (mul_nonneg hsumCp (by positivity)) fun p hp ↦
          (by simpa [W, multiAbs_def] using hpp p α :
            SchwartzMap.seminorm ℂ p.1 p.2 (SchwartzMap.hermitePiSchwartz d α) ≤
              Cp p * W ^ Np p).trans
            ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 (Finset.le_sup (f := Np) hp))
              (hCp p).le).trans (mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun q _ ↦ (hCp q).le) hp) (by positivity)))
      calc ‖T (SchwartzMap.hermitePiSchwartz d α)‖
          ≤ (C₀ : ℝ) * ((∑ p ∈ s, Cp p) * W ^ N) :=
            (hs _).trans (mul_le_mul_of_nonneg_left hsup_le C₀.coe_nonneg)
        _ ≤ C₁ * W ^ N := by
            dsimp only [C₁]; nlinarith [one_le_pow₀ hW1 (n := N)]
    obtain ⟨C₂, hC₂, r₁, h1d⟩ := oneD_pow_pointwise_bound (N + 2 * d)
    let S₀ : ℝ := ∑' α : Fin d → ℕ, ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹
    have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun _ ↦ by positivity
    refine ⟨C₁ * C₂ ^ d * (S₀ + 1), by positivity, d * r₁, fun z ↦ ?_⟩
    rw [bargmannTransformTempered_def, bargmannTransformPilipovicDual_eq_tsum]
    have hterm : ∀ α : Fin d → ℕ,
        ‖(temperedToPilipovicDualLM d T).coeff α *
            (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖ ≤
          (C₁ * C₂ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
            (1 + ∑ j : Fin d, ‖z j‖) ^ (d * r₁)) * ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ := by
      intro α
      have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
        Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, norm_prod]
      simp_rw [norm_pow]
      rw [div_le_iff₀ hsqrt_pos]
      have h1add_pow : (1 + (multiAbs α : ℝ)) ^ (N + 2 * d) ≤
          ∏ j : Fin d, (1 + (α j : ℝ)) ^ (N + 2 * d) := by
        rw [multiAbs_def, Nat.cast_sum, Finset.prod_pow]
        exact pow_le_pow_left₀ (by positivity)
          (one_add_sum_le_prod_one_add (fun j ↦ (α j : ℝ)) (fun _ ↦ Nat.cast_nonneg _))
          (N + 2 * d)
      have hprod_le : (1 + (multiAbs α : ℝ)) ^ (N + 2 * d) * (∏ j : Fin d, ‖z j‖ ^ (α j)) ≤
          (∏ j : Fin d, C₂ * Real.exp ((1 / 2 : ℝ) * ‖z j‖ ^ 2) * (1 + ‖z j‖) ^ r₁) *
            Real.sqrt (multiFactorial α) := by
        rw [multiFactorial_def, Nat.cast_prod, Real.sqrt_prod _ (fun _ _ ↦ Nat.cast_nonneg _)]
        calc (1 + (multiAbs α : ℝ)) ^ (N + 2 * d) * (∏ j : Fin d, ‖z j‖ ^ (α j))
            ≤ (∏ j : Fin d, (1 + (α j : ℝ)) ^ (N + 2 * d)) * (∏ j : Fin d, ‖z j‖ ^ (α j)) :=
              mul_le_mul_of_nonneg_right h1add_pow (by positivity)
          _ = ∏ j : Fin d, ((1 + (α j : ℝ)) ^ (N + 2 * d) * ‖z j‖ ^ (α j)) := by
              rw [← Finset.prod_mul_distrib]
          _ ≤ ∏ j : Fin d, (C₂ * Real.exp ((1 / 2 : ℝ) * ‖z j‖ ^ 2) * (1 + ‖z j‖) ^ r₁ *
                Real.sqrt ((α j).factorial)) := by
              refine prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
              have h1j := h1d ‖z j‖ (norm_nonneg _) (α j)
              rwa [div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos (α j))))] at h1j
          _ = (∏ j : Fin d, C₂ * Real.exp ((1 / 2 : ℝ) * ‖z j‖ ^ 2) * (1 + ‖z j‖) ^ r₁) *
                ∏ j : Fin d, Real.sqrt ((α j).factorial) := Finset.prod_mul_distrib
      have hprod_z_le : (∏ j : Fin d, (1 + ‖z j‖) ^ r₁) ≤ (1 + ∑ j : Fin d, ‖z j‖) ^ (d * r₁) := by
        rw [Finset.prod_pow, pow_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ r₁
        calc ∏ j : Fin d, (1 + ‖z j‖)
            ≤ ∏ _j : Fin d, (1 + ∑ i : Fin d, ‖z i‖) :=
              prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ by positivity) fun j _ ↦ by
                linarith [Finset.single_le_sum (fun i _ ↦ norm_nonneg (z i)) (Finset.mem_univ j)]
          _ = (1 + ∑ j : Fin d, ‖z j‖) ^ d := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hprod_rhs : (∏ j : Fin d, C₂ * Real.exp ((1 / 2 : ℝ) * ‖z j‖ ^ 2) * (1 + ‖z j‖) ^ r₁) ≤
          C₂ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
            (1 + ∑ j : Fin d, ‖z j‖) ^ (d * r₁) := by
        calc ∏ j : Fin d, (C₂ * Real.exp ((1 / 2 : ℝ) * ‖z j‖ ^ 2) * (1 + ‖z j‖) ^ r₁)
            = (∏ _j : Fin d, C₂) * (∏ j : Fin d, Real.exp ((1 / 2 : ℝ) * ‖z j‖ ^ 2)) *
                (∏ j : Fin d, (1 + ‖z j‖) ^ r₁) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          _ = C₂ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
                (∏ j : Fin d, (1 + ‖z j‖) ^ r₁) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
                ← Finset.mul_sum]
          _ ≤ C₂ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
                (1 + ∑ j : Fin d, ‖z j‖) ^ (d * r₁) :=
              mul_le_mul_of_nonneg_left hprod_z_le (by positivity)
      have hpow_split : (1 + (multiAbs α : ℝ)) ^ (N + 2 * d) =
          (1 + (multiAbs α : ℝ)) ^ N * (1 + (multiAbs α : ℝ)) ^ (2 * d) := by ring
      have h1add2_pos : (0 : ℝ) < (1 + (multiAbs α : ℝ)) ^ (2 * d) := by positivity
      calc ‖(temperedToPilipovicDualLM d T).coeff α‖ * (∏ j : Fin d, ‖z j‖ ^ (α j))
          ≤ (C₁ * (1 + (multiAbs α : ℝ)) ^ N) * (∏ j : Fin d, ‖z j‖ ^ (α j)) :=
            mul_le_mul_of_nonneg_right (hcoeff_bound α) (by positivity)
        _ = C₁ * ((1 + (multiAbs α : ℝ)) ^ (N + 2 * d) * (∏ j : Fin d, ‖z j‖ ^ (α j))) *
              ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ := by
            rw [hpow_split]; field_simp [h1add2_pos.ne']
        _ ≤ C₁ * ((C₂ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
              (1 + ∑ j : Fin d, ‖z j‖) ^ (d * r₁)) * Real.sqrt (multiFactorial α)) *
              ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₁.le) (by positivity)
            exact hprod_le.trans (mul_le_mul_of_nonneg_right hprod_rhs (Real.sqrt_nonneg _))
        _ = (C₁ * C₂ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
              (1 + ∑ j : Fin d, ‖z j‖) ^ (d * r₁)) * ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ *
              Real.sqrt (multiFactorial α) := by ring
    let B : ℝ := C₁ * C₂ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
      (1 + ∑ j : Fin d, ‖z j‖) ^ (d * r₁)
    have hB : 0 ≤ B := by positivity
    have hsum_maj : Summable fun α : Fin d → ℕ ↦ B * ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ :=
      (summable_inv_one_add_multiAbs_pow_two_mul d).mul_left B
    have hsum_norm : Summable fun α : Fin d → ℕ ↦
        ‖(temperedToPilipovicDualLM d T).coeff α *
          (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖ :=
      hsum_maj.of_norm_bounded fun α ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hterm α
    calc ‖∑' α : Fin d → ℕ, (temperedToPilipovicDualLM d T).coeff α *
            (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖
        ≤ ∑' α : Fin d → ℕ, ‖(temperedToPilipovicDualLM d T).coeff α *
            (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' α : Fin d → ℕ, B * ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ :=
          hsum_norm.tsum_le_tsum hterm hsum_maj
      _ = B * S₀ := tsum_mul_left
      _ ≤ C₁ * C₂ ^ d * (S₀ + 1) * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
            (1 + ∑ j : Fin d, ‖z j‖) ^ (d * r₁) := by
          dsimp only [B]; nlinarith
  · rintro ⟨hF, C, hC, r, hFbound⟩
    obtain ⟨u, hu⟩ := surjective_bargmannTransformPilipovicDual d F hF
    let M₀ : ℝ := C * Real.exp ((1 / 2 : ℝ) * (d : ℝ)) * ((d : ℝ) + 1) ^ r
    have hM₀ : 0 < M₀ := by positivity
    have hcoeff_bound : ∀ α : Fin d → ℕ,
        ‖u.coeff α‖ ≤ M₀ * (1 + (multiAbs α : ℝ)) ^ (r + d) := by
      intro α
      have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
        Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
      have hu_coeff : u.coeff α =
          polydiscTaylorCoeff d 1 F α * Real.sqrt (multiFactorial α) := by
        have h1 := congrArg (fun G ↦ polydiscTaylorCoeff d 1 G α) hu
        rw [polydiscTaylorCoeff_bargmannTransformPilipovicDual d u zero_lt_one α] at h1
        have hsqrt0 : (Real.sqrt (multiFactorial α) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 hsqrt_pos.ne'
        exact (div_eq_iff hsqrt0).1 h1
      rw [hu_coeff]
      have hFM : ∀ ζ : Fin d → ℂ, (∀ j, ‖ζ j‖ ≤ Real.sqrt ((α j : ℝ) + 1)) →
          ‖F ζ‖ ≤ C * Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ))) *
            (((d : ℝ) + 1) * (1 + (multiAbs α : ℝ))) ^ r := by
        intro ζ hζ
        have hsq_sum : ∑ j : Fin d, ‖ζ j‖ ^ 2 ≤ (multiAbs α : ℝ) + (d : ℝ) := by
          have hd_sum : (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by simp
          rw [multiAbs_def, Nat.cast_sum, hd_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hζ j) 2
          rwa [Real.sq_sqrt (by positivity)] at h1
        have hlin_sum : 1 + ∑ j : Fin d, ‖ζ j‖ ≤ ((d : ℝ) + 1) * (1 + (multiAbs α : ℝ)) := by
          have hsum_le : ∑ j : Fin d, ‖ζ j‖ ≤ (d : ℝ) * (1 + (multiAbs α : ℝ)) := by
            calc ∑ j : Fin d, ‖ζ j‖
                ≤ ∑ _j : Fin d, (1 + (multiAbs α : ℝ)) := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  have h1 : Real.sqrt ((α j : ℝ) + 1) ≤ (α j : ℝ) + 1 := by
                    have ha1 : (1 : ℝ) ≤ (α j : ℝ) + 1 := by
                      linarith [Nat.cast_nonneg (α := ℝ) (α j)]
                    calc Real.sqrt ((α j : ℝ) + 1) ≤ Real.sqrt (((α j : ℝ) + 1) ^ 2) :=
                          Real.sqrt_le_sqrt (by nlinarith)
                      _ = (α j : ℝ) + 1 := Real.sqrt_sq (by positivity)
                  have h2 : (α j : ℝ) + 1 ≤ 1 + (multiAbs α : ℝ) := by
                    rw [multiAbs_def, Nat.cast_sum]
                    linarith [Finset.single_le_sum
                      (fun i _ ↦ (Nat.cast_nonneg (α i) : (0 : ℝ) ≤ α i)) (Finset.mem_univ j)]
                  exact (hζ j).trans (h1.trans h2)
              _ = (d : ℝ) * (1 + (multiAbs α : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          nlinarith [Nat.cast_nonneg (α := ℝ) (multiAbs α)]
        exact (hFbound ζ).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC.le)
          (pow_le_pow_left₀ (by positivity) hlin_sum r) (by positivity) (by positivity))
      have hcb := cauchy_radius_sqrt_coeff_bound hF α (by positivity) hFM
      have hprod_sqrt : (∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)) ≤
          (1 + (multiAbs α : ℝ)) ^ d := by
        calc ∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)
            ≤ ∏ _j : Fin d, (1 + (multiAbs α : ℝ)) := by
              refine prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦ ?_
              have h1 : Real.sqrt ((α j : ℝ) + 1) ≤ (α j : ℝ) + 1 := by
                have ha1 : (1 : ℝ) ≤ (α j : ℝ) + 1 := by
                  linarith [Nat.cast_nonneg (α := ℝ) (α j)]
                calc Real.sqrt ((α j : ℝ) + 1) ≤ Real.sqrt (((α j : ℝ) + 1) ^ 2) :=
                      Real.sqrt_le_sqrt (by nlinarith)
                  _ = (α j : ℝ) + 1 := Real.sqrt_sq (by positivity)
              have h2 : (α j : ℝ) + 1 ≤ 1 + (multiAbs α : ℝ) := by
                rw [multiAbs_def, Nat.cast_sum]
                linarith [Finset.single_le_sum
                  (fun i _ ↦ (Nat.cast_nonneg (α i) : (0 : ℝ) ≤ α i)) (Finset.mem_univ j)]
              exact h1.trans h2
          _ = (1 + (multiAbs α : ℝ)) ^ d := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hexp_cancel : Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ))) *
          Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) = Real.exp ((1 / 2 : ℝ) * (d : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖polydiscTaylorCoeff d 1 F α * Real.sqrt (multiFactorial α)‖
          ≤ (C * Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ))) *
              (((d : ℝ) + 1) * (1 + (multiAbs α : ℝ))) ^ r) *
              Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
              (1 + (multiAbs α : ℝ)) ^ d :=
            hcb.trans (mul_le_mul_of_nonneg_left hprod_sqrt (by positivity))
        _ = C * (Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ))) *
              Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ))) *
              ((d : ℝ) + 1) ^ r *
              ((1 + (multiAbs α : ℝ)) ^ r * (1 + (multiAbs α : ℝ)) ^ d) := by
            rw [mul_pow]; ring
        _ = M₀ * (1 + (multiAbs α : ℝ)) ^ (r + d) := by
            rw [hexp_cancel, ← pow_add]
    obtain ⟨sₛ, Cₛ, hCₛ, hsem⟩ :=
      SchwartzMap.exists_pow_mul_norm_hermiteCoeffCLM_le d (r + d + 2 * d)
    let S₀ : ℝ := ∑' α : Fin d → ℕ, ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹
    have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun _ ↦ by positivity
    have hsum_term : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        Summable fun α : Fin d → ℕ ↦ u.coeff α * SchwartzMap.hermiteCoeffCLM d α φ := by
      intro φ
      refine ((summable_inv_one_add_multiAbs_pow_two_mul d).mul_left
        (M₀ * Cₛ * (sₛ.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ)
        ).of_norm_bounded fun α ↦ ?_
      rw [norm_mul]
      have h1add_pos : (0 : ℝ) < 1 + (multiAbs α : ℝ) := by positivity
      have hc_phi : ‖SchwartzMap.hermiteCoeffCLM d α φ‖ ≤
          Cₛ * (sₛ.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ /
            (1 + (multiAbs α : ℝ)) ^ (r + d + 2 * d) := by
        rw [le_div_iff₀ (pow_pos h1add_pos _), mul_comm]
        simpa [multiAbs_def] using hsem φ α
      calc ‖u.coeff α‖ * ‖SchwartzMap.hermiteCoeffCLM d α φ‖
          ≤ (M₀ * (1 + (multiAbs α : ℝ)) ^ (r + d)) *
              (Cₛ * (sₛ.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ /
                (1 + (multiAbs α : ℝ)) ^ (r + d + 2 * d)) :=
            mul_le_mul (hcoeff_bound α) hc_phi (norm_nonneg _) (by positivity)
        _ = (M₀ * Cₛ * (sₛ.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ) *
              ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ := by
            have hpow_sp : (1 + (multiAbs α : ℝ)) ^ (r + d + 2 * d) =
                (1 + (multiAbs α : ℝ)) ^ (r + d) * (1 + (multiAbs α : ℝ)) ^ (2 * d) := by ring
            rw [hpow_sp]; field_simp [h1add_pos.ne']
    let T_lm : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun φ ↦ ∑' α : Fin d → ℕ, u.coeff α * SchwartzMap.hermiteCoeffCLM d α φ
        map_add' := fun φ₁ φ₂ ↦ by
          simp_rw [map_add, mul_add]
          exact ((hsum_term φ₁).hasSum.add (hsum_term φ₂).hasSum).tsum_eq
        map_smul' := fun c φ ↦ by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply]
          have hmul : ∀ α : Fin d → ℕ,
              u.coeff α * (c * SchwartzMap.hermiteCoeffCLM d α φ) =
                c * (u.coeff α * SchwartzMap.hermiteCoeffCLM d α φ) := fun _ ↦ by ring
          simp_rw [hmul]
          exact ((hsum_term φ).hasSum.mul_left c).tsum_eq }
    have hcont_T : Continuous T_lm := by
      refine WithSeminorms.continuous_of_isBounded
        (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
        (norm_withSeminorms ℂ ℂ) T_lm (Seminorm.IsBounded.of_real fun _ ↦ ?_)
      refine ⟨sₛ, M₀ * Cₛ * S₀, fun φ ↦ ?_⟩
      simp only [coe_normSeminorm]
      have hdom : ∀ α : Fin d → ℕ,
          ‖u.coeff α * SchwartzMap.hermiteCoeffCLM d α φ‖ ≤
            (M₀ * Cₛ * (sₛ.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ) *
              ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ := fun α ↦ by
        rw [norm_mul]
        have h1add_pos : (0 : ℝ) < 1 + (multiAbs α : ℝ) := by positivity
        have hc_phi : ‖SchwartzMap.hermiteCoeffCLM d α φ‖ ≤
            Cₛ * (sₛ.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ /
              (1 + (multiAbs α : ℝ)) ^ (r + d + 2 * d) := by
          rw [le_div_iff₀ (pow_pos h1add_pos _), mul_comm]
          simpa [multiAbs_def] using hsem φ α
        calc ‖u.coeff α‖ * ‖SchwartzMap.hermiteCoeffCLM d α φ‖
            ≤ (M₀ * (1 + (multiAbs α : ℝ)) ^ (r + d)) *
                (Cₛ * (sₛ.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ /
                  (1 + (multiAbs α : ℝ)) ^ (r + d + 2 * d)) :=
              mul_le_mul (hcoeff_bound α) hc_phi (norm_nonneg _) (by positivity)
          _ = (M₀ * Cₛ * (sₛ.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ) *
                ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ := by
              have hpow_sp : (1 + (multiAbs α : ℝ)) ^ (r + d + 2 * d) =
                  (1 + (multiAbs α : ℝ)) ^ (r + d) * (1 + (multiAbs α : ℝ)) ^ (2 * d) := by ring
              rw [hpow_sp]; field_simp [h1add_pos.ne']
      calc ‖∑' α : Fin d → ℕ, u.coeff α * SchwartzMap.hermiteCoeffCLM d α φ‖
          ≤ ∑' α : Fin d → ℕ, ‖u.coeff α * SchwartzMap.hermiteCoeffCLM d α φ‖ :=
            norm_tsum_le_tsum_norm (hsum_term φ).norm
        _ ≤ ∑' α : Fin d → ℕ,
              (M₀ * Cₛ * (sₛ.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ) *
                ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ :=
            (hsum_term φ).norm.tsum_le_tsum hdom
              ((summable_inv_one_add_multiAbs_pow_two_mul d).mul_left _)
        _ = M₀ * Cₛ * S₀ *
              (sₛ.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ := by
            rw [tsum_mul_left]; dsimp only [S₀]; ring
    let T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
      UniformConvergenceCLM.ofFun (RingHom.id ℂ) ℂ
        {s : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ) | Finite s} ⟨T_lm, hcont_T⟩
    have hTu : temperedToPilipovicDualLM d T = u := by
      ext α
      rw [temperedToPilipovicDualLM_coeff]
      change ∑' β : Fin d → ℕ, u.coeff β *
        SchwartzMap.hermiteCoeffCLM d β (SchwartzMap.hermitePiSchwartz d α) = u.coeff α
      simp only [SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz, mul_ite, mul_one, mul_zero]
      exact (tsum_eq_single α fun β hβ ↦ ite_eq_right_iff.2 fun h ↦ absurd h hβ).trans
        (ite_eq_left_iff.2 fun h ↦ absurd rfl h)
    exact ⟨T, by ext z; rw [bargmannTransformTempered_def, hTu, hu]⟩

/-! ### Bargmann–Fock Hilbert space $A^2(\mathbf{C}^d)$ and reproducing kernel -/

/-- The Bargmann–Fock Hilbert space $A^2(\mathbf{C}^d)$ realized via its orthonormal
monomial basis $\{z^\alpha / \sqrt{\alpha!}\}_{\alpha \in \mathbf{N}^d}$ as
`lp (fun _ : Fin d → ℕ ↦ ℂ) 2` (Remark 2.3). -/
abbrev BargmannFockSpace (d : ℕ) : Type :=
  lp (fun _ : Fin d → ℕ ↦ ℂ) 2

private theorem fockStepConst_exists (d : ℕ) (h : ℝ) (hh : 0 < h) :
    ∃ C > 0, ∀ α : Fin d → ℕ,
      1 / (Real.sqrt (multiFactorial α) * h ^ multiAbs α) ≤ C := by
  by_cases hh1 : 1 ≤ h
  · refine ⟨1, zero_lt_one, fun α ↦ ?_⟩
    have hsqrt1 : 1 ≤ Real.sqrt (multiFactorial α) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (Nat.one_le_cast.2 (multiFactorial_pos α))
    have hpow1 : 1 ≤ h ^ multiAbs α := one_le_pow₀ hh1
    have hden1 : 1 ≤ Real.sqrt (multiFactorial α) * h ^ multiAbs α :=
      one_le_mul_of_one_le_of_one_le hsqrt1 hpow1
    exact div_le_one_of_le₀ hden1 (by positivity)
  · push Not at hh1
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨1, zero_lt_one, fun α ↦ by simp [multiAbs_def, multiFactorial_def]⟩
    obtain ⟨C, hC, hdom⟩ := exists_pow_le_factorial ((1 / h) ^ 2 * (d : ℝ)) (by positivity)
    refine ⟨Real.sqrt C + 1, by positivity, fun α ↦ ?_⟩
    have hpow_le : (1 / h) ^ multiAbs α ≤ Real.sqrt C * Real.sqrt (multiFactorial α) := by
      have hs := Real.sqrt_le_sqrt (hdom (multiAbs α))
      rw [sqrt_pow_nonneg (by positivity) _, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), Real.sqrt_mul hC.le] at hs
      have hfact_sqrt : Real.sqrt ((multiAbs α).factorial : ℝ) ≤
          (Real.sqrt (d : ℝ)) ^ multiAbs α * Real.sqrt (multiFactorial α) := by
        have h3 := Real.sqrt_le_sqrt
          (by exact_mod_cast multiAbs_factorial_le_pow_mul_multiFactorial α :
            ((multiAbs α).factorial : ℝ) ≤ ((d : ℝ) ^ multiAbs α) * (multiFactorial α : ℝ))
        rwa [Real.sqrt_mul (by positivity), sqrt_pow_nonneg (Nat.cast_nonneg d) _] at h3
      have hcomb : (1 / h) ^ multiAbs α * (Real.sqrt (d : ℝ)) ^ multiAbs α ≤
          (Real.sqrt C * Real.sqrt (multiFactorial α)) * (Real.sqrt (d : ℝ)) ^ multiAbs α := by
        calc (1 / h) ^ multiAbs α * (Real.sqrt (d : ℝ)) ^ multiAbs α
            = (1 / h * Real.sqrt (d : ℝ)) ^ multiAbs α := (mul_pow _ _ _).symm
          _ ≤ Real.sqrt C * Real.sqrt ((multiAbs α).factorial : ℝ) := hs
          _ ≤ Real.sqrt C * ((Real.sqrt (d : ℝ)) ^ multiAbs α * Real.sqrt (multiFactorial α)) :=
              mul_le_mul_of_nonneg_left hfact_sqrt (Real.sqrt_nonneg _)
          _ = (Real.sqrt C * Real.sqrt (multiFactorial α)) * (Real.sqrt (d : ℝ)) ^ multiAbs α := by
              ring
      exact le_of_mul_le_mul_right hcomb
        (pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hd)) _)
    have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
    have hfrac_le : 1 / (Real.sqrt (multiFactorial α) * h ^ multiAbs α) ≤ Real.sqrt C := by
      rw [div_le_iff₀ (mul_pos hsqrt_pos (pow_pos hh _))]
      have h1 := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hh.le (multiAbs α))
      rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hh.ne')] at h1
      linarith [show Real.sqrt C * Real.sqrt (multiFactorial α) * h ^ multiAbs α =
        Real.sqrt C * (Real.sqrt (multiFactorial α) * h ^ multiAbs α) by ring]
    linarith

/-- Continuous linear embedding $A^2(\mathbf{C}^d) \hookrightarrow \mathcal{H}_\flat'(\mathbf{R}^d)$
(Remark 2.3(2)). -/
def fockToPilipovicDual (d : ℕ) : BargmannFockSpace d →L[ℂ] PilipovicFlatDual d :=
  let lm : BargmannFockSpace d →ₗ[ℂ] PilipovicFlatDual d :=
    { toFun := fun c ↦ ⟨fun α ↦ c α, fun h hh ↦ by
        obtain ⟨C, _, hC⟩ := fockStepConst_exists d h hh
        refine ⟨‖c‖ * C, ?_⟩
        rintro _ ⟨α, rfl⟩
        have hc_le : ‖c α‖ ≤ ‖c‖ := lp.norm_apply_le_norm (by norm_num) c α
        calc ‖c α‖ / (Real.sqrt (multiFactorial α) * h ^ multiAbs α)
            = ‖c α‖ * (1 / (Real.sqrt (multiFactorial α) * h ^ multiAbs α)) := by ring
          _ ≤ ‖c‖ * C := mul_le_mul hc_le (hC α) (by positivity) (norm_nonneg c)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := lm
    cont := by
      refine WithSeminorms.continuous_of_isBounded (norm_withSeminorms ℂ (BargmannFockSpace d))
        (withSeminorms_pilipovicDual d) lm fun h ↦ ?_
      have hh1 : 0 < h.1 := h.2
      obtain ⟨C, hC, hC_bound⟩ := fockStepConst_exists d h.1 hh1
      refine ⟨{()}, ⟨C, hC.le⟩, fun c ↦ ?_⟩
      simp only [Finset.sup_singleton]
      refine ciSup_le fun α ↦ ?_
      have hc_le : ‖c α‖ ≤ ‖c‖ := lp.norm_apply_le_norm (by norm_num) c α
      calc ‖c α‖ / (Real.sqrt (multiFactorial α) * h.1 ^ multiAbs α)
          = ‖c α‖ * (1 / (Real.sqrt (multiFactorial α) * h.1 ^ multiAbs α)) := by ring
        _ ≤ ‖c‖ * C := mul_le_mul hc_le (hC_bound α) (by positivity) (norm_nonneg c)
        _ = C * ‖c‖ := mul_comm _ _ }

theorem injective_fockToPilipovicDual (d : ℕ) : Function.Injective (fockToPilipovicDual d) :=
  fun _ _ h ↦ lp.ext (congrArg PilipovicFlatDual.coeff h)

/-- Evaluation of an element `c : BargmannFockSpace d` as an entire function on `Fin d → ℂ`,
`F_c(z) = ∑' α, c α * z^α / √(α!)` (Remark 2.3). -/
def fockEval (d : ℕ) (c : BargmannFockSpace d) (z : Fin d → ℂ) : ℂ :=
  bargmannTransformPilipovicDual d (fockToPilipovicDual d c) z

theorem fockEval_eq_tsum (d : ℕ) (c : BargmannFockSpace d) (z : Fin d → ℂ) :
    fockEval d c z =
      ∑' α : Fin d → ℕ, c α * (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α) :=
  bargmannTransformPilipovicDual_eq_tsum d (fockToPilipovicDual d c) z

theorem differentiable_fockEval (d : ℕ) (c : BargmannFockSpace d) :
    Differentiable ℂ (fockEval d c) :=
  differentiable_bargmannTransformPilipovicDual d (fockToPilipovicDual d c)

theorem fockEval_injective (d : ℕ) : Function.Injective (fockEval d) :=
  (injective_bargmannTransformPilipovicDual d).comp (injective_fockToPilipovicDual d)

/-- Continuous point evaluation functional `c ↦ fockEval d c z` on `BargmannFockSpace d`. -/
def fockEvalCLM (d : ℕ) (z : Fin d → ℂ) : BargmannFockSpace d →L[ℂ] ℂ :=
  (pilipovicDualPairingCLMLeft d (bargmannKernelPilipovicFlat d z)).comp (fockToPilipovicDual d)

theorem fockEvalCLM_apply (d : ℕ) (z : Fin d → ℂ) (c : BargmannFockSpace d) :
    fockEvalCLM d z c = fockEval d c z := rfl

/-- The Bargmann–Fock reproducing kernel $K_z(w) = e^{(w, z)} = e^{\sum_j w_j \overline{z_j}}$
(`\eqref{Eq:BargmannRepKernel}`, Remark 2.3). -/
def fockReproducingKernel (d : ℕ) (z w : Fin d → ℂ) : ℂ :=
  Complex.exp (∑ j : Fin d, w j * starRingEnd ℂ (z j))

/-- Square-summability of the reproducing kernel coefficients
`α ↦ z̄^α / √(α!)` in `ℓ²(ℕᵈ)`. -/
theorem memℓp_fockReproducingKernel (d : ℕ) (z : Fin d → ℂ) :
    Memℓp (fun α : Fin d → ℕ ↦
      (∏ j : Fin d, (starRingEnd ℂ (z j)) ^ (α j)) / Real.sqrt (multiFactorial α)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat]
  have hcoord : ∀ j : Fin d, Summable fun n : ℕ ↦ (‖z j‖ ^ 2) ^ n / (n.factorial : ℝ) :=
    fun j ↦ Real.summable_pow_div_factorial (‖z j‖ ^ 2)
  have hpi := summable_pi_of_summable_coord
    (fun j n ↦ (‖z j‖ ^ 2) ^ n / (n.factorial : ℝ)) hcoord (fun _ _ ↦ by positivity)
  refine hpi.congr fun α ↦ ?_
  have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
  rw [Real.rpow_two, norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg _), norm_prod, multiFactorial_def, Nat.cast_prod,
    ← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_pow, starRingEnd_apply, norm_star, ← pow_mul, ← pow_mul, mul_comm (α j) 2]

/-- The reproducing kernel element $K_z \in A^2(\mathbf{C}^d)$ (`\eqref{Eq:BargmannRepKernel}`,
Remark 2.3). -/
def fockReproducingKernelFock (d : ℕ) (z : Fin d → ℂ) : BargmannFockSpace d :=
  ⟨fun α ↦ (∏ j : Fin d, (starRingEnd ℂ (z j)) ^ (α j)) / Real.sqrt (multiFactorial α),
    memℓp_fockReproducingKernel d z⟩

@[simp]
theorem fockReproducingKernelFock_apply (d : ℕ) (z : Fin d → ℂ) (α : Fin d → ℕ) :
    fockReproducingKernelFock d z α =
      (∏ j : Fin d, (starRingEnd ℂ (z j)) ^ (α j)) / Real.sqrt (multiFactorial α) :=
  rfl

/-- Evaluation of `fockReproducingKernelFock d z` at `w` equals `fockReproducingKernel d z w`
(`\eqref{Eq:BargmannRepKernel}`). -/
theorem fockEval_fockReproducingKernelFock (d : ℕ) (z w : Fin d → ℂ) :
    fockEval d (fockReproducingKernelFock d z) w = fockReproducingKernel d z w := by
  rw [fockEval_eq_tsum, fockReproducingKernel]
  have hcoord : ∀ j : Fin d,
      HasSum (fun n : ℕ ↦ (w j * starRingEnd ℂ (z j)) ^ n / (n.factorial : ℝ))
        (Complex.exp (w j * starRingEnd ℂ (z j))) := fun j ↦ by
    simpa using Complex.exp_eq_exp_ℂ.symm ▸
      (NormedSpace.expSeries_div_hasSum_exp (w j * starRingEnd ℂ (z j)))
  have hpi := hasSum_pi_of_hasSum_coord
    (fun j n ↦ (w j * starRingEnd ℂ (z j)) ^ n / (n.factorial : ℝ))
    (fun j ↦ Complex.exp (w j * starRingEnd ℂ (z j))) hcoord fun j ↦ by
      exact (hcoord j).summable.norm.congr fun n ↦ by
        simp [norm_pow, div_eq_mul_inv, mul_comm]
  rw [Complex.exp_sum, ← hpi.tsum_eq]
  refine tsum_congr fun α ↦ ?_
  rw [fockReproducingKernelFock_apply, multiFactorial_def, Nat.cast_prod,
    Real.sqrt_prod _ (fun _ _ ↦ Nat.cast_nonneg _)]
  push_cast
  rw [div_mul_eq_mul_div, div_div, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsq_c : (Real.sqrt ((α j).factorial : ℝ) : ℂ) * (Real.sqrt ((α j).factorial : ℝ) : ℂ) =
      (((α j).factorial : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [hsq_c, mul_pow, mul_comm ((w j) ^ (α j))]
  norm_cast

/-- Reproducing kernel property $F(z) = (F, K_z)_{A^2}$ (`\eqref{Eq:BargmannRepKernel}`,
Remark 2.3). -/
theorem inner_fockReproducingKernelFock (d : ℕ) (z : Fin d → ℂ) (c : BargmannFockSpace d) :
    inner ℂ (fockReproducingKernelFock d z) c = fockEval d c z := by
  rw [lp.inner_eq_tsum, fockEval_eq_tsum]
  refine tsum_congr fun α ↦ ?_
  simp only [RCLike.inner_apply, fockReproducingKernelFock_apply, map_div₀, map_prod, map_pow,
    starRingEnd_self_apply, Complex.conj_ofReal]
  ring

/-- Canonical isometric identification between `L²(ℝᵈ)` on `EuclideanSpace ℝ (Fin d)`
and `L²` on the product space `Fin d → ℝ`. -/
def lpEuclideanEquiv (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
  let hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    (f := MeasurableEquiv.toLp 2 (Fin d → ℝ))
    (g := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)
    hmp1.symm hmp1 (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- The Bargmann transform as an isometric isomorphism
$\mathfrak{V}_d : L^2(\mathbf{R}^d) \xrightarrow{\sim} A^2(\mathbf{C}^d)$ (Remark 2.3). -/
def bargmannTransformLp (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ] BargmannFockSpace d :=
  (lpEuclideanEquiv d).trans (TauCeti.hermiteFunctionPiBasis ℂ (Fin d)).repr

/-- Compatibility of `bargmannTransformLp` with the distributional Bargmann transform
`bargmannTransformTempered` on `L²(ℝᵈ)` (Remark 2.3). -/
theorem fockEval_bargmannTransformLp (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (z : Fin d → ℂ) :
    fockEval d (bargmannTransformLp d f) z =
      bargmannTransformTempered d
        (MeasureTheory.Lp.toTemperedDistributionCLM ℂ
          (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 f) z := by
  rw [fockEval_eq_tsum, bargmannTransformTempered_def, bargmannTransformPilipovicDual_eq_tsum]
  refine tsum_congr fun α ↦ ?_
  congr 2
  simp only [temperedToPilipovicDualLM_coeff, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply, smul_eq_mul]
  change (TauCeti.hermiteFunctionPiBasis ℂ (Fin d)).repr (lpEuclideanEquiv d f) α =
    ∫ x : EuclideanSpace ℝ (Fin d), SchwartzMap.hermitePiSchwartz d α x * f x
  rw [TauCeti.hermiteFunctionPiBasis_repr_eq_integral]
  have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  change (∫ x : Fin d → ℝ,
      (∏ i, (algebraMap ℝ ℂ) (TauCeti.hermiteFunction (α i) (x i))) *
        ((lpEuclideanEquiv d) f : (Fin d → ℝ) → ℂ) x ∂volume) =
    ∫ x : EuclideanSpace ℝ (Fin d), SchwartzMap.hermitePiSchwartz d α x * f x
  rw [← hmp1.symm.integral_comp'
    (g := fun y : EuclideanSpace ℝ (Fin d) ↦
      SchwartzMap.hermitePiSchwartz d α y * f y)]
  refine integral_congr_ae ?_
  have hae := MeasureTheory.Lp.coeFn_compMeasurePreserving f hmp1.symm
  filter_upwards [hae] with x hx
  have hlp : (lpEuclideanEquiv d) f =
      MeasureTheory.Lp.compMeasurePreserving _ hmp1.symm f :=
    MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv_apply ℂ hmp1.symm hmp1 _ f
  rw [hlp, hx, Function.comp_apply, SchwartzMap.hermitePiSchwartz_apply]
  rfl

/-! ### Weyl map and Bargmann–Weyl intertwining
(`\eqref{Eq:WeylMap}`, `\eqref{Eq:BargTranslMod}`) -/

/-- The Weyl map $(W_w F)(z) = e^{-\frac{1}{2}|w|^2 + (z, w)} F(z - w)$ on functions
`F : (Fin d → ℂ) → ℂ` (`\eqref{Eq:WeylMap}`). -/
def weylMap (d : ℕ) (w : Fin d → ℂ) (F : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) +
    ∑ j : Fin d, z j * starRingEnd ℂ (w j)) * F (z - w)

/-- Bargmann–Weyl intertwining identity (`\eqref{Eq:BargTranslMod}`, `main.tex:1485–1495`):
$\mathfrak{V}_d(e^{i\langle\cdot, \xi\rangle} T(\cdot - x))(z) =
e^{\frac{i}{2}\langle x, \xi\rangle} (W_{\overline{w}/\sqrt{2}}(\mathfrak{V}_d T))(z)$
where $w = x + i\xi \in \mathbf{C}^d$. -/
theorem bargmannTransformTempered_tfShiftTempered (d : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (z : Fin d → ℂ) :
    bargmannTransformTempered d (tfShiftTempered x ξ T) z =
      Complex.exp (Complex.I / 2 * (⟪x, ξ⟫ : ℂ)) *
        weylMap d (fun j ↦ starRingEnd ℂ ((x j : ℂ) + Complex.I * (ξ j : ℂ)) / Real.sqrt 2)
          (bargmannTransformTempered d T) z := by
  let w : Fin d → ℂ := fun j ↦ (x j : ℂ) + Complex.I * (ξ j : ℂ)
  let u : Fin d → ℂ := fun j ↦ starRingEnd ℂ (w j) / Real.sqrt 2
  let c : ℂ := Complex.exp (Complex.I / 2 * (⟪x, ξ⟫ : ℂ)) *
    Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖u j‖ ^ 2 : ℝ) : ℂ)) +
      ∑ j : Fin d, z j * starRingEnd ℂ (u j))
  rw [bargmannTransformTempered_eq_pairing, tfShiftTempered_apply, weylMap,
    bargmannTransformTempered_eq_pairing, ← mul_assoc]
  have hschwartz : translateSchwartz (-x) (modulateSchwartz ξ (bargmannKernelPilipovicFlat d z).1) =
      c • (bargmannKernelPilipovicFlat d (z - u)).1 := by
    ext y
    simp only [translateSchwartz_apply, modulateSchwartz_apply, smul_apply,
      smul_eq_mul, sub_neg_eq_add, bargmannKernelPilipovicFlat_apply, bargmannKernel_def,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hsqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hsqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
    have hexp_eq : Complex.I * (⟪y + x, ξ⟫ : ℂ) +
        (-(1 / 2 : ℂ) * ((∑ j : Fin d, z j ^ 2) +
            ((∑ j : Fin d, ((y + x).ofLp j) ^ 2 : ℝ) : ℂ)) +
          (Real.sqrt 2 : ℝ) * ∑ j : Fin d, z j * (((y + x) j : ℝ) : ℂ)) =
        (Complex.I / 2 * (⟪x, ξ⟫ : ℂ) +
          (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖u j‖ ^ 2 : ℝ) : ℂ)) +
            ∑ j : Fin d, z j * starRingEnd ℂ (u j))) +
        (-(1 / 2 : ℂ) * ((∑ j : Fin d, (z - u) j ^ 2) +
            ((∑ j : Fin d, (y.ofLp j) ^ 2 : ℝ) : ℂ)) +
          (Real.sqrt 2 : ℝ) * ∑ j : Fin d, (z - u) j * ((y j : ℝ) : ℂ)) := by
      have hinner_yx : (⟪y + x, ξ⟫ : ℂ) =
          ∑ j : Fin d, (((y j : ℝ) : ℂ) + (x j : ℝ)) * (ξ j : ℝ) := by
        rw [PiLp.inner_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [PiLp.add_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul,
          Complex.ofReal_add]
        ring
      have hinner_x : (⟪x, ξ⟫ : ℂ) = ∑ j : Fin d, ((x j : ℝ) : ℂ) * (ξ j : ℝ) := by
        rw [PiLp.inner_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
        ring
      have hnorm_u : ∀ j : Fin d, ((‖u j‖ ^ 2 : ℝ) : ℂ) =
          (((x j : ℝ) : ℂ) ^ 2 + ((ξ j : ℝ) : ℂ) ^ 2) / 2 := fun j ↦ by
        have h1 : ‖u j‖ ^ 2 = ((x j) ^ 2 + (ξ j) ^ 2) / 2 := by
          simp only [u, w, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          rw [Complex.sq_norm, Complex.normSq_conj, mul_comm Complex.I, Complex.normSq_add_mul_I]
        rw [h1]; push_cast; ring
      rw [hinner_yx, hinner_x]
      simp_rw [hnorm_u]
      simp only [Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum,
        ← Finset.sum_add_distrib, Pi.sub_apply, PiLp.add_apply, Complex.ofReal_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [u, w]
      simp only [map_div₀, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      field_simp [hsqrt2_ne]
      linear_combination
        (4 * (Real.sqrt 2 : ℂ) * (x j : ℂ) * z j +
          2 * Complex.I * (x j : ℂ) * (ξ j : ℂ) -
          (x j : ℂ) ^ 2 + (ξ j : ℂ) ^ 2) * hsqrt2_sq +
        (2 * ((ξ j : ℂ) ^ 2)) * Complex.I_sq
    calc Complex.exp (Complex.I * (⟪y + x, ξ⟫ : ℂ)) *
          (((Real.pi : ℝ) ^ (-(d : ℝ) / 4) : ℝ) *
            Complex.exp (-(1 / 2 : ℂ) * ((∑ j : Fin d, z j ^ 2) +
                ((∑ j : Fin d, ((y + x).ofLp j) ^ 2 : ℝ) : ℂ)) +
              (Real.sqrt 2 : ℝ) * ∑ j : Fin d, z j * (((y + x) j : ℝ) : ℂ)))
        = (((Real.pi : ℝ) ^ (-(d : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (⟪y + x, ξ⟫ : ℂ) +
              (-(1 / 2 : ℂ) * ((∑ j : Fin d, z j ^ 2) +
                  ((∑ j : Fin d, ((y + x).ofLp j) ^ 2 : ℝ) : ℂ)) +
                (Real.sqrt 2 : ℝ) * ∑ j : Fin d, z j * (((y + x) j : ℝ) : ℂ))) := by
            rw [mul_left_comm, ← Complex.exp_add]
      _ = (((Real.pi : ℝ) ^ (-(d : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp ((Complex.I / 2 * (⟪x, ξ⟫ : ℂ) +
              (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖u j‖ ^ 2 : ℝ) : ℂ)) +
                ∑ j : Fin d, z j * starRingEnd ℂ (u j))) +
              (-(1 / 2 : ℂ) * ((∑ j : Fin d, (z - u) j ^ 2) +
                  ((∑ j : Fin d, (y.ofLp j) ^ 2 : ℝ) : ℂ)) +
                (Real.sqrt 2 : ℝ) * ∑ j : Fin d, (z - u) j * ((y j : ℝ) : ℂ))) := by
            rw [hexp_eq]
      _ = c * ((((Real.pi : ℝ) ^ (-(d : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp (-(1 / 2 : ℂ) * ((∑ j : Fin d, (z - u) j ^ 2) +
                ((∑ j : Fin d, (y.ofLp j) ^ 2 : ℝ) : ℂ)) +
              (Real.sqrt 2 : ℝ) * ∑ j : Fin d, (z - u) j * ((y j : ℝ) : ℂ))) := by
            dsimp only [c]; rw [Complex.exp_add, Complex.exp_add]; ring
  rw [hschwartz, map_smul, smul_eq_mul]

/-! ### Hilbert space separability (`Prop:Separability2` and `Prop:Separability`) -/

/-- **Proposition 2.2** (`\label{Prop:Separability2}`, `main.tex:1109–1113`):
Suppose that a complex Hilbert space $\mathcal{H}$ is continuously embedded in
$\mathcal{H}_\flat'(\mathbf{R}^d)$. Then $\mathcal{H}$ is separable. -/
theorem separableSpace_of_continuous_pilipovicDual (d : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : H →L[ℂ] PilipovicFlatDual d) (hι : Function.Injective ι) :
    TopologicalSpace.SeparableSpace H := by
  let ℓ : (Fin d → ℂ) → (H →L[ℂ] ℂ) := fun z ↦
    (pilipovicDualPairingCLMLeft d (bargmannKernelPilipovicFlat d z)).comp ι
  let k : (Fin d → ℂ) → H := fun z ↦ (InnerProductSpace.toDual ℂ H).symm (ℓ z)
  have hk_inner : ∀ (z : Fin d → ℂ) (f : H),
      inner ℂ (k z) f = bargmannTransformPilipovicDual d (ι f) z := fun z f ↦ by
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Fin d → ℂ)
  let S₀ : Submodule ℂ H := Submodule.span ℂ (k '' D)
  let S : Submodule ℂ H := S₀.topologicalClosure
  have hS₀_orth : S₀ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hzero_D : ∀ z ∈ D, bargmannTransformPilipovicDual d (ι f) z = 0 := fun z hz ↦ by
      rw [← hk_inner z f]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_image_of_mem k hz)) hf
    have hzero_all : bargmannTransformPilipovicDual d (ι f) = 0 := by
      ext z
      have hcont : Continuous (bargmannTransformPilipovicDual d (ι f)) :=
        (differentiable_bargmannTransformPilipovicDual d (ι f)).continuous
      exact hD_dense.induction (P := fun z ↦ bargmannTransformPilipovicDual d (ι f) z = 0)
        hzero_D (isClosed_eq hcont continuous_const) z
    have hzero_arg : bargmannTransformPilipovicDual d (ι f) =
        bargmannTransformPilipovicDual d 0 :=
      hzero_all.trans (by ext z; exact (bargmannTransformPilipovicDual_zero d z).symm)
    exact hι ((injective_bargmannTransformPilipovicDual d hzero_arg).trans (map_zero ι).symm)
  have hS_top : S = ⊤ := Submodule.topologicalClosure_eq_top_iff.mpr hS₀_orth
  have hspan_sep : TopologicalSpace.IsSeparable (S₀ : Set H) :=
    (hD_count.image k).isSeparable.span
  have huniv_sep : TopologicalSpace.IsSeparable (Set.univ : Set H) := by
    have hcl : closure (S₀ : Set H) = (S : Set H) := rfl
    rw [hS_top, Submodule.top_coe] at hcl
    rw [← hcl]
    exact hspan_sep.closure
  exact (TopologicalSpace.isSeparable_univ_iff).1 huniv_sep

/-- **Proposition 1.2** (`\label{Prop:Separability}`, `main.tex:585–589`):
Suppose that a complex Hilbert space $\mathcal{H}$ is continuously embedded in
$\mathcal{S}'(\mathbf{R}^d)$. Then $\mathcal{H}$ is separable. -/
theorem separableSpace_of_continuous_tempered (d : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hι : Function.Injective ι) :
    TopologicalSpace.SeparableSpace H := by
  let e := UniformConvergenceCLM.ofFun (RingHom.id ℂ) ℂ
    {s : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ) | Finite s}
  have he : ∀ (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
      (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)), e.symm T φ = T φ := fun T φ ↦
    congrFun (congrArg DFunLike.coe (e.apply_symm_apply T)) φ
  let ι_lm : H →ₗ[ℂ] StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    { toFun := fun f ↦ e.symm (ι f)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun φ ↦ by simp [he, map_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun φ ↦ by simp [he, map_smul] }
  have hι_cont : Continuous ι_lm := by
    refine continuous_of_continuousAt_zero ι_lm ?_
    rw [ContinuousAt, map_zero, ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
    rintro ⟨B, V⟩ ⟨hB, hV⟩
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 hV
    let F : B → (H →L[ℂ] ℂ) := fun φ ↦
      ⟨{ toFun := fun f ↦ ι f φ.1
         map_add' := fun f g ↦ by simp [map_add]
         map_smul' := fun c f ↦ by simp [map_smul] },
        (continuous_eval_const φ.1).comp ι.continuous⟩
    have hF_bdd : ∀ f : H, ∃ C : ℝ, ∀ φ : B, ‖F φ f‖ ≤ C := fun f ↦ by
      obtain ⟨s, C₀, -, hs⟩ := Seminorm.bound_of_continuous
        (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
        ((normSeminorm ℂ ℂ).comp (e.symm (ι f)).toLinearMap)
        (continuous_norm.comp (e.symm (ι f)).continuous)
      choose M₀ hM₀_pos hM₀ using fun p : ℕ × ℕ ↦
        ((WithSeminorms.isVonNBounded_iff_seminorm_bounded
          (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)).1 hB) p
      refine ⟨(C₀ : ℝ) * ∑ p ∈ s, M₀ p, fun φ ↦ ?_⟩
      have hsup : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ.1 ≤
          ∑ p ∈ s, M₀ p :=
        Seminorm.finset_sup_apply_le
          (Finset.sum_nonneg fun p _ ↦ (hM₀_pos p).le)
          fun p hp ↦ (hM₀ p φ.1 φ.2).le.trans
            (Finset.single_le_sum (fun q _ ↦ (hM₀_pos q).le) hp)
      calc ‖F φ f‖ = ‖(e.symm (ι f)) φ.1‖ := by
            change ‖ι f φ.1‖ = _; rw [he]
        _ ≤ (C₀ : ℝ) *
              (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ.1 := hs φ.1
        _ ≤ (C₀ : ℝ) * ∑ p ∈ s, M₀ p := mul_le_mul_of_nonneg_left hsup C₀.coe_nonneg
    obtain ⟨C, hC⟩ := banach_steinhaus hF_bdd
    let C₁ : ℝ := max C 0 + 1
    have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
    filter_upwards [Metric.ball_mem_nhds (0 : H) (div_pos hε hC₁_pos)] with f hf φ hφB
    apply hball
    rw [Metric.mem_ball, dist_zero_right] at hf ⊢
    calc ‖ι_lm f φ‖ = ‖F ⟨φ, hφB⟩ f‖ := by
          change ‖(e.symm (ι f)) φ‖ = ‖ι f φ‖; rw [he]
      _ ≤ ‖F ⟨φ, hφB⟩‖ * ‖f‖ := (F ⟨φ, hφB⟩).le_opNorm f
      _ ≤ C₁ * ‖f‖ := mul_le_mul_of_nonneg_right
            ((hC ⟨φ, hφB⟩).trans (by dsimp only [C₁]; linarith [le_max_left C 0]))
            (norm_nonneg f)
      _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hf hC₁_pos
      _ = ε := mul_div_cancel₀ ε hC₁_pos.ne'
  let ι_strong : H →L[ℂ] StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    ⟨ι_lm, hι_cont⟩
  have hι_strong_inj : Function.Injective ι_strong :=
    fun _ _ h ↦ hι (e.symm.injective h)
  exact separableSpace_of_continuous_pilipovicDual d
    ((strongDualToPilipovicDual d).comp ι_strong)
    ((injective_strongDualToPilipovicDual d).comp hι_strong_inj)

end Papers.arxiv_2407_08435
