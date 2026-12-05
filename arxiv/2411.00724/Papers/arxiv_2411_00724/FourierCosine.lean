module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentina Bucur and Bakhtier Vasiev, "Formation of stationary periodic patterns in a model of two
competing populations with chemotaxis", arXiv:2411.00724 (v1), https://arxiv.org/abs/2411.00724v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Fourier.CosineSeries
public import Papers.arxiv_2411_00724.ChemotaxisPDE

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Truncated Fourier Cosine Expansions and $L^2$ Profile Discrepancy (`arXiv:2411.00724`)

This module formalizes the truncated Fourier cosine ansatz, orthogonality coefficient recovery, and
$L^2$ profile discrepancy error from Sections 3–4 of Bucur–Vasiev (`arXiv:2411.00724v1`):

1. **Truncated Fourier cosine series (`\eqref{twospecies_Fouriersol}`)**:
   - `cosineSeries`: the `M`-term Fourier cosine expansion `∑ i ≤ M, a i * cos (i * (π / L) * x)`.
   - Regularity (`continuous_cosineSeries`, `contDiff_cosineSeries`), exact first and second
     derivatives (`deriv_cosineSeries`, `deriv_deriv_cosineSeries`), and automatic homogeneous
     Neumann boundary conditions on `(0, L)` (`hasNeumannBC_cosineSeries`).
2. **Spectral decomposition (`\eqref{alphas}`)**:
   - `cosineCoeff₀` and `cosineCoeff`: the normalized cosine projection functionals on `(0, L)`.
   - Exact orthogonality recovery for finite cosine expansions (`cosineCoeff₀_cosineSeries`,
     `cosineCoeff_cosineSeries`).
3. **$L^2$ profile discrepancy (`\eqref{erfor}`)**:
   - `profileL2Error`: `∫₀^L (pA x - pN x)^2 dx`, nonnegativity (`profileL2Error_nonneg`), zero
     characterization for continuous profiles (`profileL2Error_eq_zero_iff`), and the exact
     finite-series Parseval formula (`profileL2Error_cosineSeries`).

## Main declarations

* `Papers.arxiv_2411_00724.cosineSeries`, `Papers.arxiv_2411_00724.cosineSeries_def`,
  `Papers.arxiv_2411_00724.cosineSeries_zero`,
  `Papers.arxiv_2411_00724.continuous_cosineSeries`,
  `Papers.arxiv_2411_00724.contDiff_cosineSeries`,
  `Papers.arxiv_2411_00724.deriv_cosineSeries`,
  `Papers.arxiv_2411_00724.deriv_deriv_cosineSeries`,
  `Papers.arxiv_2411_00724.hasNeumannBC_cosineSeries`.
* `Papers.arxiv_2411_00724.cosineCoeff₀`, `Papers.arxiv_2411_00724.cosineCoeff₀_def`,
  `Papers.arxiv_2411_00724.cosineCoeff`, `Papers.arxiv_2411_00724.cosineCoeff_def`,
  `Papers.arxiv_2411_00724.cosineCoeff₀_cosineSeries`,
  `Papers.arxiv_2411_00724.cosineCoeff_cosineSeries`.
* `Papers.arxiv_2411_00724.profileL2Error`, `Papers.arxiv_2411_00724.profileL2Error_def`,
  `Papers.arxiv_2411_00724.profileL2Error_nonneg`,
  `Papers.arxiv_2411_00724.profileL2Error_eq_zero_iff`,
  `Papers.arxiv_2411_00724.profileL2Error_cosineSeries`.

## Source correspondence

Read against `manuscript_arxiv.tex` (`arXiv:2411.00724v1`):
- Section 3, Eqs. `\eqref{twospecies_Fouriersol}` and `\eqref{alphas}` (lines 329–345):
  `cosineSeries`, `contDiff_cosineSeries`, `hasNeumannBC_cosineSeries`, `cosineCoeff₀`,
  `cosineCoeff`, `cosineCoeff₀_cosineSeries`, `cosineCoeff_cosineSeries`.
- Section 4, Eq. `\eqref{erfor}` (lines 447–450): `profileL2Error`, `profileL2Error_nonneg`,
  `profileL2Error_eq_zero_iff`, `profileL2Error_cosineSeries`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_00724

open MeasureTheory intervalIntegral

/-! ### 1. Truncated Fourier Cosine Series and Orthogonality Recovery -/

/-- Truncated `M`-term Fourier cosine series `x ↦ ∑_{i=0}^M a i * cos (i * (π / L) * x)`. -/
def cosineSeries (L : ℝ) (M : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (M + 1), a i * Real.cos ((i : ℝ) * (Real.pi / L) * x)

/-- Definitional unfolding of `cosineSeries`. -/
theorem cosineSeries_def (L : ℝ) (M : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    cosineSeries L M a x =
      ∑ i ∈ Finset.range (M + 1), a i * Real.cos ((i : ℝ) * (Real.pi / L) * x) :=
  rfl

/-- `cosineSeries` reduces at zero truncation (`M = 0`) to the constant `a 0`. -/
@[simp, grind =]
theorem cosineSeries_zero (L : ℝ) (a : ℕ → ℝ) (x : ℝ) :
    cosineSeries L 0 a x = a 0 := by
  simp [cosineSeries]

/-- Continuity of `cosineSeries L M a`. -/
theorem continuous_cosineSeries (L : ℝ) (M : ℕ) (a : ℕ → ℝ) :
    Continuous (cosineSeries L M a) := by
  unfold cosineSeries
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact continuous_const.mul (Real.continuous_cos.comp (by fun_prop))

/-- Smoothness (`C^∞`, hence `C²`) of `cosineSeries L M a`. -/
theorem contDiff_cosineSeries (L : ℝ) (M : ℕ) (a : ℕ → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (cosineSeries L M a) := by
  unfold cosineSeries
  refine ContDiff.sum fun i _ ↦ ?_
  exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_cosineSeries (L : ℝ) (M : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (cosineSeries L M a)
      (-∑ i ∈ Finset.range (M + 1),
        (i : ℝ) * (Real.pi / L) * a i * Real.sin ((i : ℝ) * (Real.pi / L) * x)) x := by
  unfold cosineSeries
  have hterm : ∀ i ∈ Finset.range (M + 1),
      HasDerivAt (fun y ↦ a i * Real.cos ((i : ℝ) * (Real.pi / L) * y))
        (-((i : ℝ) * (Real.pi / L) * a i * Real.sin ((i : ℝ) * (Real.pi / L) * x))) x := by
    intro i _
    have hmul : HasDerivAt (fun y ↦ (i : ℝ) * (Real.pi / L) * y)
        ((i : ℝ) * (Real.pi / L)) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((i : ℝ) * (Real.pi / L))
    exact (hmul.cos.const_mul (a i)).congr_deriv (by ring)
  simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum hterm

private lemma hasDerivAt_deriv_cosineSeries (L : ℝ) (M : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (deriv (cosineSeries L M a))
      (-∑ i ∈ Finset.range (M + 1),
        ((i : ℝ) * (Real.pi / L)) ^ 2 * a i * Real.cos ((i : ℝ) * (Real.pi / L) * x)) x := by
  have hd : deriv (cosineSeries L M a) = fun y ↦
      -∑ i ∈ Finset.range (M + 1),
        (i : ℝ) * (Real.pi / L) * a i * Real.sin ((i : ℝ) * (Real.pi / L) * y) := by
    funext y
    exact (hasDerivAt_cosineSeries L M a y).deriv
  rw [hd]
  have hterm : ∀ i ∈ Finset.range (M + 1),
      HasDerivAt (fun y ↦ (i : ℝ) * (Real.pi / L) * a i * Real.sin ((i : ℝ) * (Real.pi / L) * y))
        (((i : ℝ) * (Real.pi / L)) ^ 2 * a i * Real.cos ((i : ℝ) * (Real.pi / L) * x)) x := by
    intro i _
    have hmul : HasDerivAt (fun y ↦ (i : ℝ) * (Real.pi / L) * y)
        ((i : ℝ) * (Real.pi / L)) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((i : ℝ) * (Real.pi / L))
    exact (hmul.sin.const_mul ((i : ℝ) * (Real.pi / L) * a i)).congr_deriv (by ring)
  exact (HasDerivAt.fun_sum hterm).neg

/-- Exact first derivative of `cosineSeries L M a` at `x`. -/
theorem deriv_cosineSeries (L : ℝ) (M : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    deriv (cosineSeries L M a) x =
      -∑ i ∈ Finset.range (M + 1),
        (i : ℝ) * (Real.pi / L) * a i * Real.sin ((i : ℝ) * (Real.pi / L) * x) :=
  (hasDerivAt_cosineSeries L M a x).deriv

/-- Exact second derivative of `cosineSeries L M a` at `x`. -/
theorem deriv_deriv_cosineSeries (L : ℝ) (M : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    deriv (deriv (cosineSeries L M a)) x =
      -∑ i ∈ Finset.range (M + 1),
        ((i : ℝ) * (Real.pi / L)) ^ 2 * a i * Real.cos ((i : ℝ) * (Real.pi / L) * x) :=
  (hasDerivAt_deriv_cosineSeries L M a x).deriv

/-- Every finite cosine expansion `cosineSeries L M a` satisfies homogeneous Neumann boundary
conditions on `(0, L)` when `L ≠ 0`. -/
theorem hasNeumannBC_cosineSeries {L : ℝ} (hL : L ≠ 0) (M : ℕ) (a : ℕ → ℝ) :
    HasNeumannBC L (cosineSeries L M a) := by
  rw [hasNeumannBC_iff]
  have hd0 := hasDerivAt_cosineSeries L M a 0
  have hdL := hasDerivAt_cosineSeries L M a L
  have hval0 : (-∑ i ∈ Finset.range (M + 1),
      (i : ℝ) * (Real.pi / L) * a i * Real.sin ((i : ℝ) * (Real.pi / L) * 0)) = 0 := by
    simp
  have hvalL : (-∑ i ∈ Finset.range (M + 1),
      (i : ℝ) * (Real.pi / L) * a i * Real.sin ((i : ℝ) * (Real.pi / L) * L)) = 0 := by
    simp only [neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have harg : (i : ℝ) * (Real.pi / L) * L = (i : ℝ) * Real.pi := by
      field_simp [hL]
    rw [harg, Real.sin_nat_mul_pi, mul_zero]
  exact ⟨hd0.congr_deriv hval0, hdL.congr_deriv hvalL⟩

/-- Zeroth Fourier cosine coefficient Eq. `\eqref{alphas}`: `α₀ = (1 / L) * ∫₀^L u(x) dx`. -/
def cosineCoeff₀ (L : ℝ) (u : ℝ → ℝ) : ℝ :=
  (1 / L) * ∫ x in (0 : ℝ)..L, u x

/-- Mode-`m` (`m > 0`) Fourier cosine coefficient Eq. `\eqref{alphas}`:
`α_m = (2 / L) * ∫₀^L u(x) cos (m π x / L) dx`. -/
def cosineCoeff (L : ℝ) (u : ℝ → ℝ) (m : ℕ) : ℝ :=
  (2 / L) * ∫ x in (0 : ℝ)..L, u x * Real.cos ((m : ℝ) * Real.pi * x / L)

/-- Definitional unfolding of `cosineCoeff₀`. -/
theorem cosineCoeff₀_def (L : ℝ) (u : ℝ → ℝ) :
    cosineCoeff₀ L u = (1 / L) * ∫ x in (0 : ℝ)..L, u x :=
  rfl

/-- Definitional unfolding of `cosineCoeff`. -/
theorem cosineCoeff_def (L : ℝ) (u : ℝ → ℝ) (m : ℕ) :
    cosineCoeff L u m = (2 / L) * ∫ x in (0 : ℝ)..L, u x * Real.cos ((m : ℝ) * Real.pi * x / L) :=
  rfl

private lemma cos_freq_eq (L : ℝ) (i x : ℝ) :
    i * (Real.pi / L) * x = i * Real.pi * (x - 0) / (L - 0) := by
  ring

private lemma intervalIntegrable_cos_mul_cos (L : ℝ) (m n : ℕ) :
    IntervalIntegrable
      (fun x ↦ Real.cos ((m : ℝ) * Real.pi * (x - 0) / (L - 0)) *
        Real.cos ((n : ℝ) * Real.pi * (x - 0) / (L - 0))) volume 0 L :=
  ((Real.continuous_cos.comp (by fun_prop)).mul
    (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _

/-- **Exact zeroth-coefficient recovery**: for `L ≠ 0`,
`cosineCoeff₀ L (cosineSeries L M a) = a 0`. -/
theorem cosineCoeff₀_cosineSeries {L : ℝ} (hL : L ≠ 0) (M : ℕ) (a : ℕ → ℝ) :
    cosineCoeff₀ L (cosineSeries L M a) = a 0 := by
  rw [cosineCoeff₀_def]
  have hint : ∫ x in (0 : ℝ)..L, cosineSeries L M a x = L * a 0 := by
    unfold cosineSeries
    have hfun : (fun x ↦ ∑ i ∈ Finset.range (M + 1), a i * Real.cos ((i : ℝ) * (Real.pi / L) * x)) =
        fun x ↦ ∑ i ∈ Finset.range (M + 1),
          a i * (Real.cos ((i : ℝ) * Real.pi * (x - 0) / (L - 0)) *
            Real.cos ((0 : ℕ) * Real.pi * (x - 0) / (L - 0))) := by
      funext x
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [cos_freq_eq]
    rw [hfun, intervalIntegral.integral_finsetSum]
    · have h0 : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
      rw [Finset.sum_eq_single 0]
      · have h0fun : (fun x ↦ a 0 * (Real.cos ((0 : ℕ) * Real.pi * (x - 0) / (L - 0)) *
            Real.cos ((0 : ℕ) * Real.pi * (x - 0) / (L - 0)))) = fun _ ↦ a 0 := by
          funext x; simp
        rw [h0fun, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      · intro i _ hi0
        rw [intervalIntegral.integral_const_mul,
          TauCeti.integral_cos_mul_cos_eq_zero hi0, mul_zero]
      · intro hnot; exact absurd h0 hnot
    · intro i _
      exact ((intervalIntegrable_cos_mul_cos L i 0).const_mul (a i))
  rw [hint]
  field_simp [hL]

/-- **Exact positive-mode coefficient recovery**: for `L ≠ 0` and `0 < m`,
`cosineCoeff L (cosineSeries L M a) m = if m ≤ M then a m else 0`. -/
theorem cosineCoeff_cosineSeries {L : ℝ} (hL : L ≠ 0) (M m : ℕ) (hm : 0 < m) (a : ℕ → ℝ) :
    cosineCoeff L (cosineSeries L M a) m = if m ≤ M then a m else 0 := by
  rw [cosineCoeff_def]
  have hfun : (fun x ↦ cosineSeries L M a x * Real.cos ((m : ℝ) * Real.pi * x / L)) =
      fun x ↦ ∑ i ∈ Finset.range (M + 1),
        a i * (Real.cos ((i : ℝ) * Real.pi * (x - 0) / (L - 0)) *
          Real.cos ((m : ℝ) * Real.pi * (x - 0) / (L - 0))) := by
    funext x
    unfold cosineSeries
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, cos_freq_eq L i x]
    simp
  rw [hfun, intervalIntegral.integral_finsetSum]
  · by_cases hmM : m ≤ M
    · simp only [hmM, ↓reduceIte]
      have hmem : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmM)
      rw [Finset.sum_eq_single m]
      · rw [intervalIntegral.integral_const_mul]
        have hsq : ∫ x in (0 : ℝ)..L,
            Real.cos ((m : ℝ) * Real.pi * (x - 0) / (L - 0)) *
              Real.cos ((m : ℝ) * Real.pi * (x - 0) / (L - 0)) = L / 2 := by
          have h := TauCeti.integral_cos_sq_pos (a := (0 : ℝ)) (b := L) hm
          simpa [sq] using h
        rw [hsq]
        field_simp [hL]
      · intro i _ him
        rw [intervalIntegral.integral_const_mul,
          TauCeti.integral_cos_mul_cos_eq_zero him, mul_zero]
      · intro hnot; exact absurd hmem hnot
    · simp only [hmM, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      · ring
      · intro i hi
        have him : i ≠ m := by
          intro h; subst h; exact hmM (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        rw [intervalIntegral.integral_const_mul,
          TauCeti.integral_cos_mul_cos_eq_zero him, mul_zero]
  · intro i _
    exact (intervalIntegrable_cos_mul_cos L i m).const_mul (a i)

/-- **`L²` discrepancy error Eq. `\eqref{erfor}`**: `ER = ∫₀^L (P_A x - P_N x) ^ 2 dx`. -/
def profileL2Error (L : ℝ) (pA pN : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (pA x - pN x) ^ 2

/-- Definitional unfolding of `profileL2Error`. -/
theorem profileL2Error_def (L : ℝ) (pA pN : ℝ → ℝ) :
    profileL2Error L pA pN = ∫ x in (0 : ℝ)..L, (pA x - pN x) ^ 2 :=
  rfl

/-- Nonnegativity of `profileL2Error` on `Set.Icc 0 L` when `0 ≤ L`. -/
theorem profileL2Error_nonneg {L : ℝ} (hL : 0 ≤ L) (pA pN : ℝ → ℝ) :
    0 ≤ profileL2Error L pA pN := by
  rw [profileL2Error_def]
  exact intervalIntegral.integral_nonneg hL fun x _ ↦ sq_nonneg _

/-- For continuous profiles on `[0, L]` with `0 < L`, `profileL2Error L pA pN = 0` if and only if
`pA` and `pN` agree pointwise on `[0, L]`. -/
theorem profileL2Error_eq_zero_iff {L : ℝ} (hL : 0 < L) {pA pN : ℝ → ℝ}
    (hpA : ContinuousOn pA (Set.Icc 0 L)) (hpN : ContinuousOn pN (Set.Icc 0 L)) :
    profileL2Error L pA pN = 0 ↔ ∀ x ∈ Set.Icc 0 L, pA x = pN x := by
  rw [profileL2Error_def]
  have hsq : ContinuousOn (fun x ↦ (pA x - pN x) ^ 2) (Set.Icc 0 L) :=
    (hpA.sub hpN).pow 2
  have hint : IntervalIntegrable (fun x ↦ (pA x - pN x) ^ 2) volume 0 L :=
    hsq.intervalIntegrable_of_Icc hL.le
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hL.le
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
  constructor
  · intro hae
    have hae' : (fun x ↦ (pA x - pN x) ^ 2) =ᵐ[volume.restrict (Set.Icc 0 L)] 0 := by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
    have heq := Measure.eqOn_Icc_of_ae_eq (μ := volume) hL.ne hae' hsq continuousOn_const
    intro x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (heq hx))
  · intro h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp [h x ⟨hx.1.le, hx.2⟩]

/-- Exact `L²` discrepancy (`∫ x in (0 : ℝ)..L`) between two `M`-term Fourier cosine expansions
for arbitrary `L : ℝ` (orthogonality / finite-series Parseval identity). -/
theorem profileL2Error_cosineSeries (L : ℝ) (M : ℕ) (a b : ℕ → ℝ) :
    profileL2Error L (cosineSeries L M a) (cosineSeries L M b) =
      L * (a 0 - b 0) ^ 2 + (L / 2) * ∑ i ∈ Finset.Ico 1 (M + 1), (a i - b i) ^ 2 := by
  rw [profileL2Error_def]
  have hdiff : (fun x ↦ (cosineSeries L M a x - cosineSeries L M b x) ^ 2) =
      fun x ↦ ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        ((a i - b i) * (a j - b j)) *
          (Real.cos ((i : ℝ) * Real.pi * (x - 0) / (L - 0)) *
            Real.cos ((j : ℝ) * Real.pi * (x - 0) / (L - 0))) := by
    funext x
    have hsub : cosineSeries L M a x - cosineSeries L M b x =
        ∑ i ∈ Finset.range (M + 1),
          (a i - b i) * Real.cos ((i : ℝ) * Real.pi * (x - 0) / (L - 0)) := by
      unfold cosineSeries
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [cos_freq_eq, sub_mul]
    rw [hsub, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff, intervalIntegral.integral_finsetSum]
  · have hinner : ∀ i ∈ Finset.range (M + 1),
        (∫ x in (0 : ℝ)..L, ∑ j ∈ Finset.range (M + 1),
          ((a i - b i) * (a j - b j)) *
            (Real.cos ((i : ℝ) * Real.pi * (x - 0) / (L - 0)) *
              Real.cos ((j : ℝ) * Real.pi * (x - 0) / (L - 0)))) =
          (a i - b i) ^ 2 * (if i = 0 then L else L / 2) := by
      intro i hi
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.sum_eq_single i]
        · rw [intervalIntegral.integral_const_mul]
          have hsq : ∫ x in (0 : ℝ)..L,
              Real.cos ((i : ℝ) * Real.pi * (x - 0) / (L - 0)) *
                Real.cos ((i : ℝ) * Real.pi * (x - 0) / (L - 0)) =
              if i = 0 then L else L / 2 := by
            have h := TauCeti.integral_cos_sq (a := (0 : ℝ)) (b := L) i
            simpa [sq, sub_zero] using h
          rw [hsq]
          ring
        · intro j _ hji
          rw [intervalIntegral.integral_const_mul,
            TauCeti.integral_cos_mul_cos_eq_zero hji.symm, mul_zero]
        · intro hnot; exact absurd hi hnot
      · intro j _
        exact (intervalIntegrable_cos_mul_cos L i j).const_mul _
    rw [Finset.sum_congr rfl hinner]
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
      ext i
      simp [Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [↓reduceIte]
    have htail : ∑ i ∈ Finset.Ico 1 (M + 1),
        (a i - b i) ^ 2 * (if i = 0 then L else L / 2) =
        (L / 2) * ∑ i ∈ Finset.Ico 1 (M + 1), (a i - b i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by
        have := (Finset.mem_Ico.mp hi).1
        omega
      simp [hi0, mul_comm]
    rw [htail]
    ring
  · intro i _
    exact (continuous_finsetSum _ fun j _ ↦
      ((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_cos.comp (by fun_prop))).const_mul _).intervalIntegrable _ _

end Papers.arxiv_2411_00724
