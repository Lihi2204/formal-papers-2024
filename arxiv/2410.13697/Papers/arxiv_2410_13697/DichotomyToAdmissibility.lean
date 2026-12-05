module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević, César M. Silva, Helder
   Vilarinho, "Admissibility and generalized nonuniform dichotomies for nonautonomous random
   dynamical systems", arXiv:2410.13697, https://arxiv.org/abs/2410.13697, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129441. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13697.AdmissibilitySpaces

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# From $\mu$-Dichotomy to Admissibility

Formalizes the forward implication from a $\mu$-dichotomy with respect to a random norm
$\mathcal{N}$ to admissibility of $(\mathcal{Y}_C^\Pi(\tilde{\Omega}),
\mathcal{Y}^0(\tilde{\Omega}))$ in Section 3 of `arXiv:2410.13697`: the forward
$\Theta$-invariant weight $C(\ell, \omega)$, the stable sum $x^{(s)}$ and unstable Lyapunov--Perron
series $x^{(u)}$, their shifted random-norm estimates, joint
strong measurability, telescoping verification of `\label{ADM}`, and homogeneous uniqueness, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_13697.dichotomyAdmissWeight`,
  `Papers.arxiv_2410_13697.dichotomyAdmissWeight_pos`,
  `Papers.arxiv_2410_13697.HasMuDichotomyOn.isSkewShiftRV_dichotomyAdmissWeight`.
- `Papers.arxiv_2410_13697.eq_zero_of_homog_admissWeighted`,
  `Papers.arxiv_2410_13697.HasMuDichotomyOn.exists_isAdmissible`,
  `Papers.arxiv_2410_13697.muDichotomy_implies_admissible`.

## Source correspondence

- `main.tex`, lines 645--736: `dichotomyAdmissWeight` unifies the `\label{7-13}` factor across
  all $\lambda(\ell, \omega) > 0$ via $\eta^{\lambda + 1} / \lambda$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set TopologicalSpace Dynamics
open scoped Topology

/-! ### Admissibility weight and scalar integral-sum estimates -/

/-- Positive weight $C(\ell, \omega) = \lambda(\ell, \omega) /
(2 D(\ell, \omega) \eta^{\lambda(\ell, \omega) + 1})$ associated with a $\mu$-dichotomy. -/
noncomputable def dichotomyAdmissWeight {Ω : Type*} {s : Set Ω} (η : ℝ)
    (lam D : ℕ → ↥s → ℝ) (ℓ : ℕ) (ω : ↥s) : ℝ :=
  lam ℓ ω / (2 * D ℓ ω * η ^ (lam ℓ ω + 1))

theorem dichotomyAdmissWeight_def {Ω : Type*} {s : Set Ω} (η : ℝ)
    (lam D : ℕ → ↥s → ℝ) (ℓ : ℕ) (ω : ↥s) :
    dichotomyAdmissWeight η lam D ℓ ω = lam ℓ ω / (2 * D ℓ ω * η ^ (lam ℓ ω + 1)) := by rfl

@[simp, grind =] theorem dichotomyAdmissWeight_apply {Ω : Type*} {s : Set Ω} (η : ℝ)
    (lam D : ℕ → ↥s → ℝ) (ℓ : ℕ) (ω : ↥s) :
    dichotomyAdmissWeight η lam D ℓ ω = lam ℓ ω / (2 * D ℓ ω * η ^ (lam ℓ ω + 1)) := by rfl

/-- Strict positivity of `dichotomyAdmissWeight η lam D` when `0 < η`, `0 < lam`, and `1 ≤ D`. -/
theorem dichotomyAdmissWeight_pos {Ω : Type*} {s : Set Ω} {η : ℝ} (hη : 0 < η)
    {lam D : ℕ → ↥s → ℝ} (hlam : ∀ ℓ ω, 0 < lam ℓ ω) (hD : ∀ ℓ ω, 1 ≤ D ℓ ω) (ℓ : ℕ) (ω : ↥s) :
    0 < dichotomyAdmissWeight η lam D ℓ ω :=
  div_pos (hlam ℓ ω) (mul_pos (mul_pos zero_lt_two (zero_lt_one.trans_le (hD ℓ ω)))
    (Real.rpow_pos_of_pos hη (lam ℓ ω + 1)))

/-- Forward $\Theta$-invariance and joint measurability of `dichotomyAdmissWeight η lam D` for a
$\mu$-dichotomy on `s`. -/
theorem HasMuDichotomyOn.isSkewShiftRV_dichotomyAdmissWeight {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {θ : ℤ → Ω → Ω} {s : Set Ω}
    {hs : IsZActionInvariant θ s} {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ}
    {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)} {lam D : ℕ → ↥s → ℝ}
    (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) (η : ℝ) :
    IsSkewShiftRV hs (dichotomyAdmissWeight η lam D) :=
  hd.rv_lam.div (((IsSkewShiftRV.const hs 2).mul hd.rv_D).mul
    ((IsSkewShiftRV.const hs η).rpow (hd.rv_lam.add (IsSkewShiftRV.const hs 1))))

private lemma stable_rate_factor_eq {μ_rate : ℕ → ℝ} {η : ℝ} (hμ : IsGrowthRateWith μ_rate η)
    (lam : ℝ) (m j : ℕ) : (growthDiff μ_rate j / μ_rate j) * (μ_rate m / μ_rate j) ^ (-lam) =
      μ_rate m ^ (-lam) * (μ_rate j ^ (lam - 1) * growthDiff μ_rate j) := by
  have hmj : (μ_rate m / μ_rate j) ^ (-lam) = μ_rate m ^ (-lam) * μ_rate j ^ lam := by
    rw [Real.div_rpow (hμ.nonneg m) (hμ.nonneg j), div_eq_mul_inv, ← Real.rpow_neg (hμ.nonneg j),
      neg_neg]
  rw [hmj, Real.rpow_sub (hμ.pos j), Real.rpow_one]; ring

private lemma unstable_rate_factor_eq {μ_rate : ℕ → ℝ} {η : ℝ} (hμ : IsGrowthRateWith μ_rate η)
    (lam : ℝ) (m j : ℕ) : (growthDiff μ_rate j / μ_rate j) * (μ_rate j / μ_rate m) ^ (-lam) =
      μ_rate m ^ lam * (μ_rate j ^ (-(lam + 1)) * growthDiff μ_rate j) := by
  have hjm : (μ_rate j / μ_rate m) ^ (-lam) = μ_rate m ^ lam * μ_rate j ^ (-lam) := by
    rw [Real.div_rpow (hμ.nonneg j) (hμ.nonneg m), div_eq_mul_inv, ← Real.rpow_neg (hμ.nonneg m),
      neg_neg, mul_comm]
  rw [hjm, show -(lam + 1) = -lam - 1 by ring, Real.rpow_sub (hμ.pos j), Real.rpow_one]; ring

private lemma stable_rate_sum_le {μ_rate : ℕ → ℝ} {η lam : ℝ} (hμ : IsGrowthRateWith μ_rate η)
    (hlam : 0 < lam) (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) : μ_rate (ℓ + n) ^ (-lam) *
      ∑ k ∈ Finset.Icc 1 n, μ_rate (ℓ + k) ^ (lam - 1) * growthDiff μ_rate (ℓ + k) ≤
        η ^ (lam + 1) / lam := by
  have hreindex : ∑ k ∈ Finset.Icc 1 n, μ_rate (ℓ + k) ^ (lam - 1) * growthDiff μ_rate (ℓ + k) =
      ∑ j ∈ Finset.Icc (ℓ + 1) (ℓ + n), μ_rate j ^ (lam - 1) * growthDiff μ_rate j :=
    Finset.sum_bij (fun k _ ↦ ℓ + k) (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨j - ℓ, by simp only [Finset.mem_Icc] at hj ⊢; omega,
        by simp only [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)
  rw [hreindex]
  have hsr : ℓ + 1 ≤ ℓ + n := Nat.add_le_add_left hn ℓ
  have hsub_le : μ_rate (ℓ + n + 1) ^ lam - μ_rate (ℓ + 1) ^ lam ≤
      η ^ lam * μ_rate (ℓ + n) ^ lam := by
    refine (sub_le_self _ (Real.rpow_nonneg (hμ.nonneg (ℓ + 1)) lam)).trans ?_
    rw [← Real.mul_rpow hμ.eta_pos.le (hμ.nonneg (ℓ + n))]
    exact Real.rpow_le_rpow (hμ.nonneg (ℓ + n + 1)) (hμ.mul_le (ℓ + n)) hlam.le
  have hcanc : μ_rate (ℓ + n) ^ (-lam) * μ_rate (ℓ + n) ^ lam = 1 := by
    rw [← Real.rpow_add (hμ.pos (ℓ + n)), neg_add_cancel, Real.rpow_zero]
  rcases lt_or_ge lam 1 with hlt | hge
  · have hsum := (sum_rpow_mul_growthDiff_bounds hμ (sub_pos.mpr hlt) (by linarith) hsr).2
    simp only [show -(1 - lam) = lam - 1 by ring, show 1 - (1 - lam) = lam by ring] at hsum
    have h1 : ∑ j ∈ Finset.Icc (ℓ + 1) (ℓ + n), μ_rate j ^ (lam - 1) * growthDiff μ_rate j ≤
        η ^ (1 : ℝ) * μ_rate (ℓ + n) ^ lam / lam := by
      calc ∑ j ∈ Finset.Icc (ℓ + 1) (ℓ + n), μ_rate j ^ (lam - 1) * growthDiff μ_rate j
          ≤ η ^ (1 - lam) * ((η ^ lam * μ_rate (ℓ + n) ^ lam) / lam) :=
            hsum.trans (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hsub_le hlam.le) (Real.rpow_nonneg hμ.eta_pos.le _))
        _ = (η ^ (1 - lam) * η ^ lam) * μ_rate (ℓ + n) ^ lam / lam := by ring
        _ = η ^ (1 : ℝ) * μ_rate (ℓ + n) ^ lam / lam := by
            rw [← Real.rpow_add hμ.eta_pos, sub_add_cancel]
    calc μ_rate (ℓ + n) ^ (-lam) * _
        ≤ η ^ (1 : ℝ) * (μ_rate (ℓ + n) ^ (-lam) * μ_rate (ℓ + n) ^ lam) / lam :=
          (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (hμ.nonneg _) _)).trans_eq (by ring)
      _ = η ^ (1 : ℝ) / lam := by rw [hcanc, mul_one]
      _ ≤ η ^ (lam + 1) / lam := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hμ.one_le_eta (by linarith)) hlam.le
  · have hsum := sum_rpow_mul_growthDiff_le_of_nonneg hμ.isGrowthRate (sub_nonneg.mpr hge) hsr
    rw [sub_add_cancel] at hsum
    calc μ_rate (ℓ + n) ^ (-lam) * _
        ≤ η ^ lam * (μ_rate (ℓ + n) ^ (-lam) * μ_rate (ℓ + n) ^ lam) / lam :=
          (mul_le_mul_of_nonneg_left (hsum.trans (div_le_div_of_nonneg_right hsub_le hlam.le))
            (Real.rpow_nonneg (hμ.nonneg _) _)).trans_eq (by ring)
      _ = η ^ lam / lam := by rw [hcanc, mul_one]
      _ ≤ η ^ (lam + 1) / lam := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hμ.one_le_eta (by linarith)) hlam.le

private lemma unstable_rate_sum_le {μ_rate : ℕ → ℝ} {η lam : ℝ} (hμ : IsGrowthRateWith μ_rate η)
    (hlam : 0 < lam) (m R : ℕ) : μ_rate m ^ lam * ∑ k ∈ Finset.range R,
      μ_rate (m + (k + 1)) ^ (-(lam + 1)) * growthDiff μ_rate (m + (k + 1)) ≤
        η ^ (lam + 1) / lam := by
  rcases R with _ | r
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact div_nonneg (Real.rpow_nonneg hμ.eta_pos.le _) hlam.le
  · have hreindex : ∑ k ∈ Finset.range (r + 1),
        μ_rate (m + (k + 1)) ^ (-(lam + 1)) * growthDiff μ_rate (m + (k + 1)) =
        ∑ j ∈ Finset.Icc (m + 1) (m + (r + 1)), μ_rate j ^ (-(lam + 1)) * growthDiff μ_rate j :=
      Finset.sum_bij (fun k _ ↦ m + (k + 1))
        (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨j - m - 1,
          by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega,
          by simp only [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)
    rw [hreindex]
    have hsum := (sum_rpow_mul_growthDiff_bounds hμ (by linarith : 0 < lam + 1)
      (by linarith : lam + 1 ≠ 1) (by omega : m + 1 ≤ m + (r + 1))).2
    rw [show 1 - (lam + 1) = -lam by ring] at hsum
    have hfrac : (μ_rate (m + (r + 1) + 1) ^ (-lam) - μ_rate (m + 1) ^ (-lam)) / (-lam) ≤
        μ_rate m ^ (-lam) / lam := by
      rw [show (μ_rate (m + (r + 1) + 1) ^ (-lam) - μ_rate (m + 1) ^ (-lam)) / (-lam) =
        (μ_rate (m + 1) ^ (-lam) - μ_rate (m + (r + 1) + 1) ^ (-lam)) / lam by ring]
      exact div_le_div_of_nonneg_right ((sub_le_self _ (Real.rpow_nonneg (hμ.nonneg _) _)).trans
        (Real.rpow_le_rpow_of_nonpos (hμ.pos m) (hμ.le_of_le (Nat.le_succ m))
          (neg_nonpos.mpr hlam.le))) hlam.le
    calc μ_rate m ^ lam * _
        ≤ η ^ (lam + 1) * (μ_rate m ^ lam * μ_rate m ^ (-lam)) / lam :=
          (mul_le_mul_of_nonneg_left
            (hsum.trans (mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg hμ.eta_pos.le _)))
            (Real.rpow_nonneg (hμ.nonneg m) _)).trans_eq (by ring)
      _ = η ^ (lam + 1) / lam := by
          rw [← Real.rpow_add (hμ.pos m), add_neg_cancel, Real.rpow_zero, mul_one]

/-! ### Stable and unstable Green trajectories (`main.tex` lines 658--715) -/

section GreenEstimates
variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω} {s : Set Ω} {hs : IsZActionInvariant θ s}
  {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ} {η : ℝ}
  {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)} {lam D : ℕ → ↥s → ℝ}

private noncomputable def xStable (hs : IsZActionInvariant θ s) (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X))
    (μ_rate : ℕ → ℝ) (P : ℕ → ↥s → (X →L[ℝ] X)) (y : ℕ → ↥s → ℕ → X) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    X := ∑ k ∈ Finset.range (n + 1), (growthRatio μ_rate (ℓ + k))⁻¹ •
      Φ (n - k) (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1
        (P (ℓ + k) (zActionRestrict hs (k : ℤ) ω) (y ℓ ω k))

private lemma xStable_zero (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate : ℕ → ℝ)
    (P : ℕ → ↥s → (X →L[ℝ] X)) (y : AdmissZeroSpace hs N) (ℓ : ℕ) (ω : ↥s) :
    xStable hs Φ μ_rate P y ℓ ω 0 = 0 := by simp [xStable]

private lemma xStable_step (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hs : IsZActionInvariant θ s) (hΦ : IsLinearNRDS θ Φ) (μ_rate : ℕ → ℝ)
    (P : ℕ → ↥s → (X →L[ℝ] X)) (y : ℕ → ↥s → ℕ → X) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    xStable hs Φ μ_rate P y ℓ ω (n + 1) -
        Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (xStable hs Φ μ_rate P y ℓ ω n) =
      (growthRatio μ_rate (ℓ + n + 1))⁻¹ •
        P (ℓ + n + 1) (zActionRestrict hs ((n + 1 : ℕ) : ℤ) ω) (y ℓ ω (n + 1)) := by
  dsimp only [xStable]
  rw [Finset.sum_range_succ, Nat.sub_self, hΦ.zero_apply, ← Nat.add_assoc, map_sum,
    show (∑ k ∈ Finset.range (n + 1), (growthRatio μ_rate (ℓ + k))⁻¹ •
        Φ (n + 1 - k) (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1
          (P (ℓ + k) (zActionRestrict hs (k : ℤ) ω) (y ℓ ω k))) =
      ∑ k ∈ Finset.range (n + 1), Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1
        ((growthRatio μ_rate (ℓ + k))⁻¹ • Φ (n - k) (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1
          (P (ℓ + k) (zActionRestrict hs (k : ℤ) ω) (y ℓ ω k))) from
    Finset.sum_congr rfl fun k hk ↦ by
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hact : θ ((n - k : ℕ) : ℤ) (zActionRestrict hs (k : ℤ) ω).1 =
          (zActionRestrict hs (n : ℤ) ω).1 := by
        rw [coe_zActionRestrict, coe_zActionRestrict, ← hθ.add_apply]; congr 1; omega
      rw [map_smul, show n + 1 - k = 1 + (n - k) by omega, hΦ.add_apply,
        show (ℓ + k) + (n - k) = ℓ + n by omega, hact]]
  exact add_sub_cancel_left _ _

private noncomputable def uTerm (hs : IsZActionInvariant θ s) (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X))
    (μ_rate : ℕ → ℝ) (P : ℕ → ↥s → (X →L[ℝ] X)) (y : ℕ → ↥s → ℕ → X) (ℓ : ℕ) (ω : ↥s) (n m : ℕ) :
    X := (growthRatio μ_rate (ℓ + n + (m + 1)))⁻¹ •
      cocycleBack Φ hs P (m + 1) (ℓ + n) (zActionRestrict hs (n : ℤ) ω) (y ℓ ω (n + (m + 1)))

private noncomputable def xUnstable (hs : IsZActionInvariant θ s) (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X))
    (μ_rate : ℕ → ℝ) (P : ℕ → ↥s → (X →L[ℝ] X)) (y : ℕ → ↥s → ℕ → X) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    X := -∑' m : ℕ, uTerm hs Φ μ_rate P y ℓ ω n m

variable [CompleteSpace X]

private lemma xStable_norm_le (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hμ : IsGrowthRateWith μ_rate η) (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D)
    (y : AdmissZeroSpace hs N) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (xStable hs Φ μ_rate P y ℓ ω n) ≤
      D ℓ ω * ‖y‖ * (η ^ (lam ℓ ω + 1) / lam ℓ ω) := by
  have hD_nn : 0 ≤ D ℓ ω := zero_le_one.trans (hd.one_le_D ℓ ω)
  have hDy_nn : 0 ≤ D ℓ ω * ‖y‖ := mul_nonneg hD_nn y.norm_nonneg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [xStable_zero, N.norm_zero]
    exact mul_nonneg hDy_nn (div_nonneg (Real.rpow_nonneg hμ.eta_pos.le _) (hd.lam_pos ℓ ω).le)
  · dsimp only [xStable]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), y.apply_zero,
      map_zero, map_zero, smul_zero, zero_add, zero_add, Nat.succ_eq_add_one,
      Finset.Ico_add_one_right_eq_Icc]
    refine ((N.sum_le _ _ _ _).trans (Finset.sum_le_sum (g := fun k ↦ D ℓ ω * ‖y‖ *
      (μ_rate (ℓ + n) ^ (-lam ℓ ω) * (μ_rate (ℓ + k) ^ (lam ℓ ω - 1) * growthDiff μ_rate (ℓ + k))))
      fun k hk ↦ ?_)).trans ?_
    · have hkle : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hinv_pos := hμ.isGrowthRate.inv_growthRatio_pos (ℓ + k)
      have hact : zActionRestrict hs ((n - k : ℕ) : ℤ) (zActionRestrict hs (k : ℤ) ω) =
          zActionRestrict hs (n : ℤ) ω := by rw [← zActionRestrict_add hθ hs]; congr 1; omega
      have hest := hd.stable_est (n - k) (ℓ + k) (zActionRestrict hs (k : ℤ) ω) (y ℓ ω k)
      rw [show (ℓ + k) + (n - k) = ℓ + n by omega, hact, hd.rv_D.shift_add hθ k ℓ ω,
        hd.rv_lam.shift_add hθ k ℓ ω] at hest
      have hest' := hest.trans (mul_le_mul_of_nonneg_left (y.pointwise_norm_le ℓ ω k)
        (mul_nonneg hD_nn (Real.rpow_nonneg (hμ.div_pos _ _).le _)))
      rw [N.map_smul, Real.norm_eq_abs, abs_of_pos hinv_pos, growthRatio_inv_eq_div]
      calc (growthDiff μ_rate (ℓ + k) / μ_rate (ℓ + k)) * _
          ≤ D ℓ ω * ‖y‖ * ((growthDiff μ_rate (ℓ + k) / μ_rate (ℓ + k)) *
              (μ_rate (ℓ + n) / μ_rate (ℓ + k)) ^ (-lam ℓ ω)) :=
            (mul_le_mul_of_nonneg_left hest'
              (by rw [← growthRatio_inv_eq_div]; exact hinv_pos.le)).trans_eq (by ring)
        _ = D ℓ ω * ‖y‖ * (μ_rate (ℓ + n) ^ (-lam ℓ ω) *
              (μ_rate (ℓ + k) ^ (lam ℓ ω - 1) * growthDiff μ_rate (ℓ + k))) := by
            rw [stable_rate_factor_eq hμ]
    · rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (stable_rate_sum_le hμ (hd.lam_pos ℓ ω) ℓ hn) hDy_nn

private lemma stronglyMeasurable_xStable (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (μ_rate : ℕ → ℝ) (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D)
    (y : AdmissZeroSpace hs N) :
    StronglyMeasurable (fun q : (ℕ × ↥s) × ℕ ↦ xStable hs Φ μ_rate P y q.1.1 q.1.2 q.2) := by
  classical
  let sTerm (k : ℕ) (q : (ℕ × ↥s) × ℕ) : X := (growthRatio μ_rate (q.1.1 + k))⁻¹ •
    Φ (q.2 - k) (q.1.1 + k) (zActionRestrict hs (k : ℤ) q.1.2).1
      (P (q.1.1 + k) (zActionRestrict hs (k : ℤ) q.1.2) (y q.1.1 q.1.2 k))
  have hsTerm : ∀ k : ℕ, StronglyMeasurable (sTerm k) := fun k ↦ by
    have hm_ell : Measurable (fun q : (ℕ × ↥s) × ℕ ↦ q.1.1 + k) :=
      (measurable_from_top : Measurable (· + k)).comp (measurable_fst.comp measurable_fst)
    have hm_sub : Measurable (fun q : (ℕ × ↥s) × ℕ ↦ q.2 - k) :=
      (measurable_from_top : Measurable (· - k)).comp measurable_snd
    have hm_z : Measurable (fun q : (ℕ × ↥s) × ℕ ↦ zActionRestrict hs (k : ℤ) q.1.2) :=
      (measurable_zActionRestrict hθ hs (k : ℤ)).comp (measurable_snd.comp measurable_fst)
    have hy_k : StronglyMeasurable (fun q : (ℕ × ↥s) × ℕ ↦ y q.1.1 q.1.2 k) :=
      y.stronglyMeasurable_toFun.comp_measurable (Measurable.prodMk measurable_fst measurable_const)
    have hP_k := stronglyMeasurable_clm_apply
      (fun v ↦ (hd.stronglyMeasurable_joint_proj v).comp_measurable
        (Measurable.prodMk hm_ell hm_z)) hy_k
    exact (((measurable_from_top : Measurable fun j : ℕ ↦ (growthRatio μ_rate j)⁻¹).comp
      hm_ell).stronglyMeasurable).smul
      (hΦ.stronglyMeasurable_comp_apply hm_sub hm_ell (measurable_subtype_coe.comp hm_z) hP_k)
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun M ↦ ∑ k ∈ Finset.range M, ({q' : (ℕ × ↥s) × ℕ | k ≤ q'.2}).indicator (sTerm k))
    (fun M ↦ Finset.stronglyMeasurable_sum (Finset.range M) fun k _ ↦
      (hsTerm k).indicator (measurable_snd (MeasurableSet.of_discrete (s := {n : ℕ | k ≤ n})))) ?_
  refine tendsto_pi_nhds.mpr fun q ↦ tendsto_atTop_of_eventually_const (i₀ := q.2 + 1) fun M hM ↦ ?_
  rw [Finset.sum_apply, ← Finset.sum_subset (Finset.range_mono hM)]
  · exact Finset.sum_congr rfl fun k hk ↦
      Set.indicator_of_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _
  · exact fun k _ hnot ↦ Set.indicator_of_notMem
      (fun hle ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))) _

private lemma sum_range_uTerm_norm_le (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hμ : IsGrowthRateWith μ_rate η) (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D)
    (y : AdmissZeroSpace hs N) (ℓ : ℕ) (ω : ↥s) (n R : ℕ) :
    ∑ m ∈ Finset.range R,
        N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (uTerm hs Φ μ_rate P y ℓ ω n m) ≤
      D ℓ ω * ‖y‖ * (η ^ (lam ℓ ω + 1) / lam ℓ ω) := by
  have hD_nn : 0 ≤ D ℓ ω := zero_le_one.trans (hd.one_le_D ℓ ω)
  have hDy_nn : 0 ≤ D ℓ ω * ‖y‖ := mul_nonneg hD_nn y.norm_nonneg
  refine (Finset.sum_le_sum (g := fun m ↦ D ℓ ω * ‖y‖ * (μ_rate (ℓ + n) ^ (lam ℓ ω) *
    (μ_rate (ℓ + n + (m + 1)) ^ (-(lam ℓ ω + 1)) * growthDiff μ_rate (ℓ + n + (m + 1)))))
    fun m _ ↦ ?_).trans ?_
  · set j := ℓ + n + (m + 1)
    have hinv_pos := hμ.isGrowthRate.inv_growthRatio_pos j
    have hest := hd.unstable_est (m + 1) (ℓ + n) (zActionRestrict hs (n : ℤ) ω)
      (y ℓ ω (n + (m + 1)))
    rw [hd.rv_D.shift_add hθ n ℓ ω, hd.rv_lam.shift_add hθ n ℓ ω] at hest
    have hact : zActionRestrict hs ((m + 1 : ℕ) : ℤ) (zActionRestrict hs (n : ℤ) ω) =
        zActionRestrict hs ((n + (m + 1) : ℕ) : ℤ) ω := by
      rw [← zActionRestrict_add hθ hs]; congr 1; omega
    have hynorm : N ((ℓ + n) + (m + 1))
        (zActionRestrict hs ((m + 1 : ℕ) : ℤ) (zActionRestrict hs (n : ℤ) ω)).1
        (y ℓ ω (n + (m + 1))) ≤ ‖y‖ := by
      rw [hact, Nat.add_assoc]; exact y.pointwise_norm_le ℓ ω (n + (m + 1))
    have hest' := hest.trans (mul_le_mul_of_nonneg_left hynorm
      (mul_nonneg hD_nn (Real.rpow_nonneg (hμ.div_pos _ _).le _)))
    dsimp only [uTerm]
    rw [N.map_smul, Real.norm_eq_abs, abs_of_pos hinv_pos, growthRatio_inv_eq_div]
    calc (growthDiff μ_rate j / μ_rate j) * _
        ≤ D ℓ ω * ‖y‖ * ((growthDiff μ_rate j / μ_rate j) *
            (μ_rate j / μ_rate (ℓ + n)) ^ (-lam ℓ ω)) :=
          (mul_le_mul_of_nonneg_left hest'
            (by rw [← growthRatio_inv_eq_div]; exact hinv_pos.le)).trans_eq (by ring)
      _ = D ℓ ω * ‖y‖ * (μ_rate (ℓ + n) ^ (lam ℓ ω) *
            (μ_rate j ^ (-(lam ℓ ω + 1)) * growthDiff μ_rate j)) := by
          rw [unstable_rate_factor_eq hμ]
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (unstable_rate_sum_le hμ (hd.lam_pos ℓ ω) (ℓ + n) R) hDy_nn

private lemma summable_uTerm (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hμ : IsGrowthRateWith μ_rate η) (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D)
    (y : AdmissZeroSpace hs N) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    Summable (uTerm hs Φ μ_rate P y ℓ ω n) := by
  obtain ⟨c, hc, _, _, hbounds⟩ := N.equiv_bounds (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1
  refine Summable.of_norm (summable_of_sum_range_le (fun m ↦ norm_nonneg _)
    (c := (D ℓ ω * ‖y‖ * (η ^ (lam ℓ ω + 1) / lam ℓ ω)) / c) fun R ↦ ?_)
  rw [le_div_iff₀' hc, Finset.mul_sum]
  exact (Finset.sum_le_sum fun m _ ↦ (hbounds _).1).trans
    (sum_range_uTerm_norm_le hθ hμ hd y ℓ ω n R)

private lemma proj_xUnstable_zero (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hμ : IsGrowthRateWith μ_rate η) (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D)
    (y : AdmissZeroSpace hs N) (ℓ : ℕ) (ω : ↥s) : P ℓ ω (xUnstable hs Φ μ_rate P y ℓ ω 0) = 0 := by
  have hpt : Tendsto (fun R ↦ P ℓ ω (∑ m ∈ Finset.range R, uTerm hs Φ μ_rate P y ℓ ω 0 m)) atTop
      (𝓝 (P ℓ ω (∑' m : ℕ, uTerm hs Φ μ_rate P y ℓ ω 0 m))) :=
    ((P ℓ ω).continuous.tendsto _).comp (summable_uTerm hθ hμ hd y ℓ ω 0).hasSum.tendsto_sum_nat
  have hzero : (fun R ↦ P ℓ ω (∑ m ∈ Finset.range R, uTerm hs Φ μ_rate P y ℓ ω 0 m)) = 0 := by
    ext R; rw [Pi.zero_apply, map_sum]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    dsimp only [uTerm]; rw [Nat.add_zero, Int.natCast_zero, zActionRestrict_zero hθ hs ω, map_smul,
      hd.proj_cocycleBack, smul_zero]
  rw [xUnstable, map_neg, neg_eq_zero]; exact tendsto_nhds_unique (hzero ▸ hpt) tendsto_const_nhds

private lemma xUnstable_norm_le (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hμ : IsGrowthRateWith μ_rate η) (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D)
    (y : AdmissZeroSpace hs N) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (xUnstable hs Φ μ_rate P y ℓ ω n) ≤
      D ℓ ω * ‖y‖ * (η ^ (lam ℓ ω + 1) / lam ℓ ω) := by
  rw [xUnstable, N.norm_neg]
  exact le_of_tendsto' (((N.continuous_apply (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1).tendsto _
    ).comp (summable_uTerm hθ hμ hd y ℓ ω n).hasSum.tendsto_sum_nat)
    fun R ↦ (N.sum_le _ _ _ _).trans (sum_range_uTerm_norm_le hθ hμ hd y ℓ ω n R)

private lemma stronglyMeasurable_xUnstable (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hμ : IsGrowthRateWith μ_rate η) (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D)
    (y : AdmissZeroSpace hs N) :
    StronglyMeasurable (fun q : (ℕ × ↥s) × ℕ ↦ xUnstable hs Φ μ_rate P y q.1.1 q.1.2 q.2) := by
  have hm_elln : Measurable (fun q : (ℕ × ↥s) × ℕ ↦ q.1.1 + q.2) :=
    (measurable_fst.comp measurable_fst).add measurable_snd
  have hm_z : Measurable (fun q : (ℕ × ↥s) × ℕ ↦ zActionRestrict hs (q.2 : ℤ) q.1.2) :=
    measurable_from_prod_countable_left fun n ↦
      (measurable_zActionRestrict hθ hs (n : ℤ)).comp measurable_snd
  have hterm_sm : ∀ m : ℕ, StronglyMeasurable
      (fun q : (ℕ × ↥s) × ℕ ↦ uTerm hs Φ μ_rate P y q.1.1 q.1.2 q.2 m) := fun m ↦ by
    have hy_m : StronglyMeasurable (fun q : (ℕ × ↥s) × ℕ ↦ y q.1.1 q.1.2 (q.2 + (m + 1))) :=
      y.stronglyMeasurable_toFun.comp_measurable (Measurable.prodMk measurable_fst
        ((measurable_from_top : Measurable (· + (m + 1))).comp measurable_snd))
    exact (((measurable_from_top :
      Measurable fun k : ℕ ↦ (growthRatio μ_rate (k + (m + 1)))⁻¹).comp hm_elln).stronglyMeasurable
      ).smul (stronglyMeasurable_clm_apply (fun v ↦ (hd.stronglyMeasurable_back (m + 1) v
        ).comp_measurable (Measurable.prodMk hm_elln hm_z)) hy_m)
  refine (stronglyMeasurable_of_tendsto atTop (f := fun R ↦ ∑ m ∈ Finset.range R,
      fun q : (ℕ × ↥s) × ℕ ↦ uTerm hs Φ μ_rate P y q.1.1 q.1.2 q.2 m)
    (fun R ↦ Finset.stronglyMeasurable_sum (Finset.range R) fun m _ ↦ hterm_sm m) ?_).neg
  refine tendsto_pi_nhds.mpr fun q ↦ ?_
  simpa only [Finset.sum_apply] using
    (summable_uTerm hθ hμ hd y q.1.1 q.1.2 q.2).hasSum.tendsto_sum_nat

private lemma xUnstable_step (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hμ : IsGrowthRateWith μ_rate η)
    (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) (y : AdmissZeroSpace hs N)
    (ℓ : ℕ) (ω : ↥s) (n : ℕ) : xUnstable hs Φ μ_rate P y ℓ ω (n + 1) -
      Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (xUnstable hs Φ μ_rate P y ℓ ω n) =
        (growthRatio μ_rate (ℓ + n + 1))⁻¹ • (y ℓ ω (n + 1) -
          P (ℓ + n + 1) (zActionRestrict hs ((n + 1 : ℕ) : ℤ) ω) (y ℓ ω (n + 1))) := by
  let T : X →L[ℝ] X := Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1
  have hshift_sum := (hasSum_nat_add_iff' (f := fun m ↦ T (uTerm hs Φ μ_rate P y ℓ ω n m)) 1).mpr
    ((summable_uTerm hθ hμ hd y ℓ ω n).hasSum.mapL T)
  have hact1 : zActionRestrict hs ((1 : ℕ) : ℤ) (zActionRestrict hs (n : ℤ) ω) =
      zActionRestrict hs ((n + 1 : ℕ) : ℤ) ω := by rw [← zActionRestrict_add hθ hs]; congr 1; omega
  have hterm_succ : (fun r ↦ T (uTerm hs Φ μ_rate P y ℓ ω n (r + 1))) =
      uTerm hs Φ μ_rate P y ℓ ω (n + 1) := by
    ext r; dsimp only [T, uTerm]
    rw [map_smul, hd.cocycleBack_add hθ hΦ (r + 1) 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω),
      hd.apply_cocycleBack 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω),
      hd.proj_cocycleBack (r + 1) (ℓ + n + 1), sub_zero, hact1,
      show ℓ + n + (r + 1 + 1) = ℓ + (n + 1) + (r + 1) by omega,
      show ℓ + n + 1 = ℓ + (n + 1) by omega, show n + (r + 1 + 1) = n + 1 + (r + 1) by omega]
  have hterm0 : T (uTerm hs Φ μ_rate P y ℓ ω n 0) = (growthRatio μ_rate (ℓ + n + 1))⁻¹ •
      (y ℓ ω (n + 1) - P (ℓ + n + 1) (zActionRestrict hs ((n + 1 : ℕ) : ℤ) ω) (y ℓ ω (n + 1))) := by
    dsimp only [T, uTerm]
    rw [zero_add, map_smul, hd.apply_cocycleBack 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω), hact1]
  rw [hterm_succ, Finset.sum_range_one, hterm0] at hshift_sum
  change -(∑' m : ℕ, uTerm hs Φ μ_rate P y ℓ ω (n + 1) m) -
      T (-(∑' m : ℕ, uTerm hs Φ μ_rate P y ℓ ω n m)) = _
  rw [map_neg, (summable_uTerm hθ hμ hd y ℓ ω (n + 1)).hasSum.unique hshift_sum]; abel

private noncomputable def greenAdmissSol (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hμ : IsGrowthRateWith μ_rate η)
    (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) (y : AdmissZeroSpace hs N) :
    AdmissWeightedSpace hs N P (dichotomyAdmissWeight η lam D)
      (dichotomyAdmissWeight_pos hμ.eta_pos hd.lam_pos hd.one_le_D) where
  toFun ℓ ω n := xStable hs Φ μ_rate P y ℓ ω n + xUnstable hs Φ μ_rate P y ℓ ω n
  stronglyMeasurable_toFun :=
    (stronglyMeasurable_xStable hθ hΦ μ_rate hd y).add (stronglyMeasurable_xUnstable hθ hμ hd y)
  init_ker ℓ ω := by rw [xStable_zero, zero_add, proj_xUnstable_zero hθ hμ hd y ℓ ω]
  bdd_toFun := ⟨‖y‖, fun ℓ ω n ↦ by
    have hC_pos := dichotomyAdmissWeight_pos hμ.eta_pos hd.lam_pos hd.one_le_D ℓ ω
    have hsum_le : N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1
          (xStable hs Φ μ_rate P y ℓ ω n + xUnstable hs Φ μ_rate P y ℓ ω n) ≤
        (2 * D ℓ ω * η ^ (lam ℓ ω + 1) / lam ℓ ω) * ‖y‖ :=
      ((N.add_le _ _ _ _).trans (add_le_add (xStable_norm_le hθ hμ hd y ℓ ω n)
        (xUnstable_norm_le hθ hμ hd y ℓ ω n))).trans_eq (by ring)
    have hlam_ne : lam ℓ ω ≠ 0 := (hd.lam_pos ℓ ω).ne'
    have hD_ne : D ℓ ω ≠ 0 := (zero_lt_one.trans_le (hd.one_le_D ℓ ω)).ne'
    have hpow_ne : η ^ (lam ℓ ω + 1) ≠ 0 := (Real.rpow_pos_of_pos hμ.eta_pos _).ne'
    calc dichotomyAdmissWeight η lam D ℓ ω * _
        ≤ dichotomyAdmissWeight η lam D ℓ ω * ((2 * D ℓ ω * η ^ (lam ℓ ω + 1) / lam ℓ ω) * ‖y‖) :=
          mul_le_mul_of_nonneg_left hsum_le hC_pos.le
      _ = ‖y‖ := by rw [dichotomyAdmissWeight_apply]; field_simp [hlam_ne, hD_ne, hpow_ne]⟩

private lemma solvesAdmissEq_greenAdmissSol (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hμ : IsGrowthRateWith μ_rate η)
    (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) (y : AdmissZeroSpace hs N) :
    SolvesAdmissEq hs Φ μ_rate (greenAdmissSol hθ hΦ hμ hd y) y := by
  rw [solvesAdmissEq_iff]; intro ℓ ω n
  have hs_step := sub_eq_iff_eq_add.mp (xStable_step hθ hs hΦ μ_rate P y ℓ ω n)
  have hu_step := sub_eq_iff_eq_add.mp (xUnstable_step hθ hΦ hμ hd y ℓ ω n)
  change xStable hs Φ μ_rate P y ℓ ω (n + 1) + xUnstable hs Φ μ_rate P y ℓ ω (n + 1) =
    Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1
      (xStable hs Φ μ_rate P y ℓ ω n + xUnstable hs Φ μ_rate P y ℓ ω n) + _
  rw [map_add, hs_step, hu_step, smul_sub]; abel

end GreenEstimates

/-! ### Uniqueness and admissibility theorems (`\label{T51}`, `main.tex` lines 645--736) -/

/-- Any trajectory in `AdmissWeightedSpace hs N P C hC` solving the homogeneous difference equation
`z(ℓ, ω, n + 1) = Φ(1, ℓ + n, θ^n ω) z(ℓ, ω, n)` under a $\mu$-dichotomy vanishes
identically. -/
theorem eq_zero_of_homog_admissWeighted {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ_meas) {s : Set Ω} {hs : IsZActionInvariant θ s}
    {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} (hΦ : IsLinearNRDS θ Φ) {μ_rate : ℕ → ℝ}
    (hμ : IsGrowthRate μ_rate) {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)}
    {lam D C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω}
    (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) {z : AdmissWeightedSpace hs N P C hC}
    (hhom : ∀ (ℓ : ℕ) (ω : ↥s) (n : ℕ),
      z ℓ ω (n + 1) = Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (z ℓ ω n)) :
    z = 0 := by
  ext ℓ ω n
  have hiter : ∀ k : ℕ, z ℓ ω k = Φ k ℓ ω.1 (z ℓ ω 0) := fun k ↦
    solvesAdmissEq_homog_iterate hθ hΦ ℓ ω k fun j _ ↦ hhom ℓ ω j
  have hz0_bound : ∀ k : ℕ, N ℓ ω.1 (z ℓ ω 0) ≤
      (D ℓ ω * (‖z‖ / C ℓ ω)) * (μ_rate (ℓ + k) / μ_rate ℓ) ^ (-lam ℓ ω) := fun k ↦ by
    have hback : cocycleBack Φ hs P k ℓ ω (z ℓ ω k) = z ℓ ω 0 := by
      rw [hiter k, cocycleBack_def]
      exact unstableBackOp_apply_of_mem_ker (hd.isProj (ℓ + k) (zActionRestrict hs (k : ℤ) ω))
        (hd.unstable_bij k ℓ ω) (z.init_ker ℓ ω)
    calc N ℓ ω.1 (z ℓ ω 0)
        = N ℓ ω.1 (cocycleBack Φ hs P k ℓ ω (z ℓ ω k)) := by rw [hback]
      _ ≤ (D ℓ ω * (‖z‖ / C ℓ ω)) * (μ_rate (ℓ + k) / μ_rate ℓ) ^ (-lam ℓ ω) :=
          ((hd.unstable_est k ℓ ω (z ℓ ω k)).trans
            (mul_le_mul_of_nonneg_left (z.pointwise_randomNorm_le ℓ ω k)
              (mul_nonneg (zero_le_one.trans (hd.one_le_D ℓ ω))
                (Real.rpow_nonneg (hμ.div_pos _ _).le _)))).trans_eq (by ring)
  have hdiv_top : Tendsto (fun k : ℕ ↦ μ_rate (ℓ + k) / μ_rate ℓ) atTop atTop :=
    Tendsto.atTop_div_const (hμ.pos ℓ)
      (hμ.tendsto_atTop.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_left k ℓ) tendsto_id))
  have htend0 : Tendsto (fun k : ℕ ↦
      (D ℓ ω * (‖z‖ / C ℓ ω)) * (μ_rate (ℓ + k) / μ_rate ℓ) ^ (-lam ℓ ω)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (hd.lam_pos ℓ ω)).comp hdiv_top).const_mul (D ℓ ω * (‖z‖ / C ℓ ω))
  have hz0 : z ℓ ω 0 = 0 := (N.eq_zero_iff ℓ ω.1 _).mp
    (le_antisymm (ge_of_tendsto' htend0 hz0_bound) (N.nonneg ℓ ω.1 _))
  rw [hiter n, hz0, map_zero, AdmissWeightedSpace.zero_apply]

/-- Concrete witness-level admissibility from a $\mu$-dichotomy on `s`: preserving `s` and `P`,
there exists a positive forward $\Theta$-invariant `C` making `(𝒴_C^Π(s), 𝒴^0(s))` admissible. -/
theorem HasMuDichotomyOn.exists_isAdmissible {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ_meas) {s : Set Ω} {hs : IsZActionInvariant θ s}
    {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} (hΦ : IsLinearNRDS θ Φ) {μ_rate : ℕ → ℝ} {η : ℝ}
    (hμ : IsGrowthRateWith μ_rate η) {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)}
    {lam D : ℕ → ↥s → ℝ} (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) :
    ∃ (C : ℕ → ↥s → ℝ) (hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω),
      IsSkewShiftRV hs C ∧ IsAdmissible hs Φ μ_rate N P C hC :=
  ⟨dichotomyAdmissWeight η lam D, dichotomyAdmissWeight_pos hμ.eta_pos hd.lam_pos hd.one_le_D,
    hd.isSkewShiftRV_dichotomyAdmissWeight η, isAdmissible_iff.mpr fun y ↦
      ⟨greenAdmissSol hθ hΦ hμ hd y, solvesAdmissEq_greenAdmissSol hθ hΦ hμ hd y, fun _ hx ↦
        sub_eq_zero.mp (eq_zero_of_homog_admissWeighted hθ hΦ hμ.isGrowthRate hd fun ℓ ω n ↦ by
          simpa [AdmissWeightedSpace.sub_apply] using solvesAdmissEq_iff.mp
            (hx.sub (solvesAdmissEq_greenAdmissSol hθ hΦ hμ hd y)) ℓ ω n)⟩⟩

/-- Every measurable linear NRDS `Φ` over a metric dynamical system `(Ω, ℱ, μ_meas, θ)` admitting a
$\mu$-dichotomy with respect to a random norm `N` admits full-measure dichotomy data `(s, P, lam,
D)` and a positive forward $\Theta$-invariant weight `C` making `(𝒴_C^Π(s), 𝒴^0(s))`
admissible. -/
theorem muDichotomy_implies_admissible {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    (hMDS : IsMetricDynamicalSystem θ μ_meas) {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)}
    (hΦ : IsLinearNRDS θ Φ) {μ_rate : ℕ → ℝ} (hμ : IsGrowthRate μ_rate) {N : RandomNorm ℝ Ω X}
    (hd : HasMuDichotomy θ μ_meas Φ μ_rate N) :
    ∃ (s : Set Ω) (hs : IsZActionInvariant θ s), μ_meas sᶜ = 0 ∧
      ∃ (P : ℕ → ↥s → (X →L[ℝ] X)) (lam D : ℕ → ↥s → ℝ), HasMuDichotomyOn hs Φ μ_rate N P lam D ∧
        ∃ (C : ℕ → ↥s → ℝ) (hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω),
          IsSkewShiftRV hs C ∧ IsAdmissible hs Φ μ_rate N P C hC := by
  obtain ⟨η, hμ_eta⟩ := isGrowthRate_iff.mp hμ
  obtain ⟨s, hs, hfull, P, lam, D, hd_on⟩ := hasMuDichotomy_iff.mp hd
  exact ⟨s, hs, hfull, P, lam, D, hd_on, hd_on.exists_isAdmissible hMDS.zAction hΦ hμ_eta⟩

end Papers.arxiv_2410_13697
