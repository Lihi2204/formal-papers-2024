module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Frank den Hollander, Adrian
   Röllin, "The Moran model with random resampling rates", arXiv:2402.01333 (v1),
   https://arxiv.org/abs/2402.01333, DOI: https://doi.org/10.1214/25-aap2159. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2402_01333.Process

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Macroscopic Taylor Expansion, Drift-Aligned Projections, and Multinomial Error Bounds

This module formalizes the macroscopic state box and coordinatewise $C^3$ generator expansion, the
drift-aligned projection geometry (including the explicit two-rate numerical witness illustrating
sideways generator drift), the `ℓ²` operator-norm bounds on the drift-aligned projection, and the
multinomial strong-law convergence of the third error term in *The Moran model with random
resampling rates* (`arXiv:2402.01333v1`) under standard Lean axioms:

1. State box `inStateBox`, exact identities/bounds for `rateUp` and `rateDown`, and the
   coordinatewise $C^3$ Taylor expansion of `macroGenerator`.
2. Rate-rescaled coordinates `transformedCoord` and `transformedProj`, rescaling to `driftProj`,
   vanishing generator drift of `transformedProj`, `driftProj`, and `driftAlignedScalar` vs.
   sideways drift of `massProj` (verified on an `N = 100` Moran configuration), and `ℓ²` bounds.
3. Pointwise and expectation bounds for `driftAlignedProcess`, yielding quenched almost-sure
   uniform convergence on `ℝ≥0` (and compacts in `(0, ∞)`) of the third `ℓ²` error term.

## Main declarations

* `Papers.arxiv_2402_01333.inStateBox`, `Papers.arxiv_2402_01333.rateUp_sub_rateDown`,
  `Papers.arxiv_2402_01333.rateUp_add_rateDown`,
  `Papers.arxiv_2402_01333.abs_macroGenerator_sub_taylor_le`,
  `Papers.arxiv_2402_01333.abs_macroGenerator_sub_taylor_le_uniform`.
* `Papers.arxiv_2402_01333.transformedCoord`, `Papers.arxiv_2402_01333.transformedProj`,
  `Papers.arxiv_2402_01333.driftProj_eq_smul_transformedProj`,
  `Papers.arxiv_2402_01333.macroGenerator_massProj_eq`,
  `Papers.arxiv_2402_01333.macroGenerator_transformedProj_eq_zero`,
  `Papers.arxiv_2402_01333.figure1_sideways_drift_and_projection_mismatch`,
  `Papers.arxiv_2402_01333.norm_driftProjLp_le`,
  `Papers.arxiv_2402_01333.norm_massProjLp_sub_driftProjLp_le`.
* `Papers.arxiv_2402_01333.norm_driftAligned_smul_empWeightLp_sub_rateWeightLp_le`,
  `Papers.arxiv_2402_01333.ae_tendstoUniformlyOn_term3_univ`,
  `Papers.arxiv_2402_01333.ae_tendstoUniformlyOn_term3`.

## Source correspondence

`main.tex`, Sections 3.1, 3.3, 3.4, Figure 1, and Remark 3.2.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01333

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### 1. Macroscopic state box, rate identities, and coordinate $C^3$ Taylor expansion -/

section StateBoxAndTaylor

/-- Strict positivity of every resampling rate extracted from `AssumptionOne μ r`. -/
theorem AssumptionOne.pos {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) : ∀ k, 0 < r k :=
  (assumptionOne_iff.mp h).1

/-- Distinctness (`Function.Injective r`) extracted from `AssumptionOne μ r`. -/
theorem AssumptionOne.injective {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    Function.Injective r :=
  (assumptionOne_iff.mp h).2.1

/-- Macroscopic state box `Q = {y : ℕ → ℝ | ∀ k, 0 ≤ y k ∧ y k ≤ n^N_k}`. -/
def inStateBox (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) : Prop :=
  ∀ k, 0 ≤ y k ∧ y k ≤ empWeight r N R k

/-- Definitional expansion of `inStateBox`. -/
theorem inStateBox_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    inStateBox r N R y ↔ ∀ k, 0 ≤ y k ∧ y k ≤ empWeight r N R k := Iff.rfl

/-- Unfolding characterization of `inStateBox`. -/
@[simp, grind =]
theorem inStateBox_iff {r : ℕ → ℝ} {N : ℕ} {R : ℕ → ℝ} {y : ℕ → ℝ} :
    inStateBox r N R y ↔ ∀ k, 0 ≤ y k ∧ y k ≤ empWeight r N R k := Iff.rfl

/-- Every microscopic configuration coordinate vector lies in `inStateBox`. -/
theorem inStateBox_configCoord (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) :
    inStateBox r N R (configCoord r N R σ) :=
  fun k ↦ ⟨configCoord_nonneg r N R σ k, configCoord_le_empWeight r N R σ k⟩

/-- Every sample path value of `moranCoordProcess` lies in `inStateBox`. -/
theorem inStateBox_moranCoordProcess (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    inStateBox r N R (moranCoordProcess r N R t ω) := by
  rw [moranCoordProcess_def]; exact inStateBox_configCoord r N R (moranPath N t ω)

/-- The mass projection `massProj` maps `inStateBox` into itself. -/
theorem inStateBox_massProj {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ}
    (hy : inStateBox r N R y) : inStateBox r N R (massProj r N R y) :=
  fun k ↦ massProj_mem_box hr_inj hN hR (fun j ↦ (hy j).1) (fun j ↦ (hy j).2) k

/-- The drift-aligned projection `driftProj` maps `inStateBox` into itself. -/
theorem inStateBox_driftProj {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ}
    (hy : inStateBox r N R y) : inStateBox r N R (driftProj r N R y) :=
  fun k ↦ driftProj_mem_box hr_pos hr_inj hN hR (fun j ↦ (hy j).1) (fun j ↦ (hy j).2) k

/-- On `inStateBox`, `totalMass r N R y ∈ [0, 1]` whenever `N ≥ 1` and `R` takes values in
`Set.range r`. -/
theorem totalMass_mem_Icc_of_inStateBox {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ}
    (hy : inStateBox r N R y) : totalMass r N R y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨totalMass_nonneg fun k _ ↦ (hy k).1, totalMass_le_one hr_inj hN hR fun k _ ↦ (hy k).2⟩

/-- Any vector in `inStateBox` vanishes outside `activeSupport r N R` when `r` is injective. -/
theorem eq_zero_of_inStateBox_of_not_mem_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} {y : ℕ → ℝ} (hy : inStateBox r N R y) {k : ℕ}
    (hk : k ∉ activeSupport r N R) : y k = 0 :=
  le_antisymm ((hy k).2.trans (empWeight_eq_zero_of_not_mem_activeSupport hr_inj hk).le) (hy k).1

/-- On `inStateBox`, `-empWeight r N R k ≤ coordDev r N R y k ≤ empWeight r N R k`. -/
theorem abs_coordDev_le_empWeight {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ}
    (hy : inStateBox r N R y) (k : ℕ) : |coordDev r N R y k| ≤ empWeight r N R k := by
  have hs := totalMass_mem_Icc_of_inStateBox hr_inj hN hR hy
  have hn := empWeight_nonneg r N R k
  have h0 : 0 ≤ empWeight r N R k * totalMass r N R y := mul_nonneg hn hs.1
  have h1 : empWeight r N R k * totalMass r N R y ≤ empWeight r N R k :=
    mul_le_of_le_one_right hn hs.2
  rw [coordDev_def, abs_le]; exact ⟨by linarith [(hy k).1], by linarith [(hy k).2]⟩

/-- First-order net jump rate identity `R^{k, +1}(y) - R^{k, -1}(y) = -r_k Δ^N_k(y)`. -/
theorem rateUp_sub_rateDown (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) (y : ℕ → ℝ) :
    rateUp r N R k y - rateDown r N R k y = -r k * coordDev r N R y k := by
  rw [rateUp_def, rateDown_def, coordDev_def, totalMass_def]; ring

/-- Second-order total jump rate identity for `R^{k, +1}(y) + R^{k, -1}(y)`. -/
theorem rateUp_add_rateDown (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) (y : ℕ → ℝ) :
    rateUp r N R k y + rateDown r N R k y =
      r k * (y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) := by
  rw [rateUp_def, rateDown_def, totalMass_def]; ring

/-- Nonnegativity of `rateUp` on `inStateBox`. -/
theorem rateUp_nonneg_of_inStateBox {r : ℕ → ℝ} {k : ℕ} (hrk : 0 ≤ r k)
    {N : ℕ} {R : ℕ → ℝ} {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    0 ≤ rateUp r N R k y := by
  rw [rateUp_def, ← totalMass_def]
  exact mul_nonneg (mul_nonneg hrk (sub_nonneg.mpr (hy k).2))
    (totalMass_nonneg fun j _ ↦ (hy j).1)

/-- Nonnegativity of `rateDown` on `inStateBox`. -/
theorem rateDown_nonneg_of_inStateBox {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {k : ℕ} (hrk : 0 ≤ r k) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    0 ≤ rateDown r N R k y := by
  rw [rateDown_def, ← totalMass_def]
  have hs := totalMass_mem_Icc_of_inStateBox hr_inj hN hR hy
  exact mul_nonneg (mul_nonneg hrk (hy k).1) (sub_nonneg.mpr hs.2)

/-- Nonnegativity of `rateUp + rateDown` on `inStateBox`. -/
theorem rateUp_add_rateDown_nonneg {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {k : ℕ} (hrk : 0 ≤ r k) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    0 ≤ rateUp r N R k y + rateDown r N R k y :=
  add_nonneg (rateUp_nonneg_of_inStateBox hrk hy)
    (rateDown_nonneg_of_inStateBox hr_inj hrk hN hR hy)

/-- Upper bound `rateUp + rateDown ≤ 2 * r k * empWeight r N R k` on `inStateBox`. -/
theorem rateUp_add_rateDown_le_two_mul_empWeight {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {k : ℕ} (hrk : 0 ≤ r k) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    rateUp r N R k y + rateDown r N R k y ≤ 2 * r k * empWeight r N R k := by
  rw [rateUp_def, rateDown_def, ← totalMass_def]
  have hs := totalMass_mem_Icc_of_inStateBox hr_inj hN hR hy
  have h1 : (empWeight r N R k - y k) * totalMass r N R y ≤ empWeight r N R k := by
    nlinarith [(hy k).1, (hy k).2, hs.1, hs.2]
  have h2 : y k * (1 - totalMass r N R y) ≤ empWeight r N R k := by
    nlinarith [(hy k).1, (hy k).2, hs.1, hs.2]
  calc r k * (empWeight r N R k - y k) * totalMass r N R y +
        r k * y k * (1 - totalMass r N R y)
      = r k * ((empWeight r N R k - y k) * totalMass r N R y +
          y k * (1 - totalMass r N R y)) := by ring
    _ ≤ r k * (2 * empWeight r N R k) := mul_le_mul_of_nonneg_left (by linarith) hrk
    _ = 2 * r k * empWeight r N R k := by ring

/-- Upper bound `rateUp + rateDown ≤ 2 * r k` on `inStateBox`. -/
theorem rateUp_add_rateDown_le_two_mul {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {k : ℕ} (hrk : 0 ≤ r k) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    rateUp r N R k y + rateDown r N R k y ≤ 2 * r k :=
  (rateUp_add_rateDown_le_two_mul_empWeight hr_inj hrk hN hR hy).trans <|
    mul_le_of_le_one_right (by positivity) (empWeight_le_one r N R k)

private lemma cubic_rem_monotone_of_deriv3_le {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {M : ℝ}
    (hM : ∀ u, iteratedDeriv 3 g u ≤ M) :
    Monotone (fun t ↦ M * t ^ 3 / 6 - (g t - g 0 - t * deriv g 0 - t ^ 2 / 2 * deriv (deriv g) 0))
    := by
  have hd0 : Differentiable ℝ g := by
    simpa only [iteratedDeriv_zero] using hg.differentiable_iteratedDeriv 0 (by decide)
  have hd1 : Differentiable ℝ (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.differentiable_iteratedDeriv 1 (by decide)
  have hd2 : Differentiable ℝ (deriv (deriv g)) := by
    have h2 := hg.differentiable_iteratedDeriv 2 (by decide)
    rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hiter3 (t : ℝ) : iteratedDeriv 3 g t = deriv (deriv (deriv g)) t := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_one]
  set φ₂ : ℝ → ℝ := fun t ↦ M * t - (deriv (deriv g) t - deriv (deriv g) 0)
  have hφ₂_deriv (t : ℝ) : HasDerivAt φ₂ (M - deriv (deriv (deriv g)) t) t :=
    (((hasDerivAt_id' t).const_mul M).sub ((hd2 t).hasDerivAt.sub_const _)).congr_deriv (by ring)
  have hφ₂_mono : Monotone φ₂ := monotone_of_hasDerivAt_nonneg hφ₂_deriv fun t ↦ by
    simp only [Pi.zero_apply]; linarith [hM t, hiter3 t]
  have hφ₂_zero : φ₂ 0 = 0 := by simp [φ₂]
  set φ₁ : ℝ → ℝ := fun t ↦ M * t ^ 2 / 2 - (deriv g t - deriv g 0 - t * deriv (deriv g) 0)
  have hφ₁_deriv (t : ℝ) : HasDerivAt φ₁ (φ₂ t) t := by
    have hpow : HasDerivAt (fun x : ℝ ↦ M * x ^ 2 / 2) (M * t) t :=
      ((((hasDerivAt_id' t).pow 2).const_mul M).div_const 2).congr_deriv (by ring)
    have hlin : HasDerivAt (fun x : ℝ ↦ deriv g x - deriv g 0 - x * deriv (deriv g) 0)
        (deriv (deriv g) t - deriv (deriv g) 0) t :=
      (((hd1 t).hasDerivAt.sub_const (deriv g 0)).sub
        ((hasDerivAt_id' t).mul_const (deriv (deriv g) 0))).congr_deriv (by ring)
    exact hpow.sub hlin
  have hφ₁_zero : φ₁ 0 = 0 := by simp [φ₁]
  have hφ₁_nonneg (t : ℝ) : 0 ≤ φ₁ t := by
    rcases le_total 0 t with ht | ht
    · have hmono_pos : MonotoneOn φ₁ (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ ↦ (hφ₁_deriv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hφ₁_deriv x).differentiableAt.differentiableWithinAt)
          fun x hx ↦ by rw [(hφ₁_deriv x).deriv]; exact hφ₂_zero ▸ hφ₂_mono (interior_subset hx)
      exact hφ₁_zero ▸ hmono_pos (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    · have hmono_neg : MonotoneOn (-φ₁) (Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun x _ ↦ (hφ₁_deriv x).neg.continuousAt.continuousWithinAt)
          (fun x _ ↦ (hφ₁_deriv x).neg.differentiableAt.differentiableWithinAt)
          fun x hx ↦ by
            rw [(hφ₁_deriv x).neg.deriv]; linarith [hφ₂_mono (interior_subset hx), hφ₂_zero]
      have hle := hmono_neg (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
      simp only [Pi.neg_apply] at hle
      linarith [hφ₁_zero]
  refine monotone_of_hasDerivAt_nonneg (f' := φ₁) (fun t ↦ ?_) fun t ↦ by
    simp only [Pi.zero_apply]; exact hφ₁_nonneg t
  have hpow3 : HasDerivAt (fun x : ℝ ↦ M * x ^ 3 / 6) (M * t ^ 2 / 2) t :=
    ((((hasDerivAt_id' t).pow 3).const_mul M).div_const 6).congr_deriv (by ring)
  have hq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 * deriv (deriv g) 0) (t * deriv (deriv g) 0) t :=
    ((((hasDerivAt_id' t).pow 2).div_const 2).mul_const (deriv (deriv g) 0)).congr_deriv (by ring)
  have hrem : HasDerivAt (fun x : ℝ ↦ g x - g 0 - x * deriv g 0 - x ^ 2 / 2 * deriv (deriv g) 0)
      (deriv g t - deriv g 0 - t * deriv (deriv g) 0) t :=
    ((((hd0 t).hasDerivAt.sub_const (g 0)).sub
      ((hasDerivAt_id' t).mul_const (deriv g 0))).sub hq).congr_deriv (by ring)
  exact hpow3.sub hrem

private lemma abs_taylor_two_sub_le {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {M : ℝ}
    (hM : ∀ u, |iteratedDeriv 3 g u| ≤ M) (u : ℝ) :
    |g u - (g 0 + u * deriv g 0 + (1 / 2) * u ^ 2 * deriv (deriv g) 0)| ≤ M * |u| ^ 3 / 6 := by
  have hpos_mono := cubic_rem_monotone_of_deriv3_le hg fun t ↦ (le_abs_self _).trans (hM t)
  have hneg_iter (t : ℝ) : iteratedDeriv 3 (fun x ↦ -g x) t = -iteratedDeriv 3 g t := by
    change iteratedDeriv 3 (-g) t = -iteratedDeriv 3 g t; rw [iteratedDeriv_neg]
  have hneg_mono := cubic_rem_monotone_of_deriv3_le hg.neg fun t ↦ by
    rw [hneg_iter]; exact (neg_le_abs _).trans (hM t)
  have hd1_neg : deriv (fun x ↦ -g x) 0 = -deriv g 0 := deriv.neg
  have hd2_neg : deriv (deriv (fun x ↦ -g x)) 0 = -deriv (deriv g) 0 := by
    rw [show deriv (fun x ↦ -g x) = fun x ↦ -deriv g x from funext fun _ ↦ deriv.neg]
    exact deriv.neg
  rw [abs_le]
  rcases le_total 0 u with hu | hu
  · have h1 := hpos_mono hu; have h2 := hneg_mono hu
    simp only [pow_three, zero_mul, mul_zero, zero_div, sub_self] at h1 h2
    rw [hd1_neg, hd2_neg] at h2; rw [abs_of_nonneg hu, pow_three]; constructor <;> linarith
  · have h1 := hpos_mono hu; have h2 := hneg_mono hu
    simp only [pow_three, zero_mul, mul_zero, zero_div, sub_self] at h1 h2
    rw [hd1_neg, hd2_neg] at h2; rw [abs_of_nonpos hu, pow_three]; constructor <;> linarith

/-- Coordinatewise $C^3$ Taylor expansion of `macroGenerator` on `inStateBox` with
coordinate-dependent third-derivative bound `M₃ : ℕ → ℝ`. -/
theorem abs_macroGenerator_sub_taylor_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {f : (ℕ → ℝ) → ℝ} {y : ℕ → ℝ}
    (hy : inStateBox r N R y) {f₁ f₂ M₃ : ℕ → ℝ}
    (hC3 : ∀ k ∈ activeSupport r N R, ContDiff ℝ 3 (fun u ↦ f (Function.update y k (y k + u))))
    (hf₁ : ∀ k ∈ activeSupport r N R,
      deriv (fun u ↦ f (Function.update y k (y k + u))) 0 = f₁ k)
    (hf₂ : ∀ k ∈ activeSupport r N R,
      deriv (deriv (fun u ↦ f (Function.update y k (y k + u)))) 0 = f₂ k)
    (hM₃ : ∀ k ∈ activeSupport r N R, ∀ u : ℝ,
      |iteratedDeriv 3 (fun v ↦ f (Function.update y k (y k + v))) u| ≤ M₃ k) :
    |macroGenerator r N R f y -
        (-(N : ℝ) * ∑ k ∈ activeSupport r N R, r k * coordDev r N R y k * f₁ k +
          (1 / 2) * ∑ k ∈ activeSupport r N R,
            r k * (y k - 2 * y k * totalMass r N R y +
              empWeight r N R k * totalMass r N R y) * f₂ k)| ≤
      (1 / (3 * (N : ℝ))) * ∑ k ∈ activeSupport r N R, r k * M₃ k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [macroGenerator_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  set g : ℝ → ℝ := fun u ↦ f (Function.update y k (y k + u))
  have hg0 : g 0 = f y := by simp [g]
  have hg_pos : g (1 / (N : ℝ)) = f (shiftCoord N k 1 y) := by simp [g, shiftCoord_def]
  have hg_neg : g (-(1 / (N : ℝ))) = f (shiftCoord N k (-1) y) := by
    simp [g, shiftCoord_def, neg_div]
  set E_pos : ℝ := g (1 / (N : ℝ)) -
    (g 0 + (1 / (N : ℝ)) * deriv g 0 + (1 / 2) * (1 / (N : ℝ)) ^ 2 * deriv (deriv g) 0)
  set E_neg : ℝ := g (-(1 / (N : ℝ))) -
    (g 0 + (-(1 / (N : ℝ))) * deriv g 0 + (1 / 2) * (-(1 / (N : ℝ))) ^ 2 * deriv (deriv g) 0)
  have hE_pos : |E_pos| ≤ M₃ k * (1 / (N : ℝ)) ^ 3 / 6 := by
    simpa only [E_pos, abs_of_pos (one_div_pos.mpr hNpos)] using
      abs_taylor_two_sub_le (hC3 k hk) (hM₃ k hk) (1 / (N : ℝ))
  have hE_neg : |E_neg| ≤ M₃ k * (1 / (N : ℝ)) ^ 3 / 6 := by
    simpa only [E_neg, abs_neg, abs_of_pos (one_div_pos.mpr hNpos)] using
      abs_taylor_two_sub_le (hC3 k hk) (hM₃ k hk) (-(1 / (N : ℝ)))
  have hM3_nn : 0 ≤ M₃ k := (abs_nonneg _).trans (hM₃ k hk 0)
  have hup_nn : 0 ≤ rateUp r N R k y := rateUp_nonneg_of_inStateBox (hr_pos k).le hy
  have hdn_nn : 0 ≤ rateDown r N R k y :=
    rateDown_nonneg_of_inStateBox hr_inj (hr_pos k).le hN hR hy
  have h1 : f (shiftCoord N k 1 y) - f y =
      (1 / (N : ℝ)) * f₁ k + (1 / 2) * (1 / (N : ℝ)) ^ 2 * f₂ k + E_pos := by
    dsimp only [E_pos]; rw [hg_pos, hg0, hf₁ k hk, hf₂ k hk]; ring
  have h2 : f (shiftCoord N k (-1) y) - f y =
      -(1 / (N : ℝ)) * f₁ k + (1 / 2) * (1 / (N : ℝ)) ^ 2 * f₂ k + E_neg := by
    dsimp only [E_neg]; rw [hg_neg, hg0, hf₁ k hk, hf₂ k hk]; ring
  have hterm_eq :
      (rateUp r N R k y * (f (shiftCoord N k 1 y) - f y) +
          rateDown r N R k y * (f (shiftCoord N k (-1) y) - f y)) * (N : ℝ) ^ 2 -
        (-(N : ℝ) * (r k * coordDev r N R y k * f₁ k) +
          1 / 2 * (r k * (y k - 2 * y k * totalMass r N R y +
            empWeight r N R k * totalMass r N R y) * f₂ k)) =
      (rateUp r N R k y * E_pos + rateDown r N R k y * E_neg) * (N : ℝ) ^ 2 := by
    rw [h1, h2]
    have hstep : (rateUp r N R k y *
          ((1 / (N : ℝ)) * f₁ k + (1 / 2) * (1 / (N : ℝ)) ^ 2 * f₂ k + E_pos) +
        rateDown r N R k y *
          (-(1 / (N : ℝ)) * f₁ k + (1 / 2) * (1 / (N : ℝ)) ^ 2 * f₂ k + E_neg)) * (N : ℝ) ^ 2 =
        (rateUp r N R k y - rateDown r N R k y) * (N : ℝ) * f₁ k +
          (1 / 2) * (rateUp r N R k y + rateDown r N R k y) * f₂ k +
          (rateUp r N R k y * E_pos + rateDown r N R k y * E_neg) * (N : ℝ) ^ 2 := by
      field_simp [hN0]; ring
    rw [hstep, rateUp_sub_rateDown, rateUp_add_rateDown]; ring
  rw [hterm_eq, abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
  have habs_comb : |rateUp r N R k y * E_pos + rateDown r N R k y * E_neg| ≤
      (rateUp r N R k y + rateDown r N R k y) * (M₃ k * (1 / (N : ℝ)) ^ 3 / 6) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hup_nn, abs_mul, abs_of_nonneg hdn_nn]
    nlinarith [mul_le_mul_of_nonneg_left hE_pos hup_nn, mul_le_mul_of_nonneg_left hE_neg hdn_nn]
  calc |rateUp r N R k y * E_pos + rateDown r N R k y * E_neg| * (N : ℝ) ^ 2
      ≤ (2 * r k) * (M₃ k * (1 / (N : ℝ)) ^ 3 / 6) * (N : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_right (habs_comb.trans ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right
          (rateUp_add_rateDown_le_two_mul hr_inj (hr_pos k).le hN hR hy) (by positivity)
    _ = 1 / (3 * (N : ℝ)) * (r k * M₃ k) := by field_simp [hN0]; ring

/-- Uniform third-derivative specialization of `abs_macroGenerator_sub_taylor_le`. -/
theorem abs_macroGenerator_sub_taylor_le_uniform {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {f : (ℕ → ℝ) → ℝ} {y : ℕ → ℝ}
    (hy : inStateBox r N R y) {f₁ f₂ : ℕ → ℝ} {B₃ : ℝ}
    (hC3 : ∀ k ∈ activeSupport r N R, ContDiff ℝ 3 (fun u ↦ f (Function.update y k (y k + u))))
    (hf₁ : ∀ k ∈ activeSupport r N R,
      deriv (fun u ↦ f (Function.update y k (y k + u))) 0 = f₁ k)
    (hf₂ : ∀ k ∈ activeSupport r N R,
      deriv (deriv (fun u ↦ f (Function.update y k (y k + u)))) 0 = f₂ k)
    (hB₃ : ∀ k ∈ activeSupport r N R, ∀ u : ℝ,
      |iteratedDeriv 3 (fun v ↦ f (Function.update y k (y k + v))) u| ≤ B₃) :
    |macroGenerator r N R f y -
        (-(N : ℝ) * ∑ k ∈ activeSupport r N R, r k * coordDev r N R y k * f₁ k +
          (1 / 2) * ∑ k ∈ activeSupport r N R,
            r k * (y k - 2 * y k * totalMass r N R y +
              empWeight r N R k * totalMass r N R y) * f₂ k)| ≤
      (B₃ / (3 * (N : ℝ))) * sumRate r N R := by
  refine (abs_macroGenerator_sub_taylor_le hr_pos hr_inj hN hR hy hC3 hf₁ hf₂
    (M₃ := fun _ ↦ B₃) hB₃).trans_eq ?_
  rw [← Finset.sum_mul, ← sumRate_def]; ring

/-- Every observable of the finite Moran configuration at time `t` is integrable under
`moranLaw`. -/
theorem integrable_comp_moranPath {N : ℕ} {R : ℕ → ℝ} (hR_nn : ∀ i < N, 0 ≤ R i)
    (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀]
    (φ : MoranConfig N → ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ φ (moranPath N t ω)) (moranLaw N R μ₀) := by
  have _ : IsProbabilityMeasure (moranLaw N R μ₀) := isProbabilityMeasure_moranLaw hR_nn μ₀
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun σ : MoranConfig N ↦ ‖φ σ‖)
  exact Integrable.of_bound
    ((Measurable.of_discrete (f := φ)).comp (measurable_moranPath_eval N t)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun _ ↦ Finset.le_sup' (fun σ ↦ ‖φ σ‖) (Finset.mem_univ _))

end StateBoxAndTaylor

/-! ### 2. Drift-aligned projections, sideways-wind geometry, and `ℓ²` operator-norm bounds -/

section DriftProjectionGeometry

/-- Rate-rescaled coordinate vector `Z^N_k(y) = y_k / r_k` on `activeSupport r N R` (`0` outside).
-/
def transformedCoord (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ∈ activeSupport r N R then y k / r k else 0

/-- Definitional expansion of `transformedCoord`. -/
theorem transformedCoord_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    transformedCoord r N R y k = if k ∈ activeSupport r N R then y k / r k else 0 := by rfl

/-- Evaluation of `transformedCoord` on an active index `k ∈ activeSupport r N R`. -/
@[simp, grind =]
theorem transformedCoord_of_mem {r : ℕ → ℝ} {N : ℕ} {R : ℕ → ℝ} (y : ℕ → ℝ) {k : ℕ}
    (hk : k ∈ activeSupport r N R) :
    transformedCoord r N R y k = y k / r k := by
  rw [transformedCoord_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Evaluation of `transformedCoord` outside `activeSupport r N R`. -/
@[simp, grind =]
theorem transformedCoord_of_not_mem {r : ℕ → ℝ} {N : ℕ} {R : ℕ → ℝ} (y : ℕ → ℝ) {k : ℕ}
    (hk : k ∉ activeSupport r N R) :
    transformedCoord r N R y k = 0 := by
  rw [transformedCoord_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]

/-- Projection `Ž^N(y) = (∑_{l ∈ N_R} y_l / r_l) • n^N` of the rate-rescaled coordinates. -/
def transformedProj (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) : ℕ → ℝ :=
  (∑ l ∈ activeSupport r N R, y l / r l) • empWeight r N R

/-- Definitional expansion of `transformedProj`. -/
theorem transformedProj_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    transformedProj r N R y = (∑ l ∈ activeSupport r N R, y l / r l) • empWeight r N R := by rfl

/-- Coordinate evaluation of `transformedProj`. -/
@[simp, grind =]
theorem transformedProj_apply (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    transformedProj r N R y k = (∑ l ∈ activeSupport r N R, y l / r l) * empWeight r N R k := by
  rfl

/-- `transformedProj` equals `massProj` applied to `transformedCoord`. -/
theorem transformedProj_eq_massProj_transformedCoord (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ)
    (y : ℕ → ℝ) :
    transformedProj r N R y = massProj r N R (transformedCoord r N R y) := by
  rw [transformedProj_def, massProj_def, totalMass_def]
  congr 1; exact Finset.sum_congr rfl fun l hl ↦ (transformedCoord_of_mem y hl).symm

/-- Total active mass of `transformedProj r N R y` equals `∑_{l ∈ N_R} y_l / r_l`. -/
theorem totalMass_transformedProj {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    totalMass r N R (transformedProj r N R y) = ∑ l ∈ activeSupport r N R, y l / r l := by
  rw [transformedProj_def, totalMass_smul, totalMass_empWeight hr_inj hN hR, mul_one]

/-- Rescaling identity `driftProj r N R y = empDiffusionConst r N R • transformedProj r N R y`. -/
theorem driftProj_eq_smul_transformedProj (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    driftProj r N R y = empDiffusionConst r N R • transformedProj r N R y := by
  rw [driftProj_def, driftAlignedScalar_def, transformedProj_def, mul_smul]

/-- Exact coordinate drift of `y ↦ y m` under `macroGenerator` for an active index `m`. -/
theorem macroGenerator_coord_eq {r : ℕ → ℝ} {N m : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hm : m ∈ activeSupport r N R) (y : ℕ → ℝ) :
    macroGenerator r N R (fun z ↦ z m) y = -(N : ℝ) * r m * coordDev r N R y m := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [macroGenerator_def, Finset.sum_eq_single m]
  · simp only [shiftCoord_apply, ↓reduceIte]
    have hstep : (rateUp r N R m y * (y m + 1 / (N : ℝ) - y m) +
          rateDown r N R m y * (y m + -1 / (N : ℝ) - y m)) * (N : ℝ) ^ 2 =
        (rateUp r N R m y - rateDown r N R m y) * (N : ℝ) := by field_simp [hN0]; ring
    rw [hstep, rateUp_sub_rateDown]; ring
  · intro k _ hkm; simp [shiftCoord_apply, Ne.symm hkm]
  · intro hnot; exact absurd hm hnot

/-- Exact sideways drift of `massProj` along `empWeight`:
`L^N (P ·)_m (y) = -N (∑_{k ∈ N_R} r_k Δ^N_k(y)) n^N_m`. -/
theorem macroGenerator_massProj_eq (r : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    (fun m ↦ macroGenerator r N R (fun z ↦ massProj r N R z m) y) =
      (-(N : ℝ) * ∑ k ∈ activeSupport r N R, r k * coordDev r N R y k) • empWeight r N R := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext m
  simp only [macroGenerator_def, massProj_apply, Pi.smul_apply, smul_eq_mul]
  have hterm (k : ℕ) (hk : k ∈ activeSupport r N R) :
      (rateUp r N R k y *
          (totalMass r N R (shiftCoord N k 1 y) * empWeight r N R m -
            totalMass r N R y * empWeight r N R m) +
        rateDown r N R k y *
          (totalMass r N R (shiftCoord N k (-1) y) * empWeight r N R m -
            totalMass r N R y * empWeight r N R m)) * (N : ℝ) ^ 2 =
        (-(N : ℝ) * (r k * coordDev r N R y k)) * empWeight r N R m := by
    rw [totalMass_shiftCoord hk 1 y, totalMass_shiftCoord hk (-1) y]
    have hstep : (rateUp r N R k y *
          ((totalMass r N R y + 1 / (N : ℝ)) * empWeight r N R m -
            totalMass r N R y * empWeight r N R m) +
        rateDown r N R k y *
          ((totalMass r N R y + -1 / (N : ℝ)) * empWeight r N R m -
            totalMass r N R y * empWeight r N R m)) * (N : ℝ) ^ 2 =
        (rateUp r N R k y - rateDown r N R k y) * (N : ℝ) * empWeight r N R m := by
      field_simp [hN0]; ring
    rw [hstep, rateUp_sub_rateDown]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma macroGenerator_const_mul (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (c : ℝ)
    (f : (ℕ → ℝ) → ℝ) (y : ℕ → ℝ) :
    macroGenerator r N R (fun z ↦ c * f z) y = c * macroGenerator r N R f y := by
  simp only [macroGenerator_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma macroGenerator_sum_div_rate_eq_zero {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    macroGenerator r N R (fun z ↦ ∑ l ∈ activeSupport r N R, z l / r l) y = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [macroGenerator_def]
  have hterm (k : ℕ) (hk : k ∈ activeSupport r N R) :
      (rateUp r N R k y * ((∑ l ∈ activeSupport r N R, shiftCoord N k 1 y l / r l) -
          ∑ l ∈ activeSupport r N R, y l / r l) +
        rateDown r N R k y * ((∑ l ∈ activeSupport r N R, shiftCoord N k (-1) y l / r l) -
          ∑ l ∈ activeSupport r N R, y l / r l)) * (N : ℝ) ^ 2 =
        -(N : ℝ) * coordDev r N R y k := by
    have hshift (Δ : ℝ) :
        (∑ l ∈ activeSupport r N R, shiftCoord N k Δ y l / r l) -
          (∑ l ∈ activeSupport r N R, y l / r l) = Δ / ((N : ℝ) * r k) := by
      classical
      rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase (activeSupport r N R) _ hk,
        shiftCoord_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [Finset.sum_congr rfl fun l hl ↦ by
        rw [shiftCoord_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hl).1],
        add_div, div_div]; ring
    rw [hshift 1, hshift (-1)]
    have hrk0 : r k ≠ 0 := (hr_pos k).ne'
    have hstep : (rateUp r N R k y * (1 / ((N : ℝ) * r k)) +
          rateDown r N R k y * (-1 / ((N : ℝ) * r k))) * (N : ℝ) ^ 2 =
        (rateUp r N R k y - rateDown r N R k y) / r k * (N : ℝ) := by field_simp [hN0, hrk0]; ring
    rw [hstep, rateUp_sub_rateDown]; field_simp [hrk0]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_coordDev_activeSupport hr_inj hN hR y,
    mul_zero]

/-- Exact coordinate drift of `transformedCoord` for an active index `m`:
`L^N (Z^N_m)(y) = -N Δ^N_m(y)`, cancelling the rate factor `r_m`. -/
theorem macroGenerator_transformedCoord_eq {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    {N m : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hm : m ∈ activeSupport r N R) (y : ℕ → ℝ) :
    macroGenerator r N R (fun z ↦ transformedCoord r N R z m) y =
      -(N : ℝ) * coordDev r N R y m := by
  rw [show (fun z ↦ transformedCoord r N R z m) = fun z ↦ (r m)⁻¹ * z m from
    funext fun z ↦ by rw [transformedCoord_of_mem z hm, div_eq_inv_mul],
    macroGenerator_const_mul, macroGenerator_coord_eq hN hm y]
  field_simp [(hr_pos m).ne']

/-- Exact vanishing of `macroGenerator` on every coordinate of `transformedProj` (`Ž^N`). -/
theorem macroGenerator_transformedProj_eq_zero {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) (m : ℕ) :
    macroGenerator r N R (fun z ↦ transformedProj r N R z m) y = 0 := by
  rw [show (fun z ↦ transformedProj r N R z m) =
      fun z ↦ empWeight r N R m * ∑ l ∈ activeSupport r N R, z l / r l from
    funext fun z ↦ by rw [transformedProj_apply, mul_comm],
    macroGenerator_const_mul, macroGenerator_sum_div_rate_eq_zero hr_pos hr_inj hN hR y, mul_zero]

/-- Exact vanishing of `macroGenerator` on `driftAlignedScalar` (`š^N`). -/
theorem macroGenerator_driftAlignedScalar_eq_zero {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    macroGenerator r N R (driftAlignedScalar r N R) y = 0 := by
  rw [show driftAlignedScalar r N R =
      fun z ↦ empDiffusionConst r N R * ∑ l ∈ activeSupport r N R, z l / r l from
    funext (driftAlignedScalar_def r N R),
    macroGenerator_const_mul, macroGenerator_sum_div_rate_eq_zero hr_pos hr_inj hN hR y, mul_zero]

/-- Exact vanishing of `macroGenerator` on every coordinate of `driftProj` (`P̌`). -/
theorem macroGenerator_driftProj_eq_zero {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) (m : ℕ) :
    macroGenerator r N R (fun z ↦ driftProj r N R z m) y = 0 := by
  rw [show (fun z ↦ driftProj r N R z m) =
      fun z ↦ empDiffusionConst r N R * transformedProj r N R z m from
    funext fun z ↦ by rw [driftProj_eq_smul_transformedProj, Pi.smul_apply, smul_eq_mul],
    macroGenerator_const_mul, macroGenerator_transformedProj_eq_zero hr_pos hr_inj hN hR y m,
    mul_zero]

/-- Resampling rate sequence realizing the two-rate numerical example `(0.8, 3.5)`. -/
def fig1Rate (k : ℕ) : ℝ :=
  if k = 0 then 4 / 5 else if k = 1 then 7 / 2 else (k : ℝ) + 4

/-- Rate environment at `N = 100` giving empirical weights `n^N = (37/100, 63/100)`. -/
def fig1Env (i : ℕ) : ℝ :=
  if i < 37 then 4 / 5 else 7 / 2

/-- Microscopic configuration at `N = 100` giving `Y^N = (17/100, 61/100)`. -/
def fig1Config (i : Fin 100) : Bool :=
  decide (i.val < 17 ∨ (37 ≤ i.val ∧ i.val < 98))

private lemma fig1Rate_pos : ∀ k, 0 < fig1Rate k := fun k ↦ by
  dsimp only [fig1Rate]; split_ifs <;> positivity

private lemma fig1Rate_injective : Function.Injective fig1Rate := by
  refine (strictMono_nat_of_lt_succ fun k ↦ ?_).injective
  rcases k with _ | _ | k
  · norm_num [fig1Rate]
  · norm_num [fig1Rate]
  · have h1 : fig1Rate (k + 2) = ((k + 2 : ℕ) : ℝ) + 4 := by
      rw [fig1Rate, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    have h2 : fig1Rate (k + 3) = ((k + 3 : ℕ) : ℝ) + 4 := by
      rw [fig1Rate, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    rw [h1, h2]; push_cast; linarith

private lemma fig1Env_mem_range : ∀ i < 100, fig1Env i ∈ Set.range fig1Rate := fun i _ ↦ by
  dsimp only [fig1Env]; split_ifs; exacts [⟨0, by simp [fig1Rate]⟩, ⟨1, by simp [fig1Rate]⟩]

private lemma activeSupport_fig1 : activeSupport fig1Rate 100 fig1Env = {0, 1} := by
  ext k; rw [mem_activeSupport_iff fig1Rate_injective, empCount_def]
  rcases k with _ | _ | k
  · simp only [Finset.mem_insert, true_or, iff_true, Finset.card_pos]
    exact ⟨0, Finset.mem_filter.mpr ⟨by simp, by simp [fig1Env, fig1Rate]⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Nat.succ_ne_zero, false_or, iff_true,
      Finset.card_pos]
    exact ⟨37, Finset.mem_filter.mpr ⟨by simp, by simp [fig1Env, fig1Rate]⟩⟩
  · have hk0 : k + 2 ≠ 0 := by omega
    have hk1 : k + 2 ≠ 1 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton, hk0, hk1, or_self, iff_false, not_lt,
      Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; dsimp only [fig1Env]
    have hfk : fig1Rate (k + 2) = ((k + 2 : ℕ) : ℝ) + 4 := by
      rw [fig1Rate, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    rw [hfk]; push_cast
    split_ifs <;> linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]

private lemma empWeight_fig1 :
    empWeight fig1Rate 100 fig1Env 0 = 37 / 100 ∧
      empWeight fig1Rate 100 fig1Env 1 = 63 / 100 := by
  have hr0 : fig1Rate 0 = 4 / 5 := by norm_num [fig1Rate]
  have hc0 : empCount fig1Rate 100 fig1Env 0 = 37 := by
    rw [empCount_def]
    have hset : ((Finset.range 100).filter fun i ↦ fig1Env i = fig1Rate 0) = Finset.range 37 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, hr0, fig1Env]
      by_cases h : i < 37
      · simp only [h, ↓reduceIte]; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨by omega, trivial⟩⟩
      · simp only [h, ↓reduceIte]; norm_num
    rw [hset, Finset.card_range]
  have hc1 : empCount fig1Rate 100 fig1Env 1 = 63 := by
    have hsum := sum_empCount_activeSupport fig1Rate_injective fig1Env_mem_range
    rw [activeSupport_fig1, Finset.sum_pair zero_ne_one, hc0] at hsum; omega
  rw [empWeight_def, empWeight_def, hc0, hc1]; norm_num

private lemma configCoord_fig1 :
    configCoord fig1Rate 100 fig1Env fig1Config 0 = 17 / 100 ∧
      configCoord fig1Rate 100 fig1Env fig1Config 1 = 61 / 100 := by
  classical
  have hr0 : fig1Rate 0 = 4 / 5 := by norm_num [fig1Rate]
  have hr1 : fig1Rate 1 = 7 / 2 := by norm_num [fig1Rate]
  have hf0 : (Finset.univ.filter fun i : Fin 100 ↦
      fig1Config i = true ∧ fig1Env i.val = fig1Rate 0) =
      Finset.univ.filter fun i : Fin 100 ↦ i.val < 17 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fig1Config,
      decide_eq_true_eq, hr0, fig1Env]
    by_cases h : i.val < 37
    · simp only [h, ↓reduceIte]; exact ⟨fun ⟨h1, _⟩ ↦ by omega, fun h1 ↦ ⟨Or.inl h1, trivial⟩⟩
    · simp only [h, ↓reduceIte]; norm_num; omega
  have hf1 : (Finset.univ.filter fun i : Fin 100 ↦
      fig1Config i = true ∧ fig1Env i.val = fig1Rate 1) =
      Finset.univ.filter fun i : Fin 100 ↦ 37 ≤ i.val ∧ i.val < 98 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fig1Config,
      decide_eq_true_eq, hr1, fig1Env]
    by_cases h : i.val < 37
    · simp only [h, ↓reduceIte]; norm_num; omega
    · simp only [h, ↓reduceIte]; exact ⟨fun ⟨h1, _⟩ ↦ by omega, fun h1 ↦ ⟨Or.inr h1, trivial⟩⟩
  have hc0 : (Finset.univ.filter fun i : Fin 100 ↦ i.val < 17).card = 17 := by decide
  have hc1 : (Finset.univ.filter fun i : Fin 100 ↦ 37 ≤ i.val ∧ i.val < 98).card = 61 := by decide
  rw [configCoord_def, configCoord_def, hf0, hf1, hc0, hc1]; norm_num

/-- Verification on the genuine `N = 100` Moran configuration realizing the two-rate figure
proportions `n^N = (37/100, 63/100)`, `Y^N = (17/100, 61/100)`, `r = (4/5, 7/2)`:
`massProj` experiences a strictly nonzero sideways drift (`∑ r_k Δ^N_k = 16011 / 50000 ≠ 0`) and
differs from `driftProj` (`s^N = 39/50 ≠ 1083/1799 = š^N`), whereas `transformedProj` and
`driftProj` have identically zero generator drift. -/
theorem figure1_sideways_drift_and_projection_mismatch :
    let y := configCoord fig1Rate 100 fig1Env fig1Config
    (![empWeight fig1Rate 100 fig1Env 0, empWeight fig1Rate 100 fig1Env 1] =
        ![(37 : ℝ) / 100, 63 / 100]) ∧
      (![y 0, y 1] = ![(17 : ℝ) / 100, 61 / 100]) ∧
      (![fig1Rate 0, fig1Rate 1] = ![(4 : ℝ) / 5, 7 / 2]) ∧
      ∑ k ∈ activeSupport fig1Rate 100 fig1Env,
          fig1Rate k * coordDev fig1Rate 100 fig1Env y k = 16011 / 50000 ∧
      ∑ k ∈ activeSupport fig1Rate 100 fig1Env,
          fig1Rate k * coordDev fig1Rate 100 fig1Env y k ≠ 0 ∧
      driftProj fig1Rate 100 fig1Env y ≠ massProj fig1Rate 100 fig1Env y ∧
      (∀ m, macroGenerator fig1Rate 100 fig1Env
        (fun z ↦ transformedProj fig1Rate 100 fig1Env z m) y = 0) ∧
      (∀ m, macroGenerator fig1Rate 100 fig1Env
        (fun z ↦ driftProj fig1Rate 100 fig1Env z m) y = 0) := by
  dsimp only
  obtain ⟨hn0, hn1⟩ := empWeight_fig1
  obtain ⟨hy0, hy1⟩ := configCoord_fig1
  set y := configCoord fig1Rate 100 fig1Env fig1Config
  have hr0 : fig1Rate 0 = 4 / 5 := by simp [fig1Rate]
  have hr1 : fig1Rate 1 = 7 / 2 := by simp [fig1Rate]
  have htot : totalMass fig1Rate 100 fig1Env y = 39 / 50 := by
    rw [totalMass_def, activeSupport_fig1, Finset.sum_pair zero_ne_one, hy0, hy1]; norm_num
  have hwind : ∑ k ∈ activeSupport fig1Rate 100 fig1Env,
      fig1Rate k * coordDev fig1Rate 100 fig1Env y k = 16011 / 50000 := by
    rw [activeSupport_fig1, Finset.sum_pair zero_ne_one, coordDev_def, coordDev_def,
      hr0, hr1, hy0, hy1, hn0, hn1, htot]; norm_num
  have hne : driftProj fig1Rate 100 fig1Env y ≠ massProj fig1Rate 100 fig1Env y := by
    intro heq
    have h0 := congrFun heq 0
    rw [driftProj_apply, massProj_apply, driftAlignedScalar_def, empDiffusionConst_def,
      empInvDiffusionConst_def, activeSupport_fig1, Finset.sum_pair zero_ne_one,
      Finset.sum_pair zero_ne_one, hr0, hr1, hy0, hy1, hn0, hn1, htot] at h0
    norm_num at h0
  refine ⟨by ext i; fin_cases i; exacts [hn0, hn1],
    by ext i; fin_cases i; exacts [hy0, hy1],
    by ext i; fin_cases i; exacts [hr0, hr1],
    hwind, by rw [hwind]; norm_num, hne,
    macroGenerator_transformedProj_eq_zero fig1Rate_pos fig1Rate_injective (by decide)
      fig1Env_mem_range y,
    macroGenerator_driftProj_eq_zero fig1Rate_pos fig1Rate_injective (by decide)
      fig1Env_mem_range y⟩

/-- `ℓ²` operator-norm bound on `driftProjLp`:
`‖P̌ y‖₂ ≤ D^N (M_N^{(-2)})^{1/2} (∑_{k ∈ N_R} y_k^2)^{1/2}`. -/
theorem norm_driftProjLp_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    ‖driftProjLp hr_inj N R y‖ ≤
      empDiffusionConst r N R * Real.sqrt (sumInvSqRate r N R) *
        Real.sqrt (∑ k ∈ activeSupport r N R, (y k) ^ 2) := by
  have hDN_nn := empDiffusionConst_nonneg (fun k ↦ (hr_pos k).le) N R
  have hcs : |∑ k ∈ activeSupport r N R, y k / r k| ≤
      Real.sqrt (sumInvSqRate r N R) * Real.sqrt (∑ k ∈ activeSupport r N R, (y k) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sumInvSqRate_nonneg r N R)]
    refine Real.sqrt_le_sqrt ?_
    rw [sumInvSqRate_def]
    simpa only [div_eq_inv_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq (activeSupport r N R) (fun k ↦ (r k)⁻¹) y
  rw [driftProjLp_def, norm_smul, Real.norm_eq_abs, driftAlignedScalar_def, abs_mul,
    abs_of_nonneg hDN_nn]
  calc empDiffusionConst r N R * |∑ k ∈ activeSupport r N R, y k / r k| *
        ‖empWeightLp hr_inj N R‖
      ≤ empDiffusionConst r N R * |∑ k ∈ activeSupport r N R, y k / r k| * 1 :=
        mul_le_mul_of_nonneg_left (norm_empWeightLp_le_one hr_inj hR) (by positivity)
    _ ≤ empDiffusionConst r N R * Real.sqrt (sumInvSqRate r N R) *
          Real.sqrt (∑ k ∈ activeSupport r N R, (y k) ^ 2) := by
        rw [mul_one, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs hDN_nn

/-- Projection mismatch bound `‖P y - P̌ y‖₂ ≤ D^N (M_N^{(-2)})^{1/2} (∑_{k ∈ N_R} Δ_k(y)^2)^{1/2}`.
-/
theorem norm_massProjLp_sub_driftProjLp_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    ‖massProjLp hr_inj N R y - driftProjLp hr_inj N R y‖ ≤
      empDiffusionConst r N R * Real.sqrt (sumInvSqRate r N R) *
        Real.sqrt (∑ k ∈ activeSupport r N R, (coordDev r N R y k) ^ 2) := by
  have heq : massProjLp hr_inj N R y - driftProjLp hr_inj N R y =
      driftProjLp hr_inj N R (massProj r N R y - y) := by
    ext k; simp only [lp.coeFn_sub, Pi.sub_apply, massProjLp_apply, driftProjLp_apply]
    exact congrFun (massProj_sub_driftProj_eq_driftProj_sub hr_pos hr_inj hN hR y) k
  have hsq_eq : ∑ k ∈ activeSupport r N R, ((massProj r N R y - y) k) ^ 2 =
      ∑ k ∈ activeSupport r N R, (coordDev r N R y k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Pi.sub_apply, ← neg_sub, sub_massProj_apply, neg_sq]
  rw [heq, ← hsq_eq]
  exact norm_driftProjLp_le hr_pos hr_inj hR (massProj r N R y - y)

end DriftProjectionGeometry

/-! ### 3. Multinomial strong law and uniform convergence of the third error term -/

section MultinomialTermThree

/-- Pointwise bound `‖Š^N(t) n^N - Š^N(t) μ‖₂ ≤ ‖n^N - μ‖₂` for `N ≥ 1`. -/
theorem norm_driftAligned_smul_empWeightLp_sub_rateWeightLp_le (μ : PMF ℕ)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r)
    (t : ℝ≥0) (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    ‖driftAlignedProcess r N R t ω • empWeightLp hr_inj N R -
        driftAlignedProcess r N R t ω • rateWeightLp μ‖ ≤
      ‖empWeightLp hr_inj N R - rateWeightLp μ‖ := by
  have hs := driftAlignedProcess_mem_Icc hr_pos hr_inj hN hR t ω
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

/-- Expectation bound for the third error term at fixed `N ≥ 1` and `t : ℝ≥0`. -/
theorem integral_norm_driftAligned_smul_sub_le (μ : PMF ℕ)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r)
    (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀] (t : ℝ≥0) :
    ∫ ω, ‖driftAlignedProcess r N R t ω • empWeightLp hr_inj N R -
        driftAlignedProcess r N R t ω • rateWeightLp μ‖ ∂(moranLaw N R μ₀) ≤
      ‖empWeightLp hr_inj N R - rateWeightLp μ‖ := by
  have hR_nn : ∀ i < N, 0 ≤ R i := fun i hi ↦ let ⟨k, hk⟩ := hR i hi; hk ▸ (hr_pos k).le
  have _ : IsProbabilityMeasure (moranLaw N R μ₀) := isProbabilityMeasure_moranLaw hR_nn μ₀
  have hint : Integrable (fun ω ↦ ‖driftAlignedProcess r N R t ω • empWeightLp hr_inj N R -
      driftAlignedProcess r N R t ω • rateWeightLp μ‖) (moranLaw N R μ₀) := by
    simpa only [driftAlignedProcess_def, moranCoordProcess_def] using
      integrable_comp_moranPath hR_nn μ₀
        (fun σ ↦ ‖driftAlignedScalar r N R (configCoord r N R σ) • empWeightLp hr_inj N R -
          driftAlignedScalar r N R (configCoord r N R σ) • rateWeightLp μ‖) t
  refine (integral_mono hint (integrable_const _) fun ω ↦
    norm_driftAligned_smul_empWeightLp_sub_rateWeightLp_le μ hr_pos hr_inj hN hR t ω).trans_eq
    (by simp)

/-- Under `AssumptionOne μ r`, almost surely the expected third error term converges to `0`
uniformly across all `t ∈ Set.univ`. -/
theorem ae_tendstoUniformlyOn_term3_univ {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)],
        TendstoUniformlyOn
          (fun N t ↦ ∫ ω, ‖driftAlignedProcess r N R t ω • empWeightLp h.injective N R -
            driftAlignedProcess r N R t ω • rateWeightLp μ‖ ∂(moranLaw N R (μ₀ N)))
          (fun _ ↦ 0) atTop Set.univ := by
  have hr_pos := h.pos
  have hr_inj := h.injective
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_empWeightLp μ hr_inj] with R hR_range
    hemp
  intro μ₀ _
  rw [tendsto_iff_norm_sub_tendsto_zero] at hemp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, hemp.eventually (gt_mem_nhds hε)] with N hN hnorm_lt t _
  have hR_N : ∀ i < N, R i ∈ Set.range r := fun i _ ↦ hR_range i
  have hint_nn : 0 ≤ ∫ ω, ‖driftAlignedProcess r N R t ω • empWeightLp hr_inj N R -
      driftAlignedProcess r N R t ω • rateWeightLp μ‖ ∂(moranLaw N R (μ₀ N)) :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hint_nn]
  exact lt_of_le_of_lt
    (integral_norm_driftAligned_smul_sub_le μ hr_pos hr_inj hN hR_N (μ₀ N) t) hnorm_lt

/-- **Third term of the four-term decomposition**: under `AssumptionOne μ r`, almost surely the
expected `ℓ²` distance between `Š^N(t) n^N` and `Š^N(t) μ` tends to `0` uniformly on every subset
`K ⊆ ℝ≥0` (and in particular on every compact `K ⊆ (0, ∞)`). -/
theorem ae_tendstoUniformlyOn_term3 {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)] (K : Set ℝ≥0),
        TendstoUniformlyOn
          (fun N t ↦ ∫ ω, ‖driftAlignedProcess r N R t ω • empWeightLp h.injective N R -
            driftAlignedProcess r N R t ω • rateWeightLp μ‖ ∂(moranLaw N R (μ₀ N)))
          (fun _ ↦ 0) atTop K := by
  filter_upwards [ae_tendstoUniformlyOn_term3_univ h] with R hR μ₀ _ K
  exact (hR μ₀).mono (Set.subset_univ K)

end MultinomialTermThree

end Papers.arxiv_2402_01333
