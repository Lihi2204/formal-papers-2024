module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_02628.LinearizedConjugation

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Case-1 Refutations and Sharp Repairs for Remainder Bounds (`Lemma 3.2` and `Prop. 3.1(iii)`)

This module formalizes the Case-1 source erratum and sharp repairs for the remainder operator
$\mathcal{R}(u)$ in Lemma 3.2 (`\label{upper:R}`, eq. `(3.10)`) and the conjugated remainder
operator $\tilde{\mathcal{R}}$ in Proposition 3.1(iii) (`\label{R2}`, eq. `(3.5)`) of
`arXiv:2401.02628v3` (`main.tex`, lines 336–460):

- **Why the literal $H^{\rho,s}_0 \to H^{\rho,s}_0$ bounds fail**: The spatial energy pairing
  `energyInnerAngle` inside $\mathcal{R}(u) h$ contains the first-order angle derivative
  $\int_{\mathbb{T}^d} (\omega \cdot \nabla_\varphi u)(\omega \cdot \nabla_\varphi h)\,
  \mathrm{d}x$. Testing against a fixed nonzero single-mode profile $u$ supported on
  $\pm(k_0, j_0)$ (with $\omega \cdot k_0 \ne 0$ and $j_0 \ne 0$) and high-frequency angle modes
  $h_N$ supported on $\pm(N k_0, j_0)$ shows that
  $\|\mathcal{R}(u) h_N\|_{\rho, s} / \|h_N\|_{\rho, s}$ grows linearly in $N$. Using the
  invertibility of the gauge operator $\mathcal{A}$ (`gaugeMultOp` and `gaugeMultInvOp`), the
  same unboundedness transfers to $\tilde{\mathcal{R}} = \varepsilon^{2p}\alpha \mathcal{A}^{-1}
  \circ \mathcal{R}(u) \circ \mathcal{A} + \dots$ evaluated on $\mathcal{A}^{-1} h_N$.
- **Sharp Case-1 repairs**: Both $\mathcal{R}(u)$ and $\tilde{\mathcal{R}}$ are bounded on
  $\widetilde{H}^{\rho, s+1}_0 \to \widetilde{H}^{\rho, s}_0$ (`beamRemainderOp`,
  `reducedRemainderOp`) and on the anisotropic graph domain
  `BeamAnisoSpace ν d ω ρ s → \widetilde{H}^{\rho, s}_0` (`beamRemainderOpAniso`,
  `reducedRemainderOpAniso`).

## Main declarations

- `remainderMode`, `coeff_remainderMode`, `norm_remainderMode`
- `coeff_beamRemainderOp_remainderMode`, `norm_beamRemainderOp_remainderMode_ge`
- `exists_beamRemainderOp_unbounded_zeroOrder`, `not_lemma_3_2_literal`,
  `not_lemma_3_2_diophantine_witness`
- `exists_reducedRemainderOp_unbounded_zeroOrder`, `not_prop_3_1_iii_literal`,
  `not_prop_3_1_iii_diophantine_witness`
- `remainderCounterexample_hypotheses_nonvacuous`
- `lemma_3_2_remainder_sobolev_repair`, `lemma_3_2_remainder_aniso_repair`,
  `prop_3_1_iii_sobolev_repair`, `prop_3_1_iii_aniso_repair`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, lines 336–460):
- Lemma 3.2 (`\label{upper:R}`, lines 444–451): refuted on $H^{\rho, s}_0 \to H^{\rho, s}_0$ by
  `not_lemma_3_2_literal`; sharp repairs in `lemma_3_2_remainder_sobolev_repair` and
  `lemma_3_2_remainder_aniso_repair`.
- Proposition 3.1(iii) (`\label{R2}`, lines 336–371): refuted on $H^{\rho, s}_0 \to H^{\rho, s}_0$
  by `not_prop_3_1_iii_literal`; sharp repairs in `prop_3_1_iii_sobolev_repair` and
  `prop_3_1_iii_aniso_repair`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics
open scoped ENNReal NNReal

/-! ### Part 1 — Single-mode zero-spatial-mean cosine test functions -/

section RemainderModes

private lemma remainder_ne_neg_of_ne_zero {d : ℕ} {j : Fin d → ℤ} (hj : j ≠ 0) :
    j ≠ -j := by
  intro heq
  apply hj
  ext i
  have hi : j i = -j i := congrFun heq i
  have hi0 : j i = 0 := by omega
  exact hi0

/-- Real-valued single-mode cosine element
$e^{\mathrm{i}(k \cdot \varphi + j \cdot x)} + e^{-\mathrm{i}(k \cdot \varphi + j \cdot x)}$
in `BeamZeroMeanSpace ν d ρ s` for a nonzero spatial frequency $j \ne 0$. -/
noncomputable def remainderMode {ν d : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) {j : Fin d → ℤ}
    (hj : j ≠ 0) : BeamZeroMeanSpace ν d ρ s where
  coeff q := if q = (k, j) ∨ q = (-k, -j) then 1 else 0
  conj_symm k' j' := by
    have hiff : ((-k', -j') = (k, j) ∨ (-k', -j') = (-k, -j)) ↔
        ((k', j') = (k, j) ∨ (k', j') = (-k, -j)) := by
      simp only [Prod.mk.injEq, neg_eq_iff_eq_neg, neg_neg]
      tauto
    change (if (-k', -j') = (k, j) ∨ (-k', -j') = (-k, -j) then (1 : ℂ) else 0) =
      star (if (k', j') = (k, j) ∨ (k', j') = (-k, -j) then (1 : ℂ) else 0)
    simp only [hiff]
    split_ifs <;> simp
  mem_weighted_l2 := by
    refine (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr ?_
    refine summable_of_ne_finset_zero (s := {(k, j), (-k, -j)}) ?_
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [hq.1, hq.2]
  zero_spatial_mean k' := by
    have h1 : (k', (0 : Fin d → ℤ)) ≠ (k, j) := fun h ↦ hj (congr_arg Prod.snd h).symm
    have h2 : (k', (0 : Fin d → ℤ)) ≠ (-k, -j) :=
      fun h ↦ hj (neg_eq_zero.mp (congr_arg Prod.snd h).symm)
    simp [h1, h2]

@[simp, grind =]
lemma coeff_remainderMode {ν d : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) {j : Fin d → ℤ} (hj : j ≠ 0)
    (q : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (remainderMode ρ s k hj).coeff q = if q = (k, j) ∨ q = (-k, -j) then 1 else 0 := by
  rfl

@[simp]
lemma inclusionZeroMean_remainderMode {ν d : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s)
    (k : Fin ν → ℤ) {j : Fin d → ℤ} (hj : j ≠ 0) :
    inclusionZeroMean hρ hs (remainderMode ρ s k hj) = remainderMode ρ' s' k hj := by
  ext q
  simp

/-- Exact norm $\| \mathrm{remainderMode}\,\rho\,s\,k\,j \| = \sqrt{2}\, w_{\rho, s}(k, j)$. -/
theorem norm_remainderMode {ν d : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) {j : Fin d → ℤ} (hj : j ≠ 0) :
    ‖remainderMode ρ s k hj‖ = Real.sqrt 2 * spaceWeight ρ s (k, j) := by
  have hne : (k, j) ≠ (-k, -j) := by
    intro h
    exact remainder_ne_neg_of_ne_zero hj (congrArg Prod.snd h)
  have hsq : ‖remainderMode ρ s k hj‖ ^ 2 = (Real.sqrt 2 * spaceWeight ρ s (k, j)) ^ 2 := by
    rw [BeamZeroMeanSpace.norm_sq_eq_tsum]
    have hfun : (fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦
        ‖(remainderMode ρ s k hj).coeff q‖ ^ 2 *
          Real.exp (2 * ρ * ((intL1Norm q.1 : ℝ) + spatialFreqNorm q.2)) *
          spatiotemporalBracket q.1 q.2 ^ (2 * s)) =
        fun q ↦ ‖(remainderMode ρ s k hj).coeff q‖ ^ 2 * spaceWeight ρ s q ^ 2 := by
      ext q
      rw [mul_assoc, ← spaceWeight_sq ρ s q]
    rw [hfun]
    let S : Finset ((Fin ν → ℤ) × (Fin d → ℤ)) := {(k, j), (-k, -j)}
    have hsum : (∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
        ‖(remainderMode ρ s k hj).coeff q‖ ^ 2 * spaceWeight ρ s q ^ 2) =
        ∑ q ∈ S, ‖(remainderMode ρ s k hj).coeff q‖ ^ 2 * spaceWeight ρ s q ^ 2 := by
      refine tsum_eq_sum fun q hq ↦ ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      simp [hq.1, hq.2]
    rw [hsum, Finset.sum_pair hne]
    have hneg : spaceWeight ρ s (-k, -j) = spaceWeight ρ s (k, j) := spaceWeight_neg ρ s (k, j)
    have hc1 : (remainderMode ρ s k hj).coeff (k, j) = 1 := by simp
    have hc2 : (remainderMode ρ s k hj).coeff (-k, -j) = 1 := by simp
    rw [hc1, hc2, norm_one, one_pow, one_mul, one_mul, hneg,
      mul_pow (Real.sqrt 2), Real.sq_sqrt zero_le_two]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg 2) (spaceWeight_pos ρ s (k, j)).le)).mp hsq

/-- Strict positivity of `‖remainderMode ρ s k hj‖`. -/
theorem norm_remainderMode_pos {ν d : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) {j : Fin d → ℤ}
    (hj : j ≠ 0) : 0 < ‖remainderMode ρ s k hj‖ := by
  rw [norm_remainderMode]
  exact mul_pos (Real.sqrt_pos.mpr zero_lt_two) (spaceWeight_pos ρ s (k, j))

end RemainderModes

/-! ### Part 2 — Fourier mode growth and Case-1 refutation of `Lemma 3.2` (`\eqref{upper:R}`) -/

section Lemma32Counterexample

private lemma remainder_coeff_energyInnerAngleOne {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (lam c : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (k₀ k₁ : Fin ν → ℤ) (hk_ne : k₁ ≠ k₀) {j₀ : Fin d → ℤ} (hj₀ : j₀ ≠ 0) :
    (energyInnerAngleOne hρ hs lam ω (c • remainderMode ρ (s + 4) k₀ hj₀)
      (remainderMode ρ (s + 1) k₁ hj₀)).coeff (k₁ - k₀) =
      ((2 * Real.pi) ^ d : ℂ) * (c : ℂ) *
        ((lam * spatialFreqSq j₀ ^ 2 +
          freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp : ℝ) : ℂ) := by
  let u : BeamZeroMeanSpace ν d ρ (s + 4) := c • remainderMode ρ (s + 4) k₀ hj₀
  let h : BeamZeroMeanSpace ν d ρ (s + 1) := remainderMode ρ (s + 1) k₁ hj₀
  change (energyInnerAngleOne hρ hs lam ω u h).coeff (k₁ - k₀) = _
  rw [energyInnerAngleOne_apply, BeamAngleSpace.coeff_add, BeamAngleSpace.coeff_smul,
    coeff_spatialInnerAngle, coeff_spatialInnerAngle]
  have hj_ne_neg : j₀ ≠ -j₀ := remainder_ne_neg_of_ne_zero hj₀
  have hvanish : ∀ p : (Fin ν → ℤ) × (Fin d → ℤ), p ≠ (k₁, -j₀) →
      u.coeff (k₁ - k₀ - p.1, p.2) = 0 ∨ h.coeff (p.1, -p.2) = 0 := by
    rintro ⟨m, j'⟩ hp
    by_cases hm1 : (m, -j') = (k₁, j₀)
    · exfalso
      apply hp
      have hm : m = k₁ := congrArg Prod.fst hm1
      have hj'eq : -j' = j₀ := congrArg Prod.snd hm1
      exact Prod.ext hm (neg_eq_iff_eq_neg.mp hj'eq)
    · by_cases hm2 : (m, -j') = (-k₁, -j₀)
      · left
        have hm : m = -k₁ := congrArg Prod.fst hm2
        have hj'eq : -j' = -j₀ := congrArg Prod.snd hm2
        have hj'0 : j' = j₀ := neg_injective hj'eq
        rw [hm, hj'0]
        have h1 : k₁ - k₀ + k₁ ≠ k₀ := by
          intro heq
          apply hk_ne
          ext i
          have hi : k₁ i - k₀ i + k₁ i = k₀ i := congrFun heq i
          omega
        simp [u, h1, hj_ne_neg]
      · right
        simp [h, hm1, hm2]
  have hsum1 :
      (∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
        (spatialBiharmZeroMean u).coeff (k₁ - k₀ - p.1, p.2) *
          (inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h).coeff (p.1, -p.2)) =
        ((spatialFreqSq j₀ ^ 2 : ℝ) : ℂ) * (c : ℂ) := by
    rw [tsum_eq_single (k₁, -j₀)]
    · have hsub : k₁ - k₀ - k₁ = -k₀ := by ext i; dsimp; omega
      simp [u, h, hsub, spatialFreqSq_neg]
      ring
    · intro p hp
      rcases hvanish p hp with hu0 | hh0
      · simp [hu0]
      · simp [hh0]
  have hsum2 :
      (∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
        (omegaDerivZeroMean ω
          (inclusionZeroMean (ρ' := ρ) (s' := s + 1) le_rfl (by linarith) u)).coeff
            (k₁ - k₀ - p.1, p.2) *
          (omegaDerivZeroMean ω h).coeff (p.1, -p.2)) =
        (freqPairing k₀ ω.ofLp : ℂ) * (freqPairing k₁ ω.ofLp : ℂ) * (c : ℂ) := by
    rw [tsum_eq_single (k₁, -j₀)]
    · have hsub : k₁ - k₀ - k₁ = -k₀ := by ext i; dsimp; omega
      have hfp_neg : freqPairing (-k₀) ω.ofLp = -freqPairing k₀ ω.ofLp := by
        rw [freqPairing_def, freqPairing_def]
        simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      simp only [coeff_omegaDerivZeroMean, coeff_inclusionZeroMean, neg_neg, hsub, hfp_neg,
        Complex.ofReal_neg, u, h, BeamZeroMeanSpace.coeff_smul, coeff_remainderMode, or_true,
        true_or, ↓reduceIte, mul_one]
      calc Complex.I * -(freqPairing k₀ ω.ofLp : ℂ) * (c : ℂ) *
            (Complex.I * (freqPairing k₁ ω.ofLp : ℂ))
          = -(Complex.I * Complex.I) * (freqPairing k₀ ω.ofLp : ℂ) *
              (freqPairing k₁ ω.ofLp : ℂ) * (c : ℂ) := by ring
        _ = (freqPairing k₀ ω.ofLp : ℂ) * (freqPairing k₁ ω.ofLp : ℂ) * (c : ℂ) := by simp
    · intro p hp
      rcases hvanish p hp with hu0 | hh0
      · simp [hu0]
      · simp [hh0]
  rw [hsum1, hsum2]
  push_cast
  ring

/-- Exact Fourier coefficient of `beamRemainderOp` at mode `(k₁, j₀)`. -/
theorem coeff_beamRemainderOp_remainderMode {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (lam c : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (k₀ k₁ : Fin ν → ℤ) (hk_ne : k₁ ≠ k₀) {j₀ : Fin d → ℤ} (hj₀ : j₀ ≠ 0) :
    (beamRemainderOp hρ hs lam ω (c • remainderMode ρ (s + 4) k₀ hj₀)
      (remainderMode ρ (s + 1) k₁ hj₀)).coeff (k₁, j₀) =
      (2 : ℂ) * ((2 * Real.pi) ^ d : ℂ) * (c : ℂ) ^ 2 * Complex.I *
        (freqPairing k₀ ω.ofLp : ℂ) *
        ((lam * spatialFreqSq j₀ ^ 2 +
          freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp : ℝ) : ℂ) := by
  let u : BeamZeroMeanSpace ν d ρ (s + 4) := c • remainderMode ρ (s + 4) k₀ hj₀
  let h : BeamZeroMeanSpace ν d ρ (s + 1) := remainderMode ρ (s + 1) k₁ hj₀
  change (beamRemainderOp hρ hs lam ω u h).coeff (k₁, j₀) = _
  rw [beamRemainderOp_apply, BeamZeroMeanSpace.coeff_smul, coeff_smulAngleZeroMean]
  have hj_ne_neg : j₀ ≠ -j₀ := remainder_ne_neg_of_ne_zero hj₀
  have hsum :
      (∑' m : Fin ν → ℤ, (energyInnerAngleOne hρ hs lam ω u h).coeff (k₁ - m) *
        (omegaDerivZeroMean ω
          (inclusionZeroMean (ρ' := ρ) (s' := s + 1) le_rfl (by linarith) u)).coeff (m, j₀)) =
      (energyInnerAngleOne hρ hs lam ω u h).coeff (k₁ - k₀) *
        (Complex.I * (freqPairing k₀ ω.ofLp : ℂ) * (c : ℂ)) := by
    rw [tsum_eq_single k₀]
    · simp only [coeff_omegaDerivZeroMean, coeff_inclusionZeroMean, u, BeamZeroMeanSpace.coeff_smul,
        coeff_remainderMode, true_or, ↓reduceIte, mul_one]
    · intro m hm
      simp [u, hm, hj_ne_neg]
  rw [hsum, remainder_coeff_energyInnerAngleOne hρ hs lam c ω k₀ k₁ hk_ne hj₀]
  push_cast
  ring

/-- Quantitative norm lower bound for `beamRemainderOp` on `remainderMode` showing linear growth
in `|freqPairing k₁ ω.ofLp|` relative to the zero-order norm `‖inclusionZeroMean ... h‖`. -/
theorem norm_beamRemainderOp_remainderMode_ge {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (lam c : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (k₀ k₁ : Fin ν → ℤ) (hk_ne : k₁ ≠ k₀) {j₀ : Fin d → ℤ} (hj₀ : j₀ ≠ 0) :
    Real.sqrt 2 * (2 * Real.pi) ^ d * c ^ 2 * |freqPairing k₀ ω.ofLp| *
        |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp| *
        ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith)
          (remainderMode ρ (s + 1) k₁ hj₀)‖ ≤
      ‖beamRemainderOp hρ hs lam ω (c • remainderMode ρ (s + 4) k₀ hj₀)
        (remainderMode ρ (s + 1) k₁ hj₀)‖ := by
  let w := beamRemainderOp hρ hs lam ω (c • remainderMode ρ (s + 4) k₀ hj₀)
    (remainderMode ρ (s + 1) k₁ hj₀)
  have hcoeff := BeamZeroMeanSpace.norm_coeff_le w (k₁, j₀)
  have hcoeff_eq := coeff_beamRemainderOp_remainderMode hρ hs lam c ω k₀ k₁ hk_ne hj₀
  have hpi : ‖((2 * Real.pi) ^ d : ℂ)‖ = (2 * Real.pi) ^ d := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg Real.two_pi_pos.le d)]
  have hnorm_c : ‖w.coeff (k₁, j₀)‖ =
      2 * (2 * Real.pi) ^ d * c ^ 2 * |freqPairing k₀ ω.ofLp| *
        |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp| := by
    change ‖(beamRemainderOp hρ hs lam ω _ _).coeff (k₁, j₀)‖ = _
    rw [hcoeff_eq]
    simp only [norm_mul, norm_pow, Complex.norm_ofNat, hpi, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.norm_I, mul_one]
  have hwt : spaceWeight ρ s (k₁, j₀) =
      (Real.sqrt 2)⁻¹ * ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith)
        (remainderMode ρ (s + 1) k₁ hj₀)‖ := by
    rw [inclusionZeroMean_remainderMode, norm_remainderMode, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul]
  have htwo : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    calc (2 : ℝ) * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by
          rw [Real.mul_self_sqrt zero_le_two]
      _ = Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
      _ = Real.sqrt 2 := by rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', mul_one]
  calc Real.sqrt 2 * (2 * Real.pi) ^ d * c ^ 2 * |freqPairing k₀ ω.ofLp| *
        |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp| *
        ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith)
          (remainderMode ρ (s + 1) k₁ hj₀)‖
      = (2 * (2 * Real.pi) ^ d * c ^ 2 * |freqPairing k₀ ω.ofLp| *
          |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp|) *
          ((Real.sqrt 2)⁻¹ * ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith)
            (remainderMode ρ (s + 1) k₁ hj₀)‖) := by
          calc _ = Real.sqrt 2 * ((2 * Real.pi) ^ d * c ^ 2 * |freqPairing k₀ ω.ofLp| *
                  |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp| *
                  ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith)
                    (remainderMode ρ (s + 1) k₁ hj₀)‖) := by ring
            _ = (2 * (Real.sqrt 2)⁻¹) * ((2 * Real.pi) ^ d * c ^ 2 * |freqPairing k₀ ω.ofLp| *
                  |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp| *
                  ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith)
                    (remainderMode ρ (s + 1) k₁ hj₀)‖) := by rw [htwo]
            _ = _ := by ring
    _ = ‖w.coeff (k₁, j₀)‖ * spaceWeight ρ s (k₁, j₀) := by rw [← hnorm_c, ← hwt]
    _ ≤ ‖w‖ := by simpa only [← spaceWeight_def] using hcoeff

private lemma exists_coord_ne_zero_of_ne_zero {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : ω ≠ 0) : ∃ i₀ : Fin ν, ω.ofLp i₀ ≠ 0 := by
  by_contra h
  push Not at h
  exact hω (PiLp.ext h)

private lemma freqPairing_natSmul_left {ν : ℕ} (N : ℕ) (k : Fin ν → ℤ)
    (ω : EuclideanSpace ℝ (Fin ν)) :
    freqPairing ((N : ℤ) • k) ω.ofLp = (N : ℝ) * freqPairing k ω.ofLp := by
  rw [freqPairing_def, freqPairing_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

private lemma natSmul_ne_of_freqPairing_ne_zero {ν : ℕ} {N : ℕ} (hN : 2 ≤ N)
    {k : Fin ν → ℤ} {ω : EuclideanSpace ℝ (Fin ν)} (hfp : freqPairing k ω.ofLp ≠ 0) :
    (N : ℤ) • k ≠ k := by
  intro heq
  have hmul : (N : ℝ) * freqPairing k ω.ofLp = 1 * freqPairing k ω.ofLp := by
    rw [one_mul, ← freqPairing_natSmul_left, heq]
  have hN1 : (N : ℝ) = (1 : ℕ) := by
    simpa using mul_right_cancel₀ hfp hmul
  have hN1_nat : N = 1 := Nat.cast_injective hN1
  omega

/-- Unboundedness of `beamRemainderOp` with respect to the zero-order $H^{\rho, s}_0$ norm:
for a fixed nonzero $u \in \widetilde{H}^{\rho, s+4}_0$ with $\|u\| = 1/2 \le 1$, no constant
$K'$ bounds $\|\mathcal{R}(u) h\|_{\rho, s} \le K' \|u\|^2_{\rho, s+4} \|h\|_{\rho, s}$
uniformly over $h \in \widetilde{H}^{\rho, s+1}_0$. -/
theorem exists_beamRemainderOp_unbounded_zeroOrder {ν d : ℕ} (hd : 1 ≤ d) {ρ s : ℝ}
    (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (lam : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω_ne : ω ≠ 0) :
    ∃ u : BeamZeroMeanSpace ν d ρ (s + 4), 0 < ‖u‖ ∧ ‖u‖ ≤ 1 ∧
      ∀ K' : ℝ, ∃ h : BeamZeroMeanSpace ν d ρ (s + 1),
        K' * ‖u‖ ^ 2 * ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h‖ <
          ‖beamRemainderOp hρ hs lam ω u h‖ := by
  obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero_of_ne_zero hω_ne
  let k₀ : Fin ν → ℤ := Pi.single i₀ 1
  let j₀ : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1
  have hj₀ : j₀ ≠ 0 := fun h ↦ by
    have h0 : j₀ ⟨0, hd⟩ = 0 := congrFun h ⟨0, hd⟩
    simp [j₀] at h0
  have hfp0 : freqPairing k₀ ω.ofLp = ω.ofLp i₀ := by
    rw [freqPairing_def, Fintype.sum_eq_single i₀]
    · simp [k₀]
    · intro i hi
      simp [k₀, Pi.single_eq_of_ne hi]
  have hfp_ne : freqPairing k₀ ω.ofLp ≠ 0 := by rwa [hfp0]
  let w₀ : ℝ := Real.sqrt 2 * spaceWeight ρ (s + 4) (k₀, j₀)
  have hw₀_pos : 0 < w₀ :=
    mul_pos (Real.sqrt_pos.mpr zero_lt_two) (spaceWeight_pos ρ (s + 4) (k₀, j₀))
  let c : ℝ := (2 * w₀)⁻¹
  have hc_pos : 0 < c := by positivity
  let u : BeamZeroMeanSpace ν d ρ (s + 4) := c • remainderMode ρ (s + 4) k₀ hj₀
  have hu_norm : ‖u‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, norm_remainderMode]
    change c * w₀ = 1 / 2
    dsimp only [c]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hw₀_pos.ne', mul_one]
    norm_num
  refine ⟨u, by linarith, by linarith, fun K' ↦ ?_⟩
  let A : ℝ := Real.sqrt 2 * (2 * Real.pi) ^ d * c ^ 2 * |freqPairing k₀ ω.ofLp|
  have hA_pos : 0 < A := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hpi : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
    have hfp_abs : 0 < |freqPairing k₀ ω.ofLp| := abs_pos.mpr hfp_ne
    positivity
  let B : ℝ := freqPairing k₀ ω.ofLp ^ 2
  have hB_pos : 0 < B := sq_pos_of_ne_zero hfp_ne
  let L : ℝ := |lam * spatialFreqSq j₀ ^ 2|
  let T : ℝ := (|K'| * (1 / 4) + A * L) / (A * B)
  obtain ⟨N0, hN0⟩ := exists_nat_gt T
  let N : ℕ := max 2 N0
  have hN2 : 2 ≤ N := le_max_left 2 N0
  have hT_lt : T < (N : ℝ) := hN0.trans_le (by exact_mod_cast le_max_right 2 N0)
  let k₁ : Fin ν → ℤ := (N : ℤ) • k₀
  have hk_ne : k₁ ≠ k₀ := natSmul_ne_of_freqPairing_ne_zero hN2 hfp_ne
  let h : BeamZeroMeanSpace ν d ρ (s + 1) := remainderMode ρ (s + 1) k₁ hj₀
  let h₀ : BeamZeroMeanSpace ν d ρ s :=
    inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h
  have hh₀_pos : 0 < ‖h₀‖ := by
    change 0 < ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h‖
    rw [inclusionZeroMean_remainderMode]
    exact norm_remainderMode_pos ρ s k₁ hj₀
  have hfp1 : freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp = (N : ℝ) * B := by
    dsimp only [k₁, B]
    rw [freqPairing_natSmul_left]
    ring
  have habs_lo : (N : ℝ) * B - L ≤
      |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp| := by
    rw [hfp1]
    have htri := abs_sub_abs_le_abs_sub ((N : ℝ) * B) (-(lam * spatialFreqSq j₀ ^ 2))
    rw [sub_neg_eq_add, add_comm ((N : ℝ) * B), abs_neg, abs_of_nonneg (by positivity)] at htri
    exact htri
  have hAB_lt : |K'| * (1 / 4) < A * ((N : ℝ) * B - L) := by
    have h1 : |K'| * (1 / 4) + A * L < A * B * (N : ℝ) := by
      have := (div_lt_iff₀ (mul_pos hA_pos hB_pos)).mp hT_lt
      linarith
    nlinarith
  have hge := norm_beamRemainderOp_remainderMode_ge hρ hs lam c ω k₀ k₁ hk_ne hj₀
  have hstrict : K' * ‖u‖ ^ 2 < A * |lam * spatialFreqSq j₀ ^ 2 +
      freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp| := by
    have hK'_le : K' * ‖u‖ ^ 2 ≤ |K'| * (1 / 4) := by
      rw [hu_norm]
      nlinarith [le_abs_self K']
    have hA_mul : A * ((N : ℝ) * B - L) ≤
        A * |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp| :=
      mul_le_mul_of_nonneg_left habs_lo hA_pos.le
    linarith
  refine ⟨h, ?_⟩
  calc K' * ‖u‖ ^ 2 * ‖h₀‖
      < (A * |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp|) *
          ‖h₀‖ := mul_lt_mul_of_pos_right hstrict hh₀_pos
    _ ≤ ‖beamRemainderOp hρ hs lam ω u h‖ := by simpa only [A, u, h, h₀] using hge

/-- **Case-1 Refutation of Literal `Lemma 3.2` (`\eqref{upper:R}`, `main.tex:448–449`)**:
For every $\nu \ge 1$, $d \ge 1$, $\rho > 0$, $s \ge s_0$, $\lambda \in \mathbb{R}$, and
$\omega \ne 0$, there exists no constant $K'$ satisfying the zero-order bound
$\|\mathcal{R}(u) h\|_{\rho, s} \le K' \|u\|^2_{\rho, s+4} \|h\|_{\rho, s}$ uniformly in
$u \in \widetilde{H}^{\rho, s+4}_0$ and $h \in \widetilde{H}^{\rho, s+1}_0$. -/
theorem not_lemma_3_2_literal {ν d : ℕ} (hd : 1 ≤ d) {ρ s : ℝ} (hρ : 0 < ρ)
    (hs : (beamCriticalOrder ν d : ℝ) ≤ s) (lam : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω_ne : ω ≠ 0) :
    ¬ ∃ K' : ℝ, ∀ (u : BeamZeroMeanSpace ν d ρ (s + 4))
      (h : BeamZeroMeanSpace ν d ρ (s + 1)),
      ‖beamRemainderOp hρ.le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs) lam ω u h‖ ≤
        K' * ‖u‖ ^ 2 * ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h‖ := by
  rintro ⟨K', hK'⟩
  obtain ⟨u, _, _, hu⟩ := exists_beamRemainderOp_unbounded_zeroOrder hd hρ.le
    ((half_nu_lt_beamCriticalOrder ν d).trans_le hs) lam hω_ne
  obtain ⟨h, hh⟩ := hu K'
  exact absurd (hK' u h) (not_le_of_gt hh)

private lemma diophantineFreqWitness_ne_zero : diophantineFreqWitness ≠ 0 := by
  intro h0
  have hfst : diophantineFreqWitness.ofLp 0 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
  have hval : diophantineFreqWitness.ofLp 0 = 1 / 2 := by
    simp [diophantineFreqWitness_def]
  linarith

/-- Concrete Diophantine specialization of `not_lemma_3_2_literal` at
$\nu = 2, d = 1, \rho = 3, s = 3, \lambda = 1$, and $\omega = \mathrm{diophantineFreqWitness}$. -/
theorem not_lemma_3_2_diophantine_witness :
    ¬ ∃ K' : ℝ, ∀ (u : BeamZeroMeanSpace 2 1 3 (3 + 4))
      (h : BeamZeroMeanSpace 2 1 3 (3 + 1)),
      ‖beamRemainderOp (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (2 : ℝ) / 2 < 3)
        1 diophantineFreqWitness u h‖ ≤
        K' * ‖u‖ ^ 2 * ‖inclusionZeroMean (ρ' := 3) (s' := 3) le_rfl (by linarith) h‖ :=
  not_lemma_3_2_literal (by decide : 1 ≤ 1) (by norm_num : (0 : ℝ) < 3)
    (by norm_num [beamCriticalOrder_def]) 1 diophantineFreqWitness_ne_zero

end Lemma32Counterexample

/-! ### Part 3 — Case-1 refutation of `Proposition 3.1(iii)` (`\eqref{R2}`) -/

section Prop31Counterexample

private lemma inclusionZeroMean_smulAngleZeroMean {ν d : ℕ} {ρ s s' : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hs' : (ν : ℝ) / 2 < s') (hs_le : s' ≤ s)
    (a : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    inclusionZeroMean le_rfl hs_le (smulAngleZeroMean hρ hs a w) =
      smulAngleZeroMean hρ hs' (inclusionAngle le_rfl hs_le a)
        (inclusionZeroMean le_rfl hs_le w) := by
  ext q
  simp [coeff_smulAngleZeroMean]

private lemma smulAngleZeroMean_gaugeFactor_gaugeFactorInv_id {ν d : ℕ} {ρ s γ τ : ℝ}
    (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (h : BeamZeroMeanSpace ν d ρ (s + 1)) :
    let β₁ : BeamAngleSpace ν ρ (s + 1) :=
      inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u)
    let β₁inv : BeamAngleSpace ν ρ (s + 1) :=
      inclusionAngle le_rfl (by linarith) (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)
    smulAngleZeroMean hρ (by linarith) β₁ (smulAngleZeroMean hρ (by linarith) β₁inv h) = h := by
  intro β₁ β₁inv
  rw [smulAngleZeroMean_mulAngle]
  have hprod : mulAngle hρ (by linarith : (ν : ℝ) / 2 < s + 1) β₁ β₁inv = oneAngle := by
    dsimp only [β₁, β₁inv]
    rw [gaugeFactor_def, gaugeFactorInv_def,
      inclusionAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 2) hρ
        (by linarith : (ν : ℝ) / 2 < s + 1) le_rfl (by linarith),
      inclusionAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 2) hρ
        (by linarith : (ν : ℝ) / 2 < s + 1) le_rfl (by linarith),
      map_neg, mulAngle_angleExp_neg]
  rw [hprod, smulAngleZeroMean_one]

private lemma lower_bound_gaugeMultInvOp {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1)
    (z : BeamZeroMeanSpace ν d ρ s) :
    ‖z‖ ≤ 3 * angleAlgConst ν s * ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖ := by
  conv_lhs => rw [← gaugeMultOp_gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z]
  exact norm_gaugeMultOp_le hρ hs hτ lam α p hp hδ hε hω hdio u hu hsmall _

private noncomputable def remainderUnitMode {ν d : ℕ} (hν : 1 ≤ ν) (hd : 1 ≤ d)
    (ρ r : ℝ) : BeamZeroMeanSpace ν d ρ r :=
  let k₀ : Fin ν → ℤ := Pi.single ⟨0, hν⟩ 1
  let j₀ : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1
  have hj₀ : j₀ ≠ 0 := fun h ↦ by
    have h0 : j₀ ⟨0, hd⟩ = 0 := congrFun h ⟨0, hd⟩
    simp [j₀] at h0
  let w₀ : ℝ := Real.sqrt 2 * spaceWeight ρ r (k₀, j₀)
  (2 * w₀)⁻¹ • remainderMode ρ r k₀ hj₀

private lemma norm_remainderUnitMode {ν d : ℕ} (hν : 1 ≤ ν) (hd : 1 ≤ d) (ρ r : ℝ) :
    ‖remainderUnitMode hν hd ρ r‖ = 1 / 2 := by
  let k₀ : Fin ν → ℤ := Pi.single ⟨0, hν⟩ 1
  let j₀ : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1
  have hj₀ : j₀ ≠ 0 := fun h ↦ by
    have h0 : j₀ ⟨0, hd⟩ = 0 := congrFun h ⟨0, hd⟩
    simp [j₀] at h0
  let w₀ : ℝ := Real.sqrt 2 * spaceWeight ρ r (k₀, j₀)
  have hw₀_pos : 0 < w₀ :=
    mul_pos (Real.sqrt_pos.mpr zero_lt_two) (spaceWeight_pos ρ r (k₀, j₀))
  have hc_pos : 0 < (2 * w₀)⁻¹ := by positivity
  change ‖(2 * w₀)⁻¹ • remainderMode ρ r k₀ _‖ = 1 / 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, norm_remainderMode]
  change (2 * w₀)⁻¹ * w₀ = 1 / 2
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hw₀_pos.ne', mul_one]
  norm_num

private lemma remainderUnitMode_unbounded_reducedRemainder {ν d : ℕ} (hν : 1 ≤ ν) (hd : 1 ≤ d)
    {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ)
    (lam α p : ℝ) (hα : α ≠ 0) (hp : 0 ≤ p) (hδ : 0 < δ) (hε : ε ∈ dampingInterval δ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1) :
    let u := remainderUnitMode hν hd ρ (s + τ + 6)
    0 < ‖u‖ ∧ ‖u‖ ≤ 1 ∧
      ∀ Ktilde : ℝ, ∃ h : BeamZeroMeanSpace ν d ρ (s + 1),
        δ ^ (2 * p) * γ * Ktilde * ‖u‖ ^ 2 *
          ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h‖ <
          ‖reducedRemainderOp hρ hs hτ lam α p ε ω hdio u h‖ := by
  intro u
  let k₀ : Fin ν → ℤ := Pi.single ⟨0, hν⟩ 1
  let j₀ : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1
  have hk₀ : k₀ ≠ 0 := fun h ↦ by
    have h0 : k₀ ⟨0, hν⟩ = 0 := congrFun h ⟨0, hν⟩
    simp [k₀] at h0
  have hj₀ : j₀ ≠ 0 := fun h ↦ by
    have h0 : j₀ ⟨0, hd⟩ = 0 := congrFun h ⟨0, hd⟩
    simp [j₀] at h0
  have hfp_ne : freqPairing k₀ ω.ofLp ≠ 0 := hdio.freqPairing_ne_zero hk₀
  let w₀ : ℝ := Real.sqrt 2 * spaceWeight ρ (s + τ + 6) (k₀, j₀)
  let c : ℝ := (2 * w₀)⁻¹
  have hu_norm : ‖u‖ = 1 / 2 := norm_remainderUnitMode hν hd ρ (s + τ + 6)
  have hu1 : ‖u‖ ≤ 1 := by linarith
  refine ⟨by linarith, hu1, fun Ktilde ↦ ?_⟩
  let β₁inv : BeamAngleSpace ν ρ (s + 1) :=
    inclusionAngle le_rfl (by linarith) (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)
  let remAng : BeamAngleSpace ν ρ s := reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u
  have hAlg_pos : 0 < angleAlgConst ν s := angleAlgConst_pos hs
  have hε_pos : 0 < ε := pos_of_mem_dampingInterval hδ hε
  have hpre_pos : 0 < ε ^ (2 * p) * |α| :=
    mul_pos (Real.rpow_pos_of_pos hε_pos _) (abs_pos.mpr hα)
  let A : ℝ := Real.sqrt 2 * (2 * Real.pi) ^ d * c ^ 2 * |freqPairing k₀ ω.ofLp|
  have hA_pos : 0 < A := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hpi : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
    have hw₀_pos : 0 < w₀ :=
      mul_pos hs2 (spaceWeight_pos ρ (s + τ + 6) (k₀, j₀))
    have hc_pos : 0 < c := by positivity
    have hfp_abs : 0 < |freqPairing k₀ ω.ofLp| := abs_pos.mpr hfp_ne
    positivity
  let B : ℝ := freqPairing k₀ ω.ofLp ^ 2
  have hB_pos : 0 < B := sq_pos_of_ne_zero hfp_ne
  let L : ℝ := |lam * spatialFreqSq j₀ ^ 2|
  let M_target : ℝ :=
    9 * angleAlgConst ν s ^ 2 *
      (|δ ^ (2 * p) * γ * Ktilde * (1 / 4)| + angleAlgConst ν s * ‖remAng‖) /
      (ε ^ (2 * p) * |α|)
  let T : ℝ := (M_target + A * L) / (A * B)
  obtain ⟨N0, hN0⟩ := exists_nat_gt T
  let N : ℕ := max 2 N0
  have hN2 : 2 ≤ N := le_max_left 2 N0
  have hT_lt : T < (N : ℝ) := hN0.trans_le (by exact_mod_cast le_max_right 2 N0)
  let k₁ : Fin ν → ℤ := (N : ℤ) • k₀
  have hk_ne : k₁ ≠ k₀ := natSmul_ne_of_freqPairing_ne_zero hN2 hfp_ne
  let htilde : BeamZeroMeanSpace ν d ρ (s + 1) := remainderMode ρ (s + 1) k₁ hj₀
  let h : BeamZeroMeanSpace ν d ρ (s + 1) := smulAngleZeroMean hρ (by linarith) β₁inv htilde
  let h₀ : BeamZeroMeanSpace ν d ρ s :=
    inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h
  let htilde₀ : BeamZeroMeanSpace ν d ρ s :=
    inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) htilde
  have hh₀_eq : h₀ = gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u htilde₀ := by
    dsimp only [h₀, h, β₁inv, htilde₀]
    rw [inclusionZeroMean_smulAngleZeroMean hρ (by linarith) hs (by linarith)]
    ext q
    simp [gaugeMultInvOp_apply, coeff_smulAngleZeroMean]
  have hh0_le : ‖h₀‖ ≤ 3 * angleAlgConst ν s * ‖htilde₀‖ := by
    rw [hh₀_eq]
    exact norm_gaugeMultInvOp_le hρ hs hτ lam α p hp hδ hε hω hdio u hu1 hsmall htilde₀
  have hconj_h : smulAngleZeroMean hρ (by linarith)
      (inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u)) h =
      htilde :=
    smulAngleZeroMean_gaugeFactor_gaugeFactorInv_id hρ hs hτ lam α p ε ω hdio u htilde
  have hu₄_eq : inclusionZeroMean (ρ' := ρ) (s' := s + 4) le_rfl (by linarith) u =
      c • remainderMode ρ (s + 4) k₀ hj₀ := by
    ext q
    simp [u, remainderUnitMode, c, w₀, k₀, j₀]
  let z : BeamZeroMeanSpace ν d ρ s :=
    beamRemainderOp hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u) htilde
  have htilde₀_pos : 0 < ‖htilde₀‖ := by
    change 0 < ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) htilde‖
    rw [inclusionZeroMean_remainderMode]
    exact norm_remainderMode_pos ρ s k₁ hj₀
  have hfp1 : freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp = (N : ℝ) * B := by
    dsimp only [k₁, B]
    rw [freqPairing_natSmul_left]
    ring
  have habs_lo : (N : ℝ) * B - L ≤
      |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp| := by
    rw [hfp1]
    have htri := abs_sub_abs_le_abs_sub ((N : ℝ) * B) (-(lam * spatialFreqSq j₀ ^ 2))
    rw [sub_neg_eq_add, add_comm ((N : ℝ) * B), abs_neg, abs_of_nonneg (by positivity)] at htri
    exact htri
  have hz_ge_M : M_target * ‖htilde₀‖ < ‖z‖ := by
    have hM_lt : M_target < A * ((N : ℝ) * B - L) := by
      have h1 : M_target + A * L < A * B * (N : ℝ) := by
        have := (div_lt_iff₀ (mul_pos hA_pos hB_pos)).mp hT_lt
        linarith
      nlinarith
    have hA_mul : A * ((N : ℝ) * B - L) ≤
        A * |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp| :=
      mul_le_mul_of_nonneg_left habs_lo hA_pos.le
    have hrem_ge : A * |lam * spatialFreqSq j₀ ^ 2 +
          freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp| * ‖htilde₀‖ ≤ ‖z‖ := by
      simpa only [z, hu₄_eq, A, htilde₀, htilde] using
        norm_beamRemainderOp_remainderMode_ge hρ hs lam c ω k₀ k₁ hk_ne hj₀
    calc M_target * ‖htilde₀‖
        < (A * |lam * spatialFreqSq j₀ ^ 2 + freqPairing k₀ ω.ofLp * freqPairing k₁ ω.ofLp|) *
            ‖htilde₀‖ := mul_lt_mul_of_pos_right (hM_lt.trans_le hA_mul) htilde₀_pos
      _ ≤ ‖z‖ := hrem_ge
  have hz_inv : ‖z‖ ≤ 3 * angleAlgConst ν s * ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖ :=
    lower_bound_gaugeMultInvOp hρ hs hτ lam α p hp hδ hε hω hdio u hu1 hsmall z
  have hM_mul : M_target * ‖h₀‖ <
      (9 * angleAlgConst ν s ^ 2) * ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖ := by
    have hM_nn : 0 ≤ M_target := by positivity
    have h3A_pos : 0 < 3 * angleAlgConst ν s := by positivity
    calc M_target * ‖h₀‖
        ≤ M_target * (3 * angleAlgConst ν s * ‖htilde₀‖) :=
          mul_le_mul_of_nonneg_left hh0_le hM_nn
      _ = (3 * angleAlgConst ν s) * (M_target * ‖htilde₀‖) := by ring
      _ < (3 * angleAlgConst ν s) * ‖z‖ := mul_lt_mul_of_pos_left hz_ge_M h3A_pos
      _ ≤ (3 * angleAlgConst ν s) *
            (3 * angleAlgConst ν s * ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖) :=
          mul_le_mul_of_nonneg_left hz_inv h3A_pos.le
      _ = (9 * angleAlgConst ν s ^ 2) *
            ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖ := by ring
  have hcancel_M : (ε ^ (2 * p) * |α|) * M_target =
      (9 * angleAlgConst ν s ^ 2) *
        (|δ ^ (2 * p) * γ * Ktilde * (1 / 4)| + angleAlgConst ν s * ‖remAng‖) := by
    dsimp only [M_target]
    rw [mul_div_cancel₀ _ hpre_pos.ne']
  have h9A_pos : 0 < 9 * angleAlgConst ν s ^ 2 := by positivity
  have hsmul_inv_eq :
      ‖(ε ^ (2 * p) * α) • gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖ =
        (ε ^ (2 * p) * |α|) * ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε_pos.le _)]
  have hlt_9A :
      (9 * angleAlgConst ν s ^ 2) *
          ((|δ ^ (2 * p) * γ * Ktilde * (1 / 4)| + angleAlgConst ν s * ‖remAng‖) * ‖h₀‖) <
        (9 * angleAlgConst ν s ^ 2) *
          ‖(ε ^ (2 * p) * α) • gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖ := by
    have hlt_lhs :
        (9 * angleAlgConst ν s ^ 2) *
            ((|δ ^ (2 * p) * γ * Ktilde * (1 / 4)| + angleAlgConst ν s * ‖remAng‖) * ‖h₀‖) =
          ((ε ^ (2 * p) * |α|) * M_target) * ‖h₀‖ := by
      rw [hcancel_M]; ring
    calc (9 * angleAlgConst ν s ^ 2) *
          ((|δ ^ (2 * p) * γ * Ktilde * (1 / 4)| + angleAlgConst ν s * ‖remAng‖) * ‖h₀‖)
        = ((ε ^ (2 * p) * |α|) * M_target) * ‖h₀‖ := hlt_lhs
      _ = (ε ^ (2 * p) * |α|) * (M_target * ‖h₀‖) := by ring
      _ < (ε ^ (2 * p) * |α|) *
            ((9 * angleAlgConst ν s ^ 2) * ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖) :=
          mul_lt_mul_of_pos_left hM_mul hpre_pos
      _ = (9 * angleAlgConst ν s ^ 2) *
            ‖(ε ^ (2 * p) * α) • gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖ := by
          rw [hsmul_inv_eq]; ring
  have hterm1_gt :
      (|δ ^ (2 * p) * γ * Ktilde * (1 / 4)| + angleAlgConst ν s * ‖remAng‖) * ‖h₀‖ <
        ‖(ε ^ (2 * p) * α) • gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖ :=
    lt_of_mul_lt_mul_left hlt_9A h9A_pos.le
  have hrem_eq :
      reducedRemainderOp hρ hs hτ lam α p ε ω hdio u h =
        (ε ^ (2 * p) * α) • gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z +
          smulAngleZeroMean hρ hs remAng h₀ := by
    rw [reducedRemainderOp_apply, hconj_h]
  have hterm2_le : ‖smulAngleZeroMean hρ hs remAng h₀‖ ≤ angleAlgConst ν s * ‖remAng‖ * ‖h₀‖ :=
    norm_smulAngleZeroMean_le hρ hs remAng h₀
  have htri_rem :
      ‖(ε ^ (2 * p) * α) • gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z‖ ≤
        ‖reducedRemainderOp hρ hs hτ lam α p ε ω hdio u h‖ +
          ‖smulAngleZeroMean hρ hs remAng h₀‖ := by
    have hsub :
        (ε ^ (2 * p) * α) • gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u z =
          reducedRemainderOp hρ hs hτ lam α p ε ω hdio u h -
            smulAngleZeroMean hρ hs remAng h₀ := by
      rw [hrem_eq]; abel
    rw [hsub]
    exact norm_sub_le _ _
  have hK_le : δ ^ (2 * p) * γ * Ktilde * ‖u‖ ^ 2 * ‖h₀‖ ≤
      |δ ^ (2 * p) * γ * Ktilde * (1 / 4)| * ‖h₀‖ := by
    rw [hu_norm, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg h₀)
  refine ⟨h, ?_⟩
  linarith

/-- Unboundedness of `reducedRemainderOp` with respect to the zero-order $H^{\rho, s}_0$ norm:
under the standing gauge-smallness hypothesis, there exists a fixed nonzero
$u \in \widetilde{H}^{\rho, s+\tau+6}_0$ with $\|u\| = 1/2 \le 1$ such that no constant $\tilde{K}$
satisfies `\eqref{R2}` uniformly over $h \in \widetilde{H}^{\rho, s+1}_0$. -/
theorem exists_reducedRemainderOp_unbounded_zeroOrder {ν d : ℕ} (hν : 1 ≤ ν) (hd : 1 ≤ d)
    {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ)
    (lam α p : ℝ) (hα : α ≠ 0) (hp : 0 ≤ p) (hδ : 0 < δ) (hε : ε ∈ dampingInterval δ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1) :
    ∃ u : BeamZeroMeanSpace ν d ρ (s + τ + 6), 0 < ‖u‖ ∧ ‖u‖ ≤ 1 ∧
      ∀ Ktilde : ℝ, ∃ h : BeamZeroMeanSpace ν d ρ (s + 1),
        δ ^ (2 * p) * γ * Ktilde * ‖u‖ ^ 2 *
          ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h‖ <
          ‖reducedRemainderOp hρ hs hτ lam α p ε ω hdio u h‖ :=
  ⟨remainderUnitMode hν hd ρ (s + τ + 6),
    remainderUnitMode_unbounded_reducedRemainder hν hd hρ hs hτ lam α p hα hp hδ hε hω hdio
      hsmall⟩

private lemma exists_delta_for_kappa0 {ν d : ℕ} {s γ τ lam α p κ₀ : ℝ}
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (hp : 0 < p) (hγ : 1 < γ) (hκ₀ : 0 < κ₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ^ (2 * p) * γ ≤ κ₀ ∧
      δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
        gaugeExponentConst ν d s τ lam α ≤ 1 := by
  have hA1 : 0 < angleAlgConst ν s := angleAlgConst_pos hs
  have hA2 : 0 < angleAlgConst ν (s + 2) := angleAlgConst_pos (by linarith)
  have hK : 0 ≤ gaugeExponentConst ν d s τ lam α := gaugeExponentConst_nonneg d hs hτ lam α
  let B : ℝ := max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
    gaugeExponentConst ν d s τ lam α + 1
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (mul_nonneg (le_max_of_le_left hA1.le) hK)
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  let t : ℝ := min κ₀ B⁻¹
  have ht_pos : 0 < t := lt_min hκ₀ (inv_pos.mpr hB_pos)
  have ht_κ₀ : t ≤ κ₀ := min_le_left κ₀ B⁻¹
  have ht_B : t * (B - 1) ≤ 1 := by
    have ht_inv : t ≤ B⁻¹ := min_le_right κ₀ B⁻¹
    calc t * (B - 1) ≤ B⁻¹ * B :=
      mul_le_mul ht_inv (by linarith) (by positivity) (inv_nonneg.mpr hB_pos.le)
      _ = 1 := inv_mul_cancel₀ hB_pos.ne'
  let r : ℝ := min 1 (t / γ)
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hr_pos : 0 < r := lt_min zero_lt_one (div_pos ht_pos hγ_pos)
  have hr1 : r ≤ 1 := min_le_left 1 (t / γ)
  have hr_γ : r * γ ≤ t := by
    have hr_div : r ≤ t / γ := min_le_right 1 (t / γ)
    exact (le_div_iff₀ hγ_pos).mp hr_div
  let δ : ℝ := r ^ (1 / (2 * p))
  have h2p_pos : 0 < 2 * p := by linarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hr_pos _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hr_pos.le hr1 (by positivity)
  have hδp : δ ^ (2 * p) = r := by
    dsimp only [δ]
    rw [← Real.rpow_mul hr_pos.le, one_div_mul_cancel h2p_pos.ne', Real.rpow_one]
  refine ⟨δ, hδ_pos, hδ1, ?_, ?_⟩
  · rw [hδp]
    exact hr_γ.trans ht_κ₀
  · rw [hδp, mul_assoc (r * γ)]
    have hprod_le : r * γ * (max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
        gaugeExponentConst ν d s τ lam α) ≤ t * (B - 1) :=
      mul_le_mul hr_γ (by dsimp only [B]; linarith)
        (mul_nonneg (le_max_of_le_left hA1.le) hK) ht_pos.le
    exact hprod_le.trans ht_B

/-- **Case-1 Refutation of Literal `Proposition 3.1(iii)` (`\eqref{R2}`, `main.tex:367–370`)**:
Under all standing hypotheses of Proposition 3.1 ($\nu \ge 1$, $d \ge 1$, $\rho > 0$, $s \ge s_0$,
$p \in (1/2, 1)$, $\tau > \nu - 1$, $\lambda > 0$, $\alpha > 0$, `HasUnitFreqBound ω`, and
`IsDiophantineFreq ω γ τ`), there exists a fixed nonzero $u \in \widetilde{H}^{\rho, s+\tau+6}_0$
with $\|u\| = 1/2 \le 1$ such that for **every** smallness threshold $\kappa_0 \in (0, 1)$, there
exist $\delta \in (0, 1]$ with $\delta^{2p}\gamma \le \kappa_0$ and $\varepsilon \in \Lambda_\delta$
for which **no** constant $\tilde{K}$ satisfies `\eqref{R2}` uniformly over
$h \in \widetilde{H}^{\rho, s+1}_0$. -/
theorem not_prop_3_1_iii_literal {ν d : ℕ} (hν : 1 ≤ ν) (hd : 1 ≤ d) {ρ s γ τ : ℝ}
    (hρ : 0 < ρ) (hs : (beamCriticalOrder ν d : ℝ) ≤ s) {lam α p : ℝ} (hα : α ≠ 0)
    (hp_lo : 1 / 2 < p) (hp_hi : p < 1) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) :
    ∃ u : BeamZeroMeanSpace ν d ρ (s + τ + 6), 0 < ‖u‖ ∧ ‖u‖ ≤ 1 ∧
      ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ < 1 →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ^ (2 * p) * γ ≤ κ₀ ∧
          ∃ ε ∈ dampingInterval δ,
            ¬ ∃ Ktilde : ℝ, ∀ h : BeamZeroMeanSpace ν d ρ (s + 1),
              ‖reducedRemainderOp hρ.le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs)
                (by have h1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
                    linarith [hdio.2.1])
                lam α p ε ω hdio u h‖ ≤
                δ ^ (2 * p) * γ * Ktilde * ‖u‖ ^ 2 *
                  ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h‖ := by
  have hs_nu : (ν : ℝ) / 2 < s := (half_nu_lt_beamCriticalOrder ν d).trans_le hs
  have hτ : 0 ≤ τ := by
    have h1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    linarith [hdio.2.1]
  have hp_pos : 0 < p := by linarith
  let u := remainderUnitMode hν hd ρ (s + τ + 6)
  have hu_norm : ‖u‖ = 1 / 2 := norm_remainderUnitMode hν hd ρ (s + τ + 6)
  refine ⟨u, by linarith, by linarith, fun κ₀ hκ₀ _ ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ1, hδκ₀, hsmall_max⟩ :=
    exists_delta_for_kappa0 (ν := ν) (d := d) hs_nu hτ hp_pos hdio.1 hκ₀
  have hK : 0 ≤ gaugeExponentConst ν d s τ lam α := gaugeExponentConst_nonneg d hs_nu hτ lam α
  have hδγ : 0 ≤ δ ^ (2 * p) * γ :=
    mul_nonneg (Real.rpow_nonneg hδ_pos.le _) (zero_lt_one.trans hdio.1).le
  have hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hδγ) hK).trans
      hsmall_max
  have hδ_mem : δ ∈ dampingInterval δ := mem_dampingInterval_iff.mpr ⟨by linarith, le_rfl⟩
  refine ⟨δ, hδ_pos, hδ1, hδκ₀, δ, hδ_mem, ?_⟩
  rintro ⟨Ktilde, hKtilde⟩
  have hrem := remainderUnitMode_unbounded_reducedRemainder hν hd hρ.le hs_nu hτ lam α p hα
    hp_pos.le hδ_pos hδ_mem hω hdio hsmall
  obtain ⟨h, hh⟩ := hrem.2.2 Ktilde
  exact absurd (hKtilde h) (not_le_of_gt hh)

/-- Concrete Diophantine specialization of `not_prop_3_1_iii_literal` at
$\nu = 2, d = 1, \rho = 3, s = 3, \gamma = 8, \tau = 3/2, \lambda = 1, \alpha = 1, p = 3/4$, and
$\omega = \mathrm{diophantineFreqWitness}$. -/
theorem not_prop_3_1_iii_diophantine_witness :
    ∃ u : BeamZeroMeanSpace 2 1 3 (3 + (3 / 2 : ℝ) + 6), 0 < ‖u‖ ∧ ‖u‖ ≤ 1 ∧
      ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ < 1 →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ^ (2 * (3 / 4 : ℝ)) * 8 ≤ κ₀ ∧
          ∃ ε ∈ dampingInterval δ,
            ¬ ∃ Ktilde : ℝ, ∀ h : BeamZeroMeanSpace 2 1 3 (3 + 1),
              ‖reducedRemainderOp (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (2 : ℝ) / 2 < 3)
                (by norm_num : (0 : ℝ) ≤ 3 / 2) 1 1 (3 / 4) ε diophantineFreqWitness
                isDiophantineFreq_diophantineFreqWitness u h‖ ≤
                δ ^ (2 * (3 / 4 : ℝ)) * 8 * Ktilde * ‖u‖ ^ 2 *
                  ‖inclusionZeroMean (ρ' := 3) (s' := 3) le_rfl (by linarith) h‖ :=
  not_prop_3_1_iii_literal (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
    (by norm_num : (0 : ℝ) < 3) (by norm_num [beamCriticalOrder_def]) (by norm_num : (1 : ℝ) ≠ 0)
    (by norm_num) (by norm_num) hasUnitFreqBound_diophantineFreqWitness
    isDiophantineFreq_diophantineFreqWitness

end Prop31Counterexample

/-! ### Part 4 — Joint non-vacuity witness theorem -/

section NonVacuity

/-- **Standing-Hypothesis Non-Vacuity Witness**: Exhibits concrete parameters
($\nu = 2, d = 1, \rho = 3, s = 3, \gamma = 8, \tau = 3/2, \lambda = 1, \mu = 1, \alpha = 1,
p = 3/4$), the planar Diophantine vector `diophantineFreqWitness` (satisfying `HasUnitFreqBound`,
`IsDiophantineFreq`, and `IsExpNonresonant`), and a nonzero profile $u$ with $0 < \|u\| \le 1$
such that for every $\kappa_0 > 0$, there exist $\delta \in (0, 1]$ and $\varepsilon \in
\Lambda_\delta$ satisfying $\delta^{2p}\gamma \le \kappa_0$, the gauge smallness condition, and
the refutation of literal `\eqref{R2}`. -/
theorem remainderCounterexample_hypotheses_nonvacuous :
    ∃ (ν d : ℕ) (ρ s γ τ lam mu α p : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
      (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
      (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
      (hν : 1 ≤ ν) (hd : 1 ≤ d) (hρ : 0 < ρ)
      (hs₀ : (beamCriticalOrder ν d : ℝ) ≤ s) (hs : (ν : ℝ) / 2 < s)
      (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
      (hp_lo : 1 / 2 < p) (hp_hi : p < 1) (hγ : 1 < γ) (hτ_gt : (ν : ℝ) - 1 < τ)
      (hτ : 0 ≤ τ),
      IsExpNonresonant ω γ ρ 3 ∧ 0 < ‖u‖ ∧ ‖u‖ ≤ 1 ∧
      ∀ κ₀ : ℝ, 0 < κ₀ →
        ∃ (δ ε : ℝ), 0 < δ ∧ δ ≤ 1 ∧ δ ^ (2 * p) * γ ≤ κ₀ ∧ ε ∈ dampingInterval δ ∧
          δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
            gaugeExponentConst ν d s τ lam α ≤ 1 ∧
          ¬ ∃ Ktilde : ℝ, ∀ h : BeamZeroMeanSpace ν d ρ (s + 1),
            ‖reducedRemainderOp hρ.le hs hτ lam α p ε ω hdio u h‖ ≤
              δ ^ (2 * p) * γ * Ktilde * ‖u‖ ^ 2 *
                ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h‖ := by
  let u := remainderUnitMode (ν := 2) (d := 1) (by decide) (by decide) 3 (3 + (3 / 2 : ℝ) + 6)
  have hu_norm : ‖u‖ = 1 / 2 := norm_remainderUnitMode (by decide) (by decide) 3 _
  refine ⟨2, 1, 3, 3, 8, 3 / 2, 1, 1, 1, 3 / 4, diophantineFreqWitness,
    hasUnitFreqBound_diophantineFreqWitness, isDiophantineFreq_diophantineFreqWitness, u,
    by decide, by decide, by norm_num, by norm_num [beamCriticalOrder_def], by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, isExpNonresonant_diophantineFreqWitness, by linarith, by linarith,
    fun κ₀ hκ₀ ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ1, hδκ₀, hsmall_max⟩ :=
    exists_delta_for_kappa0 (ν := 2) (d := 1) (s := 3) (γ := 8) (τ := 3 / 2)
      (lam := 1) (α := 1) (p := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hκ₀
  have hK : 0 ≤ gaugeExponentConst 2 1 3 (3 / 2) 1 1 :=
    gaugeExponentConst_nonneg 1 (by norm_num) (by norm_num) 1 1
  have hδγ : 0 ≤ δ ^ (2 * (3 / 4 : ℝ)) * 8 :=
    mul_nonneg (Real.rpow_nonneg hδ_pos.le _) (by norm_num)
  have hsmall : δ ^ (2 * (3 / 4 : ℝ)) * 8 * angleAlgConst 2 (3 + 2) *
      gaugeExponentConst 2 1 3 (3 / 2) 1 1 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hδγ) hK).trans
      hsmall_max
  have hδ_mem : δ ∈ dampingInterval δ := mem_dampingInterval_iff.mpr ⟨by linarith, le_rfl⟩
  refine ⟨δ, δ, hδ_pos, hδ1, hδκ₀, hδ_mem, hsmall_max, ?_⟩
  rintro ⟨Ktilde, hKtilde⟩
  have hrem := remainderUnitMode_unbounded_reducedRemainder (by decide : 1 ≤ 2)
    (by decide : 1 ≤ 1) (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (2 : ℝ) / 2 < 3)
    (by norm_num : (0 : ℝ) ≤ 3 / 2) 1 1 (3 / 4) (by norm_num) (by norm_num) hδ_pos hδ_mem
    hasUnitFreqBound_diophantineFreqWitness isDiophantineFreq_diophantineFreqWitness hsmall
  obtain ⟨h, hh⟩ := hrem.2.2 Ktilde
  exact absurd (hKtilde h) (not_le_of_gt hh)

end NonVacuity

/-! ### Part 5 — Sharp Case-1 repairs (`\widetilde{H}^{\rho, s+1}_0` and `BeamAnisoSpace`) -/

section SharpRepairs

/-- **Sharp Case-1 Sobolev Repair of `Lemma 3.2` (`\eqref{upper:R}`)**:
On $\widetilde{H}^{\rho, s+1}_0 \to \widetilde{H}^{\rho, s}_0$, `beamRemainderOp` satisfies the
sharp $1$-derivative-loss bound $\|\mathcal{R}(u) h\|_{\rho, s} \le K' \|u\|^2_{\rho, s+4}
\|h\|_{\rho, s+1}$. -/
theorem lemma_3_2_remainder_sobolev_repair {ν d : ℕ} {ρ s : ℝ} (hρ : 0 < ρ)
    (hs : (beamCriticalOrder ν d : ℝ) ≤ s) (lam : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) :
    ∃ K' : ℝ, 0 < K' ∧
      ∀ (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamZeroMeanSpace ν d ρ (s + 1)),
        ‖beamRemainderOp hρ.le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs) lam ω u h‖ ≤
          K' * ‖u‖ ^ 2 * ‖h‖ := by
  have hs_nu : (ν : ℝ) / 2 < s := (half_nu_lt_beamCriticalOrder ν d).trans_le hs
  refine ⟨2 * angleAlgConst ν s * energyInnerConst ν d s lam,
    mul_pos (mul_pos zero_lt_two (angleAlgConst_pos hs_nu)) (energyInnerConst_pos d hs_nu lam),
    fun u h ↦ norm_beamRemainderOp_le hρ.le hs_nu lam hω u h⟩

/-- **Sharp Case-1 Anisotropic Repair of `Lemma 3.2` (`\eqref{upper:R}`)**:
On `BeamAnisoSpace ν d ω ρ s → \widetilde{H}^{\rho, s}_0`, `beamRemainderOpAniso` is bounded
with constant $K' = 2 C_{\mathrm{alg},\varphi}(\nu, s) C_E(\nu, d, s, \lambda) > 0$. -/
theorem lemma_3_2_remainder_aniso_repair {ν d : ℕ} {ρ s : ℝ} (hρ : 0 < ρ)
    (hs : (beamCriticalOrder ν d : ℝ) ≤ s) (lam : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) :
    ∃ K' : ℝ, 0 < K' ∧
      ∀ (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamAnisoSpace ν d ω ρ s),
        ‖beamRemainderOpAniso hρ.le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs) lam ω u h‖ ≤
          K' * ‖u‖ ^ 2 * ‖h‖ := by
  have hs_nu : (ν : ℝ) / 2 < s := (half_nu_lt_beamCriticalOrder ν d).trans_le hs
  refine ⟨2 * angleAlgConst ν s * energyInnerConst ν d s lam,
    mul_pos (mul_pos zero_lt_two (angleAlgConst_pos hs_nu)) (energyInnerConst_pos d hs_nu lam),
    fun u h ↦ norm_beamRemainderOpAniso_le hρ.le hs_nu lam hω u h⟩

private lemma delta_le_one_and_small_of_kappa0 {ν d : ℕ} {s γ τ lam α p δ : ℝ}
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (hp : 1 / 2 < p) (hγ : 1 < γ) (hδ : 0 < δ)
    (hδκ : δ ^ (2 * p) * γ ≤
      min (1 / 2 : ℝ)
        ((max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
          gaugeExponentConst ν d s τ lam α + 1)⁻¹)) :
    δ ≤ 1 ∧
      δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
        gaugeExponentConst ν d s τ lam α ≤ 1 := by
  have hA1 : 0 < angleAlgConst ν s := angleAlgConst_pos hs
  have hK : 0 ≤ gaugeExponentConst ν d s τ lam α := gaugeExponentConst_nonneg d hs hτ lam α
  let M : ℝ := max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
    gaugeExponentConst ν d s τ lam α
  have hM : 0 ≤ M := mul_nonneg (le_max_of_le_left hA1.le) hK
  have hM1 : 0 < M + 1 := by linarith
  have h1 : δ ^ (2 * p) * γ ≤ 1 / 2 := hδκ.trans (min_le_left _ _)
  have h2 : δ ^ (2 * p) * γ ≤ (M + 1)⁻¹ := hδκ.trans (min_le_right _ _)
  have hδp_pos : 0 < δ ^ (2 * p) := Real.rpow_pos_of_pos hδ _
  have hδp_lt : δ ^ (2 * p) < 1 := by nlinarith
  have hδ1 : δ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hpow : 1 < δ ^ (2 * p) := Real.one_lt_rpow hgt (by linarith)
    linarith
  have hsmall : δ ^ (2 * p) * γ * M ≤ 1 := by
    calc δ ^ (2 * p) * γ * M ≤ (M + 1)⁻¹ * (M + 1) :=
          mul_le_mul h2 (by linarith) hM (inv_nonneg.mpr hM1.le)
      _ = 1 := inv_mul_cancel₀ hM1.ne'
  refine ⟨hδ1, ?_⟩
  simpa only [M, mul_assoc] using hsmall

/-- **Sharp Case-1 Sobolev Repair of `Proposition 3.1(iii)` (`\eqref{R2}`)**:
On $\widetilde{H}^{\rho, s+1}_0 \to \widetilde{H}^{\rho, s}_0$, there exist $\kappa_0 \in (0, 1)$
and $\tilde{K} > 0$ such that $\|\tilde{\mathcal{R}} h\|_{\rho, s} \le \delta^{2p} \gamma
\tilde{K} \|u\|^2_{\rho, s+\tau+6} \|h\|_{\rho, s+1}$ whenever $\delta^{2p}\gamma \le \kappa_0$,
$\varepsilon \in \Lambda_\delta$, and $\|u\|_{\rho, s+\tau+6} \le 1$. -/
theorem prop_3_1_iii_sobolev_repair {ν d : ℕ} (hν : 1 ≤ ν) {ρ s γ τ : ℝ} (hρ : 0 < ρ)
    (hs : (beamCriticalOrder ν d : ℝ) ≤ s) (lam α : ℝ) {p : ℝ} (hp_lo : 1 / 2 < p) (hp_hi : p < 1)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1 ∧ ∃ Ktilde : ℝ, 0 < Ktilde ∧
      ∀ (δ ε : ℝ), 0 < δ → δ ^ (2 * p) * γ ≤ κ₀ → ε ∈ dampingInterval δ →
        ∀ (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)), ‖u‖ ≤ 1 →
          ∀ (h : BeamZeroMeanSpace ν d ρ (s + 1)),
            ‖reducedRemainderOp hρ.le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs)
              (by have h1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
                  linarith [hdio.2.1])
              lam α p ε ω hdio u h‖ ≤
              δ ^ (2 * p) * γ * Ktilde * ‖u‖ ^ 2 * ‖h‖ := by
  have hs_nu : (ν : ℝ) / 2 < s := (half_nu_lt_beamCriticalOrder ν d).trans_le hs
  have hτ : 0 ≤ τ := by
    have h1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    linarith [hdio.2.1]
  let κ₀ : ℝ := min (1 / 2 : ℝ)
    ((max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
      gaugeExponentConst ν d s τ lam α + 1)⁻¹)
  have hA1 : 0 < angleAlgConst ν s := angleAlgConst_pos hs_nu
  have hK : 0 ≤ gaugeExponentConst ν d s τ lam α := gaugeExponentConst_nonneg d hs_nu hτ lam α
  have hmax : 0 ≤ max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) := le_max_of_le_left hA1.le
  have hden_pos : 0 < max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
      gaugeExponentConst ν d s τ lam α + 1 := by
    linarith [mul_nonneg hmax hK]
  refine ⟨κ₀, lt_min (by norm_num) (inv_pos.mpr hden_pos),
    (min_le_left _ _).trans_lt (by norm_num),
    reducedRemainderConst ν d s τ lam α, reducedRemainderConst_pos d hs_nu hτ lam α,
    fun δ ε hδ hδκ hε u hu h ↦ ?_⟩
  obtain ⟨hδ1, hsmall⟩ := delta_le_one_and_small_of_kappa0 hs_nu hτ hp_lo hdio.1 hδ hδκ
  exact norm_reducedRemainderOp_le hρ.le hs_nu hτ lam α p (by linarith) hδ hδ1 hε hω hdio u hu
    hsmall h

/-- **Sharp Case-1 Anisotropic Repair of `Proposition 3.1(iii)` (`\eqref{R2}`)**:
On `BeamAnisoSpace ν d ω ρ s → \widetilde{H}^{\rho, s}_0`, there exist $\kappa_0 \in (0, 1)$
and $\tilde{K} > 0$ such that $\|\tilde{\mathcal{R}}_{\mathrm{aniso}} h\|_{\rho, s} \le
\delta^{2p} \gamma \tilde{K} \|u\|^2_{\rho, s+\tau+6} \|h\|_{\mathrm{aniso}}$ whenever
$\delta^{2p}\gamma \le \kappa_0$, $\varepsilon \in \Lambda_\delta$, and $\|u\|_{\rho, s+\tau+6}
\le 1$. -/
theorem prop_3_1_iii_aniso_repair {ν d : ℕ} (hν : 1 ≤ ν) {ρ s γ τ : ℝ} (hρ : 0 < ρ)
    (hs : (beamCriticalOrder ν d : ℝ) ≤ s) (lam α : ℝ) {p : ℝ} (hp_lo : 1 / 2 < p) (hp_hi : p < 1)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1 ∧ ∃ Ktilde : ℝ, 0 < Ktilde ∧
      ∀ (δ ε : ℝ), 0 < δ → δ ^ (2 * p) * γ ≤ κ₀ → ε ∈ dampingInterval δ →
        ∀ (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)), ‖u‖ ≤ 1 →
          ∀ (h : BeamAnisoSpace ν d ω ρ s),
            ‖reducedRemainderOpAniso hρ.le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs)
              (by have h1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
                  linarith [hdio.2.1])
              lam α p ε hω hdio u h‖ ≤
              δ ^ (2 * p) * γ * Ktilde * ‖u‖ ^ 2 * ‖h‖ := by
  have hs_nu : (ν : ℝ) / 2 < s := (half_nu_lt_beamCriticalOrder ν d).trans_le hs
  have hτ : 0 ≤ τ := by
    have h1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    linarith [hdio.2.1]
  let κ₀ : ℝ := min (1 / 2 : ℝ)
    ((max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
      gaugeExponentConst ν d s τ lam α + 1)⁻¹)
  have hA1 : 0 < angleAlgConst ν s := angleAlgConst_pos hs_nu
  have hK : 0 ≤ gaugeExponentConst ν d s τ lam α := gaugeExponentConst_nonneg d hs_nu hτ lam α
  have hmax : 0 ≤ max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) := le_max_of_le_left hA1.le
  have hden_pos : 0 < max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
      gaugeExponentConst ν d s τ lam α + 1 := by
    linarith [mul_nonneg hmax hK]
  refine ⟨κ₀, lt_min (by norm_num) (inv_pos.mpr hden_pos),
    (min_le_left _ _).trans_lt (by norm_num),
    reducedRemainderConst ν d s τ lam α, reducedRemainderConst_pos d hs_nu hτ lam α,
    fun δ ε hδ hδκ hε u hu h ↦ ?_⟩
  obtain ⟨hδ1, hsmall⟩ := delta_le_one_and_small_of_kappa0 hs_nu hτ hp_lo hdio.1 hδ hδκ
  exact norm_reducedRemainderOpAniso_le hρ.le hs_nu hτ lam α p (by linarith) hδ hδ1 hε hω hdio u hu
    hsmall h

end SharpRepairs

end Papers.arxiv_2401_02628
