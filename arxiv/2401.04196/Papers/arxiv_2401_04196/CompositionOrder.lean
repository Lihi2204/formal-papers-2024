module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution
   equations of parabolic type", arXiv:2401.04196, https://arxiv.org/abs/2401.04196v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo González,
and Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution equations of
parabolic type", arXiv:2401.04196 (v1), https://arxiv.org/abs/2401.04196v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_04196/README.md.
-/

public import Papers.arxiv_2401_04196.Defs

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Classical Order of Composition Splitting Schemes and Triple-Jump Conditions

Nonstiff classical order proofs and triple-jump Strang composition theory in complete normed
$\mathbb{C}$-algebras for operator splitting methods applied to $u'(t) = (A + B) u(t)$, formalizing
the order statements of Section 2 (elementary schemes and Table 1) and the algebraic triple-jump
fourth-order characterization of Section 4 of Blanes, Casas, González, and Thalhammer
(arXiv:2401.04196v1).

## Main declarations

- `SplittingScheme.hasClassicalOrderOn_one_of_isConsistent`,
  `lieTrotterScheme_hasClassicalOrderOn`: order-one accuracy of consistent and Lie–Trotter
  splitting schemes.
- `strangScheme_complexStepOp_mul_neg`, `strangScheme_neg_mul_complexStepOp`,
  `strangScheme_hasClassicalOrderOn`: Strang time-symmetry and order two.
- `bandraukShenScheme_hasClassicalOrderOn`: Bandrauk–Shen order three.
- `tripleJumpStrangScheme`, `tripleJumpStrangScheme_complexStepOp_eq_strang_comp`,
  `tripleJumpOrderFourCoeff`, `tripleJumpOrderFourCoeff_factor`,
  `tripleJumpOrderFourCoeff_eq_zero_iff`, `tripleJumpStrangScheme_hasClassicalOrderOn_three`,
  `tripleJumpStrangScheme_hasClassicalOrderOn_four`: 4-stage triple-jump Strang composition,
  fourth-order error coefficient, and classical orders three and four.
- `tripleJumpAlphasCounterexampleScheme`,
  `not_tripleJumpAlphasCounterexampleScheme_hasClassicalOrderOn`: symmetric-conjugate
  positive-real-part counterexample satisfying $\sum \alpha_j = 1$ and $\sum \alpha_j^3 = 0$ whose
  classical order on $2 \times 2$ negative-definite real symmetric matrices is three rather than
  four.

## Source correspondence

- Elementary schemes `\label{eq:Strang}` and `\label{tab:Table1}` (Section 2, lines 283–321;
  Table 1, lines 1150–1172): `SplittingScheme.hasClassicalOrderOn_one_of_isConsistent`,
  `lieTrotterScheme_hasClassicalOrderOn`, `strangScheme_hasClassicalOrderOn`,
  `bandraukShenScheme_hasClassicalOrderOn`.
- Triple-jump composition and `\label{eq:alphas}` (Section 4, lines 825–844):
  `tripleJumpStrangScheme`, `tripleJumpStrangScheme_complexStepOp_eq_strang_comp`,
  `tripleJumpOrderFourCoeff`, `tripleJumpOrderFourCoeff_factor`,
  `tripleJumpOrderFourCoeff_eq_zero_iff`, `tripleJumpStrangScheme_hasClassicalOrderOn_three`,
  `tripleJumpStrangScheme_hasClassicalOrderOn_four`.

## Formalization Notes

- In arXiv:2401.04196v1, Section 4, p. 14 (`CCParabolic.tex`, lines 838–843), the triple-jump
  composition $\mathcal{S}_{\alpha_3 h}^{[2]} \circ \mathcal{S}_{\alpha_2 h}^{[2]} \circ
  \mathcal{S}_{\alpha_1 h}^{[2]}$ is claimed to have order four whenever `\label{eq:alphas}`
  ($\sum \alpha_j = 1$, $\sum \alpha_j^3 = 0$) holds. Those two equations define a one-parameter
  curve on which the composition has order three in general
  (`tripleJumpStrangScheme_hasClassicalOrderOn_three`). Vanishing of the fourth-order error
  coefficient `[A + B, X₃]` requires `tripleJumpOrderFourCoeff` $= 0$, which under
  `\label{eq:alphas}` is equivalent to $\alpha_3 = \alpha_1$ or $\alpha_2 = 1/2$
  (`tripleJumpOrderFourCoeff_eq_zero_iff`). All three schemes in `\label{eq:SchemesOrder4}`
  satisfy this extra condition, whereas $\alpha_1 = \frac{1}{3} - \frac{\mathrm{i}\sqrt{2}}{6}$,
  $\alpha_2 = \frac{1}{3}$, $\alpha_3 = \overline{\alpha_1}$ (symmetric-conjugate, positive real
  parts) fails to attain order four on $2 \times 2$ negative-definite real symmetric matrices
  (`not_tripleJumpAlphasCounterexampleScheme_hasClassicalOrderOn`).
-/

@[expose] public section

open scoped Matrix Topology BigOperators Nat
open Asymptotics Filter

namespace Papers.arxiv_2401_04196

/-! ### 1. Private Polynomial Jet Machinery in Complete Normed $\mathbb{C}$-Algebras -/

section PolynomialJets
variable {𝔸 : Type*} [NormedRing 𝔸]

private lemma norm_pow_mul_le (X Y : 𝔸) (m : ℕ) : ‖X ^ m * Y‖ ≤ ‖X‖ ^ m * ‖Y‖ := by
  cases m with
  | zero => simp
  | succ m => exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_pow_le' X (Nat.succ_pos m)) (norm_nonneg Y))

private lemma isBigO_mul_sub_mul {f₁ g₁ f₂ g₂ : ℂ → 𝔸} {k : ℕ}
    (h₁ : (fun z ↦ f₁ z - g₁ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ k))
    (h₂ : (fun z ↦ f₂ z - g₂ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ k))
    (hg₁ : g₁ =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ))) (hg₂ : g₂ =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ))) :
    (fun z ↦ f₁ z * f₂ z - g₁ z * g₂ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ k) := by
  have hzk_one : (fun z : ℂ ↦ z ^ k) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [norm_pow, norm_one, one_mul]; exact pow_le_one₀ (norm_nonneg z) hz
  have hf₂_bdd : f₂ =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
    simpa [sub_add_cancel] using (h₂.trans hzk_one).add hg₂
  obtain ⟨C₁, hC₁⟩ := isBigO_iff.mp h₁; obtain ⟨C₂, hC₂⟩ := isBigO_iff.mp hf₂_bdd
  obtain ⟨C₃, hC₃⟩ := isBigO_iff.mp hg₁; obtain ⟨C₄, hC₄⟩ := isBigO_iff.mp h₂
  set M₁ := max C₁ 0; set M₂ := max C₂ 0; set M₃ := max C₃ 0; set M₄ := max C₄ 0
  refine Asymptotics.IsBigO.of_bound (M₁ * M₂ + M₃ * M₄) ?_
  filter_upwards [hC₁, hC₂, hC₃, hC₄] with z hz₁ hz₂ hz₃ hz₄
  simp only [norm_one, mul_one] at hz₂ hz₃
  rw [show f₁ z * f₂ z - g₁ z * g₂ z = (f₁ z - g₁ z) * f₂ z + g₁ z * (f₂ z - g₂ z) by noncomm_ring]
  have hL : ‖(f₁ z - g₁ z) * f₂ z‖ ≤ (M₁ * M₂) * ‖z ^ k‖ := (norm_mul_le _ _).trans <|
    (mul_le_mul (hz₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (hz₂.trans (le_max_left _ _)) (norm_nonneg _)
      (mul_nonneg (le_max_right _ _) (norm_nonneg _))).trans_eq (by ring)
  have hR : ‖g₁ z * (f₂ z - g₂ z)‖ ≤ (M₃ * M₄) * ‖z ^ k‖ := (norm_mul_le _ _).trans <|
    (mul_le_mul (hz₃.trans (le_max_left _ _)) (hz₄.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (norm_nonneg _))) (norm_nonneg _) (le_max_right _ _)).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hL hR).trans_eq (by ring))

private lemma isBigO_comp_mul_ofReal {F : ℂ → 𝔸} {k : ℕ}
    (hF : F =O[𝓝 0] (fun z : ℂ ↦ z ^ k)) :
    (fun h : ℝ ↦ F (h : ℂ)) =O[𝓝 0] (fun h : ℝ ↦ h ^ k) :=
  (hF.comp_tendsto (by simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := 0))).trans
    (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ by simp))

variable [NormedAlgebra ℂ 𝔸]

private lemma smul_pow_eq (z : ℂ) (X : 𝔸) (n : ℕ) : (z • X) ^ n = (z ^ n) • X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, smul_mul_smul_comm, ← pow_succ, ← pow_succ]

private lemma exp_smul_sub_sum_isBigO [CompleteSpace 𝔸] (X : 𝔸) (N : ℕ) :
    (fun z : ℂ ↦ NormedSpace.exp (z • X) -
      ∑ k ∈ Finset.range (N + 1), (z ^ k / (k ! : ℂ)) • X ^ k) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ (N + 1)) := by
  refine Asymptotics.IsBigO.of_bound (‖X ^ (N + 1)‖ * Real.exp ‖X‖) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hsum := NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • X)
  have hshift_norm : Summable (fun m : ℕ ↦ ‖((m + (N + 1))!⁻¹ : ℂ) • (z • X) ^ (m + (N + 1))‖) :=
    (summable_nat_add_iff (N + 1)).mpr (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (z • X))
  have hsum_eq : NormedSpace.exp (z • X) -
      ∑ k ∈ Finset.range (N + 1), (z ^ k / (k ! : ℂ)) • X ^ k =
        ∑' m : ℕ, ((m + (N + 1))!⁻¹ : ℂ) • (z • X) ^ (m + (N + 1)) := by
    rw [congr_fun (NormedSpace.exp_eq_tsum ℂ) (z • X), ← hsum.sum_add_tsum_nat_add (N + 1),
      show ∑ k ∈ Finset.range (N + 1), ((k !⁻¹ : ℂ) • (z • X) ^ k) =
        ∑ k ∈ Finset.range (N + 1), (z ^ k / (k ! : ℂ)) • X ^ k from Finset.sum_congr rfl fun k _ ↦
        by rw [smul_pow_eq, smul_smul, div_eq_inv_mul, mul_comm], add_sub_cancel_left]
  rw [hsum_eq]
  have hterm : ∀ m : ℕ, ‖((m + (N + 1))!⁻¹ : ℂ) • (z • X) ^ (m + (N + 1))‖ ≤
      (‖X ^ (N + 1)‖ * ‖z ^ (N + 1)‖) * (‖X‖ ^ m / (m ! : ℝ)) := fun m ↦ by
    rw [smul_pow_eq, pow_add X m (N + 1), smul_smul, norm_smul, norm_mul, norm_inv,
      Complex.norm_natCast, norm_pow z (m + (N + 1)), norm_pow z (N + 1), pow_add ‖z‖ m (N + 1)]
    have hfac_le : ((m + (N + 1))! : ℝ)⁻¹ ≤ (m ! : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))
        (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right m (N + 1))))
    have h2 : ((m + (N + 1))! : ℝ)⁻¹ * (‖z‖ ^ m * ‖z‖ ^ (N + 1)) ≤
        (m ! : ℝ)⁻¹ * (1 * ‖z‖ ^ (N + 1)) :=
      mul_le_mul hfac_le (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz)
        (by positivity)) (by positivity) (by positivity)
    exact (mul_le_mul h2 (norm_pow_mul_le X _ m) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [div_eq_mul_inv]; ring)
  refine (norm_tsum_le_tsum_norm hshift_norm).trans
    ((hshift_norm.tsum_le_tsum hterm ((Real.summable_pow_div_factorial ‖X‖).mul_left _)).trans_eq
      ?_)
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; ring

private lemma isBigO_zpow_smul {m k : ℕ} (hmk : k ≤ m) (M : 𝔸) :
    (fun z : ℂ ↦ (z ^ m) • M) =O[𝓝 0] (fun z : ℂ ↦ z ^ k) := by
  refine Asymptotics.IsBigO.of_bound ‖M‖ ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [norm_smul, norm_pow, norm_pow, pow_add, mul_comm ‖M‖]
  calc ‖z‖ ^ k * ‖z‖ ^ d * ‖M‖ ≤ ‖z‖ ^ k * 1 * ‖M‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (by positivity)) (norm_nonneg M)
    _ = ‖z‖ ^ k * ‖M‖ := by ring

private lemma isBigO_one_zpow_smul (k : ℕ) (M : 𝔸) :
    (fun z : ℂ ↦ (z ^ k) • M) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
  simpa using isBigO_zpow_smul (Nat.zero_le k) M

private lemma tendsto_const_mul_zero (c : ℂ) : Tendsto (fun z : ℂ ↦ c * z) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := c)).mul (tendsto_id (x := 𝓝 (0 : ℂ)))

private lemma exp_smul_sub_jet1_isBigO [CompleteSpace 𝔸] (c : ℂ) (X : 𝔸) :
    (fun z : ℂ ↦ NormedSpace.exp ((c * z) • X) - (1 + z • (c • X))) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 2) := by
  have hcomp := (exp_smul_sub_sum_isBigO X 1).comp_tendsto (tendsto_const_mul_zero c)
  have hpow : (fun z : ℂ ↦ (c * z) ^ 2) =O[𝓝 0] (fun z : ℂ ↦ z ^ 2) :=
    Asymptotics.IsBigO.of_bound (‖c‖ ^ 2) (Filter.Eventually.of_forall fun z ↦ by
      simp [norm_pow]; ring_nf; rfl)
  refine (hcomp.trans hpow).congr' (Filter.Eventually.of_forall fun z ↦ ?_) Filter.EventuallyEq.rfl
  simp only [Function.comp_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one,
    Nat.factorial_one]
  rw [mul_comm c z, mul_smul]

private def jet4Poly (c₀ c₁ c₂ c₃ c₄ : 𝔸) (z : ℂ) : 𝔸 :=
  c₀ + z • c₁ + (z ^ 2) • c₂ + (z ^ 3) • c₃ + (z ^ 4) • c₄

private lemma jet4Poly_isBigO_one (c₀ c₁ c₂ c₃ c₄ : 𝔸) :
    jet4Poly c₀ c₁ c₂ c₃ c₄ =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
  have h0 : (fun _ : ℂ ↦ c₀) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
    simpa using isBigO_one_zpow_smul 0 c₀
  have h1 : (fun z : ℂ ↦ z • c₁) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
    simpa using isBigO_one_zpow_smul 1 c₁
  exact (((h0.add h1).add (isBigO_one_zpow_smul 2 c₂)).add (isBigO_one_zpow_smul 3 c₃)).add
    (isBigO_one_zpow_smul 4 c₄)

private lemma exp_smul_sub_jet4_isBigO [CompleteSpace 𝔸] (X : 𝔸) :
    (fun z : ℂ ↦ NormedSpace.exp (z • X) -
      jet4Poly 1 X ((1 / 2 : ℂ) • X ^ 2) ((1 / 6 : ℂ) • X ^ 3) ((1 / 24 : ℂ) • X ^ 4) z)
      =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
  refine (exp_smul_sub_sum_isBigO X 4).congr' (Filter.Eventually.of_forall fun z ↦ ?_)
    Filter.EventuallyEq.rfl
  simp only [jet4Poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial, smul_smul, div_eq_mul_inv]

private lemma jet4_comp_mul {f : ℂ → 𝔸} {a₀ a₁ a₂ a₃ a₄ : 𝔸} (c : ℂ)
    (hf : (fun z ↦ f z - jet4Poly a₀ a₁ a₂ a₃ a₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5)) :
    (fun z ↦ f (c * z) -
      jet4Poly a₀ (c • a₁) ((c ^ 2) • a₂) ((c ^ 3) • a₃) ((c ^ 4) • a₄) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
  have hpow : (fun z : ℂ ↦ (c * z) ^ 5) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) :=
    Asymptotics.IsBigO.of_bound (‖c‖ ^ 5) (Filter.Eventually.of_forall fun z ↦ by
      simp [norm_pow]; ring_nf; rfl)
  exact ((hf.comp_tendsto (tendsto_const_mul_zero c)).trans hpow).congr'
    (Filter.Eventually.of_forall fun z ↦ by
      simp only [Function.comp_def, jet4Poly, smul_smul, mul_pow, mul_comm])
    Filter.EventuallyEq.rfl

private lemma jet4_sub {f g : ℂ → 𝔸} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : 𝔸}
    (hf : (fun z ↦ f z - jet4Poly a₀ a₁ a₂ a₃ a₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5))
    (hg : (fun z ↦ g z - jet4Poly b₀ b₁ b₂ b₃ b₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5)) :
    (fun z ↦ (f z - g z) -
      jet4Poly (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) (a₄ - b₄) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) :=
  (hf.sub hg).congr' (Filter.Eventually.of_forall fun z ↦ by simp only [jet4Poly, smul_sub]; abel)
    Filter.EventuallyEq.rfl

private lemma jet4_congr {f : ℂ → 𝔸} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : 𝔸}
    (hf : (fun z ↦ f z - jet4Poly a₀ a₁ a₂ a₃ a₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5))
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    (fun z ↦ f z - jet4Poly b₀ b₁ b₂ b₃ b₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
  subst h₀ h₁ h₂ h₃ h₄; exact hf

private lemma jet4Poly_mul_sub_eq (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : 𝔸) (z : ℂ) :
    jet4Poly a₀ a₁ a₂ a₃ a₄ z * jet4Poly b₀ b₁ b₂ b₃ b₄ z -
      jet4Poly (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
        (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀)
        (a₀ * b₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + a₄ * b₀) z =
      (z ^ 5) • (a₁ * b₄ + a₂ * b₃ + a₃ * b₂ + a₄ * b₁) +
        (z ^ 6) • (a₂ * b₄ + a₃ * b₃ + a₄ * b₂) +
        (z ^ 7) • (a₃ * b₄ + a₄ * b₃) + (z ^ 8) • (a₄ * b₄) := by
  simp only [jet4Poly, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  have hp : ∀ (m n : ℕ) (X : 𝔸), (z ^ m * z ^ n) • X = (z ^ (m + n)) • X :=
    fun m n X ↦ by rw [← pow_add]
  have hp1l : ∀ (n : ℕ) (X : 𝔸), (z * z ^ n) • X = (z ^ (n + 1)) • X :=
    fun n X ↦ by rw [← pow_succ']
  have hp1r : ∀ (m : ℕ) (X : 𝔸), (z ^ m * z) • X = (z ^ (m + 1)) • X :=
    fun m X ↦ by rw [← pow_succ]
  have hp11 : ∀ X : 𝔸, (z * z) • X = (z ^ 2) • X := fun X ↦ by rw [← sq]
  simp only [hp11, hp1l, hp1r, hp]; norm_num; abel

private lemma jet4_mul {f g : ℂ → 𝔸} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : 𝔸}
    (hf : (fun z ↦ f z - jet4Poly a₀ a₁ a₂ a₃ a₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5))
    (hg : (fun z ↦ g z - jet4Poly b₀ b₁ b₂ b₃ b₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5)) :
    (fun z ↦ f z * g z -
      jet4Poly (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
        (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀)
        (a₀ * b₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + a₄ * b₀) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
  have hprod := isBigO_mul_sub_mul hf hg
    (jet4Poly_isBigO_one a₀ a₁ a₂ a₃ a₄) (jet4Poly_isBigO_one b₀ b₁ b₂ b₃ b₄)
  have hrem : (fun z : ℂ ↦ jet4Poly a₀ a₁ a₂ a₃ a₄ z * jet4Poly b₀ b₁ b₂ b₃ b₄ z -
        jet4Poly (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
          (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀)
          (a₀ * b₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + a₄ * b₀) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
    simp only [jet4Poly_mul_sub_eq]
    exact (((isBigO_zpow_smul (by decide) _).add (isBigO_zpow_smul (by decide) _)).add
      (isBigO_zpow_smul (by decide) _)).add (isBigO_zpow_smul (by decide) _)
  simpa [sub_add_sub_cancel] using hprod.add hrem

private lemma eq_zero_of_hpow_four_smul_isBigO_five {M : 𝔸}
    (hM : (fun h : ℝ ↦ ((h : ℂ) ^ 4) • M) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5)) : M = 0 := by
  by_contra hne; have hpos : 0 < ‖M‖ := norm_pos_iff.mpr hne
  obtain ⟨C, hC⟩ := isBigO_iff.mp hM; obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  set K : ℝ := max C 1; have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right C 1)
  set t : ℝ := min (δ / 2) (‖M‖ / (2 * K))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos hpos (mul_pos two_pos hK))
  have hb := hball (show dist t 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs,
    abs_pow, abs_of_pos ht_pos] at hb
  have hM_le : ‖M‖ ≤ K * t := le_of_mul_le_mul_right ((mul_comm (t ^ 4) ‖M‖ ▸ hb).trans (by
    calc C * t ^ 5 ≤ K * t ^ 5 := mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
      _ = (K * t) * t ^ 4 := by ring)) (pow_pos ht_pos 4)
  have hKt_le : K * t ≤ ‖M‖ / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (by field_simp [hK.ne'])
  linarith

private lemma eq_zero_of_zpow_four_smul_isBigO_five {M : 𝔸}
    (hM : (fun z : ℂ ↦ (z ^ 4) • M) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5)) : M = 0 :=
  eq_zero_of_hpow_four_smul_isBigO_five (isBigO_comp_mul_ofReal hM)

private lemma hasClassicalOrderOn_of_complex_isBigO {s : ℕ} (S : SplittingScheme s) (A B : 𝔸)
    {p : ℕ} (hsub : (fun z : ℂ ↦ S.complexStepOp A B z - exactComplexStepOp A B z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ (p + 1))) : S.HasClassicalOrderOn A B p := by
  rw [SplittingScheme.hasClassicalOrderOn_iff]
  refine (isBigO_comp_mul_ofReal hsub).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    Filter.EventuallyEq.rfl
  simp [SplittingScheme.localErrorOp_def, SplittingScheme.stepOp_def, exactStepOp_def]

private lemma hasClassicalOrderOn_two_of_jet4 {s : ℕ} (S : SplittingScheme s) (A B : 𝔸)
    (d₃ d₄ : 𝔸) (hjet : (fun z ↦ (S.complexStepOp A B z - exactComplexStepOp A B z) -
      jet4Poly 0 0 0 d₃ d₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5)) : S.HasClassicalOrderOn A B 2 := by
  have h53 : (fun z : ℂ ↦ z ^ 5) =O[𝓝 0] (fun z : ℂ ↦ z ^ 3) := by
    simpa using isBigO_zpow_smul (𝔸 := ℂ) (m := 5) (k := 3) (by decide) 1
  refine hasClassicalOrderOn_of_complex_isBigO S A B ?_
  simpa [sub_add_cancel, jet4Poly] using (hjet.trans h53).add
    ((isBigO_zpow_smul (m := 3) (by decide) d₃).add (isBigO_zpow_smul (m := 4) (by decide) d₄))

private lemma hasClassicalOrderOn_three_of_jet4 {s : ℕ} (S : SplittingScheme s) (A B : 𝔸)
    (d₄ : 𝔸) (hjet : (fun z ↦ (S.complexStepOp A B z - exactComplexStepOp A B z) -
      jet4Poly 0 0 0 0 d₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5)) : S.HasClassicalOrderOn A B 3 := by
  have h54 : (fun z : ℂ ↦ z ^ 5) =O[𝓝 0] (fun z : ℂ ↦ z ^ 4) := by
    simpa using isBigO_zpow_smul (𝔸 := ℂ) (m := 5) (k := 4) (by decide) 1
  refine hasClassicalOrderOn_of_complex_isBigO S A B ?_
  simpa [sub_add_cancel, jet4Poly] using
    (hjet.trans h54).add (isBigO_zpow_smul (m := 4) (by decide) d₄)

private lemma hasClassicalOrderOn_four_of_jet4 {s : ℕ} (S : SplittingScheme s) (A B : 𝔸)
    (hjet : (fun z ↦ (S.complexStepOp A B z - exactComplexStepOp A B z) -
      jet4Poly 0 0 0 0 0 z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5)) : S.HasClassicalOrderOn A B 4 :=
  hasClassicalOrderOn_of_complex_isBigO S A B (by simpa [jet4Poly] using hjet)

private lemma not_hasClassicalOrderOn_four_of_jet4 {s : ℕ} (S : SplittingScheme s) (A B : 𝔸)
    {d₄ : 𝔸} (hd₄ : d₄ ≠ 0)
    (hjet : (fun z ↦ (S.complexStepOp A B z - exactComplexStepOp A B z) -
      jet4Poly 0 0 0 0 d₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5)) :
    ¬ S.HasClassicalOrderOn A B 4 := by
  intro hord; rw [SplittingScheme.hasClassicalOrderOn_iff] at hord
  have hdiff : (fun h : ℝ ↦ ((h : ℂ) ^ 4) • d₄) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
    (hord.sub (isBigO_comp_mul_ofReal hjet)).congr' (Filter.Eventually.of_forall fun h ↦ by
      simp [SplittingScheme.localErrorOp_def, SplittingScheme.stepOp_def, exactStepOp_def,
        jet4Poly]) Filter.EventuallyEq.rfl
  exact hd₄ (eq_zero_of_hpow_four_smul_isBigO_five hdiff)

end PolynomialJets

/-! ### 2. Classical Order of Consistent, Lie–Trotter, Strang, and Bandrauk–Shen Schemes -/

section ClassicalOrders
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

private lemma stagePrefixOp_sub_jet1_isBigO {s : ℕ} (S : SplittingScheme s) (A B : 𝔸)
    (k : ℕ) (hk : k ≤ s) :
    (fun z : ℂ ↦
      S.stagePrefixOp A B z k hk -
        (1 + z • ((∑ j : Fin k, S.a ⟨j.val, by omega⟩) • A +
          (∑ j : Fin k, S.b ⟨j.val, by omega⟩) • B))) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 2) := by
  induction k with
  | zero =>
    exact (isBigO_zero _ _).congr' (Filter.Eventually.of_forall fun z ↦ by simp)
      Filter.EventuallyEq.rfl
  | succ k ih =>
    set uk : 𝔸 := (∑ j : Fin k, S.a ⟨j.val, by omega⟩) • A +
      (∑ j : Fin k, S.b ⟨j.val, by omega⟩) • B
    set ak : ℂ := S.a ⟨k, hk⟩; set bk : ℂ := S.b ⟨k, hk⟩
    have hlin_bdd : ∀ M : 𝔸, (fun z : ℂ ↦ 1 + z • M) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) := fun M ↦
      (show (fun _ : ℂ ↦ (1 : 𝔸)) =O[𝓝 0] _ by simpa using isBigO_one_zpow_smul 0 (1 : 𝔸)).add
        (by simpa using isBigO_one_zpow_smul 1 M)
    have hBA_prod := isBigO_mul_sub_mul (exp_smul_sub_jet1_isBigO bk B)
      (exp_smul_sub_jet1_isBigO ak A) (hlin_bdd _) (hlin_bdd _)
    have hBA_rem : (fun z : ℂ ↦ (1 + z • (bk • B)) * (1 + z • (ak • A)) -
        (1 + z • (ak • A + bk • B))) =O[𝓝 0] (fun z : ℂ ↦ z ^ 2) := by
      refine (isBigO_zpow_smul (le_refl 2) ((bk • B) * (ak • A))).congr'
        (Filter.Eventually.of_forall fun z ↦ ?_) Filter.EventuallyEq.rfl
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_add, sq]
      rw [show (z * z * (ak * bk)) • (B * A) = (z * ak * (z * bk)) • (B * A) by congr 1; ring]
      abel
    have hBA : (fun z : ℂ ↦ NormedSpace.exp ((bk * z) • B) * NormedSpace.exp ((ak * z) • A) -
        (1 + z • (ak • A + bk • B))) =O[𝓝 0] (fun z : ℂ ↦ z ^ 2) := by
      simpa [sub_add_sub_cancel] using hBA_prod.add hBA_rem
    have hfull_prod := isBigO_mul_sub_mul hBA (ih (Nat.le_of_succ_le hk))
      (hlin_bdd _) (hlin_bdd _)
    have hfull_rem : (fun z : ℂ ↦ (1 + z • (ak • A + bk • B)) * (1 + z • uk) -
        (1 + z • ((ak • A + bk • B) + uk))) =O[𝓝 0] (fun z : ℂ ↦ z ^ 2) := by
      refine (isBigO_zpow_smul (le_refl 2) ((ak • A + bk • B) * uk)).congr'
        (Filter.Eventually.of_forall fun z ↦ ?_) Filter.EventuallyEq.rfl
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_add, sq]
      rw [show (z * z * ak) • (A * uk) + (z * z * bk) • (B * uk) =
          (z * (z * ak)) • (A * uk) + (z * (z * bk)) • (B * uk) by
        congr 1 <;> congr 1 <;> ring]
      abel
    refine (hfull_prod.add hfull_rem).congr' (Filter.Eventually.of_forall fun z ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp only; rw [SplittingScheme.stagePrefixOp_succ, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_smul]; dsimp [uk, ak, bk]; abel_nf

/-- Every consistent $s$-stage operator splitting scheme achieves classical nonstiff order at least
one in any complete normed $\mathbb{C}$-algebra. -/
theorem SplittingScheme.hasClassicalOrderOn_one_of_isConsistent {s : ℕ} (S : SplittingScheme s)
    (A B : 𝔸) (hcons : S.IsConsistent) : S.HasClassicalOrderOn A B 1 := by
  obtain ⟨ha, hb⟩ := SplittingScheme.isConsistent_iff S |>.mp hcons
  have hS : (fun z : ℂ ↦ S.complexStepOp A B z - (1 + z • (A + B))) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 2) :=
    (stagePrefixOp_sub_jet1_isBigO S A B s le_rfl).congr' (Filter.Eventually.of_forall fun z ↦ by
      simp [SplittingScheme.complexStepOp_def, ha, hb]) Filter.EventuallyEq.rfl
  have hE : (fun z : ℂ ↦ exactComplexStepOp A B z - (1 + z • (A + B))) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 2) := by
    simpa [exactComplexStepOp_def] using exp_smul_sub_jet1_isBigO 1 (A + B)
  exact hasClassicalOrderOn_of_complex_isBigO S A B
    (by simpa [sub_sub_sub_cancel_right] using hS.sub hE)

/-- The $1$-stage Lie–Trotter splitting scheme achieves classical nonstiff order one in any
complete normed $\mathbb{C}$-algebra. -/
theorem lieTrotterScheme_hasClassicalOrderOn (A B : 𝔸) :
    lieTrotterScheme.HasClassicalOrderOn A B 1 :=
  lieTrotterScheme.hasClassicalOrderOn_one_of_isConsistent A B lieTrotterScheme_isConsistent

private lemma exp_smul_mul_neg (w : ℂ) (M : 𝔸) :
    NormedSpace.exp (w • M) * NormedSpace.exp ((-w) • M) = 1 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  have hcomm : Commute (w • M) ((-w) • M) := ((Commute.refl M).smul_left w).smul_right (-w)
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

/-- Complex-time time-symmetry inverse identity $\mathcal{S}_z^{\mathrm{Strang}}
\mathcal{S}_{-z}^{\mathrm{Strang}} = 1$ in any complete normed $\mathbb{C}$-algebra. -/
theorem strangScheme_complexStepOp_mul_neg (A B : 𝔸) (z : ℂ) :
    strangScheme.complexStepOp A B z * strangScheme.complexStepOp A B (-z) = 1 := by
  rw [strangScheme_complexStepOp, strangScheme_complexStepOp, neg_div]
  calc NormedSpace.exp ((z / 2) • B) * NormedSpace.exp (z • A) * NormedSpace.exp ((z / 2) • B) *
        (NormedSpace.exp ((-(z / 2)) • B) * NormedSpace.exp ((-z) • A) *
          NormedSpace.exp ((-(z / 2)) • B))
      = NormedSpace.exp ((z / 2) • B) * (NormedSpace.exp (z • A) *
          (NormedSpace.exp ((z / 2) • B) * NormedSpace.exp ((-(z / 2)) • B)) *
          NormedSpace.exp ((-z) • A)) * NormedSpace.exp ((-(z / 2)) • B) := by simp only [mul_assoc]
    _ = 1 := by rw [exp_smul_mul_neg (z / 2) B, mul_one, exp_smul_mul_neg z A, mul_one,
          exp_smul_mul_neg (z / 2) B]

/-- Complex-time left time-symmetry inverse identity $\mathcal{S}_{-z}^{\mathrm{Strang}}
\mathcal{S}_z^{\mathrm{Strang}} = 1$ in any complete normed $\mathbb{C}$-algebra. -/
theorem strangScheme_neg_mul_complexStepOp (A B : 𝔸) (z : ℂ) :
    strangScheme.complexStepOp A B (-z) * strangScheme.complexStepOp A B z = 1 := by
  simpa using strangScheme_complexStepOp_mul_neg A B (-z)

/-- Real-time time-symmetry inverse identity $\mathcal{S}_h^{\mathrm{Strang}}
\mathcal{S}_{-h}^{\mathrm{Strang}} = 1$ in any complete normed $\mathbb{C}$-algebra. -/
theorem strangScheme_stepOp_mul_neg (A B : 𝔸) (h : ℝ) :
    strangScheme.stepOp A B h * strangScheme.stepOp A B (-h) = 1 := by
  simpa [SplittingScheme.stepOp_def] using strangScheme_complexStepOp_mul_neg A B (h : ℂ)

/-- Real-time left time-symmetry inverse identity $\mathcal{S}_{-h}^{\mathrm{Strang}}
\mathcal{S}_h^{\mathrm{Strang}} = 1$ in any complete normed $\mathbb{C}$-algebra. -/
theorem strangScheme_neg_mul_stepOp (A B : 𝔸) (h : ℝ) :
    strangScheme.stepOp A B (-h) * strangScheme.stepOp A B h = 1 := by
  simpa [SplittingScheme.stepOp_def] using strangScheme_neg_mul_complexStepOp A B (h : ℂ)

private noncomputable def strangJet3Err (A B : 𝔸) : 𝔸 :=
  (1 / 12 : ℂ) • wordE31.eval A B + (1 / 24 : ℂ) • wordE32.eval A B

private lemma strangScheme_jet4 (A B : 𝔸) :
    let X₁ := A + B
    let X₃ := strangJet3Err A B
    (fun z : ℂ ↦
      strangScheme.complexStepOp A B z -
        jet4Poly 1 X₁ ((1 / 2 : ℂ) • X₁ ^ 2) ((1 / 6 : ℂ) • X₁ ^ 3 + X₃)
          ((1 / 24 : ℂ) • X₁ ^ 4 + (1 / 2 : ℂ) • (X₁ * X₃ + X₃ * X₁)) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
  dsimp only; set X₁ := A + B; set X₃ := strangJet3Err A B
  have hB : (fun z : ℂ ↦ NormedSpace.exp ((z / 2) • B) -
      jet4Poly 1 ((1 / 2 : ℂ) • B) ((1 / 8 : ℂ) • B ^ 2) ((1 / 48 : ℂ) • B ^ 3)
        ((1 / 384 : ℂ) • B ^ 4) z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) :=
    (jet4_comp_mul (1 / 2 : ℂ) (exp_smul_sub_jet4_isBigO B)).congr'
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [show (1 / 2 : ℂ) * z = z / 2 by ring]; simp only [jet4Poly, smul_smul]
        norm_num) Filter.EventuallyEq.rfl
  set ba₁ := (1 : 𝔸) * A + (1 / 2 : ℂ) • B * 1
  set ba₂ := (1 : 𝔸) * ((1 / 2 : ℂ) • A ^ 2) + (1 / 2 : ℂ) • B * A + (1 / 8 : ℂ) • B ^ 2 * 1
  set ba₃ := (1 : 𝔸) * ((1 / 6 : ℂ) • A ^ 3) + (1 / 2 : ℂ) • B * ((1 / 2 : ℂ) • A ^ 2) +
    (1 / 8 : ℂ) • B ^ 2 * A + (1 / 48 : ℂ) • B ^ 3 * 1
  set ba₄ := (1 : 𝔸) * ((1 / 24 : ℂ) • A ^ 4) + (1 / 2 : ℂ) • B * ((1 / 6 : ℂ) • A ^ 3) +
    (1 / 8 : ℂ) • B ^ 2 * ((1 / 2 : ℂ) • A ^ 2) + (1 / 48 : ℂ) • B ^ 3 * A +
    (1 / 384 : ℂ) • B ^ 4 * 1
  have hBAB := jet4_mul (jet4_mul hB (exp_smul_sub_jet4_isBigO A)) hB
  set D₃ : 𝔸 := (1 * 1) * ((1 / 48 : ℂ) • B ^ 3) + ba₁ * ((1 / 8 : ℂ) • B ^ 2) +
    ba₂ * ((1 / 2 : ℂ) • B) + ba₃ * 1
  set C₄ : 𝔸 := (1 * 1) * ((1 / 384 : ℂ) • B ^ 4) + ba₁ * ((1 / 48 : ℂ) • B ^ 3) +
    ba₂ * ((1 / 8 : ℂ) • B ^ 2) + ba₃ * ((1 / 2 : ℂ) • B) + ba₄ * 1
  have hD₁ : (1 : 𝔸) * 1 * ((1 / 2 : ℂ) • B) + ba₁ * 1 = X₁ := by
    dsimp [ba₁, X₁]; simp only [one_mul, mul_one]; module
  have hD₂ : (1 : 𝔸) * 1 * ((1 / 8 : ℂ) • B ^ 2) + ba₁ * ((1 / 2 : ℂ) • B) + ba₂ * 1 =
      (1 / 2 : ℂ) • X₁ ^ 2 := by
    dsimp [ba₁, ba₂, X₁]
    simp only [sq, one_mul, mul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add]; norm_num; module
  have hD₃ : D₃ = (1 / 6 : ℂ) • X₁ ^ 3 + X₃ := by
    dsimp [D₃, ba₁, ba₂, ba₃, X₁, X₃]; rw [strangJet3Err, eval_wordE31, eval_wordE32]
    simp only [pow_succ, pow_zero, one_mul, mul_one, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub, mul_assoc]; norm_num; module
  have hS_raw : (fun z : ℂ ↦
      strangScheme.complexStepOp A B z - jet4Poly 1 X₁ ((1 / 2 : ℂ) • X₁ ^ 2) D₃ C₄ z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) :=
    jet4_congr (hBAB.congr' (Filter.Eventually.of_forall fun z ↦ by
      simp only [strangScheme_complexStepOp]; rfl) Filter.EventuallyEq.rfl)
      (by rw [one_mul, one_mul]) hD₁ hD₂ rfl rfl
  have hS_neg : (fun z : ℂ ↦ strangScheme.complexStepOp A B (-z) -
      jet4Poly 1 (-X₁) ((1 / 2 : ℂ) • X₁ ^ 2) (-D₃) C₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) :=
    (jet4_comp_mul (-1 : ℂ) hS_raw).congr' (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [show (-1 : ℂ) * z = -z by ring]; simp only [jet4Poly, smul_smul]
      norm_num) Filter.EventuallyEq.rfl
  have hrem_zero : (fun z : ℂ ↦ (z ^ 4) •
      (1 * C₄ + X₁ * (-D₃) + ((1 / 2 : ℂ) • X₁ ^ 2) * ((1 / 2 : ℂ) • X₁ ^ 2) +
        D₃ * (-X₁) + C₄ * 1)) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
    refine (jet4_mul hS_raw hS_neg).neg_left.congr' (Filter.Eventually.of_forall fun z ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp only; rw [strangScheme_complexStepOp_mul_neg]
    simp only [jet4Poly, one_mul, mul_one, mul_neg]
    have h1 : -X₁ + X₁ = 0 := neg_add_cancel X₁
    have h2 : (1 / 2 : ℂ) • X₁ ^ 2 + -(X₁ * X₁) + (1 / 2 : ℂ) • X₁ ^ 2 = 0 := by rw [sq]; module
    have h3 : -D₃ + X₁ * ((1 / 2 : ℂ) • X₁ ^ 2) + -((1 / 2 : ℂ) • X₁ ^ 2 * X₁) + D₃ = 0 := by
      simp only [sq, smul_mul_assoc, mul_smul_comm, mul_assoc]; abel
    rw [h1, h2, h3]; simp only [smul_zero, add_zero]; abel
  have heq0 := eq_zero_of_zpow_four_smul_isBigO_five hrem_zero
  have hC₄ : C₄ = (1 / 24 : ℂ) • X₁ ^ 4 + (1 / 2 : ℂ) • (X₁ * X₃ + X₃ * X₁) := by
    have htwo : (2 : ℂ) • C₄ = X₁ * D₃ + D₃ * X₁ - (1 / 4 : ℂ) • X₁ ^ 4 := by
      have h4pow : ((1 / 2 : ℂ) • X₁ ^ 2) * ((1 / 2 : ℂ) • X₁ ^ 2) = (1 / 4 : ℂ) • X₁ ^ 4 := by
        rw [smul_mul_smul_comm, ← pow_add]; norm_num
      have hlin : C₄ + C₄ + (-(X₁ * D₃) - D₃ * X₁ + (1 / 4 : ℂ) • X₁ ^ 4) = 0 := by
        rw [← h4pow]; convert heq0 using 1; simp only [one_mul, mul_one, mul_neg]; abel
      rw [two_smul]; exact eq_of_sub_eq_zero (by rw [← hlin]; abel)
    have hhalf := congr_arg (fun Y : 𝔸 ↦ (1 / 2 : ℂ) • Y) htwo
    rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, hD₃,
      show X₁ * ((1 / 6 : ℂ) • X₁ ^ 3 + X₃) = (1 / 6 : ℂ) • X₁ ^ 4 + X₁ * X₃ by
        rw [mul_add, mul_smul_comm, ← pow_succ'],
      show ((1 / 6 : ℂ) • X₁ ^ 3 + X₃) * X₁ = (1 / 6 : ℂ) • X₁ ^ 4 + X₃ * X₁ by
        rw [add_mul, smul_mul_assoc, ← pow_succ]] at hhalf
    rw [hhalf]; module
  exact jet4_congr hS_raw rfl rfl rfl hD₃ hC₄

/-- The $2$-stage Strang splitting scheme achieves classical nonstiff order two in any complete
normed $\mathbb{C}$-algebra. -/
theorem strangScheme_hasClassicalOrderOn (A B : 𝔸) :
    strangScheme.HasClassicalOrderOn A B 2 := by
  set X₁ := A + B; set X₃ := strangJet3Err A B
  have hE : (fun z : ℂ ↦ exactComplexStepOp A B z -
      jet4Poly 1 X₁ ((1 / 2 : ℂ) • X₁ ^ 2) ((1 / 6 : ℂ) • X₁ ^ 3) ((1 / 24 : ℂ) • X₁ ^ 4) z)
      =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
    simpa [exactComplexStepOp_def, X₁] using exp_smul_sub_jet4_isBigO (A + B)
  refine hasClassicalOrderOn_two_of_jet4 strangScheme A B X₃
    ((1 / 2 : ℂ) • (X₁ * X₃ + X₃ * X₁)) ?_
  exact (jet4_sub (strangScheme_jet4 A B) hE).congr'
    (Filter.Eventually.of_forall fun z ↦ by simp [jet4Poly, X₁, X₃]) Filter.EventuallyEq.rfl

private lemma strang_double_comp_jet4 (A B : 𝔸) (α₁ α₂ : ℂ) :
    let X₁ := A + B
    let X₃ := strangJet3Err A B
    let s₁₂ := α₁ + α₂
    (fun z : ℂ ↦
      strangScheme.complexStepOp A B (α₂ * z) * strangScheme.complexStepOp A B (α₁ * z) -
        jet4Poly 1 (s₁₂ • X₁) ((s₁₂ ^ 2 / 2) • X₁ ^ 2)
          ((s₁₂ ^ 3 / 6) • X₁ ^ 3 + (α₁ ^ 3 + α₂ ^ 3) • X₃)
          ((s₁₂ ^ 4 / 24) • X₁ ^ 4 +
            ((α₁ ^ 4 + 2 * α₂ * α₁ ^ 3 + α₂ ^ 4) / 2) • (X₁ * X₃) +
            ((α₁ ^ 4 + 2 * α₁ * α₂ ^ 3 + α₂ ^ 4) / 2) • (X₃ * X₁)) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
  dsimp only; set X₁ := A + B; set X₃ := strangJet3Err A B
  have hmul := jet4_mul (jet4_comp_mul α₂ (strangScheme_jet4 A B))
    (jet4_comp_mul α₁ (strangScheme_jet4 A B))
  have h12 : X₁ * X₁ ^ 2 = X₁ ^ 3 := by rw [← pow_succ']
  have h21 : X₁ ^ 2 * X₁ = X₁ ^ 3 := by rw [← pow_succ]
  have hL4 : X₁ * ((1 / 6 : ℂ) • X₁ ^ 3 + X₃) = (1 / 6 : ℂ) • X₁ ^ 4 + X₁ * X₃ := by
    rw [mul_add, mul_smul_comm, ← pow_succ']
  have hR4 : ((1 / 6 : ℂ) • X₁ ^ 3 + X₃) * X₁ = (1 / 6 : ℂ) • X₁ ^ 4 + X₃ * X₁ := by
    rw [add_mul, smul_mul_assoc, ← pow_succ]
  have h22 : X₁ ^ 2 * X₁ ^ 2 = X₁ ^ 4 := by rw [← pow_add]
  refine jet4_congr hmul (one_mul 1) ?_ ?_ ?_ ?_
  · simp only [one_mul, mul_one]; module
  · simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]; module
  · simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
    change _ + _ • (X₁ * X₁ ^ 2) + _ • (X₁ ^ 2 * X₁) + _ = _
    rw [h12, h21]; module
  · simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [show (A + B) * ((1 / 6 : ℂ) • (A + B) ^ 3 + strangJet3Err A B) =
        X₁ * ((1 / 6 : ℂ) • X₁ ^ 3 + X₃) from rfl,
      show ((1 / 6 : ℂ) • (A + B) ^ 3 + strangJet3Err A B) * (A + B) =
        ((1 / 6 : ℂ) • X₁ ^ 3 + X₃) * X₁ from rfl,
      show (A + B) ^ 2 * (A + B) ^ 2 = X₁ ^ 2 * X₁ ^ 2 from rfl, hL4, hR4, h22]; module

/-- The $3$-stage Bandrauk–Shen symmetric-conjugate splitting scheme achieves classical nonstiff
order three in any complete normed $\mathbb{C}$-algebra. -/
theorem bandraukShenScheme_hasClassicalOrderOn (A B : 𝔸) :
    bandraukShenScheme.HasClassicalOrderOn A B 3 := by
  set X₁ := A + B; set X₃ := strangJet3Err A B; set α := bandraukShenCoeff
  have hcomp : (fun z : ℂ ↦ bandraukShenScheme.complexStepOp A B z -
      jet4Poly 1 ((α + star α) • X₁) (((α + star α) ^ 2 / 2) • X₁ ^ 2)
        (((α + star α) ^ 3 / 6) • X₁ ^ 3 + (α ^ 3 + (star α) ^ 3) • X₃)
        (((α + star α) ^ 4 / 24) • X₁ ^ 4 +
          ((α ^ 4 + 2 * star α * α ^ 3 + (star α) ^ 4) / 2) • (X₁ * X₃) +
          ((α ^ 4 + 2 * α * (star α) ^ 3 + (star α) ^ 4) / 2) • (X₃ * X₁)) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
    simpa only [bandraukShenScheme_complexStepOp_eq_strang_comp] using
      strang_double_comp_jet4 A B α (star α)
  have hS := jet4_congr hcomp rfl (by rw [bandraukShenCoeff_add_star, one_smul])
    (by rw [bandraukShenCoeff_add_star, one_pow]) (by rw [bandraukShenCoeff_add_star,
      bandraukShenCoeff_pow_three_add_star_pow_three, one_pow, zero_smul, add_zero])
    (by rw [bandraukShenCoeff_add_star, one_pow])
  have hE : (fun z : ℂ ↦ exactComplexStepOp A B z -
      jet4Poly 1 X₁ ((1 / 2 : ℂ) • X₁ ^ 2) ((1 / 6 : ℂ) • X₁ ^ 3) ((1 / 24 : ℂ) • X₁ ^ 4) z)
      =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
    simpa [exactComplexStepOp_def, X₁] using exp_smul_sub_jet4_isBigO (A + B)
  refine hasClassicalOrderOn_three_of_jet4 bandraukShenScheme A B
    (((α ^ 4 + 2 * star α * α ^ 3 + (star α) ^ 4) / 2) • (X₁ * X₃) +
      ((α ^ 4 + 2 * α * (star α) ^ 3 + (star α) ^ 4) / 2) • (X₃ * X₁)) ?_
  refine (jet4_sub hS hE).congr' (Filter.Eventually.of_forall fun z ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only; simp only [jet4Poly, sub_self, zero_add]; congr 2; module

end ClassicalOrders

/-! ### 3. Triple-Jump Strang Composition and Fourth-Order Algebraic Characterization -/

/-- Four-stage splitting scheme obtained by the triple-jump composition
$\mathcal{S}_{\alpha_3 h}^{\mathrm{Strang}} \circ \mathcal{S}_{\alpha_2 h}^{\mathrm{Strang}} \circ
\mathcal{S}_{\alpha_1 h}^{\mathrm{Strang}}$ with merged adjacent $B$-exponentials. -/
noncomputable def tripleJumpStrangScheme (α₁ α₂ α₃ : ℂ) : SplittingScheme 4 :=
  ⟨![0, α₁, α₂, α₃], ![α₁ / 2, (α₁ + α₂) / 2, (α₂ + α₃) / 2, α₃ / 2]⟩

lemma tripleJumpStrangScheme_def (α₁ α₂ α₃ : ℂ) :
    tripleJumpStrangScheme α₁ α₂ α₃ =
      ⟨![0, α₁, α₂, α₃], ![α₁ / 2, (α₁ + α₂) / 2, (α₂ + α₃) / 2, α₃ / 2]⟩ := rfl

@[simp, grind =] lemma tripleJumpStrangScheme_a_zero (α₁ α₂ α₃ : ℂ) :
    (tripleJumpStrangScheme α₁ α₂ α₃).a 0 = 0 := rfl
@[simp, grind =] lemma tripleJumpStrangScheme_a_one (α₁ α₂ α₃ : ℂ) :
    (tripleJumpStrangScheme α₁ α₂ α₃).a 1 = α₁ := rfl
@[simp, grind =] lemma tripleJumpStrangScheme_a_two (α₁ α₂ α₃ : ℂ) :
    (tripleJumpStrangScheme α₁ α₂ α₃).a 2 = α₂ := rfl
@[simp, grind =] lemma tripleJumpStrangScheme_a_three (α₁ α₂ α₃ : ℂ) :
    (tripleJumpStrangScheme α₁ α₂ α₃).a 3 = α₃ := rfl
@[simp, grind =] lemma tripleJumpStrangScheme_b_zero (α₁ α₂ α₃ : ℂ) :
    (tripleJumpStrangScheme α₁ α₂ α₃).b 0 = α₁ / 2 := rfl
@[simp, grind =] lemma tripleJumpStrangScheme_b_one (α₁ α₂ α₃ : ℂ) :
    (tripleJumpStrangScheme α₁ α₂ α₃).b 1 = (α₁ + α₂) / 2 := rfl
@[simp, grind =] lemma tripleJumpStrangScheme_b_two (α₁ α₂ α₃ : ℂ) :
    (tripleJumpStrangScheme α₁ α₂ α₃).b 2 = (α₂ + α₃) / 2 := rfl
@[simp, grind =] lemma tripleJumpStrangScheme_b_three (α₁ α₂ α₃ : ℂ) :
    (tripleJumpStrangScheme α₁ α₂ α₃).b 3 = α₃ / 2 := rfl

/-- The triple-jump Strang scheme is consistent iff $\alpha_1 + \alpha_2 + \alpha_3 = 1$. -/
theorem tripleJumpStrangScheme_isConsistent_iff (α₁ α₂ α₃ : ℂ) :
    (tripleJumpStrangScheme α₁ α₂ α₃).IsConsistent ↔ α₁ + α₂ + α₃ = 1 := by
  rw [SplittingScheme.isConsistent_iff, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [tripleJumpStrangScheme_a_zero, tripleJumpStrangScheme_a_one,
    tripleJumpStrangScheme_a_two, tripleJumpStrangScheme_a_three, tripleJumpStrangScheme_b_zero,
    tripleJumpStrangScheme_b_one, tripleJumpStrangScheme_b_two, tripleJumpStrangScheme_b_three,
    zero_add]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linear_combination h⟩⟩

/-- When $\alpha_3 = \alpha_1$, the triple-jump Strang scheme is palindromically symmetric. -/
theorem tripleJumpStrangScheme_isSymmetric_of_eq {α₁ α₂ α₃ : ℂ} (h : α₃ = α₁) :
    (tripleJumpStrangScheme α₁ α₂ α₃).IsSymmetric := by
  refine ⟨by decide, fun _ ↦ rfl, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j
    · simp at hj
    · simpa using h
    · rfl
    · simpa using h.symm
  · fin_cases j <;> simp [h, add_comm]

/-- When $\alpha_3 = \overline{\alpha_1}$ and $\mathrm{Im}(\alpha_2) = 0$, the triple-jump Strang
scheme is symmetric-conjugate. -/
theorem tripleJumpStrangScheme_isSymmetricConjugate_of_conj {α₁ α₂ α₃ : ℂ} (h₃ : α₃ = star α₁)
    (h₂ : α₂.im = 0) : (tripleJumpStrangScheme α₁ α₂ α₃).IsSymmetricConjugate := by
  have hstar₂ : star α₂ = α₂ := Complex.conj_eq_iff_im.mpr h₂
  refine ⟨by decide, fun _ ↦ rfl, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j
    · simp at hj
    · simpa using h₃
    · simpa using hstar₂.symm
    · simp [h₃]
  · fin_cases j <;> simp [h₃, hstar₂, add_comm]

/-- Triple-jump composition identity: in any complete normed $\mathbb{C}$-algebra, the complex-time
step operator of `tripleJumpStrangScheme α₁ α₂ α₃` equals the composition of three Strang steps
with step sizes $\alpha_3 z$, $\alpha_2 z$, and $\alpha_1 z$. -/
theorem tripleJumpStrangScheme_complexStepOp_eq_strang_comp {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (α₁ α₂ α₃ : ℂ) (A B : 𝔸) (z : ℂ) :
    (tripleJumpStrangScheme α₁ α₂ α₃).complexStepOp A B z =
      strangScheme.complexStepOp A B (α₃ * z) * strangScheme.complexStepOp A B (α₂ * z) *
        strangScheme.complexStepOp A B (α₁ * z) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  rw [SplittingScheme.complexStepOp_four, strangScheme_complexStepOp, strangScheme_complexStepOp,
    strangScheme_complexStepOp]
  simp only [tripleJumpStrangScheme_a_zero, tripleJumpStrangScheme_a_one,
    tripleJumpStrangScheme_a_two, tripleJumpStrangScheme_a_three, tripleJumpStrangScheme_b_zero,
    tripleJumpStrangScheme_b_one, tripleJumpStrangScheme_b_two, tripleJumpStrangScheme_b_three,
    zero_mul, zero_smul, NormedSpace.exp_zero, mul_one]
  have hmerge : ∀ u v : ℂ, NormedSpace.exp ((u * z / 2) • B) * NormedSpace.exp ((v * z / 2) • B) =
      NormedSpace.exp (((v + u) / 2 * z) • B) := fun u v ↦ by
    have hcomm : Commute ((u * z / 2) • B) ((v * z / 2) • B) :=
      ((Commute.refl B).smul_left _).smul_right _
    rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]; congr 2; ring
  rw [show α₃ / 2 * z = α₃ * z / 2 by ring, show α₁ / 2 * z = α₁ * z / 2 by ring,
    ← hmerge α₃ α₂, ← hmerge α₂ α₁]
  simp only [mul_assoc]

/-- Real-step specialization of the triple-jump Strang composition identity. -/
theorem tripleJumpStrangScheme_stepOp_eq_strang_comp {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (α₁ α₂ α₃ : ℂ) (A B : 𝔸) (h : ℝ) :
    (tripleJumpStrangScheme α₁ α₂ α₃).stepOp A B h =
      strangScheme.complexStepOp A B (α₃ * (h : ℂ)) *
        strangScheme.complexStepOp A B (α₂ * (h : ℂ)) *
        strangScheme.complexStepOp A B (α₁ * (h : ℂ)) :=
  tripleJumpStrangScheme_complexStepOp_eq_strang_comp α₁ α₂ α₃ A B (h : ℂ)

/-- Algebraic fourth-order commutator coefficient multiplying $[A + B, X_3]$ in the degree-four
local error expansion of `tripleJumpStrangScheme α₁ α₂ α₃`. -/
noncomputable def tripleJumpOrderFourCoeff (α₁ α₂ α₃ : ℂ) : ℂ :=
  ((α₂ * α₁ ^ 3 - α₁ * α₂ ^ 3) + α₃ * (α₁ ^ 3 + α₂ ^ 3) - (α₁ + α₂) * α₃ ^ 3) / 2

lemma tripleJumpOrderFourCoeff_def (α₁ α₂ α₃ : ℂ) :
    tripleJumpOrderFourCoeff α₁ α₂ α₃ =
      ((α₂ * α₁ ^ 3 - α₁ * α₂ ^ 3) + α₃ * (α₁ ^ 3 + α₂ ^ 3) - (α₁ + α₂) * α₃ ^ 3) / 2 := rfl

/-- Under $\alpha_1 + \alpha_2 + \alpha_3 = 1$ and $\alpha_1^3 + \alpha_2^3 + \alpha_3^3 = 0$, the
shifted factors satisfy $3 (1 - \alpha_1) (1 - \alpha_2) (1 - \alpha_3) = 1$. -/
theorem tripleJump_prod_one_sub_eq {α₁ α₂ α₃ : ℂ} (hsum : α₁ + α₂ + α₃ = 1)
    (hcub : α₁ ^ 3 + α₂ ^ 3 + α₃ ^ 3 = 0) :
    3 * (1 - α₁) * (1 - α₂) * (1 - α₃) = 1 := by
  have h₃ : α₃ = 1 - α₁ - α₂ := by linear_combination hsum
  have hcub' : α₁ ^ 3 + α₂ ^ 3 + (1 - α₁ - α₂) ^ 3 = 0 := by rwa [← h₃]
  rw [h₃]; linear_combination -hcub'

/-- Under $\alpha_1 + \alpha_2 + \alpha_3 = 1$ and $\alpha_1^3 + \alpha_2^3 + \alpha_3^3 = 0$, the
factor $1 - \alpha_2$ is nonzero. -/
theorem tripleJump_one_sub_mid_ne_zero {α₁ α₂ α₃ : ℂ} (hsum : α₁ + α₂ + α₃ = 1)
    (hcub : α₁ ^ 3 + α₂ ^ 3 + α₃ ^ 3 = 0) : 1 - α₂ ≠ 0 := by
  intro hzero; have hprod := tripleJump_prod_one_sub_eq hsum hcub
  rw [hzero, mul_zero, zero_mul] at hprod; exact zero_ne_one hprod

/-- Exact polynomial factorization of `tripleJumpOrderFourCoeff` on the curve
$\alpha_1 + \alpha_2 + \alpha_3 = 1$, $\alpha_1^3 + \alpha_2^3 + \alpha_3^3 = 0$:
$6 (1 - \alpha_2) \kappa(\alpha_1, \alpha_2, \alpha_3) = (\alpha_3 - \alpha_1) (2 \alpha_2 - 1)$. -/
theorem tripleJumpOrderFourCoeff_factor {α₁ α₂ α₃ : ℂ} (hsum : α₁ + α₂ + α₃ = 1)
    (hcub : α₁ ^ 3 + α₂ ^ 3 + α₃ ^ 3 = 0) :
    6 * (1 - α₂) * tripleJumpOrderFourCoeff α₁ α₂ α₃ = (α₃ - α₁) * (2 * α₂ - 1) := by
  rw [tripleJumpOrderFourCoeff_def]
  have h₃ : α₃ = 1 - α₁ - α₂ := by linear_combination hsum
  have hcub' : α₁ ^ 3 + α₂ ^ 3 + (1 - α₁ - α₂) ^ 3 = 0 := by rwa [← h₃]
  rw [h₃]; linear_combination (1 - 2 * α₁ - α₂) * (1 - 2 * α₂) * hcub'

/-- Under $\alpha_1 + \alpha_2 + \alpha_3 = 1$ and $\alpha_1^3 + \alpha_2^3 + \alpha_3^3 = 0$, the
fourth-order error coefficient vanishes if and only if $\alpha_3 = \alpha_1$ or
$\alpha_2 = 1 / 2$. -/
theorem tripleJumpOrderFourCoeff_eq_zero_iff {α₁ α₂ α₃ : ℂ} (hsum : α₁ + α₂ + α₃ = 1)
    (hcub : α₁ ^ 3 + α₂ ^ 3 + α₃ ^ 3 = 0) :
    tripleJumpOrderFourCoeff α₁ α₂ α₃ = 0 ↔ α₃ = α₁ ∨ α₂ = 1 / 2 := by
  have hne : 6 * (1 - α₂) ≠ 0 :=
    mul_ne_zero (by norm_num) (tripleJump_one_sub_mid_ne_zero hsum hcub)
  calc tripleJumpOrderFourCoeff α₁ α₂ α₃ = 0
      ↔ 6 * (1 - α₂) * tripleJumpOrderFourCoeff α₁ α₂ α₃ = 0 :=
        ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hne⟩
    _ ↔ (α₃ - α₁) * (2 * α₂ - 1) = 0 := by rw [tripleJumpOrderFourCoeff_factor hsum hcub]
    _ ↔ α₃ - α₁ = 0 ∨ 2 * α₂ - 1 = 0 := mul_eq_zero
    _ ↔ α₃ = α₁ ∨ α₂ = 1 / 2 := by
        refine or_congr sub_eq_zero ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num⟩
        linear_combination (1 / 2 : ℂ) * h

section TripleJumpOrderProofs
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

private lemma tripleJumpStrangScheme_error_jet4 {α₁ α₂ α₃ : ℂ}
    (hsum : α₁ + α₂ + α₃ = 1) (hcub : α₁ ^ 3 + α₂ ^ 3 + α₃ ^ 3 = 0) (A B : 𝔸) :
    let X₁ := A + B
    let X₃ := strangJet3Err A B
    (fun z : ℂ ↦
      ((tripleJumpStrangScheme α₁ α₂ α₃).complexStepOp A B z - exactComplexStepOp A B z) -
        jet4Poly 0 0 0 0
          (tripleJumpOrderFourCoeff α₁ α₂ α₃ • (X₁ * X₃ - X₃ * X₁)) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
  dsimp only; set X₁ := A + B; set X₃ := strangJet3Err A B
  have h312_raw := jet4_mul (jet4_comp_mul α₃ (strangScheme_jet4 A B))
    (strang_double_comp_jet4 A B α₁ α₂)
  have h312_eq : (fun z : ℂ ↦ (tripleJumpStrangScheme α₁ α₂ α₃).complexStepOp A B z -
      jet4Poly (1 * 1)
        (1 * ((α₁ + α₂) • X₁) + α₃ • X₁ * 1)
        (1 * (((α₁ + α₂) ^ 2 / 2) • X₁ ^ 2) + α₃ • X₁ * ((α₁ + α₂) • X₁) +
          (α₃ ^ 2 • ((1 / 2 : ℂ) • X₁ ^ 2)) * 1)
        (1 * (((α₁ + α₂) ^ 3 / 6) • X₁ ^ 3 + (α₁ ^ 3 + α₂ ^ 3) • X₃) +
          α₃ • X₁ * (((α₁ + α₂) ^ 2 / 2) • X₁ ^ 2) +
          (α₃ ^ 2 • ((1 / 2 : ℂ) • X₁ ^ 2)) * ((α₁ + α₂) • X₁) +
          (α₃ ^ 3 • ((1 / 6 : ℂ) • X₁ ^ 3 + X₃)) * 1)
        (1 * (((α₁ + α₂) ^ 4 / 24) • X₁ ^ 4 +
            ((α₁ ^ 4 + 2 * α₂ * α₁ ^ 3 + α₂ ^ 4) / 2) • (X₁ * X₃) +
            ((α₁ ^ 4 + 2 * α₁ * α₂ ^ 3 + α₂ ^ 4) / 2) • (X₃ * X₁)) +
          α₃ • X₁ * (((α₁ + α₂) ^ 3 / 6) • X₁ ^ 3 + (α₁ ^ 3 + α₂ ^ 3) • X₃) +
          (α₃ ^ 2 • ((1 / 2 : ℂ) • X₁ ^ 2)) * (((α₁ + α₂) ^ 2 / 2) • X₁ ^ 2) +
          (α₃ ^ 3 • ((1 / 6 : ℂ) • X₁ ^ 3 + X₃)) * ((α₁ + α₂) • X₁) +
          (α₃ ^ 4 • ((1 / 24 : ℂ) • X₁ ^ 4 + (1 / 2 : ℂ) • (X₁ * X₃ + X₃ * X₁))) * 1) z)
      =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
    simpa only [tripleJumpStrangScheme_complexStepOp_eq_strang_comp, mul_assoc] using h312_raw
  have h12 : X₁ * X₁ ^ 2 = X₁ ^ 3 := by rw [← pow_succ']
  have h21 : X₁ ^ 2 * X₁ = X₁ ^ 3 := by rw [← pow_succ]
  have h13 : X₁ * X₁ ^ 3 = X₁ ^ 4 := by rw [← pow_succ']
  have h31 : X₁ ^ 3 * X₁ = X₁ ^ 4 := by rw [← pow_succ]
  have h22 : X₁ ^ 2 * X₁ ^ 2 = X₁ ^ 4 := by rw [← pow_add]
  have hS : (fun z : ℂ ↦ (tripleJumpStrangScheme α₁ α₂ α₃).complexStepOp A B z -
      jet4Poly 1 X₁ ((1 / 2 : ℂ) • X₁ ^ 2) ((1 / 6 : ℂ) • X₁ ^ 3)
        ((1 / 24 : ℂ) • X₁ ^ 4 +
          tripleJumpOrderFourCoeff α₁ α₂ α₃ • (X₁ * X₃ - X₃ * X₁)) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
    refine jet4_congr h312_eq (one_mul 1) ?_ ?_ ?_ ?_
    · simp only [one_mul, mul_one]; rw [← add_smul, hsum, one_smul]
    · simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]
      have hs2 : (α₁ + α₂) ^ 2 / 2 + (α₁ + α₂) * α₃ + α₃ ^ 2 * (1 / 2) = 1 / 2 := by
        linear_combination ((α₁ + α₂ + α₃ + 1) / 2) * hsum
      rw [← add_smul, ← add_smul, hs2]
    · simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      rw [h12, h21]
      have hs3 : (α₁ + α₂) ^ 3 / 6 + (α₁ + α₂) ^ 2 / 2 * α₃ +
          (α₁ + α₂) * (α₃ ^ 2 * (1 / 2)) + α₃ ^ 3 * (1 / 6) = 1 / 6 := by
        linear_combination (((α₁ + α₂ + α₃) ^ 2 + (α₁ + α₂ + α₃) + 1) / 6) * hsum
      have hcomb : ((α₁ + α₂) ^ 3 / 6) • X₁ ^ 3 + (α₁ ^ 3 + α₂ ^ 3) • X₃ +
          ((α₁ + α₂) ^ 2 / 2 * α₃) • X₁ ^ 3 + ((α₁ + α₂) * (α₃ ^ 2 * (1 / 2))) • X₁ ^ 3 +
          ((α₃ ^ 3 * (1 / 6)) • X₁ ^ 3 + α₃ ^ 3 • X₃) =
          ((α₁ + α₂) ^ 3 / 6 + (α₁ + α₂) ^ 2 / 2 * α₃ + (α₁ + α₂) * (α₃ ^ 2 * (1 / 2)) +
            α₃ ^ 3 * (1 / 6)) • X₁ ^ 3 + (α₁ ^ 3 + α₂ ^ 3 + α₃ ^ 3) • X₃ := by module
      rw [hcomb, hs3, hcub, zero_smul, add_zero]
    · simp only [one_mul, mul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [h13, h31, h22]
      have hs4 : (α₁ + α₂) ^ 4 / 24 + α₃ * ((α₁ + α₂) ^ 3 / 6) +
          (α₁ + α₂) ^ 2 / 2 * (α₃ ^ 2 * (1 / 2)) + (α₁ * α₃ ^ 3 + α₂ * α₃ ^ 3) * (1 / 6) +
          α₃ ^ 4 * (1 / 24) = 1 / 24 := by
        linear_combination (((α₁ + α₂ + α₃) ^ 3 + (α₁ + α₂ + α₃) ^ 2 +
          (α₁ + α₂ + α₃) + 1) / 24) * hsum
      have hkL : (α₁ ^ 4 + 2 * α₂ * α₁ ^ 3 + α₂ ^ 4) / 2 + α₃ * (α₁ ^ 3 + α₂ ^ 3) +
          α₃ ^ 4 * (1 / 2) = tripleJumpOrderFourCoeff α₁ α₂ α₃ := by
        rw [tripleJumpOrderFourCoeff_def]; linear_combination ((α₁ + α₂ + α₃) / 2) * hcub
      have hkR : (α₁ ^ 4 + 2 * α₁ * α₂ ^ 3 + α₂ ^ 4) / 2 + (α₁ * α₃ ^ 3 + α₂ * α₃ ^ 3) +
          α₃ ^ 4 * (1 / 2) = -tripleJumpOrderFourCoeff α₁ α₂ α₃ := by
        rw [tripleJumpOrderFourCoeff_def]; linear_combination ((α₁ + α₂ + α₃) / 2) * hcub
      have hcomb : ((α₁ + α₂) ^ 4 / 24) • X₁ ^ 4 +
          ((α₁ ^ 4 + 2 * α₂ * α₁ ^ 3 + α₂ ^ 4) / 2) • (X₁ * X₃) +
          ((α₁ ^ 4 + 2 * α₁ * α₂ ^ 3 + α₂ ^ 4) / 2) • (X₃ * X₁) +
          (((α₁ + α₂) ^ 3 / 6 * α₃) • X₁ ^ 4 + (α₁ ^ 3 * α₃ + α₂ ^ 3 * α₃) • (X₁ * X₃)) +
          ((α₁ + α₂) ^ 2 / 2 * (α₃ ^ 2 * (1 / 2))) • X₁ ^ 4 +
          (α₁ * α₃ ^ 3 + α₂ * α₃ ^ 3) • ((1 / 6 : ℂ) • X₁ ^ 4 + X₃ * X₁) +
          α₃ ^ 4 • ((1 / 24 : ℂ) • X₁ ^ 4 + (1 / 2 : ℂ) • (X₁ * X₃ + X₃ * X₁)) =
          ((α₁ + α₂) ^ 4 / 24 + α₃ * ((α₁ + α₂) ^ 3 / 6) +
            (α₁ + α₂) ^ 2 / 2 * (α₃ ^ 2 * (1 / 2)) + (α₁ * α₃ ^ 3 + α₂ * α₃ ^ 3) * (1 / 6) +
            α₃ ^ 4 * (1 / 24)) • X₁ ^ 4 +
          ((α₁ ^ 4 + 2 * α₂ * α₁ ^ 3 + α₂ ^ 4) / 2 + α₃ * (α₁ ^ 3 + α₂ ^ 3) +
            α₃ ^ 4 * (1 / 2)) • (X₁ * X₃) +
          ((α₁ ^ 4 + 2 * α₁ * α₂ ^ 3 + α₂ ^ 4) / 2 + (α₁ * α₃ ^ 3 + α₂ * α₃ ^ 3) +
            α₃ ^ 4 * (1 / 2)) • (X₃ * X₁) := by
        simp only [smul_add, smul_smul]; module
      rw [hcomb, hs4, hkL, hkR]; module
  have hE : (fun z : ℂ ↦ exactComplexStepOp A B z -
      jet4Poly 1 X₁ ((1 / 2 : ℂ) • X₁ ^ 2) ((1 / 6 : ℂ) • X₁ ^ 3) ((1 / 24 : ℂ) • X₁ ^ 4) z)
      =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
    simpa [exactComplexStepOp_def, X₁] using exp_smul_sub_jet4_isBigO (A + B)
  refine (jet4_sub hS hE).congr' (Filter.Eventually.of_forall fun z ↦ ?_) Filter.EventuallyEq.rfl
  simp [jet4Poly]

/-- Whenever $\alpha_1 + \alpha_2 + \alpha_3 = 1$ and $\alpha_1^3 + \alpha_2^3 + \alpha_3^3 = 0$,
`tripleJumpStrangScheme α₁ α₂ α₃` achieves classical nonstiff order at least three in any complete
normed $\mathbb{C}$-algebra. -/
theorem tripleJumpStrangScheme_hasClassicalOrderOn_three {α₁ α₂ α₃ : ℂ}
    (hsum : α₁ + α₂ + α₃ = 1) (hcub : α₁ ^ 3 + α₂ ^ 3 + α₃ ^ 3 = 0) (A B : 𝔸) :
    (tripleJumpStrangScheme α₁ α₂ α₃).HasClassicalOrderOn A B 3 :=
  hasClassicalOrderOn_three_of_jet4 (tripleJumpStrangScheme α₁ α₂ α₃) A B _
    (tripleJumpStrangScheme_error_jet4 hsum hcub A B)

/-- Whenever $\alpha_1 + \alpha_2 + \alpha_3 = 1$, $\alpha_1^3 + \alpha_2^3 + \alpha_3^3 = 0$, and
either $\alpha_3 = \alpha_1$ or $\alpha_2 = 1 / 2$, `tripleJumpStrangScheme α₁ α₂ α₃` achieves
classical nonstiff order four in any complete normed $\mathbb{C}$-algebra. -/
theorem tripleJumpStrangScheme_hasClassicalOrderOn_four {α₁ α₂ α₃ : ℂ}
    (hsum : α₁ + α₂ + α₃ = 1) (hcub : α₁ ^ 3 + α₂ ^ 3 + α₃ ^ 3 = 0)
    (hfour : α₃ = α₁ ∨ α₂ = 1 / 2) (A B : 𝔸) :
    (tripleJumpStrangScheme α₁ α₂ α₃).HasClassicalOrderOn A B 4 := by
  have hk0 : tripleJumpOrderFourCoeff α₁ α₂ α₃ = 0 :=
    (tripleJumpOrderFourCoeff_eq_zero_iff hsum hcub).mpr hfour
  exact hasClassicalOrderOn_four_of_jet4 _ A B ((tripleJumpStrangScheme_error_jet4 hsum hcub A
    B).congr' (Filter.Eventually.of_forall fun z ↦ by simp [hk0, jet4Poly])
    Filter.EventuallyEq.rfl)

end TripleJumpOrderProofs

/-! ### 4. Counterexample to Order Four Under Only $\sum \alpha_j = 1$ and $\sum \alpha_j^3 = 0$ -/

/-- First jump weight $\alpha_1 = \frac{1}{3} - \frac{\mathrm{i}\sqrt{2}}{6}$ on the curve
$\sum_{j=1}^3 \alpha_j = 1$, $\sum_{j=1}^3 \alpha_j^3 = 0$. -/
noncomputable def tripleJumpCounterexampleAlpha1 : ℂ :=
  1 / 3 - Complex.I * (Real.sqrt 2 : ℂ) / 6

lemma tripleJumpCounterexampleAlpha1_def :
    tripleJumpCounterexampleAlpha1 = 1 / 3 - Complex.I * (Real.sqrt 2 : ℂ) / 6 := rfl

/-- Second jump weight $\alpha_2 = \frac{1}{3}$ on the curve $\sum_{j=1}^3 \alpha_j = 1$,
$\sum_{j=1}^3 \alpha_j^3 = 0$. -/
noncomputable def tripleJumpCounterexampleAlpha2 : ℂ := 1 / 3

lemma tripleJumpCounterexampleAlpha2_def : tripleJumpCounterexampleAlpha2 = 1 / 3 := rfl

/-- Third jump weight $\alpha_3 = \frac{1}{3} + \frac{\mathrm{i}\sqrt{2}}{6} = \overline{\alpha_1}$
on the curve $\sum_{j=1}^3 \alpha_j = 1$, $\sum_{j=1}^3 \alpha_j^3 = 0$. -/
noncomputable def tripleJumpCounterexampleAlpha3 : ℂ :=
  1 / 3 + Complex.I * (Real.sqrt 2 : ℂ) / 6

lemma tripleJumpCounterexampleAlpha3_def :
    tripleJumpCounterexampleAlpha3 = 1 / 3 + Complex.I * (Real.sqrt 2 : ℂ) / 6 := rfl

/-- Symmetric-conjugate positive-real-part 4-stage triple-jump Strang scheme satisfying
$\sum_{j=1}^3 \alpha_j = 1$ and $\sum_{j=1}^3 \alpha_j^3 = 0$ with $\alpha_2 = 1/3 \ne 1/2$ and
$\alpha_3 \ne \alpha_1$. -/
noncomputable def tripleJumpAlphasCounterexampleScheme : SplittingScheme 4 :=
  tripleJumpStrangScheme tripleJumpCounterexampleAlpha1 tripleJumpCounterexampleAlpha2
    tripleJumpCounterexampleAlpha3

lemma tripleJumpAlphasCounterexampleScheme_def :
    tripleJumpAlphasCounterexampleScheme =
      tripleJumpStrangScheme tripleJumpCounterexampleAlpha1 tripleJumpCounterexampleAlpha2
        tripleJumpCounterexampleAlpha3 := rfl

/-- The counterexample triple-jump weights sum to $1$. -/
theorem tripleJumpCounterexampleAlpha_sum :
    tripleJumpCounterexampleAlpha1 + tripleJumpCounterexampleAlpha2 +
      tripleJumpCounterexampleAlpha3 = 1 := by
  rw [tripleJumpCounterexampleAlpha1_def, tripleJumpCounterexampleAlpha2_def,
    tripleJumpCounterexampleAlpha3_def]; ring

/-- The cubes of the counterexample triple-jump weights sum to $0$. -/
theorem tripleJumpCounterexampleAlpha_sum_cubes :
    tripleJumpCounterexampleAlpha1 ^ 3 + tripleJumpCounterexampleAlpha2 ^ 3 +
      tripleJumpCounterexampleAlpha3 ^ 3 = 0 := by
  rw [tripleJumpCounterexampleAlpha1_def, tripleJumpCounterexampleAlpha2_def,
    tripleJumpCounterexampleAlpha3_def]
  set s : ℂ := (Real.sqrt 2 : ℂ)
  have hsq : s ^ 2 = 2 := by
    dsimp [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  calc (1 / 3 - Complex.I * s / 6) ^ 3 + (1 / 3 : ℂ) ^ 3 + (1 / 3 + Complex.I * s / 6) ^ 3
      = 1 / 9 + (1 / 18 : ℂ) * Complex.I ^ 2 * s ^ 2 := by ring
    _ = 1 / 9 + (1 / 18 : ℂ) * (-1) * 2 := by rw [Complex.I_sq, hsq]
    _ = 0 := by norm_num

/-- `tripleJumpAlphasCounterexampleScheme` satisfies the consistency condition. -/
theorem tripleJumpAlphasCounterexampleScheme_isConsistent :
    tripleJumpAlphasCounterexampleScheme.IsConsistent :=
  (tripleJumpStrangScheme_isConsistent_iff _ _ _).mpr tripleJumpCounterexampleAlpha_sum

/-- `tripleJumpAlphasCounterexampleScheme` is symmetric-conjugate. -/
theorem tripleJumpAlphasCounterexampleScheme_isSymmetricConjugate :
    tripleJumpAlphasCounterexampleScheme.IsSymmetricConjugate := by
  rw [tripleJumpAlphasCounterexampleScheme_def]
  refine tripleJumpStrangScheme_isSymmetricConjugate_of_conj ?_ ?_
  · rw [tripleJumpCounterexampleAlpha1_def, tripleJumpCounterexampleAlpha3_def]
    simp [sub_eq_add_neg]; ring
  · rw [tripleJumpCounterexampleAlpha2_def]; simp

/-- `tripleJumpAlphasCounterexampleScheme` has strictly positive real parts on all active stages. -/
theorem tripleJumpAlphasCounterexampleScheme_hasPositiveRealParts :
    tripleJumpAlphasCounterexampleScheme.HasPositiveRealParts := by
  rw [tripleJumpAlphasCounterexampleScheme_def, SplittingScheme.hasPositiveRealParts_iff]
  refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> simp_all [tripleJumpCounterexampleAlpha1_def,
      tripleJumpCounterexampleAlpha2_def, tripleJumpCounterexampleAlpha3_def]
  · fin_cases j <;> simp [tripleJumpCounterexampleAlpha1_def, tripleJumpCounterexampleAlpha2_def,
      tripleJumpCounterexampleAlpha3_def]

/-- `tripleJumpAlphasCounterexampleScheme` has nonnegative real parts on all stages. -/
theorem tripleJumpAlphasCounterexampleScheme_hasNonnegRealParts :
    tripleJumpAlphasCounterexampleScheme.HasNonnegRealParts :=
  tripleJumpAlphasCounterexampleScheme_hasPositiveRealParts.hasNonnegRealParts (fun _ ↦ rfl)

/-- Concrete $2 \times 2$ negative-definite real symmetric matrix $\mathrm{diag}(-1, -2)$ for the
triple-jump order-four counterexample. -/
def tripleJumpCounterexampleMatA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), 0], ![0, -2]]

lemma tripleJumpCounterexampleMatA_def :
    tripleJumpCounterexampleMatA = Matrix.of ![![(-1 : ℝ), 0], ![0, -2]] := rfl

/-- Concrete $2 \times 2$ negative-definite real symmetric matrix $[[-2, 1], [1, -2]]$ for the
triple-jump order-four counterexample. -/
def tripleJumpCounterexampleMatB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-2 : ℝ), 1], ![1, -2]]

lemma tripleJumpCounterexampleMatB_def :
    tripleJumpCounterexampleMatB = Matrix.of ![![(-2 : ℝ), 1], ![1, -2]] := rfl

/-- `tripleJumpCounterexampleMatA` is symmetric. -/
theorem tripleJumpCounterexampleMatA_isSymm : tripleJumpCounterexampleMatA.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `tripleJumpCounterexampleMatB` is symmetric. -/
theorem tripleJumpCounterexampleMatB_isSymm : tripleJumpCounterexampleMatB.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `-tripleJumpCounterexampleMatA` is strictly positive definite on $\mathbb{R}^2$. -/
theorem neg_tripleJumpCounterexampleMatA_posDef : (-tripleJumpCounterexampleMatA).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [tripleJumpCounterexampleMatA_def])
    fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (by ext i; fin_cases i <;> simp [h])
  rw [show star x ⬝ᵥ ((-tripleJumpCounterexampleMatA) *ᵥ x) = (x 0) ^ 2 + 2 * (x 1) ^ 2 by
    simp [tripleJumpCounterexampleMatA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]

/-- `-tripleJumpCounterexampleMatB` is strictly positive definite on $\mathbb{R}^2$. -/
theorem neg_tripleJumpCounterexampleMatB_posDef : (-tripleJumpCounterexampleMatB).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [tripleJumpCounterexampleMatB_def])
    fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (by ext i; fin_cases i <;> simp [h])
  rw [show star x ⬝ᵥ ((-tripleJumpCounterexampleMatB) *ᵥ x) =
      (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 by
    simp [tripleJumpCounterexampleMatB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]

section CounterexampleL2Norm
open scoped Matrix.Norms.L2Operator

/-- Although `tripleJumpAlphasCounterexampleScheme` satisfies $\sum_{j=1}^3 \alpha_j = 1$,
$\sum_{j=1}^3 \alpha_j^3 = 0$, symmetric-conjugacy, and strict real-part positivity, it does not
achieve classical order four on the $2 \times 2$ negative-definite real symmetric matrices
`tripleJumpCounterexampleMatA` and `tripleJumpCounterexampleMatB`. -/
theorem not_tripleJumpAlphasCounterexampleScheme_hasClassicalOrderOn :
    ¬ tripleJumpAlphasCounterexampleScheme.HasClassicalOrderOn
      (tripleJumpCounterexampleMatA.map Complex.ofReal)
      (tripleJumpCounterexampleMatB.map Complex.ofReal) 4 := by
  rw [tripleJumpAlphasCounterexampleScheme_def]
  set Ac := tripleJumpCounterexampleMatA.map Complex.ofReal
  set Bc := tripleJumpCounterexampleMatB.map Complex.ofReal
  set X₁ := Ac + Bc; set X₃ := strangJet3Err Ac Bc
  have hk_ne : tripleJumpOrderFourCoeff tripleJumpCounterexampleAlpha1
      tripleJumpCounterexampleAlpha2 tripleJumpCounterexampleAlpha3 ≠ 0 := by
    rw [ne_eq, tripleJumpOrderFourCoeff_eq_zero_iff tripleJumpCounterexampleAlpha_sum
      tripleJumpCounterexampleAlpha_sum_cubes]
    push Not; refine ⟨?_, by rw [tripleJumpCounterexampleAlpha2_def]; norm_num⟩
    intro h31; have him := congr_arg Complex.im h31
    rw [tripleJumpCounterexampleAlpha1_def, tripleJumpCounterexampleAlpha3_def] at him
    simp only [Complex.add_im, Complex.sub_im, Complex.div_ofNat_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, one_div,
      Complex.inv_im, Complex.im_ofNat, zero_mul, one_mul, zero_add] at him
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hcomm_entry : ((X₁ * X₃ - X₃ * X₁) 0 1) = (1 / 4 : ℂ) := by
    let Y₁ := tripleJumpCounterexampleMatA + tripleJumpCounterexampleMatB
    let Y₃ := (1 / 12 : ℝ) • wordE31.eval tripleJumpCounterexampleMatA
      tripleJumpCounterexampleMatB + (1 / 24 : ℝ) • wordE32.eval tripleJumpCounterexampleMatA
      tripleJumpCounterexampleMatB
    have hcomm_real : (Y₁ * Y₃ - Y₃ * Y₁) 0 1 = (1 / 4 : ℝ) := by
      dsimp only [Y₁, Y₃]
      rw [eval_wordE31, eval_wordE32, tripleJumpCounterexampleMatA_def,
        tripleJumpCounterexampleMatB_def]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      norm_num
    let ψ : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ :=
      RingHom.mapMatrix Complex.ofRealHom
    have hψ_eval : ∀ w : LieBracketWord,
        w.eval Ac Bc = ψ (w.eval tripleJumpCounterexampleMatA tripleJumpCounterexampleMatB) := by
      intro w; induction w with
      | genA => rfl | genB => rfl | bracket _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    have hX : X₁ * X₃ - X₃ * X₁ = ψ (Y₁ * Y₃ - Y₃ * Y₁) := by
      dsimp [X₁, X₃, Y₁, Y₃]; rw [strangJet3Err, hψ_eval wordE31, hψ_eval wordE32]
      have hψA : Ac = ψ tripleJumpCounterexampleMatA := rfl
      have hψB : Bc = ψ tripleJumpCounterexampleMatB := rfl
      rw [hψA, hψB]; simp only [map_sub, map_add, map_mul, show ∀ (c : ℝ) (M : Matrix (Fin 2)
        (Fin 2) ℝ), ψ (c • M) = (c : ℂ) • ψ M from fun c M ↦ by ext i j; simp [ψ]]; norm_num
    rw [hX]; change Complex.ofRealHom ((Y₁ * Y₃ - Y₃ * Y₁) 0 1) = _; rw [hcomm_real]; norm_num
  have hd₄_ne : tripleJumpOrderFourCoeff tripleJumpCounterexampleAlpha1
      tripleJumpCounterexampleAlpha2 tripleJumpCounterexampleAlpha3 • (X₁ * X₃ - X₃ * X₁) ≠ 0 := by
    intro hzero; have hent := congr_fun₂ hzero 0 1
    rw [Matrix.smul_apply, Matrix.zero_apply, hcomm_entry, smul_eq_mul, mul_eq_zero] at hent
    exact hk_ne (hent.resolve_right (by norm_num))
  exact not_hasClassicalOrderOn_four_of_jet4 _ Ac Bc hd₄_ne
    (tripleJumpStrangScheme_error_jet4 tripleJumpCounterexampleAlpha_sum
      tripleJumpCounterexampleAlpha_sum_cubes Ac Bc)

end CounterexampleL2Norm

end Papers.arxiv_2401_04196
