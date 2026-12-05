module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano De Marchi, Giacomo Cappellazzo,
   "Fast-Decaying Polynomial Reproduction", arXiv:2411.14933, https://arxiv.org/abs/2411.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14933.StabilityConvergence

import Mathlib.Analysis.PSeries

/-!
# Algebraic-Decay Polynomial Reproduction and Inverse Multiquadric Profiles

This module formalizes Section 5.3 of Giacomo
Cappellazzo and Stefano De Marchi, *Fast-Decaying Polynomial Reproduction* (`arXiv:2411.14933`),
analyzing degenerate basis functions with algebraic decay $\varphi(r) \le C_{\mathrm{alg}} r^{-k}$
and possible singularity at the origin:

1. **Algebraic decay profiles & Light–Cheney weighted boundedness**: the algebraic decay predicate
   `HasAlgebraicDecay`, $p$-series summability of the annulus-shell series
   $\sum_{n=0}^\infty \frac{(n + 2)^{d + \ell - 1}}{(n + 1)^k}$ whenever $k > d + \ell + 1$
   (equivalently $d + \ell - k < -1$), and the Light–Cheney weighted supremum bound
   $\sup_{x \in (1, \infty)} |\varphi(x)| (1 + x)^{d + m + 1 + \lambda} < \infty$ for some
   $\lambda \in (0, 1)$.
2. **Stability & $O(h_{X,\Omega}^{m+1})$ convergence under algebraic decay**: explicit stability
   constant $K_{\mathrm{alg}}$ separating the inner shell $E_0$ from outer shells $E_n$
   ($n \ge 1$), weighted moment bound $\sum_{x_j \in X} \|x - x_j\|_2^\ell |v(x_j)| \le
   K_{\mathrm{alg}} q_X^\ell$, Lebesgue stability, and $O(h_{X,\Omega}^{m+1})$ uniform
   convergence in `Shepard.supNormOn Ω` on quasi-uniform node sets whenever $k > d + m + 2$.
3. **Inverse multiquadric (IMQ) kernels**: the profile $\varphi(r) = (c^2 + r^2)^\beta$
   ($c > 0$, $\beta < 0$), uniform boundedness $\varphi(r) \le c^{2\beta}$ at the origin, and the
   algebraic decay bound $(c^2 + r^2)^\beta \le (M r^2)^\beta = M^\beta / r^{-2\beta}$ for
   $M \in (0, 1)$ and $r > 0$.

## Main declarations

* `HasAlgebraicDecay`, `hasAlgebraicDecay_def`, `hasAlgebraicDecay_iff`,
  `summable_annulus_rpow_of_gt_add_one`, `lightCheney_bddAbove_of_hasAlgebraicDecay`: algebraic
  decay predicate, annulus $p$-series summability, and Light–Cheney decay characterization.
* `algebraicDecayStabilityConst`, `algebraicDecayStabilityConst_pos`,
  `sum_norm_sub_pow_mul_abs_le_of_algebraicDecay`,
  `sum_abs_le_lebesgueConst_of_algebraicDecay`,
  `supNormOn_sub_quasiInterpolant_le_of_algebraicDecay`: moment stability, Lebesgue bound, and
  $O(h_{X,\Omega}^{m+1})$ convergence under algebraic decay.
* `invMultiquadricProfile`, `invMultiquadricProfile_pos`,
  `invMultiquadricProfile_le_origin`, `invMultiquadricProfile_le_mul_sq_rpow`,
  `hasAlgebraicDecay_invMultiquadricProfile`: inverse multiquadric profile bounds and algebraic
  decay witness.

## Source correspondence

`template.tex` (Section 5.3):
* Equation and Light–Cheney weighted bound:
  `HasAlgebraicDecay`, `summable_annulus_rpow_of_gt_add_one`,
  `lightCheney_bddAbove_of_hasAlgebraicDecay`.
* Stability bound and convergence under
  algebraic decay: `algebraicDecayStabilityConst`,
  `sum_norm_sub_pow_mul_abs_le_of_algebraicDecay`,
  `sum_abs_le_lebesgueConst_of_algebraicDecay`,
  `supNormOn_sub_quasiInterpolant_le_of_algebraicDecay`.
* Inverse multiquadric profile $\varphi(x) = (c^2 + x^2)^\beta \le (M x^2)^\beta$:
  `invMultiquadricProfile`, `invMultiquadricProfile_le_origin`,
  `invMultiquadricProfile_le_mul_sq_rpow`, `hasAlgebraicDecay_invMultiquadricProfile`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14933

open Set Filter RadialBasis
open scoped InnerProductSpace Topology

/-! ### 1. Algebraic Decay Profiles and Light–Cheney Condition -/

/-- A function `φ : ℝ → ℝ` has *algebraic decay* of order `k` with constant `C_alg` if
`0 < C_alg`, `0 < k`, and `φ r ≤ C_alg / r ^ k` for all `r > 0`. -/
def HasAlgebraicDecay (φ : ℝ → ℝ) (C_alg k : ℝ) : Prop :=
  0 < C_alg ∧ 0 < k ∧ ∀ r > 0, φ r ≤ C_alg / r ^ k

/-- Definitional unfolding of `HasAlgebraicDecay`. -/
theorem hasAlgebraicDecay_def (φ : ℝ → ℝ) (C_alg k : ℝ) :
    HasAlgebraicDecay φ C_alg k ↔ 0 < C_alg ∧ 0 < k ∧ ∀ r > 0, φ r ≤ C_alg / r ^ k :=
  Iff.rfl

@[simp, grind =]
theorem hasAlgebraicDecay_iff {φ : ℝ → ℝ} {C_alg k : ℝ} :
    HasAlgebraicDecay φ C_alg k ↔ 0 < C_alg ∧ 0 < k ∧ ∀ r > 0, φ r ≤ C_alg / r ^ k :=
  Iff.rfl

/-- Annulus $p$-series summability: whenever `(d : ℝ) + (ℓ : ℝ) + 1 < k` (equivalently
`d + ℓ - k < -1`), the series $\sum_{n=0}^\infty \frac{(n + 2)^{d + \ell - 1}}{(n + 1)^k}$
converges. -/
theorem summable_annulus_rpow_of_gt_add_one (d ℓ : ℕ) {k : ℝ}
    (hk : (d : ℝ) + (ℓ : ℝ) + 1 < k) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 2) ^ (d + ℓ - 1) / ((n : ℝ) + 1) ^ k) := by
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk.le
  let p : ℝ := k - ((d + ℓ - 1 : ℕ) : ℝ)
  have hp_gt_one : 1 < p := by
    have hle : ((d + ℓ - 1 : ℕ) : ℝ) ≤ (d : ℝ) + (ℓ : ℝ) := by
      exact_mod_cast Nat.sub_le (d + ℓ) 1
    dsimp [p]
    linarith
  have hp_series : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (d + ℓ - 1) * (((n : ℝ) + 1) ^ p)⁻¹) :=
    ((Real.summable_nat_rpow_inv.mpr hp_gt_one).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h) |>.congr
        fun n : ℕ ↦ by simp [Nat.cast_add, Nat.cast_one]).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hp_series
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnum_le :
      ((n : ℝ) + 2) ^ (d + ℓ - 1) ≤ (2 : ℝ) ^ (d + ℓ - 1) * ((n : ℝ) + 1) ^ (d + ℓ - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hpow_eq :
      ((n : ℝ) + 1) ^ (d + ℓ - 1) / ((n : ℝ) + 1) ^ k = (((n : ℝ) + 1) ^ p)⁻¹ := by
    rw [← Real.rpow_natCast ((n : ℝ) + 1) (d + ℓ - 1), ← Real.rpow_sub hn1_pos,
      ← Real.rpow_neg hn1_pos.le]
    congr 1
    dsimp [p]
    ring
  calc ((n : ℝ) + 2) ^ (d + ℓ - 1) / ((n : ℝ) + 1) ^ k
      ≤ ((2 : ℝ) ^ (d + ℓ - 1) * ((n : ℝ) + 1) ^ (d + ℓ - 1)) / ((n : ℝ) + 1) ^ k :=
        div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg hn1_pos.le k)
    _ = (2 : ℝ) ^ (d + ℓ - 1) * (((n : ℝ) + 1) ^ (d + ℓ - 1) / ((n : ℝ) + 1) ^ k) :=
        mul_div_assoc _ _ _
    _ = (2 : ℝ) ^ (d + ℓ - 1) * (((n : ℝ) + 1) ^ p)⁻¹ := by rw [hpow_eq]

/-- **Light–Cheney weighted decay condition**: if `|φ x| ≤ C_alg / x ^ k` for `x > 0` with
`k > d + m + 1`, then there exists `λ ∈ (0, 1)` such that
`x ↦ |φ x| * (1 + x) ^ (d + m + 1 + λ)` is bounded above on `(1, ∞)`. -/
theorem lightCheney_bddAbove_of_hasAlgebraicDecay (d m : ℕ) {φ : ℝ → ℝ} {C_alg k : ℝ}
    (hC : 0 < C_alg) (hk : (d : ℝ) + (m : ℝ) + 1 < k)
    (hφ : ∀ x > 0, |φ x| ≤ C_alg / x ^ k) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      BddAbove ((fun x : ℝ ↦ |φ x| * (1 + x) ^ ((d : ℝ) + (m : ℝ) + 1 + lam)) '' Set.Ioi 1) := by
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk.le
  let lam : ℝ := min (1 / 2) ((k - ((d : ℝ) + (m : ℝ) + 1)) / 2)
  have hlam_pos : 0 < lam := lt_min (by norm_num) (by linarith)
  have hlam_lt_one : lam < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlam_le_gap : lam ≤ k - ((d : ℝ) + (m : ℝ) + 1) :=
    (min_le_right _ _).trans (by linarith)
  refine ⟨lam, ⟨hlam_pos, hlam_lt_one⟩, C_alg * (2 : ℝ) ^ k, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : (1 : ℝ) < x := hx
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have h1x_pos : 0 < 1 + x := by linarith
  have hexp_le : (d : ℝ) + (m : ℝ) + 1 + lam ≤ k := by linarith
  have hrpow1 : (1 + x) ^ ((d : ℝ) + (m : ℝ) + 1 + lam) ≤ (1 + x) ^ k :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
  have hrpow2 : (1 + x) ^ k ≤ (2 * x) ^ k :=
    Real.rpow_le_rpow h1x_pos.le (by linarith) hk_pos.le
  have hmul_pow : (2 * x) ^ k = (2 : ℝ) ^ k * x ^ k :=
    Real.mul_rpow zero_le_two hx_pos.le
  have hxk_pos : 0 < x ^ k := Real.rpow_pos_of_pos hx_pos k
  calc |φ x| * (1 + x) ^ ((d : ℝ) + (m : ℝ) + 1 + lam)
      ≤ (C_alg / x ^ k) * ((2 : ℝ) ^ k * x ^ k) :=
        mul_le_mul (hφ x hx_pos) (hrpow1.trans (hrpow2.trans_eq hmul_pow))
          (Real.rpow_nonneg h1x_pos.le _) (div_nonneg hC.le hxk_pos.le)
    _ = (C_alg * (2 : ℝ) ^ k) * (x ^ k / x ^ k) := by ring
    _ = C_alg * (2 : ℝ) ^ k := by rw [div_self hxk_pos.ne', mul_one]

/-! ### 2. Stability and Convergence under Algebraic Decay -/

/-- Explicit algebraic-decay stability constant
$K_{\mathrm{alg}} = 3^d M_0 + 3^d C C_{\mathrm{alg}} \sum_{n=0}^\infty
\frac{(n + 2)^{d + \ell - 1}}{(n + 1)^k}$. -/
noncomputable def algebraicDecayStabilityConst (d ℓ : ℕ) (M₀ C C_alg k : ℝ) : ℝ :=
  (3 : ℝ) ^ d * M₀ +
    (3 : ℝ) ^ d * C * C_alg *
      ∑' n : ℕ, ((n : ℝ) + 2) ^ (d + ℓ - 1) / ((n : ℝ) + 1) ^ k

/-- Definitional unfolding of `algebraicDecayStabilityConst`. -/
theorem algebraicDecayStabilityConst_def (d ℓ : ℕ) (M₀ C C_alg k : ℝ) :
    algebraicDecayStabilityConst d ℓ M₀ C C_alg k =
      (3 : ℝ) ^ d * M₀ +
        (3 : ℝ) ^ d * C * C_alg *
          ∑' n : ℕ, ((n : ℝ) + 2) ^ (d + ℓ - 1) / ((n : ℝ) + 1) ^ k := rfl

/-- Strict positivity of `algebraicDecayStabilityConst` when `0 ≤ M₀`, `0 < C`, `0 < C_alg`,
and `(d : ℝ) + (ℓ : ℝ) + 1 < k`. -/
theorem algebraicDecayStabilityConst_pos (d ℓ : ℕ) {M₀ C C_alg k : ℝ}
    (hM₀ : 0 ≤ M₀) (hC : 0 < C) (hC_alg : 0 < C_alg) (hk : (d : ℝ) + (ℓ : ℝ) + 1 < k) :
    0 < algebraicDecayStabilityConst d ℓ M₀ C C_alg k := by
  have hsum := summable_annulus_rpow_of_gt_add_one d ℓ hk
  have h0_pos :
      0 < (((0 : ℕ) : ℝ) + 2) ^ (d + ℓ - 1) / (((0 : ℕ) : ℝ) + 1) ^ k := by positivity
  rw [algebraicDecayStabilityConst_def]
  have htail_pos :
      0 < (3 : ℝ) ^ d * C * C_alg *
        ∑' n : ℕ, ((n : ℝ) + 2) ^ (d + ℓ - 1) / ((n : ℝ) + 1) ^ k :=
    mul_pos (by positivity) (h0_pos.trans_le (hsum.le_tsum 0 fun _ _ ↦ by positivity))
  linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ d * M₀ by positivity]

/-- **Algebraic-decay weighted moment bound**: when `(d : ℝ) + (ℓ : ℝ) + 1 < k`, any nodal
weights `v` bounded by `M₀` on the inner shell $E_0 = \{y : \|y - x\|_2 \le q_X\}$ and by
$C C_{\mathrm{alg}} (q_X / \|x - x_j\|_2)^k$ outside $E_0$ satisfy
$\sum_{x_j \in X} \|x - x_j\|_2^\ell |v(x_j)| \le K_{\mathrm{alg}} q_X^\ell$. -/
theorem sum_norm_sub_pow_mul_abs_le_of_algebraicDecay {d : ℕ} [NeZero d]
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX_nt : (X : Set (EuclideanSpace ℝ (Fin d))).Nontrivial)
    {M₀ C C_alg k : ℝ} (hM₀ : 0 ≤ M₀) (hC : 0 < C) (hC_alg : 0 < C_alg)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hv_inner : ∀ x_j ∈ X,
      x_j ∈ annulusShell x (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) 0 →
        |v x_j| ≤ M₀)
    (hv_outer : ∀ x_j ∈ X,
      x_j ∉ annulusShell x (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) 0 →
        |v x_j| ≤ C * C_alg *
          (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) / ‖x - x_j‖) ^ k)
    (ℓ : ℕ) (hk : (d : ℝ) + (ℓ : ℝ) + 1 < k) :
    ∑ x_j ∈ X, ‖x - x_j‖ ^ ℓ * |v x_j| ≤
      algebraicDecayStabilityConst d ℓ M₀ C C_alg k *
        (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) ^ ℓ := by
  classical
  have hd : 1 ≤ d := NeZero.one_le
  set q := Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))
  have hq : 0 < q := Metric.separationRadius_pos X.finite_toSet hX_nt
  let X_in := X.filter (fun y ↦ y ∈ annulusShell x q 0)
  let X_out := X.filter (fun y ↦ y ∉ annulusShell x q 0)
  have hinner :
      ∑ x_j ∈ X_in, ‖x - x_j‖ ^ ℓ * |v x_j| ≤ (3 : ℝ) ^ d * M₀ * q ^ ℓ := by
    have hXin_sub : (X_in : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (X : Set (EuclideanSpace ℝ (Fin d))) ∩ annulusShell x q 0 := fun y hy ↦ by
      obtain ⟨hyX, hy0⟩ := Finset.mem_filter.mp hy
      exact ⟨hyX, hy0⟩
    have hXin_card : (X_in.card : ℝ) ≤ (3 : ℝ) ^ d := by
      have hncard : X_in.card ≤ ((X : Set _) ∩ annulusShell x q 0).ncard := by
        rw [← Set.ncard_coe_finset X_in]
        exact Set.ncard_le_ncard hXin_sub (X.finite_toSet.inter_of_left _)
      simpa using (Nat.cast_le.mpr hncard).trans (ncard_inter_annulusShell_le X hq x 0)
    have hterm_in : ∀ x_j ∈ X_in, ‖x - x_j‖ ^ ℓ * |v x_j| ≤ q ^ ℓ * M₀ := fun x_j hxj ↦ by
      obtain ⟨hxjX, hxj0⟩ := Finset.mem_filter.mp hxj
      have hsh := hxj0
      rw [mem_annulusShell_iff, norm_sub_rev] at hsh
      have hle_q : ‖x - x_j‖ ≤ q := by simpa using hsh.2
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hle_q ℓ)
        (hv_inner x_j hxjX hxj0) (abs_nonneg _) (pow_nonneg hq.le ℓ)
    calc ∑ x_j ∈ X_in, ‖x - x_j‖ ^ ℓ * |v x_j|
        ≤ ∑ _x_j ∈ X_in, q ^ ℓ * M₀ := Finset.sum_le_sum hterm_in
      _ = (X_in.card : ℝ) * (q ^ ℓ * M₀) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 : ℝ) ^ d * (q ^ ℓ * M₀) :=
          mul_le_mul_of_nonneg_right hXin_card (mul_nonneg (pow_nonneg hq.le ℓ) hM₀)
      _ = (3 : ℝ) ^ d * M₀ * q ^ ℓ := by ring
  let idx : EuclideanSpace ℝ (Fin d) → ℕ := fun y ↦ Nat.floor (‖x - y‖ / q)
  let M : ℕ := X_out.sup idx + 1
  have hmaps : ∀ y ∈ X_out, idx y ∈ Finset.range M := fun y hy ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hy))
  have hmem_shell : ∀ y, y ∈ annulusShell x q (idx y) := fun y ↦ by
    rw [mem_annulusShell_iff, norm_sub_rev]
    exact ⟨(le_div_iff₀ hq).mp (Nat.floor_le (div_nonneg (norm_nonneg _) hq.le)),
      ((div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)).le⟩
  have houter_idx_ne : ∀ y ∈ X_out, idx y ≠ 0 := by
    intro y hy h0
    obtain ⟨_, hnot0⟩ := Finset.mem_filter.mp hy
    have hsh : y ∈ annulusShell x q 0 := h0 ▸ hmem_shell y
    exact hnot0 hsh
  have hshell_succ : ∀ m : ℕ,
      ∑ x_j ∈ X_out.filter (fun y ↦ idx y = m + 1), ‖x - x_j‖ ^ ℓ * |v x_j| ≤
        (3 : ℝ) ^ d * C * C_alg * q ^ ℓ *
          (((m : ℝ) + 2) ^ (d + ℓ - 1) / ((m : ℝ) + 1) ^ k) := by
    intro m
    let F := X_out.filter (fun y ↦ idx y = m + 1)
    have hF_sub : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (X : Set (EuclideanSpace ℝ (Fin d))) ∩ annulusShell x q (m + 1) := fun y hy ↦ by
      obtain ⟨hyOut, hym⟩ := Finset.mem_filter.mp hy
      exact ⟨(Finset.mem_filter.mp hyOut).1, hym ▸ hmem_shell y⟩
    have hF_card : (F.card : ℝ) ≤ (3 : ℝ) ^ d * ((m : ℝ) + 2) ^ (d - 1) := by
      have hncard : F.card ≤ ((X : Set _) ∩ annulusShell x q (m + 1)).ncard := by
        rw [← Set.ncard_coe_finset F]
        exact Set.ncard_le_ncard hF_sub (X.finite_toSet.inter_of_left _)
      have hle := (Nat.cast_le.mpr hncard).trans (ncard_inter_annulusShell_le X hq x (m + 1))
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hle
    have hterm : ∀ x_j ∈ F,
        ‖x - x_j‖ ^ ℓ * |v x_j| ≤
          (((m : ℝ) + 2) * q) ^ ℓ * (C * C_alg * (1 / ((m : ℝ) + 1)) ^ k) := by
      intro x_j hxjF
      obtain ⟨hxjOut, hxjm⟩ := Finset.mem_filter.mp hxjF
      obtain ⟨hxjX, hnot0⟩ := Finset.mem_filter.mp hxjOut
      have hsh : x_j ∈ annulusShell x q (m + 1) := hxjm ▸ hmem_shell x_j
      obtain ⟨hsh1, hsh2⟩ := mem_annulusShell_iff.mp hsh
      rw [norm_sub_rev] at hsh1 hsh2
      have hdist_lo : ((m : ℝ) + 1) * q ≤ ‖x - x_j‖ := by
        simpa [Nat.cast_add, Nat.cast_one] using hsh1
      have hdist_hi : ‖x - x_j‖ ≤ ((m : ℝ) + 2) * q := by
        have : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
        rwa [this] at hsh2
      have hdist_pos : 0 < ‖x - x_j‖ := (mul_pos (by positivity) hq).trans_le hdist_lo
      have hratio_le : q / ‖x - x_j‖ ≤ 1 / ((m : ℝ) + 1) := by
        rw [div_le_div_iff₀ hdist_pos (by positivity)]
        linarith
      have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk.le
      have hrpow_le : (q / ‖x - x_j‖) ^ k ≤ (1 / ((m : ℝ) + 1)) ^ k :=
        Real.rpow_le_rpow (div_nonneg hq.le hdist_pos.le) hratio_le hk_pos.le
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdist_hi ℓ)
        ((hv_outer x_j hxjX hnot0).trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity)))
        (abs_nonneg _) (pow_nonneg (by positivity) ℓ)
    have hexp : (d - 1) + ℓ = d + ℓ - 1 := by omega
    calc ∑ x_j ∈ F, ‖x - x_j‖ ^ ℓ * |v x_j|
        ≤ ∑ _x_j ∈ F,
            (((m : ℝ) + 2) * q) ^ ℓ * (C * C_alg * (1 / ((m : ℝ) + 1)) ^ k) :=
          Finset.sum_le_sum hterm
      _ = (F.card : ℝ) *
            ((((m : ℝ) + 2) * q) ^ ℓ * (C * C_alg * (1 / ((m : ℝ) + 1)) ^ k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 : ℝ) ^ d * ((m : ℝ) + 2) ^ (d - 1)) *
            ((((m : ℝ) + 2) * q) ^ ℓ * (C * C_alg * (1 / ((m : ℝ) + 1)) ^ k)) :=
          mul_le_mul_of_nonneg_right hF_card
            (mul_nonneg (pow_nonneg (by positivity) ℓ)
              (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) k)))
      _ = (3 : ℝ) ^ d * C * C_alg * q ^ ℓ *
            ((((m : ℝ) + 2) ^ (d - 1) * ((m : ℝ) + 2) ^ ℓ) * (1 / ((m : ℝ) + 1)) ^ k) := by
          rw [mul_pow]; ring
      _ = (3 : ℝ) ^ d * C * C_alg * q ^ ℓ *
            (((m : ℝ) + 2) ^ (d + ℓ - 1) / ((m : ℝ) + 1) ^ k) := by
          rw [← pow_add, hexp, Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
            mul_one_div]
  have houter_zero :
      ∑ x_j ∈ X_out.filter (fun y ↦ idx y = 0), ‖x - x_j‖ ^ ℓ * |v x_j| = 0 := by
    have hemp : X_out.filter (fun y ↦ idx y = 0) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hy ↦ houter_idx_ne y hy
    rw [hemp, Finset.sum_empty]
  have hsum_series := summable_annulus_rpow_of_gt_add_one d ℓ hk
  have houter :
      ∑ x_j ∈ X_out, ‖x - x_j‖ ^ ℓ * |v x_j| ≤
        (3 : ℝ) ^ d * C * C_alg * q ^ ℓ *
          ∑' m : ℕ, ((m : ℝ) + 2) ^ (d + ℓ - 1) / ((m : ℝ) + 1) ^ k := by
    calc ∑ x_j ∈ X_out, ‖x - x_j‖ ^ ℓ * |v x_j|
        = ∑ n ∈ Finset.range M,
            ∑ x_j ∈ X_out.filter (fun y ↦ idx y = n), ‖x - x_j‖ ^ ℓ * |v x_j| :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = (∑ x_j ∈ X_out.filter (fun y ↦ idx y = 0), ‖x - x_j‖ ^ ℓ * |v x_j|) +
            ∑ m ∈ Finset.range (X_out.sup idx),
              ∑ x_j ∈ X_out.filter (fun y ↦ idx y = m + 1), ‖x - x_j‖ ^ ℓ * |v x_j| := by
          dsimp [M]
          rw [Finset.sum_range_succ']
          ring
      _ = ∑ m ∈ Finset.range (X_out.sup idx),
            ∑ x_j ∈ X_out.filter (fun y ↦ idx y = m + 1), ‖x - x_j‖ ^ ℓ * |v x_j| := by
          rw [houter_zero, zero_add]
      _ ≤ ∑ m ∈ Finset.range (X_out.sup idx),
            (3 : ℝ) ^ d * C * C_alg * q ^ ℓ *
              (((m : ℝ) + 2) ^ (d + ℓ - 1) / ((m : ℝ) + 1) ^ k) :=
          Finset.sum_le_sum fun m _ ↦ hshell_succ m
      _ = (3 : ℝ) ^ d * C * C_alg * q ^ ℓ *
            ∑ m ∈ Finset.range (X_out.sup idx),
              ((m : ℝ) + 2) ^ (d + ℓ - 1) / ((m : ℝ) + 1) ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ (3 : ℝ) ^ d * C * C_alg * q ^ ℓ *
            ∑' m : ℕ, ((m : ℝ) + 2) ^ (d + ℓ - 1) / ((m : ℝ) + 1) ^ k := by
          gcongr
          exact hsum_series.sum_le_tsum (Finset.range (X_out.sup idx)) fun _ _ ↦ by positivity
  calc ∑ x_j ∈ X, ‖x - x_j‖ ^ ℓ * |v x_j|
      = (∑ x_j ∈ X_in, ‖x - x_j‖ ^ ℓ * |v x_j|) +
          ∑ x_j ∈ X_out, ‖x - x_j‖ ^ ℓ * |v x_j| :=
        (Finset.sum_filter_add_sum_filter_not X (fun y ↦ y ∈ annulusShell x q 0) _).symm
    _ ≤ (3 : ℝ) ^ d * M₀ * q ^ ℓ +
          (3 : ℝ) ^ d * C * C_alg * q ^ ℓ *
            ∑' m : ℕ, ((m : ℝ) + 2) ^ (d + ℓ - 1) / ((m : ℝ) + 1) ^ k :=
        add_le_add hinner houter
    _ = algebraicDecayStabilityConst d ℓ M₀ C C_alg k * q ^ ℓ := by
        rw [algebraicDecayStabilityConst_def]
        ring

/-- Lebesgue stability bound (`ℓ = 0`) under algebraic decay with exponent `k > d + 1`. -/
theorem sum_abs_le_lebesgueConst_of_algebraicDecay {d : ℕ} [NeZero d]
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX_nt : (X : Set (EuclideanSpace ℝ (Fin d))).Nontrivial)
    {M₀ C C_alg k : ℝ} (hM₀ : 0 ≤ M₀) (hC : 0 < C) (hC_alg : 0 < C_alg)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hv_inner : ∀ x_j ∈ X,
      x_j ∈ annulusShell x (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) 0 →
        |v x_j| ≤ M₀)
    (hv_outer : ∀ x_j ∈ X,
      x_j ∉ annulusShell x (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) 0 →
        |v x_j| ≤ C * C_alg *
          (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) / ‖x - x_j‖) ^ k)
    (hk : (d : ℝ) + 1 < k) :
    ∑ x_j ∈ X, |v x_j| ≤ algebraicDecayStabilityConst d 0 M₀ C C_alg k := by
  simpa using sum_norm_sub_pow_mul_abs_le_of_algebraicDecay
    hX_nt hM₀ hC hC_alg v x hv_inner hv_outer 0 (by simpa using hk)

/-- **$O(h_{X,\Omega}^{m+1})$ uniform convergence under algebraic decay**: on a bounded
interior-cone domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), any polynomial-reproducing
scheme `u` of degree `m` satisfying the algebraic decay bounds with exponent `k > d + m + 2`
converges at rate $O(h_{X,\Omega}^{m+1})$ in `Shepard.supNormOn Ω` on quasi-uniform node sets. -/
theorem supNormOn_sub_quasiInterpolant_le_of_algebraicDecay {d m : ℕ} [NeZero d] {r ϑ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω)
    (hΩ_cone : Metric.HasInteriorConeCondition r ϑ Ω)
    {u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {M₀ C C_alg k h₀ : ℝ} (hM₀ : 0 ≤ M₀) (hC : 0 < C) (hC_alg : 0 < C_alg)
    (hk : (d : ℝ) + (m + 1 : ℕ) + 1 < k)
    (hscheme : ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
      X.Nonempty → (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
      Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
      (∀ p ∈ euclideanPolySubspace d m, ∀ x ∈ Ω, ∑ x_j ∈ X, p x_j * u X x_j x = p x) ∧
      (∀ x ∈ Ω, ∀ x_j ∈ X,
        x_j ∈ annulusShell x (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) 0 →
          |u X x_j x| ≤ M₀) ∧
      (∀ x ∈ Ω, ∀ x_j ∈ X,
        x_j ∉ annulusShell x (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) 0 →
          |u X x_j x| ≤ C * C_alg *
            (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) / ‖x - x_j‖) ^ k))
    {c_qu : ℝ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) (hX_sub : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hqu : IsQuasiUniform c_qu (X : Set (EuclideanSpace ℝ (Fin d))) Ω)
    (hh_le : Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (closedConvexHull Ω)) :
    Shepard.supNormOn Ω (fun x ↦ f x - quasiInterpolant u f X x) ≤
      (((Real.sqrt d) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        algebraicDecayStabilityConst d (m + 1) M₀ C C_alg k) *
        (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) ^ (m + 1) *
        cDerivSeminorm (m + 1) (closedConvexHull Ω) f := by
  set Ψ := closedConvexHull Ω
  have hΩ_ne : Ω.Nonempty := (Finset.coe_nonempty.mpr hX).mono hX_sub
  have hΨ_comp : IsCompact Ψ := isCompact_closedConvexHull hbdd
  have hΨ_conv : Convex ℝ Ψ := convex_closedConvexHull Ω
  have hΨ_int : (interior Ψ).Nonempty := nonempty_interior_closedConvexHull hΩ_cone hΩ_ne
  obtain ⟨hrepro, hinner, houter⟩ := hscheme X hX hX_sub hh_le
  obtain ⟨hX_nt, -⟩ :=
    nontrivial_and_separationRadius_pos_of_isQuasiUniform hΩ_cone hbdd hX hX_sub hqu
  have hq_le_h := (isQuasiUniform_iff.mp hqu).2.1
  set M := cDerivSeminorm (m + 1) Ψ f
  have hM_nonneg : 0 ≤ M := cDerivSeminorm_nonneg (m + 1) Ψ f
  set coef : ℝ := (Real.sqrt d) ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hcoef_nonneg : 0 ≤ coef := by positivity
  have hK_pos : 0 < algebraicDecayStabilityConst d (m + 1) M₀ C C_alg k :=
    algebraicDecayStabilityConst_pos d (m + 1) hM₀ hC hC_alg hk
  rw [Shepard.supNormOn_def]
  refine csSup_le (((Finset.coe_nonempty.mpr hX).mono hX_sub).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  let p := taylorPolyWithin m Ψ x f
  have hp_mem : p ∈ euclideanPolySubspace d m :=
    taylorPolyWithin_mem_euclideanPolySubspace m Ψ x f
  have hp_self : p x = f x := taylorPolyWithin_self m Ψ x f
  have hdiff_eq : f x - quasiInterpolant u f X x =
      ∑ x_j ∈ X, (p x_j - f x_j) * u X x_j x := by
    rw [← hp_self, ← hrepro p hp_mem x hx, quasiInterpolant_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x_j _ ↦ (sub_mul _ _ _).symm
  have htay_node : ∀ x_j ∈ X, |p x_j - f x_j| ≤ coef * ‖x - x_j‖ ^ (m + 1) * M := fun x_j hx_j ↦ by
    have hxΨ : x ∈ Ψ := subset_closedConvexHull Ω hx
    have hxjΨ : x_j ∈ Ψ := subset_closedConvexHull Ω (hX_sub hx_j)
    have hseg : ∀ β : MultiIndex d (m + 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |multiDerivWithin Ψ β f (x + t • (x_j - x))| ≤ M := fun β t ht ↦ by
      have hcomb : (1 - t) • x + t • x_j = x + t • (x_j - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      exact abs_multiDerivWithin_le_cDerivSeminorm hΨ_comp hΨ_conv hΨ_int hf β
        (hcomb ▸ hΨ_conv hxΨ hxjΨ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
    have hrem := abs_sub_taylorPolyWithin_le (Nat.succ_pos m) hΨ_conv hΨ_int hf hxΨ hxjΨ
      hM_nonneg hseg
    rwa [abs_sub_comm, norm_sub_rev] at hrem
  have hstab := sum_norm_sub_pow_mul_abs_le_of_algebraicDecay hX_nt hM₀ hC hC_alg
    (fun x_j ↦ u X x_j x) x (hinner x hx) (houter x hx) (m + 1) hk
  have hq_pow :
      (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) ^ (m + 1) ≤
        (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) ^ (m + 1) :=
    pow_le_pow_left₀ (Metric.separationRadius_nonneg _) hq_le_h (m + 1)
  calc |f x - quasiInterpolant u f X x|
      = |∑ x_j ∈ X, (p x_j - f x_j) * u X x_j x| := by rw [hdiff_eq]
    _ ≤ ∑ x_j ∈ X, |(p x_j - f x_j) * u X x_j x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x_j ∈ X, |p x_j - f x_j| * |u X x_j x| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ x_j ∈ X, (coef * ‖x - x_j‖ ^ (m + 1) * M) * |u X x_j x| :=
        Finset.sum_le_sum fun x_j hx_j ↦
          mul_le_mul_of_nonneg_right (htay_node x_j hx_j) (abs_nonneg _)
    _ = coef * M * ∑ x_j ∈ X, ‖x - x_j‖ ^ (m + 1) * |u X x_j x| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ coef * M * (algebraicDecayStabilityConst d (m + 1) M₀ C C_alg k *
          (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hstab (mul_nonneg hcoef_nonneg hM_nonneg)
    _ ≤ coef * M * (algebraicDecayStabilityConst d (m + 1) M₀ C C_alg k *
          (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_pow hK_pos.le)
          (mul_nonneg hcoef_nonneg hM_nonneg)
    _ = (coef * algebraicDecayStabilityConst d (m + 1) M₀ C C_alg k) *
          (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) ^ (m + 1) * M := by
        ring

/-! ### 3. Inverse Multiquadric Radial Profiles -/

/-- Inverse multiquadric (IMQ) radial profile $\varphi(r) = (c^2 + r^2)^\beta$ for shape parameter
`c` and exponent `β`. -/
noncomputable def invMultiquadricProfile (c β r : ℝ) : ℝ :=
  (c ^ 2 + r ^ 2) ^ β

/-- Definitional unfolding of `invMultiquadricProfile`. -/
theorem invMultiquadricProfile_def (c β r : ℝ) :
    invMultiquadricProfile c β r = (c ^ 2 + r ^ 2) ^ β := rfl

/-- `invMultiquadricProfile c β r` is strictly positive whenever `c ≠ 0`. -/
theorem invMultiquadricProfile_pos {c : ℝ} (hc : c ≠ 0) (β r : ℝ) :
    0 < invMultiquadricProfile c β r := by
  rw [invMultiquadricProfile_def]
  exact Real.rpow_pos_of_pos (by positivity) β

/-- Uniform origin bound $(c^2 + r^2)^\beta \le c^{2\beta}$ for `c > 0` and `β ≤ 0`. -/
theorem invMultiquadricProfile_le_origin {c β : ℝ} (hc : 0 < c) (hβ : β ≤ 0) (r : ℝ) :
    invMultiquadricProfile c β r ≤ c ^ (2 * β) := by
  rw [invMultiquadricProfile_def]
  have hbase : c ^ (2 : ℝ) ≤ c ^ 2 + r ^ 2 := by
    rw [Real.rpow_two]
    linarith [sq_nonneg r]
  have hrpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hc 2) hbase hβ
  rwa [← Real.rpow_mul hc.le] at hrpow

/-- **Inverse multiquadric algebraic decay bound**: for `c > 0`, `β < 0`, `M ∈ (0, 1)`, and
`r ≠ 0`, $(c^2 + r^2)^\beta \le (M r^2)^\beta$. -/
theorem invMultiquadricProfile_le_mul_sq_rpow {c β M r : ℝ}
    (hc : 0 < c) (hβ : β < 0) (hM : M ∈ Set.Ioo (0 : ℝ) 1) (hr : r ≠ 0) :
    invMultiquadricProfile c β r ≤ (M * r ^ 2) ^ β := by
  rw [invMultiquadricProfile_def]
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hbase : M * r ^ 2 ≤ c ^ 2 + r ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hc.ne', hM.2]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hM.1 hr2) hbase hβ.le

/-- `invMultiquadricProfile c β` satisfies `HasAlgebraicDecay` with constant `M ^ β` and exponent
`-2 * β > 0` for every `c > 0`, `β < 0`, and `M ∈ (0, 1)`. -/
theorem hasAlgebraicDecay_invMultiquadricProfile {c β M : ℝ}
    (hc : 0 < c) (hβ : β < 0) (hM : M ∈ Set.Ioo (0 : ℝ) 1) :
    HasAlgebraicDecay (invMultiquadricProfile c β) (M ^ β) (-2 * β) := by
  refine ⟨Real.rpow_pos_of_pos hM.1 β, by linarith, fun r hr ↦ ?_⟩
  refine (invMultiquadricProfile_le_mul_sq_rpow hc hβ hM hr.ne').trans_eq ?_
  rw [Real.mul_rpow hM.1.le (sq_nonneg r), ← Real.rpow_two r, ← Real.rpow_mul hr.le,
    show -2 * β = -(2 * β) by ring, div_eq_mul_inv, Real.rpow_neg hr.le (2 * β), inv_inv]

end Papers.arxiv_2411_14933
