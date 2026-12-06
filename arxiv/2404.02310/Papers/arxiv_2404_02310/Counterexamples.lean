module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Christopher O'Neill, Vadim Ponomarenko, and Eric Ren,
   "Perspicacious $l_p$ norm parameters", arXiv:2404.02310 (v1),
   https://arxiv.org/abs/2404.02310.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications / Changes: Formalized in Lean 4; mathematical statements and
   proofs translated and adapted; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2404_02310.MainTheorem
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Boundary and Typographical Counterexamples (Formalization Notes)

This module proves standard-Lean-axiom (`propext`, `Classical.choice`, `Quot.sound`) counterexamples
documenting the three minor local statement discrepancies repaired in our formalization of
`arXiv:2404.02310v1`:

1. **Lemma 1 (`\label{muprops}`, `paper.tex:L67-L70`)**:
   - At $t_0 = \infty$ (`⊤`), $\mu_\infty(r) = \max\left(\frac{1 - r}{a_1}, \frac{r}{a_2}\right)$
     has a corner at $r_c = \frac{a_2}{a_1 + a_2} \in (0, 1)$ with left derivative $-\frac{1}{a_1}$
     and right derivative $+\frac{1}{a_2}$, so $\mu_\infty$ is not differentiable (hence not smooth)
     on $(0, 1)$ (`counterexample_muprops_top_not_differentiableAt`).
   - For $t_0 = \frac{3}{2} \in (1, 2)$, $\mu_{3/2}$ is smooth on $(0, 1)$ (`contDiffOn_Ioo_muAt`)
     and $C^1$ on $[0, 1]$, rather than $C^2$ / $C^\infty$ up to the boundary $r = 0$
     (`counterexample_approx_three_halves_boundary`).
2. **Lemma 2 (`\label{approx}`, `paper.tex:L103-L107`)**:
   - The display in `paper.tex:L104-L105` prints $+\delta \mu_t'(n a_2 / x)$ paired with the
     sign-flipped perturbation $+\left(\frac{\delta}{a_1}, -\frac{\delta}{a_2}\right)$ in the
     second norm, contradicting both the hypothesis
     $(m, n) + \left(-\frac{\delta}{a_1}, \frac{\delta}{a_2}\right)$ in `paper.tex:L104` and
     the homogeneity step in `paper.tex:L112` (`counterexample_approx_sign_typo`).
   - At $t = \frac{3}{2} \in (1, 2)$, no global constant $k_t$ bounds the quadratic Taylor error
     uniformly up to $r = 0$, justifying `approx_compact_Ioo` on compact $[u, v] \subset (0, 1)$ for
     $1 < t < 2$ alongside `approx_global_ge_two` on $[0, 1]$ for $t \ge 2$
     (`counterexample_approx_three_halves_boundary`).
3. **Proposition 4 (`\label{bigTprop}`, `paper.tex:L412-L414`)**:
   - Line 413 writes $|\mu_t(r_0(t))| > \frac{1}{a_2}$ without the derivative prime, whereas
     $\mu_t(r_0(t)) = \frac{1}{a_2}$ identically for all $t \ge 1$, while lines 384 and 420–421
     prove $|\mu_t'(r_0(t))| = |P(t)| > \frac{1}{a_2}$
     (`counterexample_bigTprop_missing_deriv_prime`).
-/

@[expose] public section

namespace Papers.arxiv_2404_02310

open scoped ENNReal NNReal
open Filter Set Topology

/-- **Counterexample 1** (Lemma 1, `\label{muprops}`, `paper.tex:L67`): at $t_0 = \infty$,
$\mu_\infty$ is not differentiable at its interior corner $r_c = \frac{a_2}{a_1 + a_2} \in (0, 1)$
(hence not $C^\infty$ on $(0, 1)$), justifying restricting Lemma 1(2) smoothness to finite
$t \in [1, \infty)$. -/
theorem counterexample_muprops_top_not_differentiableAt {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    let rc : ℝ := (a₂ : ℝ) / ((a₁ : ℝ) + a₂)
    rc ∈ Ioo (0 : ℝ) 1 ∧ ¬ DifferentiableAt ℝ (muAt a₁ a₂ ⊤) rc := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  let rc : ℝ := (a₂ : ℝ) / ((a₁ : ℝ) + a₂)
  have hrc_ioo : rc ∈ Ioo (0 : ℝ) 1 := by
    dsimp [rc]
    refine ⟨div_pos ha₂_pos (by positivity), ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨hrc_ioo, fun hdiff ↦ ?_⟩
  have hd := hdiff.hasDerivAt
  have hleft_eq : EqOn (muAt a₁ a₂ ⊤) (fun r ↦ (1 - r) / (a₁ : ℝ)) (Icc 0 rc) := by
    intro r hr
    rw [muAt_top_eq_max ⟨hr.1, le_trans hr.2 hrc_ioo.2.le⟩]
    refine max_eq_left ?_
    rw [div_le_div_iff₀ ha₂_pos ha₁_pos]
    have h1 : r * ((a₁ : ℝ) + a₂) ≤ (a₂ : ℝ) := (le_div_iff₀ (by positivity)).mp hr.2
    linarith
  have hd_lin_left : HasDerivWithinAt (fun r : ℝ ↦ (1 - r) / (a₁ : ℝ)) (-1 / (a₁ : ℝ))
      (Icc 0 rc) rc := by
    simpa [neg_div] using
      (((hasDerivAt_const rc (1 : ℝ)).sub (hasDerivAt_id rc)).div_const (a₁ : ℝ)).hasDerivWithinAt
  have hd_left : HasDerivWithinAt (muAt a₁ a₂ ⊤) (-1 / (a₁ : ℝ)) (Icc 0 rc) rc :=
    hd_lin_left.congr hleft_eq (hleft_eq ⟨hrc_ioo.1.le, le_rfl⟩)
  have hright_eq : EqOn (muAt a₁ a₂ ⊤) (fun r ↦ r / (a₂ : ℝ)) (Icc rc 1) := by
    intro r hr
    rw [muAt_top_eq_max ⟨le_trans hrc_ioo.1.le hr.1, hr.2⟩]
    refine max_eq_right ?_
    rw [div_le_div_iff₀ ha₁_pos ha₂_pos]
    have h1 : (a₂ : ℝ) ≤ r * ((a₁ : ℝ) + a₂) := (div_le_iff₀ (by positivity)).mp hr.1
    linarith
  have hd_lin_right : HasDerivWithinAt (fun r : ℝ ↦ r / (a₂ : ℝ)) (1 / (a₂ : ℝ))
      (Icc rc 1) rc := by
    simpa using ((hasDerivAt_id rc).div_const (a₂ : ℝ)).hasDerivWithinAt
  have hd_right : HasDerivWithinAt (muAt a₁ a₂ ⊤) (1 / (a₂ : ℝ)) (Icc rc 1) rc :=
    hd_lin_right.congr hright_eq (hright_eq ⟨le_rfl, hrc_ioo.2.le⟩)
  have huniq_l : deriv (muAt a₁ a₂ ⊤) rc = -1 / (a₁ : ℝ) := by
    simpa using (uniqueDiffOn_Icc hrc_ioo.1).eq ⟨hrc_ioo.1.le, le_rfl⟩ hd.hasDerivWithinAt hd_left
  have huniq_r : deriv (muAt a₁ a₂ ⊤) rc = 1 / (a₂ : ℝ) := by
    simpa using (uniqueDiffOn_Icc hrc_ioo.2).eq ⟨le_rfl, hrc_ioo.2.le⟩ hd.hasDerivWithinAt hd_right
  have hneg : -1 / (a₁ : ℝ) < 0 := by
    rw [neg_div]
    linarith [div_pos one_pos ha₁_pos]
  have hpos : 0 < 1 / (a₂ : ℝ) := by positivity
  linarith

/-- **Counterexample 2a** (Lemma 2, `\label{approx}`, `paper.tex:L103-L107`): the printed display
$\left|\|(m,n)\|_t + \delta \mu_t'(n a_2 / x) - \|(m + \delta / a_1, n - \delta / a_2)\|_t\right|
< k_t \delta^2 / x$ in `paper.tex:L104-L105` (with
$+\left(\frac{\delta}{a_1}, -\frac{\delta}{a_2}\right)$ instead of the hypothesis
$+\left(-\frac{\delta}{a_1}, \frac{\delta}{a_2}\right)$) fails at $t = 2$,
$S = \langle 2, 3 \rangle$, $(m, n) = (3, N)$ ($x = 3 N + 6$), $\delta = 6$ as $N \to \infty$
(where all three vectors $(3, N)$, $(0, N + 2)$, and $(6, N - 2)$ lie in $Z(3 N + 6)$ for
$N \ge 2$, while the left-hand side stays $> 1$ and the right-hand side is
$36 k_2 / (3 N + 6) \to 0$), confirming that the intended perturbation is
$(m - \delta / a_1, n + \delta / a_2)$ as derived in `paper.tex:L112`. -/
theorem counterexample_approx_sign_typo :
    ¬ ∃ k₂ : ℝ, 0 < k₂ ∧
      ∀ N : ℕ, 2 ≤ N →
        let x : ℝ := 3 * (N : ℝ) + 6
        let m : ℝ := 3
        let n : ℝ := (N : ℝ)
        let δ : ℝ := 6
        |pairLpNorm (ENNReal.ofReal 2) m n +
            δ * deriv (muAt 2 3 (ENNReal.ofReal 2)) (n * 3 / x) -
            pairLpNorm (ENNReal.ofReal 2) (m + δ / 2) (n - δ / 3)| <
          k₂ * δ ^ 2 / x := by
  rintro ⟨k₂, hk₂_pos, hbound⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 20 (12 * k₂))
  let N : ℕ := max 20 N₀
  have hN_ge20 : 20 ≤ N := le_max_left 20 N₀
  have hN_ge2 : 2 ≤ N := le_trans (by decide) hN_ge20
  have hN_gt_k : 12 * k₂ < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right 20 (12 * k₂))
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right 20 N₀)))
  have hN_r : (20 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge20
  have hx_pos : (0 : ℝ) < 3 * (N : ℝ) + 6 := by linarith
  have hb := hbound N hN_ge2
  dsimp only at hb
  have ht2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal one_le_two
  let r : ℝ := (N : ℝ) * 3 / (3 * (N : ℝ) + 6)
  have hr_icc : r ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hx_pos]
    linarith
  have hderiv_nonneg : 0 ≤ deriv (muAt 2 3 (ENNReal.ofReal 2)) r := by
    rw [deriv_muAt_of_mem_Icc (by decide) (by decide) one_lt_two hr_icc]
    have hmu_ge : 1 / (2 * (3 : ℝ)) ≤ muAt 2 3 (ENNReal.ofReal 2) r :=
      muAt_ge_one_div_two_mul (by decide) (by decide) ht2 hr_icc
    have hmu_pos : 0 < muAt 2 3 (ENNReal.ofReal 2) r :=
      lt_of_lt_of_le (by norm_num) hmu_ge
    refine mul_nonneg (Real.rpow_nonneg hmu_pos.le _) ?_
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h21, Real.rpow_one, Real.rpow_one]
    have h13 : 9 ≤ 13 * r := by
      dsimp [r]
      rw [mul_div_assoc', le_div_iff₀ hx_pos]
      linarith
    norm_num
    linarith
  have hn1_ge : (N : ℝ) ≤ pairLpNorm (ENNReal.ofReal 2) 3 (N : ℝ) := by
    calc
      (N : ℝ) = pairLpNorm (ENNReal.ofReal 2) 0 (N : ℝ) :=
        (pairLpNorm_zero_snd ht2 (by linarith)).symm
      _ ≤ pairLpNorm (ENNReal.ofReal 2) 3 (N : ℝ) :=
        pairLpNorm_mono ht2 le_rfl (by linarith) (by norm_num) le_rfl
  have hn2_lt : pairLpNorm (ENNReal.ofReal 2) (3 + 6 / 2) ((N : ℝ) - 6 / 3) < (N : ℝ) - 1 := by
    have heq1 : (3 : ℝ) + 6 / 2 = 6 := by norm_num
    have heq2 : (N : ℝ) - 6 / 3 = (N : ℝ) - 2 := by ring
    rw [heq1, heq2, pairLpNorm_def]
    have htoReal : (ENNReal.ofReal 2).toReal = 2 := ENNReal.toReal_ofReal (by norm_num)
    rw [WithLp.prod_norm_eq_add (by rw [htoReal]; norm_num), htoReal]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) - 2),
      Real.rpow_two]
    have hsq_lt : (6 : ℝ) ^ 2 + ((N : ℝ) - 2) ^ 2 < ((N : ℝ) - 1) ^ 2 := by nlinarith
    have hrpow_lt :=
      Real.rpow_lt_rpow (by positivity) hsq_lt (by norm_num : (0 : ℝ) < 1 / 2)
    have hrhs_eq : (((N : ℝ) - 1) ^ 2) ^ (1 / 2 : ℝ) = (N : ℝ) - 1 := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by linarith)]
      norm_num
    linarith
  have hval_gt1 : 1 < pairLpNorm (ENNReal.ofReal 2) 3 (N : ℝ) +
      6 * deriv (muAt 2 3 (ENNReal.ofReal 2)) r -
      pairLpNorm (ENNReal.ofReal 2) (3 + 6 / 2) ((N : ℝ) - 6 / 3) := by linarith
  have habs_gt1 : 1 < |pairLpNorm (ENNReal.ofReal 2) 3 (N : ℝ) +
      6 * deriv (muAt 2 3 (ENNReal.ofReal 2)) r -
      pairLpNorm (ENNReal.ofReal 2) (3 + 6 / 2) ((N : ℝ) - 6 / 3)| :=
    lt_of_lt_of_le hval_gt1 (le_abs_self _)
  have hrhs_lt1 : k₂ * (6 : ℝ) ^ 2 / (3 * (N : ℝ) + 6) < 1 := by
    rw [div_lt_one hx_pos]
    linarith
  linarith

/-- **Counterexample 2b** (Lemma 1 `\label{muprops}` `paper.tex:L67` & Lemma 2 `\label{approx}`
`paper.tex:L103-L107`): at $t = \frac{3}{2} \in (1, 2)$, the Taylor remainder ratio at $r_1 = 0$
blows up as $r_2 \to 0^+$, so no finite constant $K$ satisfies
$|\mu_{3/2}(0) + r \mu_{3/2}'(0) - \mu_{3/2}(r)| \le K r^2$ on $[0, 1]$, justifying compact
interior subintervals $[u, v] \subset (0, 1)$ for $1 < t < 2$ in `approx_compact_Ioo`. -/
theorem counterexample_approx_three_halves_boundary {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    ¬ ∃ K : ℝ, ∀ r ∈ Icc (0 : ℝ) 1,
      |muAt a₁ a₂ (ENNReal.ofReal (3 / 2 : ℝ)) 0 +
          r * deriv (muAt a₁ a₂ (ENNReal.ofReal (3 / 2 : ℝ))) 0 -
          muAt a₁ a₂ (ENNReal.ofReal (3 / 2 : ℝ)) r| ≤ K * r ^ 2 := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  rintro ⟨K, hK⟩
  let M : ℝ := max 1 K
  have hM1_pos : 0 < M + 1 := by
    dsimp [M]
    positivity
  let c : ℝ := 1 / (3 * (a₂ : ℝ) ^ (3 / 2 : ℝ) * (1 / (a₁ : ℝ)) ^ (1 / 2 : ℝ))
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  let r : ℝ := min (1 / 2) ((c / (2 * (M + 1))) ^ 2)
  have hr_pos : 0 < r := by
    dsimp [r]
    exact lt_min (by norm_num) (sq_pos_of_pos (div_pos hc_pos (by positivity)))
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr_pos.le, by linarith⟩
  have hbound := hK r hr_icc
  have ht32 : (1 : ℝ) < 3 / 2 := by norm_num
  have ht32_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht32.le
  have hmu0 : muAt a₁ a₂ (ENNReal.ofReal (3 / 2 : ℝ)) 0 = 1 / (a₁ : ℝ) :=
    (muprops_endpoints ha₁ ha ht32_enn).1
  have hd0 : deriv (muAt a₁ a₂ (ENNReal.ofReal (3 / 2 : ℝ))) 0 = -1 / (a₁ : ℝ) :=
    deriv_muAt_zero ha₁ ha₂ ht32
  have hlin_eq : muAt a₁ a₂ (ENNReal.ofReal (3 / 2 : ℝ)) 0 +
      r * deriv (muAt a₁ a₂ (ENNReal.ofReal (3 / 2 : ℝ))) 0 = (1 - r) / (a₁ : ℝ) := by
    rw [hmu0, hd0]
    ring
  let X : ℝ := ((1 - r) / (a₁ : ℝ)) ^ (3 / 2 : ℝ)
  let Y : ℝ := (r / (a₂ : ℝ)) ^ (3 / 2 : ℝ)
  have hu_pos : 0 < (1 - r) / (a₁ : ℝ) := div_pos (by linarith) ha₁_pos
  have hv_pos : 0 < r / (a₂ : ℝ) := div_pos hr_pos ha₂_pos
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hu_pos _
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hv_pos _
  have hX_pow : X ^ (2 / 3 : ℝ) = (1 - r) / (a₁ : ℝ) := by
    dsimp [X]
    rw [← Real.rpow_mul hu_pos.le]
    norm_num
  have hmu_r : muAt a₁ a₂ (ENNReal.ofReal (3 / 2 : ℝ)) r = (X + Y) ^ (2 / 3 : ℝ) := by
    rw [muAt_ofReal_eq (a₁ := a₁) (a₂ := a₂) (by norm_num : (0 : ℝ) < 3 / 2) hr_icc]
    have hexp : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
    rw [hexp]
  have hX_lt_XY : X < X + Y := lt_add_of_pos_right X hY_pos
  have hcont_23 : ContinuousOn (fun z : ℝ ↦ z ^ (2 / 3 : ℝ)) (Icc X (X + Y)) :=
    (Continuous.continuousOn continuous_id).rpow_const fun z hz ↦
      Or.inl (lt_of_lt_of_le hX_pos hz.1).ne'
  have hderiv_23 : ∀ z ∈ Ioo X (X + Y),
      HasDerivAt (fun w : ℝ ↦ w ^ (2 / 3 : ℝ)) ((2 / 3 : ℝ) * z ^ (-1 / 3 : ℝ)) z := by
    intro z hz
    have hz_pos : 0 < z := lt_trans hX_pos hz.1
    have hd := (hasDerivAt_id z).rpow_const (p := (2 / 3 : ℝ)) (Or.inl hz_pos.ne')
    refine hd.congr_deriv ?_
    dsimp only [id]
    have he : (2 / 3 : ℝ) - 1 = -1 / 3 := by norm_num
    rw [he]
    ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ ↦ w ^ (2 / 3 : ℝ))
    (fun z : ℝ ↦ (2 / 3 : ℝ) * z ^ (-1 / 3 : ℝ)) hX_lt_XY hcont_23 hderiv_23
  have hXY_le : X + Y ≤ 2 * (1 / (a₁ : ℝ)) ^ (3 / 2 : ℝ) := by
    have hX_le : X ≤ (1 / (a₁ : ℝ)) ^ (3 / 2 : ℝ) := by
      dsimp [X]
      exact Real.rpow_le_rpow hu_pos.le
        (div_le_div_of_nonneg_right (by linarith) ha₁_pos.le) (by norm_num)
    have hY_le : Y ≤ (1 / (a₁ : ℝ)) ^ (3 / 2 : ℝ) := by
      dsimp [Y]
      refine Real.rpow_le_rpow hv_pos.le ?_ (by norm_num)
      calc
        r / (a₂ : ℝ) ≤ 1 / (a₂ : ℝ) := div_le_div_of_nonneg_right (by linarith) ha₂_pos.le
        _ ≤ 1 / (a₁ : ℝ) := one_div_le_one_div_of_le ha₁_pos (Nat.cast_le.mpr ha.le)
    linarith
  have hξ_pos : 0 < ξ := lt_trans hX_pos hξ.1
  have hξ_le : ξ ≤ 8 * (1 / (a₁ : ℝ)) ^ (3 / 2 : ℝ) := by
    linarith [Real.rpow_pos_of_pos (div_pos one_pos ha₁_pos) (3 / 2 : ℝ), hξ.2]
  have hpow_ge : 1 / (2 * (1 / (a₁ : ℝ)) ^ (1 / 2 : ℝ)) ≤ ξ ^ (-1 / 3 : ℝ) := by
    have hneg13 : (-1 / 3 : ℝ) = -(1 / 3 : ℝ) := by norm_num
    have hbase : (8 * (1 / (a₁ : ℝ)) ^ (3 / 2 : ℝ)) ^ (-1 / 3 : ℝ) =
        1 / (2 * (1 / (a₁ : ℝ)) ^ (1 / 2 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
      have h8 : (8 : ℝ) ^ (-1 / 3 : ℝ) = 1 / 2 := by
        have h8_eq : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [h8_eq, ← Real.rpow_mul zero_le_two]
        norm_num
      have hexp : (3 / 2 : ℝ) * (-1 / 3) = -(1 / 2 : ℝ) := by norm_num
      rw [h8, hexp, Real.rpow_neg (by positivity)]
      ring
    rw [← hbase, hneg13, Real.rpow_neg (by positivity), Real.rpow_neg hξ_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
      (Real.rpow_le_rpow hξ_pos.le hξ_le (by norm_num))
  have hdiff_eq : (X + Y) ^ (2 / 3 : ℝ) - X ^ (2 / 3 : ℝ) =
      (2 / 3 : ℝ) * ξ ^ (-1 / 3 : ℝ) * Y := by
    have hsub_xy : X + Y - X = Y := by ring
    rw [hsub_xy] at hslope
    exact ((eq_div_iff hY_pos.ne').mp hslope).symm
  have hrem_ge : c * r ^ (3 / 2 : ℝ) ≤ (X + Y) ^ (2 / 3 : ℝ) - X ^ (2 / 3 : ℝ) := by
    rw [hdiff_eq]
    have hY_eq : Y = r ^ (3 / 2 : ℝ) / (a₂ : ℝ) ^ (3 / 2 : ℝ) :=
      Real.div_rpow hr_pos.le ha₂_pos.le (3 / 2 : ℝ)
    rw [hY_eq]
    calc
      c * r ^ (3 / 2 : ℝ) =
          (2 / 3 : ℝ) * (1 / (2 * (1 / (a₁ : ℝ)) ^ (1 / 2 : ℝ))) *
            (r ^ (3 / 2 : ℝ) / (a₂ : ℝ) ^ (3 / 2 : ℝ)) := by
        dsimp [c]
        field_simp
      _ ≤ (2 / 3 : ℝ) * ξ ^ (-1 / 3 : ℝ) * (r ^ (3 / 2 : ℝ) / (a₂ : ℝ) ^ (3 / 2 : ℝ)) := by
        gcongr
  have habs_rem :
      |muAt a₁ a₂ (ENNReal.ofReal (3 / 2 : ℝ)) 0 +
          r * deriv (muAt a₁ a₂ (ENNReal.ofReal (3 / 2 : ℝ))) 0 -
          muAt a₁ a₂ (ENNReal.ofReal (3 / 2 : ℝ)) r| =
        (X + Y) ^ (2 / 3 : ℝ) - X ^ (2 / 3 : ℝ) := by
    rw [hlin_eq, hmu_r, ← hX_pow, abs_sub_comm,
      abs_of_nonneg (le_trans (by positivity) hrem_ge)]
  rw [habs_rem] at hbound
  have hle_K : c * r ^ (3 / 2 : ℝ) ≤ (M + 1) * r ^ 2 := by
    have hKM : K ≤ M + 1 := by
      dsimp [M]
      linarith [le_max_right 1 K]
    exact le_trans hrem_ge (le_trans hbound (mul_le_mul_of_nonneg_right hKM (sq_nonneg r)))
  have hr_sqrt_le : r ^ (1 / 2 : ℝ) ≤ c / (2 * (M + 1)) := by
    have hr_le_sq : r ≤ (c / (2 * (M + 1))) ^ 2 := min_le_right _ _
    have hpos_cm : 0 < c / (2 * (M + 1)) := div_pos hc_pos (by positivity)
    calc
      r ^ (1 / 2 : ℝ) ≤ ((c / (2 * (M + 1))) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hr_pos.le hr_le_sq (by norm_num)
      _ = c / (2 * (M + 1)) := by
        rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hpos_cm.le]
        norm_num
  have hr2_split : r ^ (2 : ℕ) = r ^ (3 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_add hr_pos]
    norm_num
  rw [hr2_split] at hle_K
  have hr32_pos : 0 < r ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr_pos _
  have hc_le : c ≤ (M + 1) * r ^ (1 / 2 : ℝ) := by
    have h1 : c * r ^ (3 / 2 : ℝ) ≤ ((M + 1) * r ^ (1 / 2 : ℝ)) * r ^ (3 / 2 : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right h1 hr32_pos
  have hprod_le : (M + 1) * r ^ (1 / 2 : ℝ) ≤ c / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hr_sqrt_le hM1_pos.le
    have h2 : (M + 1) * (c / (2 * (M + 1))) = c / 2 := by
      field_simp [hM1_pos.ne']
    linarith
  linarith

/-- **Counterexample 3** (Proposition 4, `\label{bigTprop}`, `paper.tex:L412-L414`): for every
$0 < a_1 < a_2$ and $t \ge 1$, $|\mu_t(r_0(t))| = \frac{1}{a_2}$ identically, so no threshold $T$
can satisfy $|\mu_t(r_0(t))| > \frac{1}{a_2}$ for all $t \in (T, \infty)$ without the derivative
prime (`|\mu_t'(r_0(t))| > 1 / a_2`, proved in `proposition_4_bigTprop`). -/
theorem counterexample_bigTprop_missing_deriv_prime {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    (∀ t : ℝ, 1 ≤ t → |muAt a₁ a₂ (ENNReal.ofReal t) (r0Real a₁ a₂ t)| = 1 / (a₂ : ℝ)) ∧
      ¬ ∃ T : ℝ, ∀ t > T,
        1 / (a₂ : ℝ) < |muAt a₁ a₂ (ENNReal.ofReal t) (r0Real a₁ a₂ t)| := by
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  have hval : ∀ t : ℝ, 1 ≤ t →
      |muAt a₁ a₂ (ENNReal.ofReal t) (r0Real a₁ a₂ t)| = 1 / (a₂ : ℝ) := by
    intro t ht
    have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ht
    have heq := (isLeast_r0 ha₁ ha ht_enn).1.2
    rw [r0Real_apply, heq, abs_of_pos (by positivity)]
  refine ⟨hval, ?_⟩
  rintro ⟨T, hT⟩
  let t : ℝ := max 2 (T + 1)
  have ht_gt_T : T < t := lt_of_lt_of_le (by linarith) (le_max_right 2 (T + 1))
  have ht_ge1 : 1 ≤ t := le_trans one_le_two (le_max_left 2 (T + 1))
  have hlt := hT t ht_gt_T
  rw [hval t ht_ge1] at hlt
  exact lt_irrefl _ hlt

end Papers.arxiv_2404_02310
