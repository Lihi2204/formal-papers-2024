module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.StochasticCounterexampleSetup

/-!
# Single-Step Transitions of the Stochastic Counterexample

Proves single-step and idle-run transition lemmas for the deterministic and coin-conditioned
counterexample process in `StochasticCounterexampleSetup` (`ce_idle_run`, `ce_step_true`,
`ce_step_false_ge3`, `ce_step_false_zero_or_mid`, `ce_step_false_half_to_one`,
`ce_step_false_two_to_three`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01413

open Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal ENNReal Papers.arxiv_2409_01413

section Steps

/-- Subspace projection onto `{0}` leaves `vec2 a 0` invariant. -/
lemma subspaceProj_zero_vec2 (a : ℝ) :
    subspaceProj ({0} : Finset (Fin 2)) (vec2 a 0) = vec2 a 0 := by
  ext i; fin_cases i <;> simp [subspaceProj_apply, vec2_ofLp_zero, vec2_ofLp_one]

private lemma subspaceProj_one_vec2 (a : ℝ) :
    subspaceProj ({1} : Finset (Fin 2)) (vec2 a 0) = 0 := by
  ext i; fin_cases i <;> simp [subspaceProj_apply, vec2_ofLp_one]

/-- The counterexample iterate vanishes iff its negated first coordinate vanishes. -/
lemma ceX_eq_zero_iff (R₀ k : ℕ) (ω : ℕ → Bool) :
    ceX R₀ k ω = 0 ↔ -(ceX R₀ k ω).ofLp 0 = 0 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  ext i; fin_cases i
  · change (ceX R₀ k ω).ofLp 0 = 0; linarith
  · exact (ceX_ofLp_one_and_delta R₀ k ω).1

private lemma ceI_eq_one_of (R₀ k : ℕ) (ω : ℕ → Bool)
    (hx : ceX R₀ k ω = 0) (hnb : ¬ ∃ m, k = blockStart R₀ m) : ceI R₀ k ω = {1} := by
  rw [ceI_def]
  exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd ⟨hx, hnb⟩ h

/-- Active support equals `{0}` whenever the iterate is nonzero or at a block start. -/
lemma ceI_eq_zero_of (R₀ k : ℕ) (ω : ℕ → Bool)
    (h : ceX R₀ k ω ≠ 0 ∨ ∃ m, k = blockStart R₀ m) : ceI R₀ k ω = {0} := by
  rw [ceI_def]
  exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hc ↦
    h.elim (fun hne ↦ absurd hc.1 hne) (fun hm ↦ absurd hm hc.2)

private lemma cos_ge_seven_eighths {xc : ℝ} (h0 : 0 ≤ xc) (h1 : xc ≤ (1 / 2 : ℝ) ^ 9) :
    (7 / 8 : ℝ) ≤ Real.cos xc := by
  have hl := Real.lipschitzWith_cos.dist_le_mul xc 0
  rw [Real.dist_eq, Real.dist_eq, Real.cos_zero, sub_zero, NNReal.coe_one, one_mul,
    abs_of_nonneg h0] at hl
  have hle := (abs_le.mp hl).1
  norm_num at h1; linarith

private lemma sin_lt_sin_of_small {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ (1 / 2 : ℝ) ^ 9) : Real.sin a < Real.sin b := by
  have hcos : (7 / 8 : ℝ) ≤ Real.cos a := cos_ge_seven_eighths ha (by linarith)
  have htay := (abs_le.mp (ceObj_taylor_bound (vec2 a 0) (vec2 b 0))).1
  have hdiff : vec2 b 0 - vec2 a 0 = vec2 (b - a) 0 := by
    ext i; fin_cases i <;> simp [vec2_ofLp_zero, vec2_ofLp_one]
  rw [gradient_ceObj, inner_vec2_zero, hdiff, norm_vec2_zero, sq_abs,
    ceObj_apply, ceObj_apply] at htay
  simp only [vec2_ofLp_zero] at htay
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_le : b - a ≤ (1 / 2 : ℝ) ^ 9 := by linarith
  norm_num at hba_le
  nlinarith

private lemma ceAcc_eq_false_of_not_accepted {R₀ k : ℕ} {ω : ℕ → Bool}
    (h : ¬ IsAcceptedLiteral (3 / 4) 1 (ceDelta R₀ k ω) (ceI R₀ k ω) (ceG R₀ k ω)
      (ceF0 R₀ k ω) (ceFs R₀ k ω)) : ceAcc R₀ k ω = false := by
  cases hc : ceAcc R₀ k ω with
  | false => rfl
  | true => exact absurd ((ceAcc_eq_true_iff R₀ k ω).mp hc) h

private lemma ce_idle_step (R₀ k : ℕ) (ω : ℕ → Bool)
    (hx : ceX R₀ k ω = 0) (hnb : ¬ ∃ m, k = blockStart R₀ m) :
    ceX R₀ (k + 1) ω = 0 ∧ ceDelta R₀ (k + 1) ω = (1 / 2 : ℝ) * ceDelta R₀ k ω := by
  have hI : ceI R₀ k ω = {1} := ceI_eq_one_of R₀ k ω hx hnb
  have hG : ceG R₀ k ω = vec2 (1 / 2) 0 := by simp [ceG_def, hI]
  have hacc : ceAcc R₀ k ω = false := ceAcc_eq_false_of_not_accepted fun hlit ↦ by
    rw [isAcceptedLiteral_iff, hI, hG, subspaceProj_one_vec2, norm_zero] at hlit
    linarith [(ceX_ofLp_one_and_delta R₀ k ω).2.1]
  rw [ceX_succ, ceDelta_succ, hacc, nextIterate_false, nextRadius_false]
  exact ⟨hx, by norm_num⟩

/-- Idle runs starting from `0` and avoiding `blockStart` keep the iterate at `0` and halve `Δ`. -/
lemma ce_idle_run (R₀ a : ℕ) (ω : ℕ → Bool) (hx : ceX R₀ a ω = 0) :
    ∀ n : ℕ, (∀ j < n, ¬ ∃ m, a + j = blockStart R₀ m) →
      ceX R₀ (a + n) ω = 0 ∧ ceDelta R₀ (a + n) ω = (1 / 2 : ℝ) ^ n * ceDelta R₀ a ω := by
  intro n; induction n with
  | zero => intro _; simp [hx]
  | succ n ih =>
    intro hnb
    rcases ih fun j hj ↦ hnb j (by omega) with ⟨hxn, hdn⟩
    rcases ce_idle_step R₀ (a + n) ω hxn (hnb n (by omega)) with ⟨hxs, hds⟩
    exact ⟨by simpa [Nat.add_assoc] using hxs,
      by rw [show a + (n + 1) = a + n + 1 by omega, hds, hdn]; ring⟩

private lemma ce_grad_step (R₀ k : ℕ) (ω : ℕ → Bool)
    (hI : ceI R₀ k ω = {0}) (hG : ceG R₀ k ω = gradient ceObj (ceX R₀ k ω))
    (hF0 : ceF0 R₀ k ω = ceObj (ceX R₀ k ω))
    (hFs : ceFs R₀ k ω = ceObj (subspaceClippedTrialPoint (1 / 2) (ceDelta R₀ k ω)
      (ceI R₀ k ω) (ceX R₀ k ω) (ceG R₀ k ω)))
    (hdle : ceDelta R₀ k ω ≤ (1 / 2 : ℝ) ^ 10)
    (hxc0 : 0 ≤ -(ceX R₀ k ω).ofLp 0) (hxc1 : -(ceX R₀ k ω).ofLp 0 ≤ (1 / 2 : ℝ) ^ 9) :
    -(ceX R₀ (k + 1) ω).ofLp 0 = -(ceX R₀ k ω).ofLp 0 + ceDelta R₀ k ω ∧
      ceDelta R₀ (k + 1) ω = 2 * ceDelta R₀ k ω := by
  set x := ceX R₀ k ω; set d := ceDelta R₀ k ω; set xc := -x.ofLp 0
  have hdpos : 0 < d := (ceX_ofLp_one_and_delta R₀ k ω).2.1
  have hcos : (7 / 8 : ℝ) ≤ Real.cos xc := cos_ge_seven_eighths hxc0 hxc1
  have hcos_eq : Real.cos (x.ofLp 0) = Real.cos xc := by
    rw [show x.ofLp 0 = -xc by ring, Real.cos_neg]
  have hPG : subspaceProj (ceI R₀ k ω) (ceG R₀ k ω) = vec2 ((1 / 2 : ℝ) * Real.cos xc) 0 := by
    rw [hI, hG, gradient_ceObj, hcos_eq, subspaceProj_zero_vec2]
  have hnormPG : ‖subspaceProj (ceI R₀ k ω) (ceG R₀ k ω)‖ = (1 / 2 : ℝ) * Real.cos xc := by
    rw [hPG, norm_vec2_zero, abs_of_pos (by linarith)]
  have hPG_ne : subspaceProj (ceI R₀ k ω) (ceG R₀ k ω) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnormPG; linarith
  have htau : clippedStepScale (1 / 2) d (subspaceProj (ceI R₀ k ω) (ceG R₀ k ω)) =
      d / ((1 / 2 : ℝ) * Real.cos xc) := by
    rw [clippedStepScale_eq_div_of_le (by norm_num) hPG_ne (by norm_num at hdle; linarith),
      hnormPG]
  set xHat := subspaceClippedTrialPoint (1 / 2) d (ceI R₀ k ω) x (ceG R₀ k ω)
  have hxHat0 : xHat.ofLp 0 = -(xc + d) := by
    simp only [xHat, subspaceClippedTrialPoint_apply, hI, Finset.mem_singleton, ↓reduceIte]
    rw [← hI, htau, hG, gradient_ceObj, hcos_eq, vec2_ofLp_zero]
    change x.ofLp 0 - d / ((1 / 2 : ℝ) * Real.cos xc) * ((1 / 2 : ℝ) * Real.cos xc) = -(xc + d)
    rw [div_mul_cancel₀ _ (by linarith : (1 / 2 : ℝ) * Real.cos xc ≠ 0)]; ring
  have hdiff : xHat - x = vec2 (-d) 0 := by
    ext i; fin_cases i
    · change xHat.ofLp 0 - x.ofLp 0 = (vec2 (-d) 0).ofLp 0
      rw [vec2_ofLp_zero, hxHat0]; ring
    · change xHat.ofLp 1 - x.ofLp 1 = (vec2 (-d) 0).ofLp 1
      rw [vec2_ofLp_one,
        show xHat.ofLp 1 = 0 by simp [xHat, subspaceClippedTrialPoint_apply, hI],
        (ceX_ofLp_one_and_delta R₀ k ω).1, sub_zero]
  have htay := (abs_le.mp (ceObj_taylor_bound x xHat)).2
  rw [gradient_ceObj, hcos_eq, inner_vec2_zero, hdiff, vec2_ofLp_zero, norm_vec2_zero,
    abs_neg, abs_of_pos hdpos] at htay
  have hacc : ceAcc R₀ k ω = true := by
    rw [ceAcc_eq_true_iff, isAcceptedLiteral_iff, hF0, hFs, hnormPG]
    refine ⟨?_, by norm_num at hdle; linarith⟩
    rw [le_div_iff₀ (mul_pos (by linarith) hdpos)]
    have hsq : d ^ 2 ≤ ((1 / 2 : ℝ) * Real.cos xc) * d := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by norm_num at hdle; linarith) hdpos.le
    linarith
  rw [ceX_succ, ceDelta_succ, hacc, nextIterate_true, nextRadius_true]
  exact ⟨by rw [hxHat0]; ring, min_eq_left (by norm_num at hdle; linarith)⟩

/-- On a `true` even coin flip in `{0}`, the iterate advances by `Δ` and `Δ` doubles. -/
lemma ce_step_true (R₀ k : ℕ) (ω : ℕ → Bool)
    (hI : ceI R₀ k ω = {0}) (hω : ω (2 * k) = true)
    (hdle : ceDelta R₀ k ω ≤ (1 / 2 : ℝ) ^ 10)
    (hxc0 : 0 ≤ -(ceX R₀ k ω).ofLp 0) (hxc1 : -(ceX R₀ k ω).ofLp 0 ≤ (1 / 2 : ℝ) ^ 9) :
    -(ceX R₀ (k + 1) ω).ofLp 0 = -(ceX R₀ k ω).ofLp 0 + ceDelta R₀ k ω ∧
      ceDelta R₀ (k + 1) ω = 2 * ceDelta R₀ k ω :=
  ce_grad_step R₀ k ω hI
    (by simp [ceG_def, show ceI R₀ k ω ≠ {1} by rw [hI]; decide, hω])
    (by simp [ceF0_def, hω]) (by simp [ceFs_def, hω]) hdle hxc0 hxc1

/-- When `-x₀ ≥ 3Δ` in `{0}`, even on a `false` coin flip the step acts as a gradient step. -/
lemma ce_step_false_ge3 (R₀ k : ℕ) (ω : ℕ → Bool)
    (hI : ceI R₀ k ω = {0})
    (hge : 3 * ceDelta R₀ k ω ≤ -(ceX R₀ k ω).ofLp 0)
    (hdle : ceDelta R₀ k ω ≤ (1 / 2 : ℝ) ^ 10) (hxc1 : -(ceX R₀ k ω).ofLp 0 ≤ (1 / 2 : ℝ) ^ 9) :
    -(ceX R₀ (k + 1) ω).ofLp 0 = -(ceX R₀ k ω).ofLp 0 + ceDelta R₀ k ω ∧
      ceDelta R₀ (k + 1) ω = 2 * ceDelta R₀ k ω := by
  have hdpos := (ceX_ofLp_one_and_delta R₀ k ω).2.1
  have hne : ceI R₀ k ω ≠ {1} := by rw [hI]; decide
  refine ce_grad_step R₀ k ω hI ?_ ?_ ?_ hdle (by linarith) hxc1
  · rw [ceG_def]
    split_ifs <;> first | rfl | (exfalso; linarith) | (exfalso; simp_all)
  · rw [ceF0_def]; split_ifs with h <;> [exfalso; rfl]
    rcases h.2.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rw [ceFs_def]; split_ifs with h <;> [exfalso; rfl]
    rcases h.2.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- On a `false` even coin flip at `0` or in `(Δ, 2Δ)`, the step rejects and halves `Δ`. -/
lemma ce_step_false_zero_or_mid (R₀ k : ℕ) (ω : ℕ → Bool)
    (hI : ceI R₀ k ω = {0}) (hω : ω (2 * k) = false)
    (hcase : -(ceX R₀ k ω).ofLp 0 = 0 ∨
      (ceDelta R₀ k ω < -(ceX R₀ k ω).ofLp 0 ∧ -(ceX R₀ k ω).ofLp 0 < 2 * ceDelta R₀ k ω)) :
    ceX R₀ (k + 1) ω = ceX R₀ k ω ∧ ceDelta R₀ (k + 1) ω = ceDelta R₀ k ω / 2 := by
  have hdpos := (ceX_ofLp_one_and_delta R₀ k ω).2.1
  have hne : ceI R₀ k ω ≠ {1} := by rw [hI]; decide
  have hG : ceG R₀ k ω = 0 := by
    rcases hcase with h0 | ⟨h1, h2⟩ <;>
      (rw [ceG_def]
       split_ifs <;> first | rfl | (exfalso; linarith) | (exfalso; simp_all))
  have hacc : ceAcc R₀ k ω = false := ceAcc_eq_false_of_not_accepted fun hlit ↦ by
    rw [isAcceptedLiteral_iff, hG, subspaceProj_zero, norm_zero] at hlit; linarith
  rw [ceX_succ, ceDelta_succ, hacc, nextIterate_false, nextRadius_false]
  exact ⟨rfl, by ring⟩

private lemma ce_fake_step (R₀ k : ℕ) (ω : ℕ → Bool) {c : ℝ}
    (hI : ceI R₀ k ω = {0}) (hG : ceG R₀ k ω = vec2 (-2 * c) 0)
    (hclo : ceDelta R₀ k ω / 2 ≤ c) (hchi : c ≤ ceDelta R₀ k ω)
    (hcxc : c ≤ -(ceX R₀ k ω).ofLp 0) (hdle : ceDelta R₀ k ω ≤ (1 / 2 : ℝ) ^ 10)
    (hxc1 : -(ceX R₀ k ω).ofLp 0 ≤ (1 / 2 : ℝ) ^ 9) :
    (ceF0 R₀ k ω = 1 → ceFs R₀ k ω = 0 →
      -(ceX R₀ (k + 1) ω).ofLp 0 = -(ceX R₀ k ω).ofLp 0 - c ∧
        ceDelta R₀ (k + 1) ω = 2 * ceDelta R₀ k ω) ∧
    (ceF0 R₀ k ω = ceObj (ceX R₀ k ω) →
      ceFs R₀ k ω = ceObj (subspaceClippedTrialPoint (1 / 2) (ceDelta R₀ k ω)
        (ceI R₀ k ω) (ceX R₀ k ω) (ceG R₀ k ω)) →
      ceX R₀ (k + 1) ω = ceX R₀ k ω ∧ ceDelta R₀ (k + 1) ω = ceDelta R₀ k ω / 2) := by
  have hdpos := (ceX_ofLp_one_and_delta R₀ k ω).2.1
  have hPG : subspaceProj (ceI R₀ k ω) (ceG R₀ k ω) = vec2 (-2 * c) 0 := by
    rw [hI, hG, subspaceProj_zero_vec2]
  have hnormPG : ‖subspaceProj (ceI R₀ k ω) (ceG R₀ k ω)‖ = 2 * c := by
    rw [hPG, norm_vec2_zero, show -2 * c = -(2 * c) by ring, abs_neg, abs_of_pos (by linarith)]
  have hPG_ne : subspaceProj (ceI R₀ k ω) (ceG R₀ k ω) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnormPG; linarith
  have htau : clippedStepScale (1 / 2) (ceDelta R₀ k ω)
      (subspaceProj (ceI R₀ k ω) (ceG R₀ k ω)) = 1 / 2 :=
    clippedStepScale_eq_self_of_le (by norm_num) hPG_ne (by linarith)
  set xHat := subspaceClippedTrialPoint (1 / 2) (ceDelta R₀ k ω)
    (ceI R₀ k ω) (ceX R₀ k ω) (ceG R₀ k ω)
  have hxHat0 : xHat.ofLp 0 = -(-(ceX R₀ k ω).ofLp 0 - c) := by
    simp only [xHat, subspaceClippedTrialPoint_apply, hI, Finset.mem_singleton, ↓reduceIte]
    rw [← hI, htau, hG, vec2_ofLp_zero]
    change (ceX R₀ k ω).ofLp 0 - (1 / 2 : ℝ) * (-2 * c) = _; ring
  constructor
  · intro hF0 hFs
    have hacc : ceAcc R₀ k ω = true := by
      rw [ceAcc_eq_true_iff, isAcceptedLiteral_iff, hF0, hFs, hnormPG]
      refine ⟨?_, by linarith⟩
      rw [le_div_iff₀ (mul_pos (by linarith) hdpos)]
      have hprod : c * ceDelta R₀ k ω ≤ ((1 / 2 : ℝ) ^ 10) * ((1 / 2 : ℝ) ^ 10) :=
        mul_le_mul (by linarith) hdle hdpos.le (by positivity)
      norm_num at hprod; linarith
    rw [ceX_succ, ceDelta_succ, hacc, nextIterate_true, nextRadius_true]
    exact ⟨by change -xHat.ofLp 0 = _; rw [hxHat0]; ring,
      min_eq_left (by norm_num at hdle; linarith)⟩
  · intro hF0 hFs
    have hsin : Real.sin (-(ceX R₀ k ω).ofLp 0 - c) < Real.sin (-(ceX R₀ k ω).ofLp 0) :=
      sin_lt_sin_of_small (by linarith) (by linarith) hxc1
    have hsin0 : Real.sin ((ceX R₀ k ω).ofLp 0) = -Real.sin (-(ceX R₀ k ω).ofLp 0) := by
      rw [← Real.sin_neg, neg_neg]
    have hneg : ceObj (ceX R₀ k ω) - ceObj xHat < 0 := by
      rw [ceObj_apply, ceObj_apply, hxHat0, Real.sin_neg, hsin0]; linarith
    have hacc : ceAcc R₀ k ω = false := ceAcc_eq_false_of_not_accepted fun hlit ↦ by
      rw [isAcceptedLiteral_iff, hF0, hFs, hnormPG,
        le_div_iff₀ (mul_pos (by linarith) hdpos)] at hlit
      have hpos : 0 < 2 * c * ceDelta R₀ k ω := mul_pos (by linarith) hdpos
      linarith
    rw [ceX_succ, ceDelta_succ, hacc, nextIterate_false, nextRadius_false]
    exact ⟨rfl, by ring⟩

/-- When `-x₀ ∈ [Δ / 2, Δ]` on a `false` even coin, an odd `false` coin resets `ceX` to `0`. -/
lemma ce_step_false_half_to_one (R₀ k : ℕ) (ω : ℕ → Bool)
    (hI : ceI R₀ k ω = {0}) (hω : ω (2 * k) = false)
    (hlo : ceDelta R₀ k ω / 2 ≤ -(ceX R₀ k ω).ofLp 0)
    (hhi : -(ceX R₀ k ω).ofLp 0 ≤ ceDelta R₀ k ω)
    (hdle : ceDelta R₀ k ω ≤ (1 / 2 : ℝ) ^ 10) :
    (ω (2 * k + 1) = false → ceX R₀ (k + 1) ω = 0 ∧
      ceDelta R₀ (k + 1) ω = 2 * ceDelta R₀ k ω) ∧
    (ω (2 * k + 1) = true → ceX R₀ (k + 1) ω = ceX R₀ k ω ∧
      ceDelta R₀ (k + 1) ω = ceDelta R₀ k ω / 2) := by
  have hdpos := (ceX_ofLp_one_and_delta R₀ k ω).2.1
  have hne : ceI R₀ k ω ≠ {1} := by rw [hI]; decide
  have hG : ceG R₀ k ω = vec2 (-2 * -(ceX R₀ k ω).ofLp 0) 0 := by
    rw [ceG_def]
    split_ifs <;> first | rfl | (exfalso; linarith) | (exfalso; simp_all)
  have hxc1 : -(ceX R₀ k ω).ofLp 0 ≤ (1 / 2 : ℝ) ^ 9 :=
    hhi.trans (hdle.trans (by norm_num))
  rcases ce_fake_step R₀ k ω hI hG hlo hhi le_rfl hdle hxc1 with ⟨hf, ht⟩
  refine ⟨fun hω1 ↦ ?_, fun hω1 ↦ ht (by simp [ceF0_def, hω1]) (by simp [ceFs_def, hω1])⟩
  have hF0 : ceF0 R₀ k ω = 1 := by
    rw [ceF0_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hI, hω, hω1, Or.inl ⟨hlo, hhi⟩⟩ h
  have hFs : ceFs R₀ k ω = 0 := by
    rw [ceFs_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hI, hω, hω1, Or.inl ⟨hlo, hhi⟩⟩ h
  rcases hf hF0 hFs with ⟨hxc', hd'⟩
  exact ⟨(ceX_eq_zero_iff R₀ (k + 1) ω).mpr (by linarith), hd'⟩

/-- When `-x₀ ∈ [2Δ, 3Δ)` on a `false` even coin, an odd `false` coin decreases `-x₀` by `Δ`. -/
lemma ce_step_false_two_to_three (R₀ k : ℕ) (ω : ℕ → Bool)
    (hI : ceI R₀ k ω = {0}) (hω : ω (2 * k) = false)
    (hlo : 2 * ceDelta R₀ k ω ≤ -(ceX R₀ k ω).ofLp 0)
    (hhi : -(ceX R₀ k ω).ofLp 0 < 3 * ceDelta R₀ k ω)
    (hdle : ceDelta R₀ k ω ≤ (1 / 2 : ℝ) ^ 10) (hxc1 : -(ceX R₀ k ω).ofLp 0 ≤ (1 / 2 : ℝ) ^ 9) :
    (ω (2 * k + 1) = false → -(ceX R₀ (k + 1) ω).ofLp 0 = -(ceX R₀ k ω).ofLp 0 - ceDelta R₀ k ω ∧
      ceDelta R₀ (k + 1) ω = 2 * ceDelta R₀ k ω) ∧
    (ω (2 * k + 1) = true → ceX R₀ (k + 1) ω = ceX R₀ k ω ∧
      ceDelta R₀ (k + 1) ω = ceDelta R₀ k ω / 2) := by
  have hdpos := (ceX_ofLp_one_and_delta R₀ k ω).2.1
  have hne : ceI R₀ k ω ≠ {1} := by rw [hI]; decide
  have hG : ceG R₀ k ω = vec2 (-2 * ceDelta R₀ k ω) 0 := by
    rw [ceG_def]
    split_ifs <;> first | rfl | (exfalso; linarith) | (exfalso; simp_all)
  rcases ce_fake_step R₀ k ω hI hG (by linarith) le_rfl (by linarith) hdle hxc1 with ⟨hf, ht⟩
  refine ⟨fun hω1 ↦ hf ?_ ?_,
    fun hω1 ↦ ht (by simp [ceF0_def, hω1]) (by simp [ceFs_def, hω1])⟩
  · rw [ceF0_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hI, hω, hω1, Or.inr ⟨hlo, hhi⟩⟩ h
  · rw [ceFs_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hI, hω, hω1, Or.inr ⟨hlo, hhi⟩⟩ h

end Steps

end Papers.arxiv_2409_01413
