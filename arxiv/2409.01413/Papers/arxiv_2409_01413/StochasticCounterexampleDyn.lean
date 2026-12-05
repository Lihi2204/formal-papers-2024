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

public import Papers.arxiv_2409_01413.StochasticCounterexampleSteps

/-!
# Pathwise Dynamics of the Stochastic Counterexample

Proves block-level trajectory invariants and absorption upon hitting a `7`-step excursion window
(`windowHit`, `ceX_zero_to_blockEnd`, `ce_window_absorbs`) for the stochastic counterexample in
`StochasticCounterexampleSteps` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01413

open scoped InnerProductSpace Papers.arxiv_2409_01413

section Dynamics

private lemma pow_two_mul_half_le {j L : ℕ} (hj : j ≤ L) :
    (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (L + 10) ≤ (1 / 2 : ℝ) ^ 10 := by
  have h1 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (L + 10) = (1 / 2 : ℝ) ^ (L - j + 10) := by
    rw [show L + 10 = j + (L - j + 10) by omega, pow_add, ← mul_assoc, ← mul_pow]; norm_num
  rw [h1]; exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)

private lemma ce_block_invariant (R₀ m : ℕ) (ω : ℕ → Bool)
    (hx0 : ceX R₀ (blockStart R₀ m) ω = 0)
    (hd0 : ceDelta R₀ (blockStart R₀ m) ω ≤ (1 / 2 : ℝ) ^ (blockLen R₀ m + 10)) :
    ∀ j ≤ blockLen R₀ m,
      ceDelta R₀ (blockStart R₀ m + j) ω ≤ (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (blockLen R₀ m + 10) ∧
      0 ≤ -(ceX R₀ (blockStart R₀ m + j) ω).ofLp 0 ∧
      -(ceX R₀ (blockStart R₀ m + j) ω).ofLp 0 ≤
        ((2 : ℝ) ^ j - 1) * (1 / 2 : ℝ) ^ (blockLen R₀ m + 10) ∧
      (ceX R₀ (blockStart R₀ m + j) ω = 0 ∨
        (ceDelta R₀ (blockStart R₀ m + j) ω / 2 ≤ -(ceX R₀ (blockStart R₀ m + j) ω).ofLp 0 ∧
          -(ceX R₀ (blockStart R₀ m + j) ω).ofLp 0 < 6 * ceDelta R₀ (blockStart R₀ m + j) ω)) := by
  set k₀ := blockStart R₀ m; set L := blockLen R₀ m
  intro j; induction j with
  | zero =>
    intro _; simp only [Nat.add_zero, pow_zero, one_mul, sub_self, zero_mul]
    exact ⟨hd0, by simp [hx0], by simp [hx0], Or.inl hx0⟩
  | succ j ih =>
    intro hj; rcases ih (by omega) with ⟨hdj, hxc0, hxcj, hinv⟩
    set k := k₀ + j
    have hdle : ceDelta R₀ k ω ≤ (1 / 2 : ℝ) ^ 10 := hdj.trans (pow_two_mul_half_le (by omega))
    have hxc1 : -(ceX R₀ k ω).ofLp 0 ≤ (1 / 2 : ℝ) ^ 9 := by
      have h10 : (1 / 2 : ℝ) ^ 10 ≤ (1 / 2 : ℝ) ^ 9 := by norm_num
      have hstep : ((2 : ℝ) ^ j - 1) * (1 / 2 : ℝ) ^ (L + 10) ≤
          (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (L + 10) := by
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (L + 10)]
      exact hxcj.trans (hstep.trans ((pow_two_mul_half_le (by omega)).trans h10))
    have hdpos := (ceX_ofLp_one_and_delta R₀ k ω).2.1
    have hpow_succ : (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (L + 10) =
        2 * ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (L + 10)) := by ring
    have hpow_sub : ((2 : ℝ) ^ (j + 1) - 1) * (1 / 2 : ℝ) ^ (L + 10) =
        ((2 : ℝ) ^ j - 1) * (1 / 2 : ℝ) ^ (L + 10) +
          (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (L + 10) := by ring
    have hpow_nn : 0 ≤ (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (L + 10) := by positivity
    have hsub_nn : 0 ≤ ((2 : ℝ) ^ (j + 1) - 1) * (1 / 2 : ℝ) ^ (L + 10) :=
      mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
    rw [show k₀ + (j + 1) = k + 1 by omega]
    by_cases hidle : ceX R₀ k ω = 0 ∧ 0 < j
    · have hnb := not_exists_blockStart_between R₀ m k (by omega)
        (by have := blockStart_lt_succ R₀ m; omega)
      have hrun := ce_idle_run R₀ k ω hidle.1 1 fun i hi ↦ by
        have hi0 : i = 0 := by omega
        rw [hi0, Nat.add_zero]
        exact hnb
      rcases hrun with ⟨hxs, hds⟩
      rw [pow_one] at hds
      exact ⟨by rw [hds, hpow_succ]; linarith, by simp [hxs],
        by rw [hxs]; simpa using hsub_nn, Or.inl hxs⟩
    · have hI : ceI R₀ k ω = {0} := ceI_eq_zero_of R₀ k ω (by
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact Or.inr ⟨m, by simp [k, k₀]⟩
        · exact Or.inl fun h0 ↦ hidle ⟨h0, hjpos⟩)
      cases hω : ω (2 * k)
      · rcases hinv with hx_zero | ⟨hlo, hhi⟩
        · rcases ce_step_false_zero_or_mid R₀ k ω hI hω (Or.inl (by simp [hx_zero])) with
            ⟨hxs, hds⟩
          exact ⟨by rw [hds, hpow_succ]; linarith, by rw [hxs]; exact hxc0,
            by rw [hxs, hpow_sub]; linarith, Or.inl (hxs.trans hx_zero)⟩
        · by_cases hc1 : -(ceX R₀ k ω).ofLp 0 ≤ ceDelta R₀ k ω
          · rcases ce_step_false_half_to_one R₀ k ω hI hω hlo hc1 hdle with ⟨hf, ht⟩
            cases hω1 : ω (2 * k + 1)
            · rcases hf hω1 with ⟨hxs, hds⟩
              exact ⟨by rw [hds, hpow_succ]; linarith, by simp [hxs],
                by rw [hxs]; simpa using hsub_nn, Or.inl hxs⟩
            · rcases ht hω1 with ⟨hxs, hds⟩
              exact ⟨by rw [hds, hpow_succ]; linarith, by rw [hxs]; exact hxc0,
                by rw [hxs, hpow_sub]; linarith,
                Or.inr ⟨by rw [hxs, hds]; linarith, by rw [hxs, hds]; linarith⟩⟩
          · by_cases hc2 : -(ceX R₀ k ω).ofLp 0 < 2 * ceDelta R₀ k ω
            · rcases ce_step_false_zero_or_mid R₀ k ω hI hω (Or.inr ⟨by linarith, hc2⟩) with
                ⟨hxs, hds⟩
              exact ⟨by rw [hds, hpow_succ]; linarith, by rw [hxs]; exact hxc0,
                by rw [hxs, hpow_sub]; linarith,
                Or.inr ⟨by rw [hxs, hds]; linarith, by rw [hxs, hds]; linarith⟩⟩
            · by_cases hc3 : -(ceX R₀ k ω).ofLp 0 < 3 * ceDelta R₀ k ω
              · rcases ce_step_false_two_to_three R₀ k ω hI hω (by linarith) hc3 hdle hxc1 with
                  ⟨hf, ht⟩
                cases hω1 : ω (2 * k + 1)
                · rcases hf hω1 with ⟨hxs, hds⟩
                  exact ⟨by rw [hds, hpow_succ]; linarith, by linarith,
                    by rw [hxs, hpow_sub]; linarith,
                    Or.inr ⟨by rw [hxs, hds]; linarith, by rw [hxs, hds]; linarith⟩⟩
                · rcases ht hω1 with ⟨hxs, hds⟩
                  exact ⟨by rw [hds, hpow_succ]; linarith, by rw [hxs]; exact hxc0,
                    by rw [hxs, hpow_sub]; linarith,
                    Or.inr ⟨by rw [hxs, hds]; linarith, by rw [hxs, hds]; linarith⟩⟩
              · rcases ce_step_false_ge3 R₀ k ω hI (by linarith) hdle hxc1 with ⟨hxs, hds⟩
                exact ⟨by rw [hds, hpow_succ]; linarith, by linarith,
                  by rw [hxs, hpow_sub]; linarith,
                  Or.inr ⟨by rw [hxs, hds]; linarith, by rw [hxs, hds]; linarith⟩⟩
      · rcases ce_step_true R₀ k ω hI hω hdle hxc0 hxc1 with ⟨hxs, hds⟩
        refine ⟨by rw [hds, hpow_succ]; linarith, by linarith,
          by rw [hxs, hpow_sub]; linarith, Or.inr ?_⟩
        rcases hinv with hx_zero | ⟨hlo, hhi⟩
        · have hxc_zero : -(ceX R₀ k ω).ofLp 0 = 0 := by simp [hx_zero]
          exact ⟨by rw [hxs, hds, hxc_zero]; linarith, by rw [hxs, hds, hxc_zero]; linarith⟩
        · exact ⟨by rw [hxs, hds]; linarith, by rw [hxs, hds]; linarith⟩

/-- Coin-outcome pattern on a `7`-step window starting at `t` that guarantees absorption to `0`. -/
def windowHit (t : ℕ) (ω : ℕ → Bool) : Prop :=
  ω (2 * t) = true ∧ ω (2 * (t + 1)) = true ∧ ω (2 * (t + 2)) = true ∧ ω (2 * (t + 3)) = true ∧
  ω (2 * (t + 4)) = false ∧ ω (2 * (t + 4) + 1) = false ∧
  ω (2 * (t + 5)) = false ∧ ω (2 * (t + 5) + 1) = false ∧
  ω (2 * (t + 6)) = false ∧ ω (2 * (t + 6) + 1) = false

/-- Characterization of `windowHit` in terms of coordinate values. -/
lemma windowHit_iff (t : ℕ) (ω : ℕ → Bool) :
    windowHit t ω ↔
      ω (2 * t) = true ∧ ω (2 * (t + 1)) = true ∧ ω (2 * (t + 2)) = true ∧
      ω (2 * (t + 3)) = true ∧ ω (2 * (t + 4)) = false ∧ ω (2 * (t + 4) + 1) = false ∧
      ω (2 * (t + 5)) = false ∧ ω (2 * (t + 5) + 1) = false ∧
      ω (2 * (t + 6)) = false ∧ ω (2 * (t + 6) + 1) = false :=
  Iff.rfl

/-- Reaching `0` inside block `m` keeps the iterate at `0` through the end of block `m`. -/
lemma ceX_zero_to_blockEnd (R₀ m t : ℕ) (ω : ℕ → Bool)
    (ht1 : blockStart R₀ m < t) (ht2 : t ≤ blockStart R₀ m + blockLen R₀ m)
    (hx : ceX R₀ t ω = 0) :
    ceX R₀ (blockStart R₀ m + blockLen R₀ m) ω = 0 := by
  have hrun := ce_idle_run R₀ t ω hx (blockStart R₀ m + blockLen R₀ m - t) fun j hj ↦
    not_exists_blockStart_between R₀ m (t + j) (by omega)
      (by have := blockStart_lt_succ R₀ m; omega)
  simpa [Nat.add_sub_of_le ht2] using hrun.1

/-- Hitting a `7`-step window inside block `m` forces `ceX` back to `0` at the end of block `m`. -/
lemma ce_window_absorbs (R₀ m w : ℕ) (ω : ℕ → Bool)
    (hw : w < blockWindows R₀ m)
    (hx0 : ceX R₀ (blockStart R₀ m) ω = 0)
    (hd0 : ceDelta R₀ (blockStart R₀ m) ω ≤ (1 / 2 : ℝ) ^ (blockLen R₀ m + 10))
    (hhit : windowHit (blockStart R₀ m + 1 + 7 * w) ω) :
    ceX R₀ (blockStart R₀ m + blockLen R₀ m) ω = 0 := by
  set k₀ := blockStart R₀ m; set L := blockLen R₀ m; set t := k₀ + 1 + 7 * w
  have htL : t + 7 ≤ k₀ + L := by dsimp [t, L]; rw [blockLen_def]; omega
  have hinv := ce_block_invariant R₀ m ω hx0 hd0
  have hbounds : ∀ s ≤ 6, ceDelta R₀ (t + s) ω ≤ (1 / 2 : ℝ) ^ 10 ∧
      0 ≤ -(ceX R₀ (t + s) ω).ofLp 0 ∧ -(ceX R₀ (t + s) ω).ofLp 0 ≤ (1 / 2 : ℝ) ^ 9 := by
    intro s hs
    have hj : 1 + 7 * w + s ≤ L := by dsimp [L]; rw [blockLen_def]; omega
    rcases hinv (1 + 7 * w + s) hj with ⟨hdj, hxc0, hxcj, _⟩
    rw [show k₀ + (1 + 7 * w + s) = t + s by omega] at hdj hxc0 hxcj
    have hstep : ((2 : ℝ) ^ (1 + 7 * w + s) - 1) * (1 / 2 : ℝ) ^ (L + 10) ≤
        (2 : ℝ) ^ (1 + 7 * w + s) * (1 / 2 : ℝ) ^ (L + 10) := by
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (L + 10)]
    have h10 : (1 / 2 : ℝ) ^ 10 ≤ (1 / 2 : ℝ) ^ 9 := by norm_num
    exact ⟨hdj.trans (pow_two_mul_half_le hj), hxc0,
      hxcj.trans (hstep.trans ((pow_two_mul_half_le hj).trans h10))⟩
  have hstepT : ∀ s ≤ 3, ω (2 * (t + s)) = true → 0 < -(ceX R₀ (t + s) ω).ofLp 0 →
      -(ceX R₀ (t + (s + 1)) ω).ofLp 0 = -(ceX R₀ (t + s) ω).ofLp 0 + ceDelta R₀ (t + s) ω ∧
      ceDelta R₀ (t + (s + 1)) ω = 2 * ceDelta R₀ (t + s) ω := fun s hs hω hpos ↦ by
    simpa [Nat.add_assoc] using ce_step_true R₀ (t + s) ω
      (ceI_eq_zero_of R₀ (t + s) ω (Or.inl (by rw [ne_eq, ceX_eq_zero_iff]; linarith)))
      hω (hbounds s (by omega)).1 (hbounds s (by omega)).2.1 (hbounds s (by omega)).2.2
  rcases hhit with ⟨h0, h1, h2, h3, h4a, h4b, h5a, h5b, h6a, h6b⟩
  rcases (hinv (1 + 7 * w) (by rw [blockLen_def]; omega)).2.2.2 with hxz | ⟨hlo0, hhi0⟩
  · exact ceX_zero_to_blockEnd R₀ m t ω (by omega) (by omega)
      (by simpa [t, Nat.add_assoc] using hxz)
  · rw [show k₀ + (1 + 7 * w) = t by omega] at hlo0 hhi0
    have hd0_pos := (ceX_ofLp_one_and_delta R₀ t ω).2.1
    rcases hstepT 0 (by omega) h0
      (by simpa only [Nat.add_zero] using (by linarith : 0 < -(ceX R₀ t ω).ofLp 0)) with ⟨hx1, hd1⟩
    simp only [Nat.add_zero] at hx1 hd1
    rcases hstepT 1 (by omega) h1 (by linarith) with ⟨hx2, hd2⟩
    rcases hstepT 2 (by omega) h2 (by linarith) with ⟨hx3, hd3⟩
    rcases hstepT 3 (by omega) h3 (by linarith) with ⟨hx4, hd4⟩
    have hd4_pos := (ceX_ofLp_one_and_delta R₀ (t + 4) ω).2.1
    have hne4 : ceX R₀ (t + 4) ω ≠ 0 := by rw [ne_eq, ceX_eq_zero_iff]; linarith
    have hI4 : ceI R₀ (t + 4) ω = {0} := ceI_eq_zero_of R₀ (t + 4) ω (Or.inl hne4)
    by_cases hle4 : -(ceX R₀ (t + 4) ω).ofLp 0 ≤ ceDelta R₀ (t + 4) ω
    · have h5 := (ce_step_false_half_to_one R₀ (t + 4) ω hI4 h4a
        (by linarith) hle4 (hbounds 4 (by omega)).1).1 h4b
      exact ceX_zero_to_blockEnd R₀ m (t + 5) ω (by omega) (by omega) h5.1
    · rcases ce_step_false_zero_or_mid R₀ (t + 4) ω hI4 h4a
          (Or.inr ⟨by linarith, by linarith⟩) with ⟨hx5, hd5⟩
      have hI5 : ceI R₀ (t + 5) ω = {0} :=
        ceI_eq_zero_of R₀ (t + 5) ω (Or.inl (by rw [hx5]; exact hne4))
      rcases (ce_step_false_two_to_three R₀ (t + 5) ω hI5 h5a
          (by rw [hx5, hd5]; linarith) (by rw [hx5, hd5]; linarith)
          (hbounds 5 (by omega)).1 (hbounds 5 (by omega)).2.2).1 h5b with ⟨hx6, hd6⟩
      have hI6 : ceI R₀ (t + 6) ω = {0} := ceI_eq_zero_of R₀ (t + 6) ω (Or.inl (by
        rw [ne_eq, ceX_eq_zero_iff, hx6, hx5, hd5]; linarith))
      have h7 := (ce_step_false_half_to_one R₀ (t + 6) ω hI6 h6a
        (by rw [hx6, hd6, hx5, hd5]; linarith) (by rw [hx6, hd6, hx5, hd5]; linarith)
        (hbounds 6 (by omega)).1).1 h6b
      exact ceX_zero_to_blockEnd R₀ m (t + 7) ω (by omega) htL h7.1

end Dynamics

end Papers.arxiv_2409_01413
