module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Špale, Petr Stehlík, "Traveling waves
   in Bistable Reaction-Diffusion Cellular Automata", arXiv:2412.17441 (v1),
   https://arxiv.org/abs/2412.17441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17441.MovingWaves

/-!
# Pinned Waves in Bistable Reaction-Diffusion Cellular Automata

This module formalizes the theory of pinned traveling waves (`c = 0`) for discrete-state bistable
reaction-diffusion cellular automata: a concrete nonexistence example admitting neither moving nor
pinned traveling waves, unconditional existence of pinned waves and nonexistence of moving waves at
weakest diffusion `δ = 1`, the telescoping sum characterization of pinned waves, core boundary
constraints, strict monotonicity of pinned wave cores, the upper bound `N ≤ 2 * δ + 2` on core
transition length, and its sharpness at `δ = 1`.

## Main declarations

* `Papers.arxiv_2412_17441.example_nonexistence_no_moving`,
  `Papers.arxiv_2412_17441.example_nonexistence_no_pinned`,
  `Papers.arxiv_2412_17441.example_nonexistence_no_moving_or_pinned`: nonexistence of both moving
  and pinned traveling waves for `δ = 3`, `a = 3`, `K = 7`, and `maximalReaction 3 7` (and any
  reaction agreeing with it on `[0, 7]`).
* `Papers.arxiv_2412_17441.no_movingTravelingWave_of_delta_one`,
  `Papers.arxiv_2412_17441.isPinnedWave_delta_one_profile`,
  `Papers.arxiv_2412_17441.exists_pinnedWave_of_delta_one`,
  `pinned_delta_one`: nonexistence of moving traveling waves and existence of
  the explicit pinned wave `mkCoreProfile K [1, K - 1]` when `δ = 1`.
* `Papers.arxiv_2412_17441.isPinnedWave_iff_diffFlux_eq_sum`,
  `Papers.arxiv_2412_17441.pinnedWave_sum_core_eq_zero`: necessary and sufficient telescoping-sum
  condition for pinned waves and the vanishing total-reaction corollary across the wave core.
* `Papers.arxiv_2412_17441.pinnedWave_core_boundaries`,
  `Papers.arxiv_2412_17441.pinnedWave_three_le_N`: core boundary estimates
  `f (w 1) ≤ 1 ≤ w 1 < a < w (N - 1) ≤ K - 1 ≤ f (w (N - 1))` and `3 ≤ N` for `0 < δ`.
* `Papers.arxiv_2412_17441.pinnedWave_diffFlux_pos`,
  `Papers.arxiv_2412_17441.pinnedWave_strictMono_core`: positivity of interior interface fluxes and
  strict monotonicity `w (n - 1) < w n` on `0 < n ≤ N`.
* `Papers.arxiv_2412_17441.pinnedWave_card_lt_a_le_delta`,
  `Papers.arxiv_2412_17441.pinnedWave_card_gt_a_le_delta`,
  `Papers.arxiv_2412_17441.pinnedWave_card_eq_a_le_one`,
  `Papers.arxiv_2412_17441.pinnedWave_core_length_le`: cardinality bounds on core sublevels and the
  core-length estimate `N ≤ 2 * δ + 2`.
* `Papers.arxiv_2412_17441.pinnedWave_bound_optimal`,
  `Papers.arxiv_2412_17441.pinnedWave_bound_optimal_balanced`: optimality of `N ≤ 2 * δ + 2` at
  `δ = 1` via `mkCoreProfile K [1, a, K - 1]`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.17441v1`), Section 4
(`\label{s:pinned}`):

- Example 4.1 (`\label{x:nonexistence}`, `\eqref{e:bistable:x:nonexistence}`):
  `Papers.arxiv_2412_17441.example_nonexistence_reaction_eq`,
  `Papers.arxiv_2412_17441.example_nonexistence_no_moving`,
  `Papers.arxiv_2412_17441.example_nonexistence_no_pinned`,
  `Papers.arxiv_2412_17441.example_nonexistence_no_moving_or_pinned`,
  `Papers.arxiv_2412_17441.example_nonexistence_no_moving_or_pinned_of_eq`.
- Lemma 4.2 (`\label{l:pinned:trivial}`):
  `Papers.arxiv_2412_17441.no_movingTravelingWave_of_delta_one`,
  `Papers.arxiv_2412_17441.isPinnedWave_delta_one_profile`,
  `Papers.arxiv_2412_17441.exists_pinnedWave_of_delta_one`,
  `Papers.arxiv_2412_17441.pinned_delta_one`.
- Lemma 4.3 (`\label{l:pinned:ns}`, `\eqref{e:pinned:sum}`):
  `Papers.arxiv_2412_17441.isPinnedWave_iff_diffFlux_eq_sum`,
  `Papers.arxiv_2412_17441.pinnedWave_sum_core_eq_zero`.
- Corollary 4.4 (`\label{c:core:boundaries}`, `\eqref{e:pinned:NC1}`):
  `Papers.arxiv_2412_17441.pinnedWave_core_boundaries`,
  `Papers.arxiv_2412_17441.pinnedWave_three_le_N`.
- Lemma 4.5 (`\label{l:pinned:unequal}`, `\eqref{e:pinned:unequal}`):
  `Papers.arxiv_2412_17441.pinnedWave_diffFlux_pos`,
  `Papers.arxiv_2412_17441.pinnedWave_strictMono_core`.
- Corollary 4.6 (`\label{c:pinned:bound}`, `\eqref{e:pinned:bound}`):
  `Papers.arxiv_2412_17441.pinnedWave_card_lt_a_le_delta`,
  `Papers.arxiv_2412_17441.pinnedWave_card_gt_a_le_delta`,
  `Papers.arxiv_2412_17441.pinnedWave_card_eq_a_le_one`,
  `Papers.arxiv_2412_17441.pinnedWave_core_length_le`.
- Remark (lines 865–867, optimality of `\eqref{e:pinned:bound}`):
  `Papers.arxiv_2412_17441.pinnedWave_bound_optimal`,
  `Papers.arxiv_2412_17441.pinnedWave_bound_optimal_balanced`.
-/

@[expose] public section

namespace Papers.arxiv_2412_17441

/-! ### Example with neither moving nor pinned traveling waves -/

section NonexistenceExample

/-- Piecewise characterization of `maximalReaction 3 7` matching the reaction with threshold
`a = 3` and capacity `K = 7`. -/
theorem example_nonexistence_reaction_eq (u : ℕ) :
    (u < 3 → maximalReaction 3 7 u = 0) ∧
      (u = 3 → maximalReaction 3 7 u = 3) ∧
      (3 < u → maximalReaction 3 7 u = 7) :=
  ⟨maximalReaction_of_lt,
    fun h ↦ h ▸ maximalReaction_self 3 7,
    maximalReaction_of_gt⟩

private theorem isTravelingWave_congr_reaction {δ K N : ℕ} {f g : ℕ → ℕ} {c : ℤ} {w : ℤ → ℕ}
    (hfg : ∀ u ≤ K, f u = g u) (hw : IsTravelingWave δ K N f c w) :
    IsTravelingWave δ K N g c w := by
  refine ⟨hw.1, ?_⟩
  rw [isWaveEquation_iff_recurrence]
  have hrec := (isWaveEquation_iff_recurrence δ f c w).mp hw.2
  intro n
  have hL : f (w (n - 1)) = g (w (n - 1)) := hfg _ (hw.1.le_K (n - 1))
  have hC : f (w n) = g (w n) := hfg _ (hw.1.le_K n)
  have hR : f (w (n + 1)) = g (w (n + 1)) := hfg _ (hw.1.le_K (n + 1))
  rw [← hL, ← hC, ← hR]
  exact hrec n

/-- For `δ = 3`, `a = 3`, `K = 7`, and `f = maximalReaction 3 7`, there are no moving traveling
waves. -/
theorem example_nonexistence_no_moving :
    ∀ N c w, ¬ IsMovingTravelingWave 3 7 N (maximalReaction 3 7) c w := by
  intro N c w hmov
  have hf : IsBistableReaction 3 7 (maximalReaction 3 7) :=
    isBistableReaction_maximalReaction (by omega) (by omega)
  have hex : ∃ N' w' c', IsMovingTravelingWave 3 7 N' (maximalReaction 3 7) c' w' :=
    ⟨N, w, c, hmov⟩
  rw [exists_movingTravelingWave_iff (by omega) hf,
    exists_leftTravelingWave_iff (by omega) hf,
    exists_rightTravelingWave_iff (by omega) hf] at hex
  rcases hex with ⟨_, p, hp_gt, _, hp_le, _⟩ | ⟨hK_lt, _⟩
  · omega
  · omega

/-- For `δ = 3`, `a = 3`, `K = 7`, and `f = maximalReaction 3 7`, there are no pinned traveling
waves. -/
theorem example_nonexistence_no_pinned :
    ∀ N w, ¬ IsPinnedWave 3 7 N (maximalReaction 3 7) w := by
  intro N w hw
  have hf : IsBistableReaction 3 7 (maximalReaction 3 7) :=
    isBistableReaction_maximalReaction (by omega) (by omega)
  rw [isPinnedWave_iff] at hw
  have hN : 2 ≤ N := hw.two_le_N (by omega) (by omega) (by omega) hf
  have hrec := (isWaveEquation_iff_recurrence 3 (maximalReaction 3 7) 0 w).mp hw.2
  have h0_rec := hrec 0
  have hm1 : w (-1) = 0 := hw.1.eq_zero_of_le_zero (-1) (by omega)
  have h0 : w 0 = 0 := hw.1.map_zero
  have hsub0 : (0 : ℤ) - 0 = 0 := rfl
  have hm1_eq : (0 : ℤ) - 1 = -1 := rfl
  have hp1_eq : (0 : ℤ) + 1 = 1 := rfl
  rw [hsub0, hm1_eq, hp1_eq, hm1, h0, hf.map_zero, diffFlux_self] at h0_rec
  have hflux1 : diffFlux 3 (maximalReaction 3 7 (w 1)) 0 = 0 := by omega
  have hle1 : maximalReaction 3 7 (w 1) ≤ 1 := by
    have h := (diffFlux_eq_zero_iff_of_pos (δ := 3) (m := maximalReaction 3 7 (w 1))
      (n := 0) (by omega)).mp hflux1
    have habs := (abs_le.mp h).2
    omega
  have hw1_lt : w 1 < 3 := by
    by_contra hge
    have hge3 : 3 ≤ w 1 := not_lt.mp hge
    rcases eq_or_lt_of_le hge3 with heq | hgt
    · rw [heq, maximalReaction_self] at hle1
      omega
    · rw [maximalReaction_of_gt hgt] at hle1
      omega
  have hw1_pos : 0 < w 1 := hw.1.core_pos (n := 1) (by omega) (by omega)
  have hfw1 : maximalReaction 3 7 (w 1) = 0 := maximalReaction_of_lt hw1_lt
  have h1_rec := hrec 1
  have hsub1 : (1 : ℤ) - 0 = 1 := rfl
  have h1m1 : (1 : ℤ) - 1 = 0 := rfl
  have h1p1 : (1 : ℤ) + 1 = 2 := rfl
  rw [hsub1, h1m1, h1p1, h0, hf.map_zero, hfw1, diffFlux_self] at h1_rec
  have hflux2 : (w 1 : ℤ) = diffFlux 3 (maximalReaction 3 7 (w 2)) 0 := by omega
  have hw2_eq : w 2 = 3 := by
    rcases lt_trichotomy (w 2) 3 with hlt | heq | hgt
    · rw [maximalReaction_of_lt hlt, diffFlux_self] at hflux2
      omega
    · exact heq
    · rw [maximalReaction_of_gt hgt, diffFlux_zero_right] at hflux2
      have hmin : min 3 (7 / 2) = 3 := by decide
      rw [hmin] at hflux2
      omega
  have hw1_eq : w 1 = 1 := by
    rw [hw2_eq, maximalReaction_self, diffFlux_zero_right] at hflux2
    have hmin : min 3 (3 / 2) = 1 := by decide
    rw [hmin] at hflux2
    omega
  have h2_rec := hrec 2
  have hsub2 : (2 : ℤ) - 0 = 2 := rfl
  have h2m1 : (2 : ℤ) - 1 = 1 := rfl
  have h2p1 : (2 : ℤ) + 1 = 3 := rfl
  have hfw1' : maximalReaction 3 7 1 = 0 := maximalReaction_of_lt (by omega)
  have hfw3' : maximalReaction 3 7 3 = 3 := maximalReaction_self 3 7
  rw [hsub2, h2m1, h2p1, hw1_eq, hw2_eq, hfw1', hfw3'] at h2_rec
  have hflux03 : diffFlux 3 0 3 = -1 := by decide
  rw [hflux03] at h2_rec
  have hflux3 : diffFlux 3 (maximalReaction 3 7 (w 3)) 3 = 1 := by omega
  rcases lt_trichotomy (w 3) 3 with hlt | heq | hgt
  · rw [maximalReaction_of_lt hlt, hflux03] at hflux3
    omega
  · rw [heq, hfw3', diffFlux_self] at hflux3
    omega
  · rw [maximalReaction_of_gt hgt] at hflux3
    have hflux73 : diffFlux 3 7 3 = 2 := by decide
    rw [hflux73] at hflux3
    omega

/-- For `δ = 3`, `a = 3`, `K = 7`, and `f = maximalReaction 3 7`, there exist neither moving
nor pinned traveling waves. -/
theorem example_nonexistence_no_moving_or_pinned :
    (∀ N c w, ¬ IsMovingTravelingWave 3 7 N (maximalReaction 3 7) c w) ∧
      (∀ N w, ¬ IsPinnedWave 3 7 N (maximalReaction 3 7) w) :=
  ⟨example_nonexistence_no_moving, example_nonexistence_no_pinned⟩

/-- Nonexistence of moving and pinned traveling waves for `δ = 3` and `K = 7` extends to every
reaction function `f` agreeing with `maximalReaction 3 7` on `[0, 7]`. -/
theorem example_nonexistence_no_moving_or_pinned_of_eq {f : ℕ → ℕ}
    (hf : ∀ u ≤ 7, f u = maximalReaction 3 7 u) :
    (∀ N c w, ¬ IsMovingTravelingWave 3 7 N f c w) ∧
      (∀ N w, ¬ IsPinnedWave 3 7 N f w) := by
  refine ⟨fun N c w hmov ↦ ?_, fun N w hpin ↦ ?_⟩
  · rw [isMovingTravelingWave_iff] at hmov
    have htr := isTravelingWave_congr_reaction hf hmov.1
    exact example_nonexistence_no_moving N c w
      ((isMovingTravelingWave_iff 3 7 N (maximalReaction 3 7) c w).mpr ⟨htr, hmov.2⟩)
  · rw [isPinnedWave_iff] at hpin
    have htr := isTravelingWave_congr_reaction hf hpin
    exact example_nonexistence_no_pinned N w
      ((isPinnedWave_iff 3 7 N (maximalReaction 3 7) w).mpr htr)

end NonexistenceExample

/-! ### Pinned waves for `δ = 1` -/

section DeltaOne

/-- When `δ = 1` and `2 ≤ a`, `a + 2 ≤ K`, a bistable RDCA admits no moving traveling waves. -/
theorem no_movingTravelingWave_of_delta_one {a K : ℕ} {f : ℕ → ℕ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hf : IsBistableReaction a K f) :
    ∀ N c w, ¬ IsMovingTravelingWave 1 K N f c w := by
  intro N c w hmov
  have hK : 0 < K := by omega
  have hex : ∃ N' w' c', IsMovingTravelingWave 1 K N' f c' w' := ⟨N, w, c, hmov⟩
  rw [exists_movingTravelingWave_iff hK hf,
    exists_leftTravelingWave_iff hK hf,
    exists_rightTravelingWave_iff hK hf] at hex
  rcases hex with ⟨_, p, hp_gt, _, hp_le, _⟩ | ⟨_, p, _, hp_lt, hp_le, _⟩
  · omega
  · omega

/-- For `δ = 1` and any bistable reaction with `2 ≤ a` and `a + 2 ≤ K`, the profile
`mkCoreProfile K [1, K - 1]` is a pinned traveling wave of length `3`. -/
theorem isPinnedWave_delta_one_profile {a K : ℕ} {f : ℕ → ℕ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hf : IsBistableReaction a K f) :
    IsPinnedWave 1 K 3 f (mkCoreProfile K [1, K - 1]) := by
  have hK : 4 ≤ K := by omega
  have hpair : ([1, K - 1] : List ℕ).Pairwise (· ≤ ·) := by
    refine List.Pairwise.cons (fun x hx ↦ ?_) (List.pairwise_singleton _ _)
    simp only [List.mem_singleton] at hx
    subst hx
    omega
  have hbounds : ∀ x ∈ ([1, K - 1] : List ℕ), 0 < x ∧ x < K := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have hprof : IsWaveProfile K 3 (mkCoreProfile K [1, K - 1]) := by
    simpa using isWaveProfile_mkCoreProfile hpair hbounds
  rw [isPinnedWave_iff, isTravelingWave_iff]
  refine ⟨hprof, ?_⟩
  rw [isWaveEquation_iff_recurrence]
  set w := mkCoreProfile K [1, K - 1]
  have hw1 : w 1 = 1 := mkCoreProfile_core_succ (i := 0) (by simp)
  have hw2 : w 2 = K - 1 := mkCoreProfile_core_succ (i := 1) (by simp)
  have hfw1 : f (w 1) = 0 := by rw [hw1, hf.map_one_eq_zero ha]
  have hfw2 : f (w 2) = K := by rw [hw2, hf.map_sub_one_eq_K haK]
  have hfw_le0 : ∀ m : ℤ, m ≤ 1 → f (w m) = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [hprof.eq_zero_of_le_zero m (by omega), hf.map_zero]
    · exact hfw1
  have hfw_ge2 : ∀ m : ℤ, 2 ≤ m → f (w m) = K := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hgt
    · exact hfw2
    · rw [hprof.eq_K_of_ge_N m (by omega), hf.map_K]
  intro n
  have hsub0 : n - 0 = n := sub_zero n
  rw [hsub0]
  rcases lt_trichotomy n 1 with hn0 | rfl | hn1
  · have hL := hfw_le0 (n - 1) (by omega)
    have hC := hfw_le0 n (by omega)
    have hR := hfw_le0 (n + 1) (by omega)
    rw [hL, hC, hR, hprof.eq_zero_of_le_zero n (by omega), diffFlux_self]
    ring
  · have hL := hfw_le0 (1 - 1) (by omega)
    have hC := hfw1
    have hR := hfw2
    have hflux : diffFlux 1 K 0 = 1 := diffFlux_eq_delta_of_ge (by omega)
    rw [show (1 : ℤ) + 1 = 2 from rfl, hL, hC, hR, hw1, diffFlux_self, hflux]
    ring
  · rcases eq_or_lt_of_le (show (2 : ℤ) ≤ n by omega) with rfl | hn2
    · have hL := hfw1
      have hC := hfw2
      have hR := hfw_ge2 (2 + 1) (by omega)
      have hflux : diffFlux 1 0 K = -1 := diffFlux_eq_neg_delta_of_ge (by omega)
      rw [show (2 : ℤ) - 1 = 1 from rfl, hL, hC, hR, hw2, diffFlux_self, hflux]
      have h1K : 1 ≤ K := by omega
      omega
    · have hL := hfw_ge2 (n - 1) (by omega)
      have hC := hfw_ge2 n (by omega)
      have hR := hfw_ge2 (n + 1) (by omega)
      rw [hL, hC, hR, hprof.eq_K_of_ge_N n (by omega), diffFlux_self]
      ring

/-- When `δ = 1` and `2 ≤ a`, `a + 2 ≤ K`, every bistable RDCA admits a pinned traveling wave. -/
theorem exists_pinnedWave_of_delta_one {a K : ℕ} {f : ℕ → ℕ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hf : IsBistableReaction a K f) :
    ∃ N w, IsPinnedWave 1 K N f w :=
  ⟨3, mkCoreProfile K [1, K - 1], isPinnedWave_delta_one_profile ha haK hf⟩

/-- Dichotomy for `δ = 1` when `2 ≤ a` and `a + 2 ≤ K`: there are no moving traveling waves, and
there exists a pinned traveling wave. -/
theorem pinned_delta_one {a K : ℕ} {f : ℕ → ℕ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hf : IsBistableReaction a K f) :
    (∀ N c w, ¬ IsMovingTravelingWave 1 K N f c w) ∧ (∃ N w, IsPinnedWave 1 K N f w) :=
  ⟨no_movingTravelingWave_of_delta_one ha haK hf, exists_pinnedWave_of_delta_one ha haK hf⟩

end DeltaOne

/-! ### Necessary and sufficient sum characterization of pinned waves -/

section PinnedCharacterization

/-- Necessary and sufficient condition for a wave profile `w` to be a pinned wave (`c = 0`): for
every `n ≥ 1`, `diffFlux δ (f (w n)) (f (w (n - 1))) = ∑ i ∈ Finset.Ico 1 n, (w i - f (w i))`. -/
theorem isPinnedWave_iff_diffFlux_eq_sum {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hf : IsBistableReaction a K f) (hw : IsWaveProfile K N w) :
    IsPinnedWave δ K N f w ↔
      ∀ n : ℕ, 1 ≤ n →
        diffFlux δ (f (w (n : ℤ))) (f (w ((n : ℤ) - 1))) =
          ∑ i ∈ Finset.Ico 1 n, ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) := by
  rw [isPinnedWave_iff, isTravelingWave_iff, isWaveEquation_iff_recurrence]
  constructor
  · rintro ⟨_, hrec⟩ n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    clear hn
    induction k with
    | zero =>
      have h0 := hrec 0
      have hm1 : w ((0 : ℤ) - 1) = 0 := hw.eq_zero_of_le_zero ((0 : ℤ) - 1) (by omega)
      have h0_eq : (0 : ℤ) - 0 = 0 := rfl
      have h0_p1 : (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) := rfl
      have h1_m1 : ((1 : ℕ) : ℤ) - 1 = 0 := rfl
      rw [h0_eq, hm1, hw.map_zero, hf.map_zero, diffFlux_self, h0_p1] at h0
      rw [Finset.Ico_self, Finset.sum_empty, Nat.zero_add, h1_m1, hw.map_zero, hf.map_zero]
      omega
    | succ k ih =>
      have hk := hrec ((k + 1 : ℕ) : ℤ)
      have hsub : ((k + 1 : ℕ) : ℤ) - 0 = ((k + 1 : ℕ) : ℤ) := sub_zero _
      have hp1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have hm1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hsucc : k + 1 + 1 = k + 2 := rfl
      rw [hsub, hp1] at hk
      rw [diffFlux_antisymm δ (f (w ((k + 1 : ℕ) : ℤ))) (f (w (((k + 1 : ℕ) : ℤ) - 1)))] at hk
      rw [ih] at hk
      rw [hsucc, hm1, Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      omega
  · intro hsum
    refine ⟨hw, fun m ↦ ?_⟩
    rw [sub_zero]
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have hm1 : w (m - 1) = 0 := hw.eq_zero_of_le_zero (m - 1) (by omega)
      have hm0 : w m = 0 := hw.eq_zero_of_le_zero m (by omega)
      have hp1 : w (m + 1) = 0 := hw.eq_zero_of_le_zero (m + 1) (by omega)
      rw [hm1, hm0, hp1, hf.map_zero, diffFlux_self]
      ring
    · have h1 := hsum 1 le_rfl
      rw [Finset.Ico_self, Finset.sum_empty] at h1
      have hm1 : w ((0 : ℤ) - 1) = 0 := hw.eq_zero_of_le_zero ((0 : ℤ) - 1) (by omega)
      have h0p1 : (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) := rfl
      have h1m1 : ((1 : ℕ) : ℤ) - 1 = 0 := rfl
      rw [h1m1, hw.map_zero, hf.map_zero] at h1
      rw [hm1, hw.map_zero, hf.map_zero, diffFlux_self, h0p1, h1]
      ring
    · obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      have hk_pos : 1 ≤ k := by omega
      subst hk_eq
      have hsk := hsum k hk_pos
      have hsk1 := hsum (k + 1) (by omega)
      have hp1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hm1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [hm1] at hsk1
      rw [Finset.sum_Ico_succ_top hk_pos] at hsk1
      rw [diffFlux_antisymm δ (f (w (k : ℤ))) (f (w ((k : ℤ) - 1))), hsk, hp1, hsk1]
      ring

/-- For any pinned wave, the total reaction imbalance across the wave core vanishes, and the
outer boundary diffusion fluxes `diffFlux δ (f (w 1)) 0` and `diffFlux δ K (f (w (N - 1)))` are
both zero. -/
theorem pinnedWave_sum_core_eq_zero {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hf : IsBistableReaction a K f) (hw : IsPinnedWave δ K N f w) :
    ∑ i ∈ Finset.Ico 1 N, ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) = 0 ∧
      diffFlux δ (f (w 1)) 0 = 0 ∧
      diffFlux δ K (f (w ((N : ℤ) - 1))) = 0 := by
  have hprof : IsWaveProfile K N w := hw.1
  have hsum := (isPinnedWave_iff_diffFlux_eq_sum hf hprof).mp hw
  have h1 := hsum 1 le_rfl
  rw [Finset.Ico_self, Finset.sum_empty] at h1
  have h1m1 : ((1 : ℕ) : ℤ) - 1 = 0 := rfl
  rw [h1m1, hprof.map_zero, hf.map_zero] at h1
  have hN := hsum N hprof.pos_len
  rw [hprof.map_N, hf.map_K] at hN
  have hrec := (isWaveEquation_iff_recurrence δ f 0 w).mp ((isPinnedWave_iff _ _ _ _ _).mp hw).2
  have hrecN := hrec (N : ℤ)
  rw [sub_zero, hprof.map_N, hprof.eq_K_of_ge_N ((N : ℤ) + 1) (by omega), hf.map_K,
    diffFlux_self] at hrecN
  have hfluxN : diffFlux δ K (f (w ((N : ℤ) - 1))) = 0 := by
    rw [diffFlux_antisymm]
    omega
  exact ⟨by rw [← hN, hfluxN], h1, hfluxN⟩

end PinnedCharacterization

/-! ### Core boundaries, strict monotonicity, and core-length bound -/

section CoreProperties

/-- Core boundary constraints for a pinned wave when `0 < δ`, `2 ≤ a`, and `a + 2 ≤ K`:
`f (w 1) ≤ 1 ≤ w 1 < a < w (N - 1) ≤ K - 1 ≤ f (w (N - 1))`. -/
theorem pinnedWave_core_boundaries {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hδ : 0 < δ) (ha : 2 ≤ a) (haK : a + 2 ≤ K)
    (hf : IsBistableReaction a K f) (hw : IsPinnedWave δ K N f w) :
    f (w 1) ≤ 1 ∧ 1 ≤ w 1 ∧ w 1 < a ∧ a < w ((N : ℤ) - 1) ∧
      w ((N : ℤ) - 1) ≤ K - 1 ∧ K - 1 ≤ f (w ((N : ℤ) - 1)) := by
  have hprof : IsWaveProfile K N w := hw.1
  have hN : 2 ≤ N := ((isPinnedWave_iff _ _ _ _ _).mp hw).two_le_N hδ ha haK hf
  obtain ⟨_, hflux1, hfluxN⟩ := pinnedWave_sum_core_eq_zero hf hw
  have hfw1_le : f (w 1) ≤ 1 := by
    have h := (diffFlux_eq_zero_iff_of_pos hδ).mp hflux1
    have habs := (abs_le.mp h).2
    omega
  have hfwN_ge : K - 1 ≤ f (w ((N : ℤ) - 1)) := by
    have h := (diffFlux_eq_zero_iff_of_pos hδ).mp hfluxN
    have habs := (abs_le.mp h).2
    omega
  have hw1_pos : 0 < w 1 := hprof.core_pos (n := 1) (by omega) (by omega)
  have hw1_lt_K : w 1 < K := hprof.core_lt_K (n := 1) (by omega) (by omega)
  have hwN_lt_K : w ((N : ℤ) - 1) < K := hprof.core_lt_K (n := (N : ℤ) - 1) (by omega) (by omega)
  have hw1_lt_a : w 1 < a := by
    by_contra hge
    have ha_le : a ≤ w 1 := not_lt.mp hge
    have hfa := hf.self_le_of_a_le_le_K ha_le (le_of_lt hw1_lt_K)
    omega
  have ha_lt_wN : a < w ((N : ℤ) - 1) := by
    by_contra hle
    have hwN_le : w ((N : ℤ) - 1) ≤ a := not_lt.mp hle
    have hfa := hf.le_self_of_le_a hwN_le
    omega
  exact ⟨hfw1_le, hw1_pos, hw1_lt_a, ha_lt_wN, by omega, hfwN_ge⟩

/-- Every pinned wave with `0 < δ`, `2 ≤ a`, and `a + 2 ≤ K` has transition index `3 ≤ N`. -/
theorem pinnedWave_three_le_N {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hδ : 0 < δ) (ha : 2 ≤ a) (haK : a + 2 ≤ K)
    (hf : IsBistableReaction a K f) (hw : IsPinnedWave δ K N f w) :
    3 ≤ N := by
  have hb := pinnedWave_core_boundaries hδ ha haK hf hw
  have hlt : w 1 < w ((N : ℤ) - 1) := lt_trans hb.2.2.1 hb.2.2.2.1
  by_contra hle
  have hmono := hw.1.mono (show (N : ℤ) - 1 ≤ 1 by omega)
  omega

/-- For a pinned wave with `0 < δ`, `2 ≤ a`, and `a + 2 ≤ K`, every interior interface flux
`diffFlux δ (f (w n)) (f (w (n - 1)))` (`2 ≤ n < N`) is strictly positive. -/
theorem pinnedWave_diffFlux_pos {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hδ : 0 < δ) (ha : 2 ≤ a) (haK : a + 2 ≤ K)
    (hf : IsBistableReaction a K f) (hw : IsPinnedWave δ K N f w) :
    ∀ n : ℕ, 2 ≤ n → n < N → 0 < diffFlux δ (f (w (n : ℤ))) (f (w ((n : ℤ) - 1))) := by
  intro n hn2 hnN
  have hprof : IsWaveProfile K N w := hw.1
  have hsum := (isPinnedWave_iff_diffFlux_eq_sum hf hprof).mp hw
  have hcore_zero := (pinnedWave_sum_core_eq_zero hf hw).1
  have hb := pinnedWave_core_boundaries hδ ha haK hf hw
  rw [hsum n (by omega)]
  by_cases hle : w ((n : ℤ) - 1) ≤ a
  · have hnonneg : ∀ i ∈ Finset.Ico 1 n, 0 ≤ ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) := by
      intro i hi
      have hi_ico := Finset.mem_Ico.mp hi
      have hwi_le : w (i : ℤ) ≤ a := le_trans (hprof.mono (by omega)) hle
      have hfi := hf.le_self_of_le_a hwi_le
      omega
    have h1_mem : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have h1_pos : 0 < ((w (1 : ℤ) : ℤ) - (f (w (1 : ℤ)) : ℤ)) := by
      have hlt := hf.lt_of_lt_a (w 1) hb.2.1 hb.2.2.1
      omega
    exact Finset.sum_pos' hnonneg ⟨1, h1_mem, h1_pos⟩
  · have ha_lt : a < w ((n : ℤ) - 1) := not_le.mp hle
    have hsplit :
        ∑ i ∈ Finset.Ico 1 N, ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) =
          (∑ i ∈ Finset.Ico 1 n, ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ))) +
            ∑ i ∈ Finset.Ico n N, ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) :=
      (Finset.sum_Ico_consecutive (fun i ↦ ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)))
        (by omega : 1 ≤ n) (by omega : n ≤ N)).symm
    rw [hcore_zero] at hsplit
    have hneg : ∀ i ∈ Finset.Ico n N, ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) < 0 := by
      intro i hi
      have hi_ico := Finset.mem_Ico.mp hi
      have ha_wi : a < w (i : ℤ) := lt_of_lt_of_le ha_lt (hprof.mono (by omega))
      have hwi_K : w (i : ℤ) < K := hprof.core_lt_K (n := (i : ℤ)) (by omega) (by omega)
      have hgt := (hf.gt_and_le_of_a_lt_lt_K (w (i : ℤ)) ha_wi hwi_K).1
      omega
    have hsum_neg : ∑ i ∈ Finset.Ico n N, ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) < 0 :=
      Finset.sum_neg' (fun i hi ↦ le_of_lt (hneg i hi))
        ⟨n, Finset.mem_Ico.mpr ⟨le_rfl, hnN⟩, hneg n (Finset.mem_Ico.mpr ⟨le_rfl, hnN⟩)⟩
    omega

/-- The wave core of a pinned wave with `0 < δ`, `2 ≤ a`, and `a + 2 ≤ K` is strictly increasing:
`w (n - 1) < w n` for all `0 < n ≤ N`. -/
theorem pinnedWave_strictMono_core {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hδ : 0 < δ) (ha : 2 ≤ a) (haK : a + 2 ≤ K)
    (hf : IsBistableReaction a K f) (hw : IsPinnedWave δ K N f w) :
    ∀ n : ℤ, 0 < n → n ≤ (N : ℤ) → w (n - 1) < w n := by
  have hb := pinnedWave_core_boundaries hδ ha haK hf hw
  have hflux_pos := pinnedWave_diffFlux_pos hδ ha haK hf hw
  intro n h0 hN
  rcases eq_or_lt_of_le (show (1 : ℤ) ≤ n by omega) with rfl | hn1
  · rw [show (1 : ℤ) - 1 = 0 from rfl, hw.1.map_zero]
    exact hb.2.1
  · rcases eq_or_lt_of_le hN with rfl | hnN
    · rw [hw.1.map_N]
      exact lt_of_le_of_lt hb.2.2.2.2.1 (by omega)
    · have hle : w (n - 1) ≤ w n := hw.1.mono (by omega)
      have hne : w (n - 1) ≠ w n := by
        intro heq
        have hk : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
        obtain ⟨k, rfl⟩ := hk
        have hpos := hflux_pos k (by omega) (by omega)
        rw [heq, diffFlux_self] at hpos
        exact lt_irrefl 0 hpos
      exact lt_of_le_of_ne hle hne

/-- The number of core indices `i ∈ [1, N)` with `w i < a` in a pinned wave is at most `δ`. -/
theorem pinnedWave_card_lt_a_le_delta {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hf : IsBistableReaction a K f) (hw : IsPinnedWave δ K N f w) :
    ((Finset.Ico 1 N).filter (fun i : ℕ ↦ w (i : ℤ) < a)).card ≤ δ := by
  let A := (Finset.Ico 1 N).filter (fun i : ℕ ↦ w (i : ℤ) < a)
  change A.card ≤ δ
  by_cases hA : A.Nonempty
  · set m := A.max' hA
    have hm_mem : m ∈ A := Finset.max'_mem A hA
    have hm_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hm_mem).1
    have hm_lt : w (m : ℤ) < a := (Finset.mem_filter.mp hm_mem).2
    have hsub : A ⊆ Finset.Ico 1 (m + 1) := by
      intro i hi
      have hi_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      have hi_le := Finset.le_max' A i hi
      exact Finset.mem_Ico.mpr ⟨hi_ico.1, Nat.lt_succ_of_le hi_le⟩
    have hpos_term : ∀ i ∈ Finset.Ico 1 (m + 1),
        (1 : ℤ) ≤ (w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ) := by
      intro i hi
      have hi_ico := Finset.mem_Ico.mp hi
      have hwi_pos : 0 < w (i : ℤ) := hw.1.core_pos (n := (i : ℤ)) (by omega) (by omega)
      have hwi_lt : w (i : ℤ) < a := lt_of_le_of_lt (hw.1.mono (by omega)) hm_lt
      have hfi := hf.lt_of_lt_a (w (i : ℤ)) hwi_pos hwi_lt
      omega
    have hcard_le : (A.card : ℤ) ≤ (Finset.Ico 1 (m + 1)).card :=
      Int.ofNat_le.mpr (Finset.card_le_card hsub)
    have hcard_eq : ((Finset.Ico 1 (m + 1)).card : ℤ) =
        ∑ _i ∈ Finset.Ico 1 (m + 1), (1 : ℤ) := by
      simp
    have hsum_le : ∑ _i ∈ Finset.Ico 1 (m + 1), (1 : ℤ) ≤
        ∑ i ∈ Finset.Ico 1 (m + 1), ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) :=
      Finset.sum_le_sum hpos_term
    have hsum_eq := (isPinnedWave_iff_diffFlux_eq_sum hf hw.1).mp hw (m + 1) (by omega)
    have hle_delta := diffFlux_le_delta δ (f (w ((m + 1 : ℕ) : ℤ))) (f (w (((m + 1 : ℕ) : ℤ) - 1)))
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]
    exact Nat.zero_le δ

/-- The number of core indices `i ∈ [1, N)` with `a < w i` in a pinned wave is at most `δ`. -/
theorem pinnedWave_card_gt_a_le_delta {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hf : IsBistableReaction a K f) (hw : IsPinnedWave δ K N f w) :
    ((Finset.Ico 1 N).filter (fun i : ℕ ↦ a < w (i : ℤ))).card ≤ δ := by
  let B := (Finset.Ico 1 N).filter (fun i : ℕ ↦ a < w (i : ℤ))
  change B.card ≤ δ
  by_cases hB : B.Nonempty
  · set m := B.min' hB
    have hm_mem : m ∈ B := Finset.min'_mem B hB
    have hm_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hm_mem).1
    have hm_gt : a < w (m : ℤ) := (Finset.mem_filter.mp hm_mem).2
    have hsub : B ⊆ Finset.Ico m N := by
      intro i hi
      have hi_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      have hm_le := Finset.min'_le B i hi
      exact Finset.mem_Ico.mpr ⟨hm_le, hi_ico.2⟩
    have hneg_term : ∀ i ∈ Finset.Ico m N,
        (1 : ℤ) ≤ -((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) := by
      intro i hi
      have hi_ico := Finset.mem_Ico.mp hi
      have hwi_gt : a < w (i : ℤ) := lt_of_lt_of_le hm_gt (hw.1.mono (by omega))
      have hwi_lt : w (i : ℤ) < K := hw.1.core_lt_K (n := (i : ℤ)) (by omega) (by omega)
      have hfi := (hf.gt_and_le_of_a_lt_lt_K (w (i : ℤ)) hwi_gt hwi_lt).1
      omega
    have hcard_le : (B.card : ℤ) ≤ (Finset.Ico m N).card :=
      Int.ofNat_le.mpr (Finset.card_le_card hsub)
    have hcard_eq : ((Finset.Ico m N).card : ℤ) = ∑ _i ∈ Finset.Ico m N, (1 : ℤ) := by
      simp
    have hsum_le : ∑ _i ∈ Finset.Ico m N, (1 : ℤ) ≤
        ∑ i ∈ Finset.Ico m N, -((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) :=
      Finset.sum_le_sum hneg_term
    have hsplit :
        ∑ i ∈ Finset.Ico 1 N, ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) =
          (∑ i ∈ Finset.Ico 1 m, ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ))) +
            ∑ i ∈ Finset.Ico m N, ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)) :=
      (Finset.sum_Ico_consecutive (fun i ↦ ((w (i : ℤ) : ℤ) - (f (w (i : ℤ)) : ℤ)))
        hm_ico.1 (le_of_lt hm_ico.2)).symm
    have hcore_zero := (pinnedWave_sum_core_eq_zero hf hw).1
    have hsum_eq := (isPinnedWave_iff_diffFlux_eq_sum hf hw.1).mp hw m hm_ico.1
    have hle_delta := diffFlux_le_delta δ (f (w (m : ℤ))) (f (w ((m : ℤ) - 1)))
    rw [Finset.sum_neg_distrib] at hsum_le
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty]
    exact Nat.zero_le δ

/-- At most one core index `i ∈ [1, N)` of a pinned wave with `0 < δ`, `2 ≤ a`, and `a + 2 ≤ K`
satisfies `w i = a`. -/
theorem pinnedWave_card_eq_a_le_one {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hδ : 0 < δ) (ha : 2 ≤ a) (haK : a + 2 ≤ K)
    (hf : IsBistableReaction a K f) (hw : IsPinnedWave δ K N f w) :
    ((Finset.Ico 1 N).filter (fun i : ℕ ↦ w (i : ℤ) = a)).card ≤ 1 := by
  have hstrict := pinnedWave_strictMono_core hδ ha haK hf hw
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  have hi_f := Finset.mem_filter.mp hi
  have hj_f := Finset.mem_filter.mp hj
  have hi_ico := Finset.mem_Ico.mp hi_f.1
  have hj_ico := Finset.mem_Ico.mp hj_f.1
  have hlt_of_lt : ∀ x y : ℕ, 1 ≤ x → x < y → y ≤ N → w (x : ℤ) < w (y : ℤ) := by
    intro x y hx hxy hyN
    induction y with
    | zero => omega
    | succ y ih =>
      have hstep := hstrict ((y + 1 : ℕ) : ℤ) (by omega) (by omega)
      have hcast : ((y + 1 : ℕ) : ℤ) - 1 = (y : ℤ) := by push_cast; ring
      rw [hcast] at hstep
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hxy) with rfl | hlt
      · exact hstep
      · exact lt_trans (ih hlt (by omega)) hstep
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hlt_w := hlt_of_lt i j hi_ico.1 hlt (le_of_lt hj_ico.2)
    have hi_eq : w (i : ℤ) = a := hi_f.2
    have hj_eq : w (j : ℤ) = a := hj_f.2
    omega
  · rfl
  · have hlt_w := hlt_of_lt j i hj_ico.1 hgt (le_of_lt hi_ico.2)
    have hi_eq : w (i : ℤ) = a := hi_f.2
    have hj_eq : w (j : ℤ) = a := hj_f.2
    omega

/-- Upper bound `N ≤ 2 * δ + 2` on the transition length of any pinned wave when `0 < δ`, `2 ≤ a`,
and `a + 2 ≤ K`. -/
theorem pinnedWave_core_length_le {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hδ : 0 < δ) (ha : 2 ≤ a) (haK : a + 2 ≤ K)
    (hf : IsBistableReaction a K f) (hw : IsPinnedWave δ K N f w) :
    N ≤ 2 * δ + 2 := by
  have hlt := pinnedWave_card_lt_a_le_delta hf hw
  have hgt := pinnedWave_card_gt_a_le_delta hf hw
  have heq := pinnedWave_card_eq_a_le_one hδ ha haK hf hw
  have hcov : Finset.Ico 1 N ⊆
      (Finset.Ico 1 N).filter (fun i : ℕ ↦ w (i : ℤ) < a) ∪
        ((Finset.Ico 1 N).filter (fun i : ℕ ↦ w (i : ℤ) = a) ∪
          (Finset.Ico 1 N).filter (fun i : ℕ ↦ a < w (i : ℤ))) := by
    intro i hi
    rcases lt_trichotomy (w (i : ℤ)) a with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h3⟩))
  have hcard1 := Finset.card_le_card hcov
  have hcard2 := Finset.card_union_le
    ((Finset.Ico 1 N).filter (fun i : ℕ ↦ w (i : ℤ) < a))
    ((Finset.Ico 1 N).filter (fun i : ℕ ↦ w (i : ℤ) = a) ∪
      (Finset.Ico 1 N).filter (fun i : ℕ ↦ a < w (i : ℤ)))
  have hcard3 := Finset.card_union_le
    ((Finset.Ico 1 N).filter (fun i : ℕ ↦ w (i : ℤ) = a))
    ((Finset.Ico 1 N).filter (fun i : ℕ ↦ a < w (i : ℤ)))
  have hico : (Finset.Ico 1 N).card = N - 1 := Nat.card_Ico 1 N
  have hpos : 1 ≤ N := hw.1.pos_len
  omega

/-- Optimality of the core-length bound `N ≤ 2 * δ + 2` at `δ = 1`: for any bistable reaction with
`2 ≤ a` and `a + 2 ≤ K`, `mkCoreProfile K [1, a, K - 1]` is a pinned wave of transition length
`4 = 2 * 1 + 2`. -/
theorem pinnedWave_bound_optimal {a K : ℕ} {f : ℕ → ℕ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hf : IsBistableReaction a K f) :
    IsPinnedWave 1 K (2 * 1 + 2) f (mkCoreProfile K [1, a, K - 1]) := by
  have hpair : ([1, a, K - 1] : List ℕ).Pairwise (· ≤ ·) := by
    refine List.Pairwise.cons (fun x hx ↦ ?_)
      (List.Pairwise.cons (fun x hx ↦ ?_) (List.pairwise_singleton _ _))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [List.mem_singleton] at hx
      subst hx
      omega
  have hbounds : ∀ x ∈ ([1, a, K - 1] : List ℕ), 0 < x ∧ x < K := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hprof : IsWaveProfile K (2 * 1 + 2) (mkCoreProfile K [1, a, K - 1]) := by
    simpa using isWaveProfile_mkCoreProfile hpair hbounds
  rw [isPinnedWave_iff, isTravelingWave_iff]
  refine ⟨hprof, ?_⟩
  rw [isWaveEquation_iff_recurrence]
  set w := mkCoreProfile K [1, a, K - 1]
  have hw1 : w 1 = 1 := mkCoreProfile_core_succ (i := 0) (by simp)
  have hw2 : w 2 = a := mkCoreProfile_core_succ (i := 1) (by simp)
  have hw3 : w 3 = K - 1 := mkCoreProfile_core_succ (i := 2) (by simp)
  have hfw1 : f (w 1) = 0 := by rw [hw1, hf.map_one_eq_zero ha]
  have hfw2 : f (w 2) = a := by rw [hw2, hf.map_a]
  have hfw3 : f (w 3) = K := by rw [hw3, hf.map_sub_one_eq_K haK]
  have hfw_le0 : ∀ m : ℤ, m ≤ 1 → f (w m) = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [hprof.eq_zero_of_le_zero m (by omega), hf.map_zero]
    · exact hfw1
  have hfw_ge3 : ∀ m : ℤ, 3 ≤ m → f (w m) = K := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hgt
    · exact hfw3
    · rw [hprof.eq_K_of_ge_N m (by omega), hf.map_K]
  intro n
  rw [sub_zero]
  rcases lt_trichotomy n 1 with hn0 | rfl | hn1
  · have hL := hfw_le0 (n - 1) (by omega)
    have hC := hfw_le0 n (by omega)
    have hR := hfw_le0 (n + 1) (by omega)
    rw [hL, hC, hR, hprof.eq_zero_of_le_zero n (by omega), diffFlux_self]
    ring
  · have hL := hfw_le0 (1 - 1) (by omega)
    have hC := hfw1
    have hR := hfw2
    have hflux : diffFlux 1 a 0 = 1 := diffFlux_eq_delta_of_ge (by omega)
    rw [show (1 : ℤ) + 1 = 2 from rfl, hL, hC, hR, hw1, diffFlux_self, hflux]
    ring
  · rcases eq_or_lt_of_le (show (2 : ℤ) ≤ n by omega) with rfl | hn2
    · have hL := hfw1
      have hC := hfw2
      have hR := hfw3
      have hflux1 : diffFlux 1 0 a = -1 := diffFlux_eq_neg_delta_of_ge (by omega)
      have hflux2 : diffFlux 1 K a = 1 := diffFlux_eq_delta_of_ge (by omega)
      rw [show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) + 1 = 3 from rfl, hL, hC, hR, hw2,
        hflux1, hflux2]
      ring
    · rcases eq_or_lt_of_le (show (3 : ℤ) ≤ n by omega) with rfl | hn3
      · have hL := hfw2
        have hC := hfw3
        have hR := hfw_ge3 (3 + 1) (by omega)
        have hflux : diffFlux 1 a K = -1 := diffFlux_eq_neg_delta_of_ge (by omega)
        rw [show (3 : ℤ) - 1 = 2 from rfl, hL, hC, hR, hw3, diffFlux_self, hflux]
        have h1K : 1 ≤ K := by omega
        omega
      · have hL := hfw_ge3 (n - 1) (by omega)
        have hC := hfw_ge3 n (by omega)
        have hR := hfw_ge3 (n + 1) (by omega)
        rw [hL, hC, hR, hprof.eq_K_of_ge_N n (by omega), diffFlux_self]
        ring

/-- Balanced-capacity specialization (`a = K / 2`, i.e. `K = 2 * a`) of optimality of the
core-length bound `N ≤ 2 * δ + 2` at `δ = 1` for `maximalReaction a (2 * a)`. -/
theorem pinnedWave_bound_optimal_balanced {a : ℕ} (ha : 2 ≤ a) :
    IsPinnedWave 1 (2 * a) (2 * 1 + 2) (maximalReaction a (2 * a))
      (mkCoreProfile (2 * a) [1, a, 2 * a - 1]) :=
  pinnedWave_bound_optimal ha (by omega) (isBistableReaction_maximalReaction (by omega) (by omega))

end CoreProperties

end Papers.arxiv_2412_17441
