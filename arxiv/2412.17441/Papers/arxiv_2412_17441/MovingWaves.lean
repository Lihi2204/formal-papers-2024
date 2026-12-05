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

public import Papers.arxiv_2412_17441.Basic

/-!
# Moving Traveling Waves in Bistable Reaction-Diffusion Cellular Automata

This module formalizes the theory of moving traveling waves (`c ≠ 0`) for discrete-state bistable
reaction-diffusion cellular automata: nonexistence of fast traveling waves (`|c| ≥ 2`), duality
and spatial reversal equivalences between left and right traveling waves, outward and inward
radial wave propagation, necessary conditions on the first core value `w 1`, constructive
necessary and sufficient existence criteria for left and right traveling waves, and concrete
multiplicity/non-monotonicity examples.

## Main declarations

* `Papers.arxiv_2412_17441.no_fast_travelingWave`,
  `Papers.arxiv_2412_17441.IsTravelingWave.abs_speed_le_one`: nonexistence of traveling waves with
  `|c| ≥ 2`.
* `Papers.arxiv_2412_17441.dualProfile`,
  `Papers.arxiv_2412_17441.isTravelingWave_left_iff_dual_right`,
  `Papers.arxiv_2412_17441.exists_leftTravelingWave_iff_dual_right`: complement-reflection duality
  between left traveling waves (`c = -1`) for `f` and right traveling waves (`c = 1`) for
  `dualReaction K f`.
* `Papers.arxiv_2412_17441.reverseProfile`, `Papers.arxiv_2412_17441.IsDecreasingWaveProfile`,
  `Papers.arxiv_2412_17441.leftTravelingWave_iff_decreasing_right`: spatial reversal equivalence
  between increasing left traveling waves and decreasing right traveling waves.
* `Papers.arxiv_2412_17441.radialWave`, `Papers.arxiv_2412_17441.radialWave_iterate`,
  `Papers.arxiv_2412_17441.radialTrough`, `Papers.arxiv_2412_17441.radialTrough_iterate`,
  `Papers.arxiv_2412_17441.dual_radialTrough_iterate`: composite radial waves propagating
  symmetrically outward and inward.
* `Papers.arxiv_2412_17441.necessary_w1_of_leftTravelingWave`: necessary bounds `a < w 1 ≤ δ` and
  `2 * w 1 ≤ f (w 1)` on the first core entry of a left traveling wave.
* `Papers.arxiv_2412_17441.psi0`, `Papers.arxiv_2412_17441.psiStep`,
  `Papers.arxiv_2412_17441.exists_leftTravelingWave_iff`,
  `Papers.arxiv_2412_17441.exists_rightTravelingWave_iff`,
  `Papers.arxiv_2412_17441.exists_movingTravelingWave_iff`: constructive necessary and sufficient
  conditions for left, right, and general moving traveling waves.
* `Papers.arxiv_2412_17441.exNonuniquenessF`,
  `Papers.arxiv_2412_17441.exNonuniqueness_travelingWaves`: explicit reaction with four distinct
  left traveling waves and non-monotone `psiStep`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.17441v1`), Section 3
(`\label{s:traveling}`):

- Lemma 3.1 (`\label{l:nonexistence:fast}`): `Papers.arxiv_2412_17441.no_fast_travelingWave`,
  `Papers.arxiv_2412_17441.IsTravelingWave.abs_speed_le_one`.
- Lemma 3.2 (`\label{l:right:traveling}`):
  `Papers.arxiv_2412_17441.isTravelingWave_left_iff_dual_right`,
  `Papers.arxiv_2412_17441.exists_leftTravelingWave_iff_dual_right`.
- Lemma 3.3 (`\label{l:right:traveling:dec}`):
  `Papers.arxiv_2412_17441.leftTravelingWave_iff_decreasing_right`.
- Example 3.4 (`\label{x:radial}`): `Papers.arxiv_2412_17441.radialWave_iterate`,
  `radialTrough_iterate`, `dual_radialTrough_iterate`.
- Lemma 3.5 (`\label{l:necessary:w1}`):
  `Papers.arxiv_2412_17441.necessary_w1_of_leftTravelingWave`.
- Theorem 3.6 (`\label{t:ns:left}`): `Papers.arxiv_2412_17441.psi0`,
  `Papers.arxiv_2412_17441.psiStep`, `Papers.arxiv_2412_17441.exists_leftTravelingWave_iff`.
- Theorem 3.7 (`\label{t:ns:right}`): `Papers.arxiv_2412_17441.exists_rightTravelingWave_iff`,
  `Papers.arxiv_2412_17441.exists_movingTravelingWave_iff`.
- Example 3.8 (`\label{ex:nonuniqueness}`): `Papers.arxiv_2412_17441.exNonuniquenessF`,
  `Papers.arxiv_2412_17441.isBistableReaction_exNonuniquenessF`,
  `Papers.arxiv_2412_17441.exNonuniqueness_travelingWaves`,
  `Papers.arxiv_2412_17441.exNonuniqueness_psiStep_values`.
-/

@[expose] public section

namespace Papers.arxiv_2412_17441

/-! ### Nonexistence of fast traveling waves -/

section NonexistenceFast

private lemma eq_zero_of_fast_left {δ K N : ℕ} {f : ℕ → ℕ} {c : ℤ} {w : ℤ → ℕ}
    (hf0 : f 0 = 0) (hw : IsTravelingWave δ K N f c w) (hc : c ≤ -2) (k : ℕ) :
    ∀ m : ℤ, m ≤ (k : ℤ) → w m = 0 := by
  induction k with
  | zero =>
    intro m hm
    exact hw.1.eq_zero_of_le_zero m hm
  | succ k ih =>
    intro m hm
    by_cases hmk : m ≤ (k : ℤ)
    · exact ih m hmk
    · have hm_eq : m = (k : ℤ) + 1 := by omega
      have hrec := hw.2 ((k : ℤ) - 1)
      have hcoe := coe_rdcaMap_apply δ f w ((k : ℤ) - 1)
      rw [hrec] at hcoe
      have hw1 : w ((k : ℤ) - 1 - 1) = 0 := ih _ (by omega)
      have hw2 : w ((k : ℤ) - 1) = 0 := ih _ (by omega)
      have hw3 : w ((k : ℤ) - 1 + 1) = 0 := ih _ (by omega)
      rw [hw1, hw2, hw3, hf0, diffFlux_self] at hcoe
      have hzero : w ((k : ℤ) - 1 - c) = 0 := by omega
      have hle : w m ≤ w ((k : ℤ) - 1 - c) := hw.1.mono (by omega)
      omega

private lemma eq_K_of_fast_right {δ K N : ℕ} {f : ℕ → ℕ} {c : ℤ} {w : ℤ → ℕ}
    (hfK : f K = K) (hw : IsTravelingWave δ K N f c w) (hc : 2 ≤ c) (k : ℕ) :
    ∀ m : ℤ, (N : ℤ) - (k : ℤ) ≤ m → w m = K := by
  induction k with
  | zero =>
    intro m hm
    exact hw.1.eq_K_of_ge_N m (by omega)
  | succ k ih =>
    intro m hm
    by_cases hmk : (N : ℤ) - (k : ℤ) ≤ m
    · exact ih m hmk
    · have hm_eq : m = (N : ℤ) - (k : ℤ) - 1 := by omega
      have hrec := hw.2 ((N : ℤ) - (k : ℤ) + 1)
      have hcoe := coe_rdcaMap_apply δ f w ((N : ℤ) - (k : ℤ) + 1)
      rw [hrec] at hcoe
      have hw1 : w ((N : ℤ) - (k : ℤ) + 1 - 1) = K := ih _ (by omega)
      have hw2 : w ((N : ℤ) - (k : ℤ) + 1) = K := ih _ (by omega)
      have hw3 : w ((N : ℤ) - (k : ℤ) + 1 + 1) = K := ih _ (by omega)
      rw [hw1, hw2, hw3, hfK, diffFlux_self] at hcoe
      have hval : w ((N : ℤ) - (k : ℤ) + 1 - c) = K := by omega
      have hle : w ((N : ℤ) - (k : ℤ) + 1 - c) ≤ w m := hw.1.mono (by omega)
      have hmK : w m ≤ K := hw.1.le_K m
      omega

/-- Nonexistence of traveling waves with speed `|c| ≥ 2` in a bistable RDCA with `0 < K`. -/
theorem no_fast_travelingWave {δ a K N : ℕ} {f : ℕ → ℕ} {c : ℤ} {w : ℤ → ℕ}
    (hK : 0 < K) (hf : IsBistableReaction a K f)
    (hw : IsTravelingWave δ K N f c w) (hc : 2 ≤ |c|) : False := by
  rcases le_abs.mp hc with hpos | hneg
  · have h0 := eq_K_of_fast_right hf.map_K hw hpos N 0 (by omega)
    rw [hw.1.map_zero] at h0
    omega
  · have hN := eq_zero_of_fast_left hf.map_zero hw (by omega) N (N : ℤ) le_rfl
    rw [hw.1.map_N] at hN
    omega

/-- Every traveling wave in a bistable RDCA with `0 < K` has speed `|c| ≤ 1`. -/
theorem IsTravelingWave.abs_speed_le_one {δ a K N : ℕ} {f : ℕ → ℕ} {c : ℤ} {w : ℤ → ℕ}
    (hK : 0 < K) (hf : IsBistableReaction a K f)
    (hw : IsTravelingWave δ K N f c w) : |c| ≤ 1 := by
  by_contra h
  exact no_fast_travelingWave hK hf hw (by omega)

end NonexistenceFast

/-! ### Duality and spatial reversal of traveling waves -/

section DualityAndReversal

/-- Complement-reflected profile `\widehat{w}_n = K - w_{N - n}` associated to a wave profile
of length `N` and capacity `K`. -/
def dualProfile (K N : ℕ) (w : ℤ → ℕ) (n : ℤ) : ℕ :=
  K - w ((N : ℤ) - n)

/-- Definitional expansion of `dualProfile`. -/
theorem dualProfile_def (K N : ℕ) (w : ℤ → ℕ) (n : ℤ) :
    dualProfile K N w n = K - w ((N : ℤ) - n) :=
  rfl

/-- Pointwise evaluation of `dualProfile K N w` at `n : ℤ`. -/
@[simp, grind =]
theorem dualProfile_apply (K N : ℕ) (w : ℤ → ℕ) (n : ℤ) :
    dualProfile K N w n = K - w ((N : ℤ) - n) :=
  rfl

/-- Taking `dualProfile K N` twice recovers any configuration bounded above by `K`. -/
theorem dualProfile_dualProfile {K N : ℕ} {w : ℤ → ℕ} (hw : ∀ j : ℤ, w j ≤ K) :
    dualProfile K N (dualProfile K N w) = w := by
  funext n
  simp only [dualProfile_apply]
  have hsub : (N : ℤ) - ((N : ℤ) - n) = n := by omega
  rw [hsub]
  exact Nat.sub_sub_self (hw n)

private theorem isBistableReaction_a_le_K {a K : ℕ} {f : ℕ → ℕ}
    (hf : IsBistableReaction a K f) : a ≤ K := by
  by_contra h
  have hlt := (hf.ge_and_lt_of_K_lt a (Nat.lt_of_not_le h)).2
  rw [hf.map_a] at hlt
  exact lt_irrefl a hlt

/-- A wave profile `w` is a left traveling wave (`c = -1`) for `f` if and only if
`dualProfile K N w` is a right traveling wave (`c = 1`) for `dualReaction K f`. -/
theorem isTravelingWave_left_iff_dual_right {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hf : IsBistableReaction a K f) (hw : IsWaveProfile K N w) :
    IsTravelingWave δ K N f (-1) w ↔
      IsTravelingWave δ K N (dualReaction K f) 1 (dualProfile K N w) := by
  have hw_dual : IsWaveProfile K N (dualProfile K N w) := hw.dual
  constructor
  · rintro ⟨_, heq⟩
    refine ⟨hw_dual, fun n ↦ ?_⟩
    change rdcaMap δ (dualReaction K f) (fun m ↦ K - w ((N : ℤ) - m)) n = _
    rw [rdcaMap_dual_apply hf hw.le_K N n, heq ((N : ℤ) - n)]
    have hidx : (N : ℤ) - n - (-1) = (N : ℤ) - (n - 1) := by omega
    rw [hidx, dualProfile_apply]
  · rintro ⟨_, heq⟩
    refine ⟨hw, fun n ↦ ?_⟩
    have hn := heq ((N : ℤ) - n)
    change rdcaMap δ (dualReaction K f) (fun m ↦ K - w ((N : ℤ) - m)) ((N : ℤ) - n) =
      dualProfile K N w ((N : ℤ) - n - 1) at hn
    rw [rdcaMap_dual_apply hf hw.le_K N ((N : ℤ) - n)] at hn
    have hsub1 : (N : ℤ) - ((N : ℤ) - n) = n := by omega
    have hsub2 : (N : ℤ) - ((N : ℤ) - n - 1) = n - (-1) := by omega
    rw [hsub1, dualProfile_apply, hsub2] at hn
    have hle1 : rdcaMap δ f w n ≤ K := rdcaMap_le_K_of_le hf hw.le_K n
    have hle2 : w (n - (-1)) ≤ K := hw.le_K _
    omega

/-- Existence of a left traveling wave (`c = -1`) for `f` is equivalent to existence of a right
traveling wave (`c = 1`) for `dualReaction K f`. -/
theorem exists_leftTravelingWave_iff_dual_right (δ a K : ℕ) (f : ℕ → ℕ)
    (hf : IsBistableReaction a K f) :
    (∃ N w, IsTravelingWave δ K N f (-1) w) ↔
      (∃ N w, IsTravelingWave δ K N (dualReaction K f) 1 w) := by
  constructor
  · rintro ⟨N, w, hw⟩
    exact ⟨N, dualProfile K N w, (isTravelingWave_left_iff_dual_right hf hw.1).mp hw⟩
  · rintro ⟨N, w', hw'⟩
    have ha : a ≤ K := isBistableReaction_a_le_K hf
    have hf_dual : IsBistableReaction (K - a) K (dualReaction K f) :=
      isBistableReaction_dualReaction ha hf
    refine ⟨N, dualProfile K N w', hw'.1.dual, fun n ↦ ?_⟩
    have hsub2 : (N : ℤ) - (n - (-1)) = (N : ℤ) - n - 1 := by omega
    have hle : ∀ j : ℤ, dualProfile K N w' j ≤ K := fun j ↦ hw'.1.dual.le_K j
    have hcongr : rdcaMap δ (dualReaction K (dualReaction K f)) (dualProfile K N w') n =
        rdcaMap δ f (dualProfile K N w') n := by
      simp only [rdcaMap_apply]
      rw [dualReaction_dualReaction_of_le hf (hle _),
        dualReaction_dualReaction_of_le hf (hle _),
        dualReaction_dualReaction_of_le hf (hle _)]
    have hdual := rdcaMap_dual_apply (δ := δ) hf_dual hw'.1.le_K N n
    have heq' : rdcaMap δ (dualReaction K f) w' ((N : ℤ) - n) = w' ((N : ℤ) - n - 1) :=
      hw'.2 ((N : ℤ) - n)
    rw [heq'] at hdual
    change rdcaMap δ (dualReaction K (dualReaction K f)) (dualProfile K N w') n =
        K - w' ((N : ℤ) - n - 1) at hdual
    rw [hcongr] at hdual
    rw [hdual, dualProfile_apply, hsub2]

/-- Existence of a right traveling wave (`c = 1`) for `f` is equivalent to existence of a left
traveling wave (`c = -1`) for `dualReaction K f`. -/
theorem exists_rightTravelingWave_iff_dual_left (δ a K : ℕ) (f : ℕ → ℕ)
    (hf : IsBistableReaction a K f) :
    (∃ N w, IsTravelingWave δ K N f 1 w) ↔
      (∃ N w, IsTravelingWave δ K N (dualReaction K f) (-1) w) := by
  have ha : a ≤ K := isBistableReaction_a_le_K hf
  have hf_dual : IsBistableReaction (K - a) K (dualReaction K f) :=
    isBistableReaction_dualReaction ha hf
  rw [exists_leftTravelingWave_iff_dual_right δ (K - a) K (dualReaction K f) hf_dual]
  constructor <;> rintro ⟨N, w, hw⟩ <;> refine ⟨N, w, hw.1, fun n ↦ ?_⟩
  · have hcongr : rdcaMap δ (dualReaction K (dualReaction K f)) w n = rdcaMap δ f w n := by
      simp only [rdcaMap_apply]
      rw [dualReaction_dualReaction_of_le hf (hw.1.le_K _),
        dualReaction_dualReaction_of_le hf (hw.1.le_K _),
        dualReaction_dualReaction_of_le hf (hw.1.le_K _)]
    rw [hcongr, hw.2 n]
  · have hcongr : rdcaMap δ (dualReaction K (dualReaction K f)) w n = rdcaMap δ f w n := by
      simp only [rdcaMap_apply]
      rw [dualReaction_dualReaction_of_le hf (hw.1.le_K _),
        dualReaction_dualReaction_of_le hf (hw.1.le_K _),
        dualReaction_dualReaction_of_le hf (hw.1.le_K _)]
    rw [← hcongr, hw.2 n]

/-- Spatial reversal `\tilde{w}_n = w_{N - n}` of a configuration `w` around `N`. -/
def reverseProfile (N : ℕ) (w : ℤ → ℕ) (n : ℤ) : ℕ :=
  w ((N : ℤ) - n)

/-- Definitional expansion of `reverseProfile`. -/
theorem reverseProfile_def (N : ℕ) (w : ℤ → ℕ) (n : ℤ) :
    reverseProfile N w n = w ((N : ℤ) - n) :=
  rfl

/-- Pointwise evaluation of `reverseProfile N w` at `n : ℤ`. -/
@[simp, grind =]
theorem reverseProfile_apply (N : ℕ) (w : ℤ → ℕ) (n : ℤ) :
    reverseProfile N w n = w ((N : ℤ) - n) :=
  rfl

/-- Spatial reversal `reverseProfile N` is an involution. -/
@[simp]
theorem reverseProfile_reverseProfile (N : ℕ) (w : ℤ → ℕ) :
    reverseProfile N (reverseProfile N w) = w := by
  funext n
  simp only [reverseProfile_apply]
  congr 1
  omega

/-- Monotone decreasing discrete wave profile `w : ℤ → ℕ` connecting `K` (for `n ≤ 0`) to `0`
(for `n ≥ N`) with strictly interior core values `0 < w n < K` on `(0, N) ∩ ℤ`. -/
structure IsDecreasingWaveProfile (K N : ℕ) (w : ℤ → ℕ) : Prop where
  /-- The profile transition length `N` is positive. -/
  pos_len : 0 < N
  /-- The profile is nonincreasing. -/
  anti : Antitone w
  /-- Left plateau: `w n = K` for all `n ≤ 0`. -/
  eq_K_of_le_zero : ∀ n : ℤ, n ≤ 0 → w n = K
  /-- Right plateau: `w n = 0` for all `n ≥ N`. -/
  eq_zero_of_ge_N : ∀ n : ℤ, (N : ℤ) ≤ n → w n = 0
  /-- Strict core bounds: `0 < w n < K` for `0 < n < N`. -/
  core_bounds : ∀ n : ℤ, 0 < n → n < (N : ℤ) → 0 < w n ∧ w n < K

/-- Characterization of `IsDecreasingWaveProfile K N w` as a conjunction of its fields. -/
theorem isDecreasingWaveProfile_iff {K N : ℕ} {w : ℤ → ℕ} :
    IsDecreasingWaveProfile K N w ↔
      0 < N ∧ Antitone w ∧ (∀ n : ℤ, n ≤ 0 → w n = K) ∧
        (∀ n : ℤ, (N : ℤ) ≤ n → w n = 0) ∧
        (∀ n : ℤ, 0 < n → n < (N : ℤ) → 0 < w n ∧ w n < K) :=
  ⟨fun h ↦ ⟨h.pos_len, h.anti, h.eq_K_of_le_zero, h.eq_zero_of_ge_N, h.core_bounds⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Every value of a decreasing wave profile connecting `K` to `0` is bounded above by `K`. -/
theorem IsDecreasingWaveProfile.le_K {K N : ℕ} {w : ℤ → ℕ} (hw : IsDecreasingWaveProfile K N w)
    (n : ℤ) : w n ≤ K := by
  by_cases h : n ≤ 0
  · rw [hw.eq_K_of_le_zero n h]
  · calc
      w n ≤ w 0 := hw.anti (le_of_not_ge h)
      _ = K := hw.eq_K_of_le_zero 0 le_rfl

/-- A decreasing wave profile takes value `K` at `0`. -/
theorem IsDecreasingWaveProfile.map_zero {K N : ℕ} {w : ℤ → ℕ}
    (hw : IsDecreasingWaveProfile K N w) : w 0 = K :=
  hw.eq_K_of_le_zero 0 le_rfl

/-- A decreasing wave profile vanishes at `N`. -/
theorem IsDecreasingWaveProfile.map_N {K N : ℕ} {w : ℤ → ℕ}
    (hw : IsDecreasingWaveProfile K N w) : w (N : ℤ) = 0 :=
  hw.eq_zero_of_ge_N (N : ℤ) le_rfl

/-- A configuration `w` is an increasing wave profile of length `N` iff `reverseProfile N w` is a
decreasing wave profile of length `N`. -/
theorem isWaveProfile_iff_reverse {K N : ℕ} {w : ℤ → ℕ} :
    IsWaveProfile K N w ↔ IsDecreasingWaveProfile K N (reverseProfile N w) := by
  constructor
  · intro hw
    refine ⟨hw.pos_len, fun m n hmn ↦ hw.mono (by omega), fun n hn ↦ ?_, fun n hn ↦ ?_,
      fun n h0 hN ↦ ?_⟩
    · rw [reverseProfile_apply]
      exact hw.eq_K_of_ge_N ((N : ℤ) - n) (by omega)
    · rw [reverseProfile_apply]
      exact hw.eq_zero_of_le_zero ((N : ℤ) - n) (by omega)
    · rw [reverseProfile_apply]
      exact hw.core_bounds ((N : ℤ) - n) (by omega) (by omega)
  · intro hw
    refine ⟨hw.pos_len, fun m n hmn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, fun n h0 hN ↦ ?_⟩
    · have hanti := hw.anti (show (N : ℤ) - n ≤ (N : ℤ) - m by omega)
      simp only [reverseProfile_apply] at hanti
      have hm : (N : ℤ) - ((N : ℤ) - m) = m := by omega
      have hn' : (N : ℤ) - ((N : ℤ) - n) = n := by omega
      rw [hm, hn'] at hanti
      exact hanti
    · have hz := hw.eq_zero_of_ge_N ((N : ℤ) - n) (by omega)
      simp only [reverseProfile_apply] at hz
      have hsub : (N : ℤ) - ((N : ℤ) - n) = n := by omega
      rwa [hsub] at hz
    · have hK := hw.eq_K_of_le_zero ((N : ℤ) - n) (by omega)
      simp only [reverseProfile_apply] at hK
      have hsub : (N : ℤ) - ((N : ℤ) - n) = n := by omega
      rwa [hsub] at hK
    · have hb := hw.core_bounds ((N : ℤ) - n) (by omega) (by omega)
      simp only [reverseProfile_apply] at hb
      have hsub : (N : ℤ) - ((N : ℤ) - n) = n := by omega
      rwa [hsub] at hb

private theorem rdcaMap_reverseProfile (δ N : ℕ) (f : ℕ → ℕ) (w : ℤ → ℕ) (m : ℤ) :
    rdcaMap δ f (reverseProfile N w) m = rdcaMap δ f w ((N : ℤ) - m) := by
  rw [rdcaMap_apply, rdcaMap_apply, reverseProfile_apply, reverseProfile_apply,
    reverseProfile_apply]
  have h1 : (N : ℤ) - (m - 1) = (N : ℤ) - m + 1 := by omega
  have h2 : (N : ℤ) - (m + 1) = (N : ℤ) - m - 1 := by omega
  rw [h1, h2, localDiffusion_comm]

/-- A configuration `w` satisfies the left traveling wave equation (`c = -1`) iff
`reverseProfile N w` satisfies the right traveling wave equation (`c = 1`). -/
theorem isWaveEquation_left_iff_reverse_right (δ N : ℕ) (f : ℕ → ℕ) (w : ℤ → ℕ) :
    IsWaveEquation δ f (-1) w ↔ IsWaveEquation δ f 1 (reverseProfile N w) := by
  constructor
  · intro hw m
    rw [rdcaMap_reverseProfile, hw ((N : ℤ) - m), reverseProfile_apply]
    congr 1
    omega
  · intro hw n
    have hm := hw ((N : ℤ) - n)
    rw [rdcaMap_reverseProfile, reverseProfile_apply] at hm
    have h1 : (N : ℤ) - ((N : ℤ) - n) = n := by omega
    have h2 : (N : ℤ) - ((N : ℤ) - n - 1) = n - (-1) := by omega
    rwa [h1, h2] at hm

/-- A profile `w` is a left traveling wave (`c = -1`) iff its spatial reversal
`reverseProfile N w` is a decreasing right traveling wave (`c = 1`). -/
theorem leftTravelingWave_iff_decreasing_right (δ K N : ℕ) (f : ℕ → ℕ) (w : ℤ → ℕ) :
    IsTravelingWave δ K N f (-1) w ↔
      IsDecreasingWaveProfile K N (reverseProfile N w) ∧
        IsWaveEquation δ f 1 (reverseProfile N w) := by
  rw [isTravelingWave_def, isWaveProfile_iff_reverse, isWaveEquation_left_iff_reverse_right]

end DualityAndReversal

/-! ### Radial waves -/

section RadialWaves

/-- Outward-propagating radial wave profile at time `t : ℕ`, obtained by gluing an increasing
left front `w (n + t)` (`n ≤ N`), a plateau `K` (`N < n ≤ N + L`), and a reflected decreasing
right front `w (2 * N + L - n + t)` (`n > N + L`). -/
def radialWave (K N L t : ℕ) (w : ℤ → ℕ) (n : ℤ) : ℕ :=
  if n ≤ (N : ℤ) then w (n + (t : ℤ))
  else if n ≤ (N : ℤ) + (L : ℤ) then K
  else w (2 * (N : ℤ) + (L : ℤ) - n + (t : ℤ))

/-- Definitional expansion of `radialWave`. -/
theorem radialWave_def (K N L t : ℕ) (w : ℤ → ℕ) (n : ℤ) :
    radialWave K N L t w n =
      if n ≤ (N : ℤ) then w (n + (t : ℤ))
      else if n ≤ (N : ℤ) + (L : ℤ) then K
      else w (2 * (N : ℤ) + (L : ℤ) - n + (t : ℤ)) :=
  rfl

/-- Evaluation of `radialWave K N L t w` on `n ≤ N + L` when `w` is a wave profile. -/
theorem radialWave_eq_left_of_le {K N L t : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile K N w)
    {n : ℤ} (hn : n ≤ (N : ℤ) + (L : ℤ)) :
    radialWave K N L t w n = w (n + (t : ℤ)) := by
  by_cases hN : n ≤ (N : ℤ)
  · exact ite_eq_left hN
  · rw [radialWave_def, ite_eq_right hN, ite_eq_left hn,
      hw.eq_K_of_ge_N (n + (t : ℤ)) (by omega)]

/-- Evaluation of `radialWave K N L t w` on `N ≤ n` when `w` is a wave profile. -/
theorem radialWave_eq_right_of_ge {K N L t : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile K N w)
    {n : ℤ} (hn : (N : ℤ) ≤ n) :
    radialWave K N L t w n = w (2 * (N : ℤ) + (L : ℤ) - n + (t : ℤ)) := by
  by_cases hN : n ≤ (N : ℤ)
  · have hn_eq : n = (N : ℤ) := by omega
    subst hn_eq
    rw [radialWave_def, ite_eq_left le_rfl, hw.eq_K_of_ge_N ((N : ℤ) + (t : ℤ)) (by omega),
      hw.eq_K_of_ge_N (2 * (N : ℤ) + (L : ℤ) - (N : ℤ) + (t : ℤ)) (by omega)]
  · by_cases hNL : n ≤ (N : ℤ) + (L : ℤ)
    · rw [radialWave_def, ite_eq_right hN, ite_eq_left hNL,
        hw.eq_K_of_ge_N (2 * (N : ℤ) + (L : ℤ) - n + (t : ℤ)) (by omega)]
    · rw [radialWave_def, ite_eq_right hN, ite_eq_right hNL]

/-- On the middle interval `N ≤ n ≤ N + L`, `radialWave K N L t w` takes the plateau value `K`. -/
theorem radialWave_eq_K_of_between {K N L t : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile K N w)
    {n : ℤ} (hN : (N : ℤ) ≤ n) (hNL : n ≤ (N : ℤ) + (L : ℤ)) :
    radialWave K N L t w n = K := by
  rw [radialWave_eq_left_of_le hw hNL, hw.eq_K_of_ge_N (n + (t : ℤ)) (by omega)]

/-- One-step RDCA update of `radialWave K N L t w` shifts both fronts outward by `1`. -/
theorem rdcaMap_radialWave {δ K N L : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hw : IsTravelingWave δ K N f (-1) w) (hL : 1 ≤ L) (t : ℕ) :
    rdcaMap δ f (radialWave K N L t w) = radialWave K N L (t + 1) w := by
  funext n
  by_cases hN : n ≤ (N : ℤ)
  · have hm1 : radialWave K N L t w (n - 1) = w (n + (t : ℤ) - 1) := by
      rw [radialWave_eq_left_of_le hw.1 (by omega)]
      congr 1
      omega
    have hm0 : radialWave K N L t w n = w (n + (t : ℤ)) :=
      radialWave_eq_left_of_le hw.1 (by omega)
    have hp1 : radialWave K N L t w (n + 1) = w (n + (t : ℤ) + 1) := by
      rw [radialWave_eq_left_of_le hw.1 (by omega)]
      congr 1
      omega
    rw [rdcaMap_apply, hm1, hm0, hp1, ← rdcaMap_apply, hw.2 (n + (t : ℤ)),
      radialWave_eq_left_of_le hw.1 (by omega)]
    congr 1
    push_cast
    ring
  · have hN_ge : (N : ℤ) < n := not_le.mp hN
    have hm1 : radialWave K N L t w (n - 1) = w (2 * (N : ℤ) + (L : ℤ) - n + (t : ℤ) + 1) := by
      rw [radialWave_eq_right_of_ge hw.1 (by omega)]
      congr 1
      omega
    have hm0 : radialWave K N L t w n = w (2 * (N : ℤ) + (L : ℤ) - n + (t : ℤ)) :=
      radialWave_eq_right_of_ge hw.1 (by omega)
    have hp1 : radialWave K N L t w (n + 1) = w (2 * (N : ℤ) + (L : ℤ) - n + (t : ℤ) - 1) := by
      rw [radialWave_eq_right_of_ge hw.1 (by omega)]
      congr 1
      omega
    rw [rdcaMap_apply, hm1, hm0, hp1, localDiffusion_comm, ← rdcaMap_apply,
      hw.2 (2 * (N : ℤ) + (L : ℤ) - n + (t : ℤ)), radialWave_eq_right_of_ge hw.1 (by omega)]
    congr 1
    push_cast
    ring

/-- Multi-step outward radial wave propagation: `(rdcaMap δ f)^[t] (radialWave K N L 0 w) =
radialWave K N L t w` for all `t : ℕ`. -/
theorem radialWave_iterate {δ K N L : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hw : IsTravelingWave δ K N f (-1) w) (hL : 1 ≤ L) (t : ℕ) :
    (rdcaMap δ f)^[t] (radialWave K N L 0 w) = radialWave K N L t w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, rdcaMap_radialWave hw hL t]

/-- Outward-expanding `0`-trough radial profile at time `t : ℕ`, glued from a decreasing left
front `w (N - n - t)` (`n ≤ N`), a `0`-plateau (`N < n ≤ N + L`), and an increasing right front
`w (n - N - L - t)` (`n > N + L`) constructed from a right traveling wave `w` (`c = 1`). -/
def radialTrough (N L t : ℕ) (w : ℤ → ℕ) (n : ℤ) : ℕ :=
  if n ≤ (N : ℤ) then w ((N : ℤ) - n - (t : ℤ))
  else if n ≤ (N : ℤ) + (L : ℤ) then 0
  else w (n - (N : ℤ) - (L : ℤ) - (t : ℤ))

/-- Definitional expansion of `radialTrough`. -/
theorem radialTrough_def (N L t : ℕ) (w : ℤ → ℕ) (n : ℤ) :
    radialTrough N L t w n =
      if n ≤ (N : ℤ) then w ((N : ℤ) - n - (t : ℤ))
      else if n ≤ (N : ℤ) + (L : ℤ) then 0
      else w (n - (N : ℤ) - (L : ℤ) - (t : ℤ)) :=
  rfl

/-- Evaluation of `radialTrough N L t w` on `n ≤ N + L` when `w` is a wave profile. -/
theorem radialTrough_eq_left_of_le {K N L t : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile K N w)
    {n : ℤ} (hn : n ≤ (N : ℤ) + (L : ℤ)) :
    radialTrough N L t w n = w ((N : ℤ) - n - (t : ℤ)) := by
  by_cases hN : n ≤ (N : ℤ)
  · exact ite_eq_left hN
  · rw [radialTrough_def, ite_eq_right hN, ite_eq_left hn,
      hw.eq_zero_of_le_zero ((N : ℤ) - n - (t : ℤ)) (by omega)]

/-- Evaluation of `radialTrough N L t w` on `N ≤ n` when `w` is a wave profile. -/
theorem radialTrough_eq_right_of_ge {K N L t : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile K N w)
    {n : ℤ} (hn : (N : ℤ) ≤ n) :
    radialTrough N L t w n = w (n - (N : ℤ) - (L : ℤ) - (t : ℤ)) := by
  by_cases hN : n ≤ (N : ℤ)
  · have hn_eq : n = (N : ℤ) := by omega
    subst hn_eq
    rw [radialTrough_def, ite_eq_left le_rfl,
      hw.eq_zero_of_le_zero ((N : ℤ) - (N : ℤ) - (t : ℤ)) (by omega),
      hw.eq_zero_of_le_zero ((N : ℤ) - (N : ℤ) - (L : ℤ) - (t : ℤ)) (by omega)]
  · by_cases hNL : n ≤ (N : ℤ) + (L : ℤ)
    · rw [radialTrough_def, ite_eq_right hN, ite_eq_left hNL,
        hw.eq_zero_of_le_zero (n - (N : ℤ) - (L : ℤ) - (t : ℤ)) (by omega)]
    · rw [radialTrough_def, ite_eq_right hN, ite_eq_right hNL]

/-- One-step RDCA update of `radialTrough N L t w` expands the `0`-trough outward by `1`. -/
theorem rdcaMap_radialTrough {δ K N L : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hw : IsTravelingWave δ K N f 1 w) (hL : 1 ≤ L) (t : ℕ) :
    rdcaMap δ f (radialTrough N L t w) = radialTrough N L (t + 1) w := by
  funext n
  by_cases hN : n ≤ (N : ℤ)
  · have hm1 : radialTrough N L t w (n - 1) = w ((N : ℤ) - n - (t : ℤ) + 1) := by
      rw [radialTrough_eq_left_of_le hw.1 (by omega)]
      congr 1
      omega
    have hm0 : radialTrough N L t w n = w ((N : ℤ) - n - (t : ℤ)) :=
      radialTrough_eq_left_of_le hw.1 (by omega)
    have hp1 : radialTrough N L t w (n + 1) = w ((N : ℤ) - n - (t : ℤ) - 1) := by
      rw [radialTrough_eq_left_of_le hw.1 (by omega)]
      congr 1
      omega
    rw [rdcaMap_apply, hm1, hm0, hp1, localDiffusion_comm, ← rdcaMap_apply,
      hw.2 ((N : ℤ) - n - (t : ℤ)), radialTrough_eq_left_of_le hw.1 (by omega)]
    congr 1
    push_cast
    ring
  · have hN_ge : (N : ℤ) < n := not_le.mp hN
    have hm1 : radialTrough N L t w (n - 1) = w (n - (N : ℤ) - (L : ℤ) - (t : ℤ) - 1) := by
      rw [radialTrough_eq_right_of_ge hw.1 (by omega)]
      congr 1
      omega
    have hm0 : radialTrough N L t w n = w (n - (N : ℤ) - (L : ℤ) - (t : ℤ)) :=
      radialTrough_eq_right_of_ge hw.1 (by omega)
    have hp1 : radialTrough N L t w (n + 1) = w (n - (N : ℤ) - (L : ℤ) - (t : ℤ) + 1) := by
      rw [radialTrough_eq_right_of_ge hw.1 (by omega)]
      congr 1
      omega
    rw [rdcaMap_apply, hm1, hm0, hp1, ← rdcaMap_apply, hw.2 (n - (N : ℤ) - (L : ℤ) - (t : ℤ)),
      radialTrough_eq_right_of_ge hw.1 (by omega)]
    congr 1
    push_cast
    ring

/-- Multi-step propagation of the expanding-`0` radial wave from a right traveling wave (`c = 1`).
-/
theorem radialTrough_iterate {δ K N L : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hw : IsTravelingWave δ K N f 1 w) (hL : 1 ≤ L) (t : ℕ) :
    (rdcaMap δ f)^[t] (radialTrough N L 0 w) = radialTrough N L t w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, rdcaMap_radialTrough hw hL t]

/-- Dual radial trough propagation for `dualReaction K f` built from a left traveling wave `w`
(`c = -1`) for `f` via complement reflection `dualProfile K N w`. -/
theorem dual_radialTrough_iterate {δ a K N L : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hf : IsBistableReaction a K f) (hw : IsTravelingWave δ K N f (-1) w)
    (hL : 1 ≤ L) (t : ℕ) :
    (rdcaMap δ (dualReaction K f))^[t] (radialTrough N L 0 (dualProfile K N w)) =
      radialTrough N L t (dualProfile K N w) :=
  radialTrough_iterate ((isTravelingWave_left_iff_dual_right hf hw.1).mp hw) hL t

/-- Complement duality relating `radialWave` and `radialTrough`: `K - radialWave K N L t w n =
radialTrough N L t (dualProfile K N w) n`. -/
theorem sub_radialWave_eq_radialTrough (K N L t : ℕ) (w : ℤ → ℕ) (n : ℤ) :
    K - radialWave K N L t w n = radialTrough N L t (dualProfile K N w) n := by
  rw [radialWave_def, radialTrough_def]
  by_cases hN : n ≤ (N : ℤ)
  · rw [ite_eq_left hN, ite_eq_left hN, dualProfile_apply]
    congr 2
    omega
  · by_cases hNL : n ≤ (N : ℤ) + (L : ℤ)
    · rw [ite_eq_right hN, ite_eq_left hNL, ite_eq_right hN, ite_eq_left hNL, Nat.sub_self]
    · rw [ite_eq_right hN, ite_eq_right hNL, ite_eq_right hN, ite_eq_right hNL, dualProfile_apply]
      congr 2
      omega

end RadialWaves

/-! ### Necessary condition on `w 1` and characterization of moving traveling waves -/

section NecessaryAndSufficient

/-- Necessary condition on the first core entry `w 1` of a left traveling wave (`c = -1`):
`a < w 1 ≤ δ` and `2 * w 1 ≤ f (w 1)`. -/
theorem necessary_w1_of_leftTravelingWave {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hK : 0 < K) (hf : IsBistableReaction a K f) (hw : IsTravelingWave δ K N f (-1) w) :
    a < w 1 ∧ w 1 ≤ δ ∧ 2 * w 1 ≤ f (w 1) := by
  have hrec := hw.2 0
  have hcoe := coe_rdcaMap_apply δ f w 0
  rw [hrec] at hcoe
  have hz1 : (0 : ℤ) - (-1) = 1 := rfl
  have hm1 : (0 : ℤ) - 1 = -1 := rfl
  have hp1 : (0 : ℤ) + 1 = 1 := rfl
  rw [hz1, hm1, hp1, hw.1.eq_zero_of_le_zero (-1) (by omega), hw.1.map_zero,
    hf.map_zero, diffFlux_self] at hcoe
  have hw1_eq : (w 1 : ℤ) = diffFlux δ (f (w 1)) 0 := by omega
  have hle_delta : w 1 ≤ δ := by
    have h := diffFlux_le_delta δ (f (w 1)) 0
    omega
  have hle_two : 2 * w 1 ≤ f (w 1) := by
    have h := two_mul_diffFlux_zero_right_le δ (f (w 1))
    omega
  have hw1_pos : 0 < w 1 := by
    by_cases hN : N = 1
    · have h1K : w 1 = K := hw.1.eq_K_of_ge_N 1 (by omega)
      rw [h1K]
      exact hK
    · have h1N : (1 : ℤ) < (N : ℤ) := by
        have hpos := hw.1.pos_len
        omega
      exact hw.1.core_pos (n := 1) (by omega) h1N
  have ha_lt : a < w 1 := by
    by_contra hle
    have hfa := hf.le_self_of_le_a (not_lt.mp hle)
    omega
  exact ⟨ha_lt, hle_delta, hle_two⟩

/-- Auxiliary function `\psi_0(m) = h_\delta(f(m), 0) - m` used to construct `w 1`. -/
def psi0 (δ : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℤ :=
  diffFlux δ (f m) 0 - (m : ℤ)

/-- Definitional expansion of `psi0`. -/
theorem psi0_def (δ : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    psi0 δ f m = diffFlux δ (f m) 0 - (m : ℤ) :=
  rfl

/-- Pointwise evaluation of `psi0 δ f` at `m : ℕ`. -/
@[simp, grind =]
theorem psi0_apply (δ : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    psi0 δ f m = diffFlux δ (f m) 0 - (m : ℤ) :=
  rfl

/-- Auxiliary step function `\psi_n(m) = f(v) - h_\delta(f(v), f(u)) + h_\delta(f(m), f(v)) - m`
used to construct `w_{n+1}` from `u = w_{n-1}` and `v = w_n`. -/
def psiStep (δ : ℕ) (f : ℕ → ℕ) (u v m : ℕ) : ℤ :=
  (f v : ℤ) - diffFlux δ (f v) (f u) + diffFlux δ (f m) (f v) - (m : ℤ)

/-- Definitional expansion of `psiStep`. -/
theorem psiStep_def (δ : ℕ) (f : ℕ → ℕ) (u v m : ℕ) :
    psiStep δ f u v m = (f v : ℤ) - diffFlux δ (f v) (f u) + diffFlux δ (f m) (f v) - (m : ℤ) :=
  rfl

/-- Pointwise evaluation of `psiStep δ f u v` at `m : ℕ`. -/
@[simp, grind =]
theorem psiStep_apply (δ : ℕ) (f : ℕ → ℕ) (u v m : ℕ) :
    psiStep δ f u v m = (f v : ℤ) - diffFlux δ (f v) (f u) + diffFlux δ (f m) (f v) - (m : ℤ) :=
  rfl

private noncomputable def initW1 (δ K p : ℕ) (f : ℕ → ℕ) : ℕ :=
  if psi0 δ f p = 0 then p
  else
    let S := (Finset.Ico p K).filter (fun m ↦ 0 < psi0 δ f m)
    if hS : S.Nonempty then S.max' hS + 1 else p

private lemma initW1_spec {δ a K p : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    (hap : a < p) (hpK : 2 * p ≤ K) (hpδ : p ≤ δ) (hfp : 2 * p ≤ f p) :
    let w1 := initW1 δ K p f
    p ≤ w1 ∧ w1 < K ∧ psi0 δ f w1 = 0 := by
  have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le a) hap
  have hp_lt_K : p < K := by omega
  have hpsi_p : 0 ≤ psi0 δ f p := by
    rw [psi0_apply, diffFlux_zero_right]
    have hmin : p ≤ min δ (f p / 2) := le_min hpδ (by omega)
    omega
  have hpsi_K : psi0 δ f K < 0 := by
    rw [psi0_apply, hf.map_K]
    have hle := two_mul_diffFlux_zero_right_le δ K
    omega
  by_cases hz : psi0 δ f p = 0
  · have hw1_eq : initW1 δ K p f = p := by
      dsimp only [initW1]
      exact ite_eq_left hz
    rw [hw1_eq]
    exact ⟨le_rfl, hp_lt_K, hz⟩
  · have hpos : 0 < psi0 δ f p := lt_of_le_of_ne hpsi_p (Ne.symm hz)
    let S := (Finset.Ico p K).filter (fun m ↦ 0 < psi0 δ f m)
    have hS : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hp_lt_K⟩, hpos⟩⟩
    have hw1_eq : initW1 δ K p f = S.max' hS + 1 := by
      dsimp only [initW1]
      rw [ite_eq_right hz]
      exact dite_eq_left hS
    have hM_mem := Finset.max'_mem S hS
    have hM_ico := (Finset.mem_filter.mp hM_mem).1
    have hM_pos := (Finset.mem_filter.mp hM_mem).2
    have hM_ge : p ≤ S.max' hS := (Finset.mem_Ico.mp hM_ico).1
    have hM_lt : S.max' hS < K := (Finset.mem_Ico.mp hM_ico).2
    have hsucc_nonneg : 0 ≤ psi0 δ f (S.max' hS + 1) := by
      have hm := diffFlux_mono_left (δ := δ) (n := 0)
        (hf.mono (by omega : S.max' hS ≤ S.max' hS + 1))
      simp only [psi0_apply] at hM_pos ⊢
      omega
    have hsucc_lt_K : S.max' hS + 1 < K := by
      by_contra hge
      have heq : S.max' hS + 1 = K := by omega
      rw [heq] at hsucc_nonneg
      omega
    have hsucc_nonpos : psi0 δ f (S.max' hS + 1) ≤ 0 := by
      by_contra hgt
      have hmem : S.max' hS + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hsucc_lt_K⟩, not_le.mp hgt⟩
      have hle := Finset.le_max' S (S.max' hS + 1) hmem
      omega
    rw [hw1_eq]
    exact ⟨by omega, hsucc_lt_K, le_antisymm hsucc_nonpos hsucc_nonneg⟩

private noncomputable def nextLeftStep (δ K : ℕ) (f : ℕ → ℕ) (u v : ℕ) : ℕ :=
  if K ≤ v then K
  else if psiStep δ f u v v = 0 then v
  else if psiStep δ f u v K = 0 then K
  else
    let S := (Finset.Ico v K).filter (fun m ↦ 0 < psiStep δ f u v m)
    if hS : S.Nonempty then S.max' hS + 1 else K

private lemma psiStep_v_nonneg {δ a K : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    {u v : ℕ} (huv : u ≤ v) (hv_le : (v : ℤ) ≤ (f u : ℤ) + diffFlux δ (f v) (f u)) :
    0 ≤ psiStep δ f u v v := by
  rw [psiStep_apply, diffFlux_self, add_zero]
  have hle := two_mul_diffFlux_le (δ := δ) (hf.mono huv)
  omega

private lemma psiStep_K_nonpos {δ a K : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    {u v : ℕ} (huv : u ≤ v) (hvK : v ≤ K) : psiStep δ f u v K ≤ 0 := by
  rw [psiStep_apply, hf.map_K]
  have hnn : 0 ≤ diffFlux δ (f v) (f u) := diffFlux_nonneg_of_le (hf.mono huv)
  have hfvK : f v ≤ K := hf.le_K_of_le hvK
  have hle := two_mul_diffFlux_le (δ := δ) hfvK
  omega

private lemma psiStep_K_eq_zero_imp {δ a K : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    {u v : ℕ} (huv : u ≤ v) (hvK : v ≤ K) (h0 : psiStep δ f u v K = 0) : f v = K := by
  rw [psiStep_apply, hf.map_K] at h0
  have hnn : 0 ≤ diffFlux δ (f v) (f u) := diffFlux_nonneg_of_le (hf.mono huv)
  have hfvK : f v ≤ K := hf.le_K_of_le hvK
  have hle := two_mul_diffFlux_le (δ := δ) hfvK
  omega

private lemma nextLeftStep_spec {δ a K : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    {u v : ℕ} (huv : u ≤ v) (hvK : v < K)
    (hv_le : (v : ℤ) ≤ (f u : ℤ) + diffFlux δ (f v) (f u)) :
    let w' := nextLeftStep δ K f u v
    v ≤ w' ∧ w' ≤ K ∧ psiStep δ f u v w' = 0 ∧ (w' = K → f v = K) := by
  have hge0 := psiStep_v_nonneg hf huv hv_le
  have hle0 := psiStep_K_nonpos (δ := δ) hf huv (le_of_lt hvK)
  have hnot : ¬ K ≤ v := not_le.mpr hvK
  by_cases hv0 : psiStep δ f u v v = 0
  · have hw' : nextLeftStep δ K f u v = v := by
      dsimp only [nextLeftStep]
      rw [ite_eq_right hnot, ite_eq_left hv0]
    rw [hw']
    exact ⟨le_rfl, le_of_lt hvK, hv0, fun h ↦ absurd h (ne_of_lt hvK)⟩
  · by_cases hK0 : psiStep δ f u v K = 0
    · have hw' : nextLeftStep δ K f u v = K := by
        dsimp only [nextLeftStep]
        rw [ite_eq_right hnot, ite_eq_right hv0, ite_eq_left hK0]
      rw [hw']
      exact ⟨le_of_lt hvK, le_rfl, hK0, fun _ ↦ psiStep_K_eq_zero_imp hf huv (le_of_lt hvK) hK0⟩
    · have hpos : 0 < psiStep δ f u v v := lt_of_le_of_ne hge0 (Ne.symm hv0)
      have hKneg : psiStep δ f u v K < 0 := lt_of_le_of_ne hle0 hK0
      let S := (Finset.Ico v K).filter (fun m ↦ 0 < psiStep δ f u v m)
      have hS : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hvK⟩, hpos⟩⟩
      have hw' : nextLeftStep δ K f u v = S.max' hS + 1 := by
        dsimp only [nextLeftStep]
        rw [ite_eq_right hnot, ite_eq_right hv0, ite_eq_right hK0]
        exact dite_eq_left hS
      have hM_mem := Finset.max'_mem S hS
      have hM_ico := (Finset.mem_filter.mp hM_mem).1
      have hM_pos := (Finset.mem_filter.mp hM_mem).2
      have hM_ge : v ≤ S.max' hS := (Finset.mem_Ico.mp hM_ico).1
      have hM_lt : S.max' hS < K := (Finset.mem_Ico.mp hM_ico).2
      have hsucc_nonneg : 0 ≤ psiStep δ f u v (S.max' hS + 1) := by
        have hm := diffFlux_mono_left (δ := δ) (n := f v)
          (hf.mono (by omega : S.max' hS ≤ S.max' hS + 1))
        simp only [psiStep_apply] at hM_pos ⊢
        omega
      have hsucc_lt_K : S.max' hS + 1 < K := by
        by_contra hge
        have heq : S.max' hS + 1 = K := by omega
        rw [heq] at hsucc_nonneg
        omega
      have hsucc_nonpos : psiStep δ f u v (S.max' hS + 1) ≤ 0 := by
        by_contra hgt
        have hmem : S.max' hS + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hsucc_lt_K⟩, not_le.mp hgt⟩
        have hle := Finset.le_max' S (S.max' hS + 1) hmem
        omega
      rw [hw']
      exact ⟨by omega, le_of_lt hsucc_lt_K, le_antisymm hsucc_nonpos hsucc_nonneg,
        fun h ↦ absurd h (ne_of_lt hsucc_lt_K)⟩

private lemma psiStep_eq_zero_iff_rec {δ : ℕ} {f : ℕ → ℕ} {u v w' : ℕ} :
    psiStep δ f u v w' = 0 ↔
      (w' : ℤ) = (f v : ℤ) + diffFlux δ (f u) (f v) + diffFlux δ (f w') (f v) := by
  rw [psiStep_apply, diffFlux_antisymm δ (f v) (f u)]
  omega

private noncomputable def leftStepPair (δ K : ℕ) (f : ℕ → ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, nextLeftStep δ K f p.1 p.2)

private noncomputable def leftSeq (δ K w1 : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ((leftStepPair δ K f)^[n - 1] (0, w1)).2

private lemma leftSeq_props {δ a K w1 : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    (haw1 : a < w1) (hw1K : w1 < K) (hpsi0 : psi0 δ f w1 = 0) :
    (∀ n, leftSeq δ K w1 f n ≤ leftSeq δ K w1 f (n + 1)) ∧
    (∀ n, leftSeq δ K w1 f n ≤ K) ∧
    (∀ n, 0 < n → a < leftSeq δ K w1 f n) ∧
    (∀ n, leftSeq δ K w1 f n < K → (leftSeq δ K w1 f (n + 1) : ℤ) =
      (f (leftSeq δ K w1 f n) : ℤ) +
        diffFlux δ (f (leftSeq δ K w1 f (n - 1))) (f (leftSeq δ K w1 f n)) +
        diffFlux δ (f (leftSeq δ K w1 f (n + 1))) (f (leftSeq δ K w1 f n))) ∧
    (∀ n, leftSeq δ K w1 f (n + 1) = K → f (leftSeq δ K w1 f n) = K) := by
  have hinv : ∀ t : ℕ,
      let u := ((leftStepPair δ K f)^[t] (0, w1)).1
      let v := ((leftStepPair δ K f)^[t] (0, w1)).2
      u ≤ v ∧ v ≤ K ∧ a < v ∧ (v : ℤ) ≤ (f u : ℤ) + diffFlux δ (f v) (f u) ∧
        (v = K → f u = K) := by
    intro t
    induction t with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      rw [psi0_apply] at hpsi0
      refine ⟨Nat.zero_le _, le_of_lt hw1K, haw1, ?_, fun h ↦ absurd h (ne_of_lt hw1K)⟩
      rw [hf.map_zero]
      omega
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨huv, hvK, hav, hvle, _⟩
      dsimp only [leftStepPair]
      by_cases hvlt : ((leftStepPair δ K f)^[t] (0, w1)).2 < K
      · obtain ⟨hle1, hle2, hpsi, hfK⟩ := nextLeftStep_spec hf huv hvlt hvle
        rw [psiStep_eq_zero_iff_rec] at hpsi
        have hnn : diffFlux δ (f ((leftStepPair δ K f)^[t] (0, w1)).1)
            (f ((leftStepPair δ K f)^[t] (0, w1)).2) ≤ 0 :=
          diffFlux_nonpos_of_le (hf.mono huv)
        exact ⟨hle1, hle2, lt_of_lt_of_le hav hle1, by omega, hfK⟩
      · have hv_eq : ((leftStepPair δ K f)^[t] (0, w1)).2 = K := le_antisymm hvK (not_lt.mp hvlt)
        have hnext : nextLeftStep δ K f ((leftStepPair δ K f)^[t] (0, w1)).1
            ((leftStepPair δ K f)^[t] (0, w1)).2 = K := by
          dsimp only [nextLeftStep]
          exact ite_eq_left (by omega)
        rw [hnext, hv_eq, hf.map_K, diffFlux_self]
        exact ⟨le_rfl, le_rfl, lt_of_lt_of_le hav (by omega), by omega, fun _ ↦ rfl⟩
  have hfst : ∀ t : ℕ, ((leftStepPair δ K f)^[t + 1] (0, w1)).1 =
      ((leftStepPair δ K f)^[t] (0, w1)).2 := by
    intro t
    rw [Function.iterate_succ_apply']
    rfl
  have hseq_succ : ∀ n : ℕ, leftSeq δ K w1 f (n + 1) = ((leftStepPair δ K f)^[n] (0, w1)).2 :=
    fun _ ↦ rfl
  have hseq_zero : leftSeq δ K w1 f 0 = 0 := rfl
  have hmono_step : ∀ n, leftSeq δ K w1 f n ≤ leftSeq δ K w1 f (n + 1) := by
    intro n
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      rw [hseq_succ, hseq_succ, ← hfst n]
      exact (hinv (n + 1)).1
  have hle_K : ∀ n, leftSeq δ K w1 f n ≤ K := by
    intro n
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      rw [hseq_succ]
      exact (hinv n).2.1
  have hgt_a : ∀ n, 0 < n → a < leftSeq δ K w1 f n := by
    intro n hn
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ n =>
      rw [hseq_succ]
      exact (hinv n).2.2.1
  have hrec : ∀ n, leftSeq δ K w1 f n < K → (leftSeq δ K w1 f (n + 1) : ℤ) =
      (f (leftSeq δ K w1 f n) : ℤ) +
        diffFlux δ (f (leftSeq δ K w1 f (n - 1))) (f (leftSeq δ K w1 f n)) +
        diffFlux δ (f (leftSeq δ K w1 f (n + 1))) (f (leftSeq δ K w1 f n)) := by
    intro n hn
    cases n with
    | zero =>
      change (leftSeq δ K w1 f 1 : ℤ) = (f (leftSeq δ K w1 f 0) : ℤ) +
        diffFlux δ (f (leftSeq δ K w1 f 0)) (f (leftSeq δ K w1 f 0)) +
        diffFlux δ (f (leftSeq δ K w1 f 1)) (f (leftSeq δ K w1 f 0))
      rw [hseq_zero, hseq_succ]
      simp only [Function.iterate_zero, id_eq, hf.map_zero, diffFlux_self]
      rw [psi0_apply] at hpsi0
      omega
    | succ n =>
      change (leftSeq δ K w1 f (n + 2) : ℤ) = (f (leftSeq δ K w1 f (n + 1)) : ℤ) +
        diffFlux δ (f (leftSeq δ K w1 f n)) (f (leftSeq δ K w1 f (n + 1))) +
        diffFlux δ (f (leftSeq δ K w1 f (n + 2))) (f (leftSeq δ K w1 f (n + 1)))
      rw [hseq_succ, hseq_succ]
      have hpair : ((leftStepPair δ K f)^[n + 1] (0, w1)).2 =
          nextLeftStep δ K f ((leftStepPair δ K f)^[n] (0, w1)).1
            ((leftStepPair δ K f)^[n] (0, w1)).2 := by
        rw [Function.iterate_succ_apply']
        rfl
      rw [hpair]
      rcases hinv n with ⟨huv, _, _, hvle, _⟩
      have hvlt : ((leftStepPair δ K f)^[n] (0, w1)).2 < K := by rwa [← hseq_succ]
      obtain ⟨_, _, hpsi, _⟩ := nextLeftStep_spec hf huv hvlt hvle
      rw [psiStep_eq_zero_iff_rec] at hpsi
      cases n with
      | zero => exact hpsi
      | succ n =>
        rw [hseq_succ, ← hfst n]
        exact hpsi
  have hfK : ∀ n, leftSeq δ K w1 f (n + 1) = K → f (leftSeq δ K w1 f n) = K := by
    intro n hn
    cases n with
    | zero =>
      rw [hseq_succ] at hn
      exact absurd hn (ne_of_lt hw1K)
    | succ n =>
      rw [hseq_succ] at hn ⊢
      have hK_inv := (hinv (n + 1)).2.2.2.2 hn
      rwa [hfst n] at hK_inv
  exact ⟨hmono_step, hle_K, hgt_a, hrec, hfK⟩

/-- Necessary and sufficient condition for the existence of a left traveling wave (`c = -1`) in a
bistable RDCA with `0 < K`. -/
theorem exists_leftTravelingWave_iff {δ a K : ℕ} {f : ℕ → ℕ}
    (hK : 0 < K) (hf : IsBistableReaction a K f) :
    (∃ N w, IsTravelingWave δ K N f (-1) w) ↔
      2 * a < K ∧ ∃ p, a < p ∧ 2 * p ≤ K ∧ p ≤ δ ∧ 2 * p ≤ f p := by
  constructor
  · rintro ⟨N, w, hw⟩
    obtain ⟨haw1, hw1δ, hw1f⟩ := necessary_w1_of_leftTravelingWave hK hf hw
    have hw1K : w 1 ≤ K := hw.1.le_K 1
    have h2w1K : 2 * w 1 ≤ K := le_trans hw1f (hf.le_K_of_le hw1K)
    exact ⟨by omega, w 1, haw1, h2w1K, hw1δ, hw1f⟩
  · rintro ⟨_, p, hap, hpK, hpδ, hfp⟩
    classical
    obtain ⟨hpw1, hw1K, hpsi0⟩ := initW1_spec hf hap hpK hpδ hfp
    set w1 := initW1 δ K p f
    obtain ⟨hmono_step, hle_K, hgt_a, hrec, hfK⟩ :=
      leftSeq_props hf (lt_of_lt_of_le hap hpw1) hw1K hpsi0
    have hmono : Monotone (leftSeq δ K w1 f) := monotone_nat_of_le_succ hmono_step
    have htwo_step : ∀ n, 0 < n → leftSeq δ K w1 f n < K →
        leftSeq δ K w1 f (n - 1) + 1 ≤ leftSeq δ K w1 f (n + 1) := by
      intro n hn hlt
      by_cases heq : leftSeq δ K w1 f (n - 1) = leftSeq δ K w1 f n
      · have hgt : a < leftSeq δ K w1 f n := hgt_a n hn
        have hfn : leftSeq δ K w1 f n < f (leftSeq δ K w1 f n) :=
          (hf.gt_and_le_of_a_lt_lt_K (leftSeq δ K w1 f n) hgt hlt).1
        have hrec_n := hrec n hlt
        rw [heq, diffFlux_self, add_zero] at hrec_n
        have hnn : 0 ≤ diffFlux δ (f (leftSeq δ K w1 f (n + 1))) (f (leftSeq δ K w1 f n)) :=
          diffFlux_nonneg_of_le (hf.mono (hmono_step n))
        omega
      · have hle := hmono_step (n - 1)
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
        rw [hsub] at hle
        have hle2 := hmono_step n
        omega
    have heven_lb : ∀ k : ℕ, leftSeq δ K w1 f (2 * k) < K → k ≤ leftSeq δ K w1 f (2 * k) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hlt
        have hlt_prev : leftSeq δ K w1 f (2 * k + 1) < K :=
          lt_of_le_of_lt (hmono_step (2 * k + 1)) hlt
        have hlt_even : leftSeq δ K w1 f (2 * k) < K :=
          lt_of_le_of_lt (hmono_step (2 * k)) hlt_prev
        have hstep := htwo_step (2 * k + 1) (Nat.succ_pos _) hlt_prev
        have ih' := ih hlt_even
        have heq1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
        have hsub1 : 2 * k + 1 - 1 = 2 * k := rfl
        rw [heq1]
        rw [hsub1] at hstep
        omega
    have hreach : ∃ n, leftSeq δ K w1 f n = K := by
      refine ⟨2 * K + 2, ?_⟩
      by_contra hne
      have hlt : leftSeq δ K w1 f (2 * (K + 1)) < K := lt_of_le_of_ne (hle_K _) hne
      have hlb := heven_lb (K + 1) hlt
      omega
    let N := Nat.find hreach
    have hN_spec : leftSeq δ K w1 f N = K := Nat.find_spec hreach
    have hN_min : ∀ m, m < N → leftSeq δ K w1 f m < K := fun m hm ↦
      lt_of_le_of_ne (hle_K m) (Nat.find_min hreach hm)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      have hseq0 : leftSeq δ K w1 f 0 = 0 := rfl
      rw [hN0, hseq0] at hN_spec
      omega
    have hge_N : ∀ n, N ≤ n → leftSeq δ K w1 f n = K := by
      intro n hn
      have h1 : K ≤ leftSeq δ K w1 f n := calc
        K = leftSeq δ K w1 f N := hN_spec.symm
        _ ≤ leftSeq δ K w1 f n := hmono hn
      exact le_antisymm (hle_K n) h1
    let w : ℤ → ℕ := fun n ↦ if n ≤ 0 then 0 else leftSeq δ K w1 f n.toNat
    have hw_prof : IsWaveProfile K N w := by
      refine ⟨hN_pos, fun m n hmn ↦ ?_, fun n hn ↦ ite_eq_left hn, fun n hn ↦ ?_,
        fun n h0 hN ↦ ?_⟩
      · by_cases hm : m ≤ 0
        · simp only [w, ite_eq_left hm, Nat.zero_le]
        · have hn : ¬ n ≤ 0 := by omega
          simp only [w, ite_eq_right hm, ite_eq_right hn]
          exact hmono (by omega)
      · have hn0 : ¬ n ≤ 0 := by omega
        simp only [w, ite_eq_right hn0]
        exact hge_N n.toNat (by omega)
      · have hn0 : ¬ n ≤ 0 := by omega
        simp only [w, ite_eq_right hn0]
        exact ⟨lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le a) (hgt_a n.toNat (by omega)))
          le_rfl, hN_min n.toNat (by omega)⟩
    refine ⟨N, w, hw_prof, fun n ↦ ?_⟩
    apply Nat.cast_injective (R := ℤ)
    rw [coe_rdcaMap_apply]
    have hsub : n - (-1) = n + 1 := by omega
    rw [hsub]
    by_cases hn_neg : n ≤ -1
    · have hm1 : w (n - 1) = 0 := hw_prof.eq_zero_of_le_zero (n - 1) (by omega)
      have hm0 : w n = 0 := hw_prof.eq_zero_of_le_zero n (by omega)
      have hp1 : w (n + 1) = 0 := hw_prof.eq_zero_of_le_zero (n + 1) (by omega)
      rw [hm1, hm0, hp1, hf.map_zero, diffFlux_self]
      ring
    · have hn_nn : 0 ≤ n := by omega
      have hw_nat : ∀ k : ℕ, w (k : ℤ) = leftSeq δ K w1 f k := by
        intro k
        cases k with
        | zero => exact hw_prof.map_zero
        | succ k =>
          have hgt : ¬ ((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
          simp [w]
      have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn_nn
      by_cases hltN : n.toNat < N
      · have hrec_n := hrec n.toNat (hN_min n.toNat hltN)
        have hnp1 : n + 1 = ((n.toNat + 1 : ℕ) : ℤ) := by omega
        have hm1_val : w (n - 1) = leftSeq δ K w1 f (n.toNat - 1) := by
          cases hnat : n.toNat with
          | zero =>
            have hn0 : n = 0 := by omega
            subst hn0
            exact hw_prof.eq_zero_of_le_zero (-1) (by omega)
          | succ m =>
            have hm_eq : n - 1 = (m : ℤ) := by omega
            rw [hm_eq, hw_nat m]
            rfl
        have h0_val : w n = leftSeq δ K w1 f n.toNat := by rw [← hw_nat n.toNat, hn_eq]
        have hp1_val : w (n + 1) = leftSeq δ K w1 f (n.toNat + 1) := by rw [hnp1, hw_nat]
        rw [hm1_val, h0_val, hp1_val, ← hrec_n]
      · have hgeN : N ≤ n.toNat := not_lt.mp hltN
        have hseq_n : leftSeq δ K w1 f n.toNat = K := hge_N n.toNat hgeN
        have hm1_val : w (n - 1) = leftSeq δ K w1 f (n.toNat - 1) := by
          have hpos : 0 < n.toNat := lt_of_lt_of_le hN_pos hgeN
          have hm_eq : n - 1 = ((n.toNat - 1 : ℕ) : ℤ) := by omega
          rw [hm_eq, hw_nat]
        have hf_prev : f (w (n - 1)) = K := by
          rw [hm1_val]
          by_cases heqN : n.toNat = N
          · have hsub1 : n.toNat - 1 + 1 = n.toNat := Nat.sub_add_cancel (by omega)
            exact hfK (n.toNat - 1) (by rw [hsub1, heqN, hN_spec])
          · have hgtN : N ≤ n.toNat - 1 := by omega
            rw [hge_N (n.toNat - 1) hgtN, hf.map_K]
        have h0_val : w n = K := hw_prof.eq_K_of_ge_N n (by omega)
        have hp1_val : w (n + 1) = K := hw_prof.eq_K_of_ge_N (n + 1) (by omega)
        rw [h0_val, hp1_val, hf_prev, hf.map_K, diffFlux_self]
        ring

/-- Necessary and sufficient condition for the existence of a right traveling wave (`c = 1`) in
a bistable RDCA with `0 < K`. -/
theorem exists_rightTravelingWave_iff {δ a K : ℕ} {f : ℕ → ℕ}
    (hK : 0 < K) (hf : IsBistableReaction a K f) :
    (∃ N w, IsTravelingWave δ K N f 1 w) ↔
      K < 2 * a ∧ ∃ p, K ≤ 2 * p ∧ p < a ∧ K - p ≤ δ ∧ f p + K ≤ 2 * p := by
  have ha : a ≤ K := isBistableReaction_a_le_K hf
  have hf_dual : IsBistableReaction (K - a) K (dualReaction K f) :=
    isBistableReaction_dualReaction ha hf
  rw [exists_rightTravelingWave_iff_dual_left δ a K f hf,
    exists_leftTravelingWave_iff hK hf_dual]
  constructor
  · rintro ⟨hKa, q, hq_gt, hq_le, hq_δ, hq_f⟩
    refine ⟨by omega, K - q, by omega, by omega, by omega, ?_⟩
    have hqK : q ≤ K := by omega
    rw [dualReaction_of_le hqK] at hq_f
    have hfpK : f (K - q) ≤ K := hf.le_K_of_le (Nat.sub_le K q)
    omega
  · rintro ⟨hKa, p, hp_le, hp_lt, hp_δ, hp_f⟩
    have hpK : p ≤ K := le_trans (le_of_lt hp_lt) ha
    refine ⟨by omega, K - p, by omega, by omega, by omega, ?_⟩
    rw [dualReaction_of_le (Nat.sub_le K p), Nat.sub_sub_self hpK]
    have hfpK : f p ≤ K := hf.le_K_of_le hpK
    omega

/-- Integer-arithmetic variant of `exists_rightTravelingWave_iff` expressing `f p + K ≤ 2 * p`
as `(f p : ℤ) ≤ 2 * (p : ℤ) - (K : ℤ)`. -/
theorem exists_rightTravelingWave_iff_int {δ a K : ℕ} {f : ℕ → ℕ}
    (hK : 0 < K) (hf : IsBistableReaction a K f) :
    (∃ N w, IsTravelingWave δ K N f 1 w) ↔
      K < 2 * a ∧ ∃ p, K ≤ 2 * p ∧ p < a ∧ K - p ≤ δ ∧ (f p : ℤ) ≤ 2 * (p : ℤ) - (K : ℤ) := by
  rw [exists_rightTravelingWave_iff hK hf]
  constructor
  · rintro ⟨h1, p, h2, h3, h4, h5⟩
    exact ⟨h1, p, h2, h3, h4, by omega⟩
  · rintro ⟨h1, p, h2, h3, h4, h5⟩
    exact ⟨h1, p, h2, h3, h4, by omega⟩

/-- A bistable RDCA with `0 < K` admits a moving traveling wave (`c ≠ 0`) iff it admits a left
traveling wave with `c = -1` or a right traveling wave with `c = 1`. -/
theorem exists_movingTravelingWave_iff {δ a K : ℕ} {f : ℕ → ℕ}
    (hK : 0 < K) (hf : IsBistableReaction a K f) :
    (∃ N w c, IsMovingTravelingWave δ K N f c w) ↔
      (∃ N w, IsTravelingWave δ K N f (-1) w) ∨ (∃ N w, IsTravelingWave δ K N f 1 w) := by
  constructor
  · rintro ⟨N, w, c, hmov⟩
    rw [isMovingTravelingWave_iff] at hmov
    have hc1 := abs_le.mp (hmov.1.abs_speed_le_one hK hf)
    have hne := hmov.2
    rcases show c = -1 ∨ c = 1 by omega with rfl | rfl
    · exact Or.inl ⟨N, w, hmov.1⟩
    · exact Or.inr ⟨N, w, hmov.1⟩
  · rintro (⟨N, w, hw⟩ | ⟨N, w, hw⟩)
    · exact ⟨N, w, -1, (isMovingTravelingWave_iff _ _ _ _ _ _).mpr ⟨hw, by omega⟩⟩
    · exact ⟨N, w, 1, (isMovingTravelingWave_iff _ _ _ _ _ _).mpr ⟨hw, by omega⟩⟩

end NecessaryAndSufficient

/-! ### Multiplicity example (`a = 3`, `K = 30`, `δ = 5`) -/

section NonuniquenessExample

/-- Concrete bistable reaction function for `a = 3` and `K = 30` exhibiting four distinct left
traveling wave profiles for `δ = 5` and non-monotonicity of `psiStep`. -/
def exNonuniquenessF (u : ℕ) : ℕ :=
  match u with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 10
  | 5 => 12
  | 6 => 16
  | 7 => 17
  | 8 => 18
  | 9 => 19
  | 10 => 20
  | 11 => 21
  | 12 => 22
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 26
  | 17 => 26
  | 18 => 26
  | 19 => 27
  | 20 => 27
  | 21 => 27
  | 22 => 27
  | 23 => 28
  | 24 => 28
  | 25 => 28
  | 26 => 28
  | 27 => 29
  | 28 => 29
  | _ => 30

/-- Definitional expansion of `exNonuniquenessF` above `28`. -/
theorem exNonuniquenessF_of_ge {u : ℕ} (hu : 29 ≤ u) : exNonuniquenessF u = 30 := by
  rcases Nat.exists_eq_add_of_le' hu with ⟨k, rfl⟩
  rfl

/-- `exNonuniquenessF` is a bistable reaction with `a = 3` and `K = 30`. -/
theorem isBistableReaction_exNonuniquenessF : IsBistableReaction 3 30 exNonuniquenessF where
  mono := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    by_cases hn : n < 29
    · have h : ∀ i : Fin 29, exNonuniquenessF i ≤ exNonuniquenessF (i + 1) := by decide
      exact h ⟨n, hn⟩
    · rw [exNonuniquenessF_of_ge (by omega), exNonuniquenessF_of_ge (by omega)]
  map_zero := rfl
  map_a := rfl
  map_K := rfl
  lt_of_lt_a := by
    intro u hpos hlt
    have h : ∀ i : Fin 3, 0 < i.1 → exNonuniquenessF i.1 < i.1 := by decide
    exact h ⟨u, hlt⟩ hpos
  gt_and_le_of_a_lt_lt_K := by
    intro u hgt hlt
    have h : ∀ i : Fin 30, 3 < i.1 → i.1 < exNonuniquenessF i.1 ∧ exNonuniquenessF i.1 ≤ 30 := by
      decide
    exact h ⟨u, hlt⟩ hgt
  ge_and_lt_of_K_lt := by
    intro u hgt
    rw [exNonuniquenessF_of_ge (by omega)]
    exact ⟨le_rfl, hgt⟩

private lemma exNonuniqueness_mkCore_traveling {core : List ℕ}
    (hlen : core.length = 6)
    (hpair : core.Pairwise (· ≤ ·))
    (hbounds : ∀ x ∈ core, 0 < x ∧ x < 30)
    (hwin : ∀ i : Fin 8,
      rdcaMap 5 exNonuniquenessF (mkCoreProfile 30 core) (i : ℤ) =
        mkCoreProfile 30 core ((i : ℤ) + 1)) :
    IsTravelingWave 5 30 7 exNonuniquenessF (-1) (mkCoreProfile 30 core) := by
  have hw := isWaveProfile_mkCoreProfile hpair hbounds
  rw [hlen] at hw
  refine ⟨hw, fun n ↦ ?_⟩
  have hsub : n - (-1) = n + 1 := by omega
  rw [hsub]
  by_cases hn0 : n < 0
  · have hm1 : mkCoreProfile 30 core (n - 1) = 0 := mkCoreProfile_of_le_zero (by omega)
    have hm0 : mkCoreProfile 30 core n = 0 := mkCoreProfile_of_le_zero (by omega)
    have hp1 : mkCoreProfile 30 core (n + 1) = 0 := mkCoreProfile_of_le_zero (by omega)
    rw [rdcaMap_apply, hm1, hm0, hp1]
    decide
  · by_cases hn7 : 8 ≤ n
    · have hm1 : mkCoreProfile 30 core (n - 1) = 30 := mkCoreProfile_of_gt (by omega)
      have hm0 : mkCoreProfile 30 core n = 30 := mkCoreProfile_of_gt (by omega)
      have hp1 : mkCoreProfile 30 core (n + 1) = 30 := mkCoreProfile_of_gt (by omega)
      rw [rdcaMap_apply, hm1, hm0, hp1]
      decide
    · have hi : n.toNat < 8 := by omega
      have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
      have h := hwin ⟨n.toNat, hi⟩
      simpa [hcast] using h

private lemma exNonuniqueness_rdca_check (core : List ℕ) (hlen : core.length = 6)
    (hcheck : ∀ i : Fin 8,
      localDiffusion 5
        (exNonuniquenessF (if (i : ℤ) - 1 ≤ 0 then 0 else if (i : ℤ) - 1 ≤ (6 : ℤ) then
          core.getD (((i : ℤ) - 1).toNat - 1) 30 else 30))
        (exNonuniquenessF (if (i : ℤ) ≤ 0 then 0 else if (i : ℤ) ≤ (6 : ℤ) then
          core.getD ((i : ℤ).toNat - 1) 30 else 30))
        (exNonuniquenessF (if (i : ℤ) + 1 ≤ 0 then 0 else if (i : ℤ) + 1 ≤ (6 : ℤ) then
          core.getD (((i : ℤ) + 1).toNat - 1) 30 else 30)) =
      (if (i : ℤ) + 1 ≤ 0 then 0 else if (i : ℤ) + 1 ≤ (6 : ℤ) then
        core.getD (((i : ℤ) + 1).toNat - 1) 30 else 30)) :
    ∀ i : Fin 8,
      rdcaMap 5 exNonuniquenessF (mkCoreProfile 30 core) (i : ℤ) =
        mkCoreProfile 30 core ((i : ℤ) + 1) := by
  intro i
  simp only [rdcaMap_apply, mkCoreProfile_def, hlen, Nat.cast_ofNat]
  exact hcheck i

/-- Four distinct left traveling wave profiles for `exNonuniquenessF` with `δ = 5` and `K = 30`.
-/
theorem exNonuniqueness_travelingWaves :
    let w1 := mkCoreProfile 30 [5, 11, 20, 24, 28, 29]
    let w2 := mkCoreProfile 30 [5, 11, 20, 24, 29, 29]
    let w3 := mkCoreProfile 30 [5, 12, 19, 25, 28, 29]
    let w4 := mkCoreProfile 30 [5, 12, 19, 25, 29, 29]
    IsTravelingWave 5 30 7 exNonuniquenessF (-1) w1 ∧
    IsTravelingWave 5 30 7 exNonuniquenessF (-1) w2 ∧
    IsTravelingWave 5 30 7 exNonuniquenessF (-1) w3 ∧
    IsTravelingWave 5 30 7 exNonuniquenessF (-1) w4 ∧
    w1 ≠ w2 ∧ w1 ≠ w3 ∧ w1 ≠ w4 ∧ w2 ≠ w3 ∧ w2 ≠ w4 ∧ w3 ≠ w4 := by
  intro w1 w2 w3 w4
  have h1 : IsTravelingWave 5 30 7 exNonuniquenessF (-1) w1 :=
    exNonuniqueness_mkCore_traveling rfl (by decide) (by decide)
      (exNonuniqueness_rdca_check _ rfl (by decide))
  have h2 : IsTravelingWave 5 30 7 exNonuniquenessF (-1) w2 :=
    exNonuniqueness_mkCore_traveling rfl (by decide) (by decide)
      (exNonuniqueness_rdca_check _ rfl (by decide))
  have h3 : IsTravelingWave 5 30 7 exNonuniquenessF (-1) w3 :=
    exNonuniqueness_mkCore_traveling rfl (by decide) (by decide)
      (exNonuniqueness_rdca_check _ rfl (by decide))
  have h4 : IsTravelingWave 5 30 7 exNonuniquenessF (-1) w4 :=
    exNonuniqueness_mkCore_traveling rfl (by decide) (by decide)
      (exNonuniqueness_rdca_check _ rfl (by decide))
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
  · have h := congrFun heq 5
    have hv1 : w1 5 = 28 := mkCoreProfile_core_succ (i := 4) (by decide)
    have hv2 : w2 5 = 29 := mkCoreProfile_core_succ (i := 4) (by decide)
    omega
  · have h := congrFun heq 2
    have hv1 : w1 2 = 11 := mkCoreProfile_core_succ (i := 1) (by decide)
    have hv3 : w3 2 = 12 := mkCoreProfile_core_succ (i := 1) (by decide)
    omega
  · have h := congrFun heq 2
    have hv1 : w1 2 = 11 := mkCoreProfile_core_succ (i := 1) (by decide)
    have hv4 : w4 2 = 12 := mkCoreProfile_core_succ (i := 1) (by decide)
    omega
  · have h := congrFun heq 2
    have hv2 : w2 2 = 11 := mkCoreProfile_core_succ (i := 1) (by decide)
    have hv3 : w3 2 = 12 := mkCoreProfile_core_succ (i := 1) (by decide)
    omega
  · have h := congrFun heq 2
    have hv2 : w2 2 = 11 := mkCoreProfile_core_succ (i := 1) (by decide)
    have hv4 : w4 2 = 12 := mkCoreProfile_core_succ (i := 1) (by decide)
    omega
  · have h := congrFun heq 5
    have hv3 : w3 5 = 28 := mkCoreProfile_core_succ (i := 4) (by decide)
    have hv4 : w4 5 = 29 := mkCoreProfile_core_succ (i := 4) (by decide)
    omega

/-- Sample values of `psiStep 5 exNonuniquenessF 0 5` demonstrating both non-monotonicity
(`2, 3, 2` at `m = 5, 6, 7`) and multiple roots (`0` at `m = 11` and `m = 12`). -/
theorem exNonuniqueness_psiStep_values :
    psiStep 5 exNonuniquenessF 0 5 5 = 2 ∧
    psiStep 5 exNonuniquenessF 0 5 6 = 3 ∧
    psiStep 5 exNonuniquenessF 0 5 7 = 2 ∧
    psiStep 5 exNonuniquenessF 0 5 11 = 0 ∧
    psiStep 5 exNonuniquenessF 0 5 12 = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end NonuniquenessExample

end Papers.arxiv_2412_17441
