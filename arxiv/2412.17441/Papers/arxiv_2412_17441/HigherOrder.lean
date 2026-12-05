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

public import Papers.arxiv_2412_17441.PinnedWaves

/-!
# Higher-Order Traveling Waves in Bistable Reaction-Diffusion Cellular Automata

This module formalizes higher-order `(c, m)`-traveling waves and the wave classification for the
maximal (Heaviside-like) bistable reaction `maximalReaction a K`: complement-reflection duality for
iterated RDCA dynamics, higher-order waves, and pinned waves; the concrete `(-1, 2)`-wave for
`K = 7`, `a = 3`, and all `δ ≥ 3`; sharp repaired sufficient conditions and boundary counterexamples
for `(±1, 2)`-waves; the complete repaired parameter-space classification (with a counterexample to
the uncorrected `δ = a` branch); and the three capacity regimes illustrated by `K = 7, 8, 9`.

## Main declarations

* `Papers.arxiv_2412_17441.dualReaction_maximalReaction`,
  `Papers.arxiv_2412_17441.dualProfile_mkCoreProfile_pair`,
  `rdcaMap_dualProfile`, `rdcaMap_iterate_dualProfile`,
  `Papers.arxiv_2412_17441.isHigherOrderWave_dual_iff`,
  `Papers.arxiv_2412_17441.isHigherOrderWave_left_iff_dual_right`,
  `Papers.arxiv_2412_17441.isPinnedWave_dual_iff`: complement-reflection duality for iterated RDCA
  maps, higher-order waves, and pinned waves.
* `Papers.arxiv_2412_17441.exHigherOrderW`, `Papers.arxiv_2412_17441.exHigherOrderWBar`,
  `exHigherOrder_one_step`, `exHigherOrder_two_step`,
  `Papers.arxiv_2412_17441.exHigherOrder_isHigherOrderWave`,
  `exHigherOrderWBar_isHigherOrderWave`: explicit `(-1, 2)`-traveling wave of
  speed `-1 / 2` for `K = 7`, `a = 3`, and every `δ ≥ 3`.
* `Papers.arxiv_2412_17441.diffFlux_gt_half_iff`,
  `Papers.arxiv_2412_17441.diffFlux_zero_right_gt_half_iff`,
  `Papers.arxiv_2412_17441.lemma_sufHigherOrder_left_counterexample`,
  `Papers.arxiv_2412_17441.sufHigherOrder_left_repaired`,
  `Papers.arxiv_2412_17441.sufHigherOrder_left_of_not_even_boundary`,
  `Papers.arxiv_2412_17441.lemma_sufHigherOrder_right_hyp_vacuous`,
  `Papers.arxiv_2412_17441.lemma_sufHigherOrder_right_counterexample`,
  `Papers.arxiv_2412_17441.sufHigherOrder_right_repaired`,
  `Papers.arxiv_2412_17441.sufHigherOrder_right_of_not_even_boundary`: counterexamples and sharp
  repaired sufficient conditions for `(±1, 2)`-waves under `maximalReaction a K`.
* `Papers.arxiv_2412_17441.charMaximal_case3a_counterexample`,
  `Papers.arxiv_2412_17441.isPinnedWave_maximalReaction_of_le_min`,
  `Papers.arxiv_2412_17441.isPinnedWave_maximalReaction_balanced`,
  `Papers.arxiv_2412_17441.no_movingTravelingWave_of_balanced`,
  `Papers.arxiv_2412_17441.char_maximalReaction`: counterexample to the `δ = a` branch and repaired
  classification of pinned, higher-order, and moving waves for `maximalReaction a K`.
* `example_three_cases_K7`, `example_three_cases_K8`,
  `Papers.arxiv_2412_17441.example_three_cases_K9`: concrete examples of the three capacity regimes.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.17441v1`), Section 5
(`\label{s:higher}`):

- Example 5.2 (`\label{x:nonexistence:1-2}`): `exHigherOrderW`, `exHigherOrderWBar`,
  `exHigherOrder_one_step`, `exHigherOrder_two_step`, `exHigherOrder_isHigherOrderWave`,
  `exHigherOrderWBar_isHigherOrderWave`.
- Lemma 5.3 (`\label{l:suf:higher:order}`): `lemma_sufHigherOrder_left_counterexample`,
  `sufHigherOrder_left_repaired`, `sufHigherOrder_left_of_not_even_boundary`,
  `lemma_sufHigherOrder_right_hyp_vacuous`, `lemma_sufHigherOrder_right_counterexample`,
  `sufHigherOrder_right_repaired`, `sufHigherOrder_right_of_not_even_boundary`.
- Corollary 5.4 (`\label{c:char:maximal}`): `charMaximal_case3a_counterexample`,
  `char_maximalReaction`.
- Example 5.5 (`\label{x:3cases}`): `example_three_cases_K7`, `example_three_cases_K8`,
  `example_three_cases_K9`.
-/

@[expose] public section

namespace Papers.arxiv_2412_17441

private lemma mkCoreProfile_pair_one (K x y : ℕ) : mkCoreProfile K [x, y] 1 = x :=
  mkCoreProfile_core_succ (i := 0) (by simp)

private lemma mkCoreProfile_pair_two (K x y : ℕ) : mkCoreProfile K [x, y] 2 = y :=
  mkCoreProfile_core_succ (i := 1) (by simp)

private lemma mkCoreProfile_triple_one (K x y z : ℕ) : mkCoreProfile K [x, y, z] 1 = x :=
  mkCoreProfile_core_succ (i := 0) (by simp)

private lemma mkCoreProfile_triple_two (K x y z : ℕ) : mkCoreProfile K [x, y, z] 2 = y :=
  mkCoreProfile_core_succ (i := 1) (by simp)

private lemma mkCoreProfile_triple_three (K x y z : ℕ) : mkCoreProfile K [x, y, z] 3 = z :=
  mkCoreProfile_core_succ (i := 2) (by simp)

private lemma isWaveProfile_mkCoreProfile_pair {K x y : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < K) : IsWaveProfile K 3 (mkCoreProfile K [x, y]) :=
  isWaveProfile_mkCoreProfile (core := [x, y]) (by simp [hxy]) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> omega)

private lemma isWaveProfile_mkCoreProfile_triple {K x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hz : z < K) : IsWaveProfile K 4 (mkCoreProfile K [x, y, z]) :=
  isWaveProfile_mkCoreProfile (core := [x, y, z]) (by simp [hxy, hyz, le_trans hxy hyz]) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl | rfl) <;> omega)

/-! ### Duality for higher-order and pinned waves -/

section HigherOrderDuality

/-- The complement-dual of `maximalReaction a K` equals `maximalReaction (K - a) K` globally on
`ℕ` whenever `a ≤ K`. -/
theorem dualReaction_maximalReaction {a K : ℕ} (ha : a ≤ K) :
    dualReaction K (maximalReaction a K) = maximalReaction (K - a) K := by
  funext u
  by_cases hu : u ≤ K
  · exact dualReaction_maximalReaction_of_le ha hu
  · rw [dualReaction_of_gt (not_le.mp hu), maximalReaction_of_gt (by omega)]

/-- Complement reflection of a length-`3` two-entry core profile `[x, y]` reverses and complements
the core entries to `[K - y, K - x]`. -/
theorem dualProfile_mkCoreProfile_pair {K x y : ℕ} :
    dualProfile K 3 (mkCoreProfile K [x, y]) = mkCoreProfile K [K - y, K - x] := by
  funext n
  rw [dualProfile_apply]
  by_cases hn0 : n ≤ 0
  · rw [mkCoreProfile_of_le_zero hn0,
      mkCoreProfile_of_gt (by simp only [List.length_cons, List.length_nil]; omega), Nat.sub_self]
  · rcases eq_or_ne n 1 with rfl | hn1
    · rw [show ((3 : ℕ) : ℤ) - 1 = 2 from rfl, mkCoreProfile_pair_two, mkCoreProfile_pair_one]
    · rcases eq_or_ne n 2 with rfl | hn2
      · rw [show ((3 : ℕ) : ℤ) - 2 = 1 from rfl, mkCoreProfile_pair_one, mkCoreProfile_pair_two]
      · rw [mkCoreProfile_of_le_zero (by omega), Nat.sub_zero,
          mkCoreProfile_of_gt (by simp only [List.length_cons, List.length_nil]; omega)]

/-- One-step RDCA update commutes with `dualProfile K N` and `dualReaction K` on configurations
bounded by `K`. -/
theorem rdcaMap_dualProfile {δ a K : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    {u : ℤ → ℕ} (hu : ∀ j, u j ≤ K) (N : ℕ) :
    rdcaMap δ (dualReaction K f) (dualProfile K N u) = dualProfile K N (rdcaMap δ f u) := by
  funext i
  have hfun : dualProfile K N u = fun n ↦ K - u ((N : ℤ) - n) := funext (dualProfile_apply K N u)
  rw [hfun, rdcaMap_dual_apply hf hu N i, ← dualProfile_apply]

/-- Arbitrary iterates `(rdcaMap δ _)^[m]` commute with `dualProfile K N` and `dualReaction K` on
configurations bounded by `K`. -/
theorem rdcaMap_iterate_dualProfile {δ a K : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    {u : ℤ → ℕ} (hu : ∀ j, u j ≤ K) (N m : ℕ) :
    (rdcaMap δ (dualReaction K f))^[m] (dualProfile K N u) =
      dualProfile K N ((rdcaMap δ f)^[m] u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact rdcaMap_dualProfile hf (rdcaMap_iterate_le_K_of_le hf hu m) N

/-- Complement-reflection duality for higher-order `(c, m)`-traveling waves: a wave profile `w` is
a `(c, m)`-wave for `f` if and only if `dualProfile K N w` is a `(-c, m)`-wave for
`dualReaction K f`. -/
theorem isHigherOrderWave_dual_iff {δ a K N m : ℕ} {f : ℕ → ℕ} {c : ℤ} {w : ℤ → ℕ}
    (hf : IsBistableReaction a K f) (hw : IsWaveProfile K N w) :
    IsHigherOrderWave δ K N f c m w ↔
      IsHigherOrderWave δ K N (dualReaction K f) (-c) m (dualProfile K N w) := by
  have hw_dual : IsWaveProfile K N (dualProfile K N w) := by
    have hfun : dualProfile K N w = fun n ↦ K - w ((N : ℤ) - n) := funext (dualProfile_apply K N w)
    rw [hfun]
    exact hw.dual
  rw [isHigherOrderWave_def, isHigherOrderWave_def]
  constructor
  · rintro ⟨hm, _, heq⟩
    refine ⟨hm, hw_dual, fun n ↦ ?_⟩
    rw [rdcaMap_iterate_dualProfile hf hw.le_K N m, dualProfile_apply, heq ((N : ℤ) - n),
      dualProfile_apply]
    congr 2
    omega
  · rintro ⟨hm, _, heq⟩
    refine ⟨hm, hw, fun n ↦ ?_⟩
    have hn := heq ((N : ℤ) - n)
    rw [rdcaMap_iterate_dualProfile hf hw.le_K N m, dualProfile_apply, dualProfile_apply,
      show (N : ℤ) - ((N : ℤ) - n) = n by omega,
      show (N : ℤ) - ((N : ℤ) - n - -c) = n - c by omega] at hn
    have hle1 : (rdcaMap δ f)^[m] w n ≤ K := rdcaMap_iterate_le_K_of_le hf hw.le_K m n
    have hle2 : w (n - c) ≤ K := hw.le_K (n - c)
    omega

/-- Specialization of higher-order wave duality to left `(-1, m)`-waves and right `(1, m)`-waves.
-/
theorem isHigherOrderWave_left_iff_dual_right {δ a K N m : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hf : IsBistableReaction a K f) (hw : IsWaveProfile K N w) :
    IsHigherOrderWave δ K N f (-1) m w ↔
      IsHigherOrderWave δ K N (dualReaction K f) 1 m (dualProfile K N w) := by
  simpa using isHigherOrderWave_dual_iff (δ := δ) (m := m) (c := -1) hf hw

/-- Complement-reflection duality for pinned waves (`c = 0`). -/
theorem isPinnedWave_dual_iff {δ a K N : ℕ} {f : ℕ → ℕ} {w : ℤ → ℕ}
    (hf : IsBistableReaction a K f) (hw : IsWaveProfile K N w) :
    IsPinnedWave δ K N f w ↔ IsPinnedWave δ K N (dualReaction K f) (dualProfile K N w) := by
  rw [isPinnedWave_iff, isPinnedWave_iff, ← isHigherOrderWave_one_iff,
    ← isHigherOrderWave_one_iff]
  simpa using isHigherOrderWave_dual_iff (δ := δ) (m := 1) (c := 0) hf hw

end HigherOrderDuality

/-! ### Higher-order `(-1, 2)`-traveling wave for `K = 7` and `a = 3` -/

section ConcreteHigherOrderExample

/-- Concrete length-`3` wave profile `(..., 0, 0, 3, 4, 7, 7, ...)` for `K = 7` and `a = 3`. -/
def exHigherOrderW : ℤ → ℕ :=
  mkCoreProfile 7 [3, 4]

/-- Definitional expansion of `exHigherOrderW`. -/
theorem exHigherOrderW_def : exHigherOrderW = mkCoreProfile 7 [3, 4] :=
  rfl

/-- Pointwise evaluation of `exHigherOrderW`. -/
@[simp, grind =]
theorem exHigherOrderW_apply (n : ℤ) : exHigherOrderW n = mkCoreProfile 7 [3, 4] n :=
  rfl

/-- Concrete length-`4` intermediate wave profile `(..., 0, 0, 1, 4, 5, 7, 7, ...)` for `K = 7`
and `a = 3`. -/
def exHigherOrderWBar : ℤ → ℕ :=
  mkCoreProfile 7 [1, 4, 5]

/-- Definitional expansion of `exHigherOrderWBar`. -/
theorem exHigherOrderWBar_def : exHigherOrderWBar = mkCoreProfile 7 [1, 4, 5] :=
  rfl

/-- Pointwise evaluation of `exHigherOrderWBar`. -/
@[simp, grind =]
theorem exHigherOrderWBar_apply (n : ℤ) : exHigherOrderWBar n = mkCoreProfile 7 [1, 4, 5] n :=
  rfl

private lemma isWaveProfile_exHigherOrderW : IsWaveProfile 7 3 exHigherOrderW :=
  exHigherOrderW_def ▸ isWaveProfile_mkCoreProfile_pair (by omega) (by omega) (by omega)

private lemma isWaveProfile_exHigherOrderWBar : IsWaveProfile 7 4 exHigherOrderWBar :=
  exHigherOrderWBar_def ▸
    isWaveProfile_mkCoreProfile_triple (by omega) (by omega) (by omega) (by omega)

/-- One RDCA step with `maximalReaction 3 7` and any `δ ≥ 3` maps `exHigherOrderW` to the
left-shifted intermediate profile `n ↦ exHigherOrderWBar (n + 1)`. -/
theorem exHigherOrder_one_step {δ : ℕ} (hδ : 3 ≤ δ) :
    rdcaMap δ (maximalReaction 3 7) exHigherOrderW = fun n ↦ exHigherOrderWBar (n + 1) := by
  have hw := isWaveProfile_exHigherOrderW
  have hwb := isWaveProfile_exHigherOrderWBar
  have hfw_le0 : ∀ m : ℤ, m ≤ 0 → maximalReaction 3 7 (exHigherOrderW m) = 0 := fun m hm ↦ by
    rw [hw.eq_zero_of_le_zero m hm, maximalReaction_of_lt (by omega)]
  have hfw1 : maximalReaction 3 7 (exHigherOrderW 1) = 3 := by
    rw [exHigherOrderW_apply, mkCoreProfile_pair_one, maximalReaction_self]
  have hfw_ge2 : ∀ m : ℤ, 2 ≤ m → maximalReaction 3 7 (exHigherOrderW m) = 7 := fun m hm ↦ by
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [exHigherOrderW_apply, mkCoreProfile_pair_two, maximalReaction_of_gt (by omega)]
    · rw [hw.eq_K_of_ge_N m (by omega), maximalReaction_of_gt (by omega)]
  have hflux30 : diffFlux δ 3 0 = 1 := by
    simpa using diffFlux_eq_div_two_of_le (δ := δ) (m := 3) (n := 0) (by omega) (by omega)
  have hflux73 : diffFlux δ 7 3 = 2 := by
    simpa using diffFlux_eq_div_two_of_le (δ := δ) (m := 7) (n := 3) (by omega) (by omega)
  funext n
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · rw [rdcaMap_apply, hfw_le0 (n - 1) (by omega), hfw_le0 n (by omega),
      hfw_le0 (n + 1) (by omega), localDiffusion_const, hwb.eq_zero_of_le_zero (n + 1) (by omega)]
  · apply Nat.cast_injective (R := ℤ)
    rw [coe_rdcaMap_apply, show (0 : ℤ) - 1 = -1 from rfl, show (0 : ℤ) + 1 = 1 from rfl,
      hfw_le0 (-1) (by omega), hfw_le0 0 le_rfl, hfw1, diffFlux_self, hflux30,
      exHigherOrderWBar_apply, mkCoreProfile_triple_one]
    norm_num
  · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ n by omega) with rfl | hn1
    · apply Nat.cast_injective (R := ℤ)
      rw [coe_rdcaMap_apply, show (1 : ℤ) - 1 = 0 from rfl, show (1 : ℤ) + 1 = 2 from rfl,
        hfw_le0 0 le_rfl, hfw1, hfw_ge2 2 le_rfl, diffFlux_antisymm δ 3 0, hflux30, hflux73,
        exHigherOrderWBar_apply, mkCoreProfile_triple_two]
      norm_num
    · rcases eq_or_lt_of_le (show (2 : ℤ) ≤ n by omega) with rfl | hn2
      · apply Nat.cast_injective (R := ℤ)
        rw [coe_rdcaMap_apply, show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) + 1 = 3 from rfl,
          hfw1, hfw_ge2 2 le_rfl, hfw_ge2 3 (by omega), diffFlux_antisymm δ 7 3, hflux73,
          diffFlux_self, exHigherOrderWBar_apply, mkCoreProfile_triple_three]
        norm_num
      · rw [rdcaMap_apply, hfw_ge2 (n - 1) (by omega), hfw_ge2 n (by omega),
          hfw_ge2 (n + 1) (by omega), localDiffusion_const, hwb.eq_K_of_ge_N (n + 1) (by omega)]

private lemma exHigherOrderWBar_one_step {δ : ℕ} (hδ : 3 ≤ δ) :
    rdcaMap δ (maximalReaction 3 7) exHigherOrderWBar = exHigherOrderW := by
  have hw := isWaveProfile_exHigherOrderW
  have hwb := isWaveProfile_exHigherOrderWBar
  have hfwb_le1 : ∀ m : ℤ, m ≤ 1 → maximalReaction 3 7 (exHigherOrderWBar m) = 0 := fun m hm ↦ by
    rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [hwb.eq_zero_of_le_zero m (by omega), maximalReaction_of_lt (by omega)]
    · rw [exHigherOrderWBar_apply, mkCoreProfile_triple_one, maximalReaction_of_lt (by omega)]
  have hfwb_ge2 : ∀ m : ℤ, 2 ≤ m → maximalReaction 3 7 (exHigherOrderWBar m) = 7 := fun m hm ↦ by
    have h4 : exHigherOrderWBar 2 = 4 := by rw [exHigherOrderWBar_apply, mkCoreProfile_triple_two]
    have hge4 : 4 ≤ exHigherOrderWBar m := h4 ▸ hwb.mono hm
    exact maximalReaction_of_gt (by omega)
  have hflux70 : diffFlux δ 7 0 = 3 := by
    simpa using diffFlux_eq_div_two_of_le (δ := δ) (m := 7) (n := 0) (by omega) (by omega)
  funext n
  rcases lt_trichotomy n 1 with hn0 | rfl | hn1
  · rw [rdcaMap_apply, hfwb_le1 (n - 1) (by omega), hfwb_le1 n (by omega),
      hfwb_le1 (n + 1) (by omega), localDiffusion_const, hw.eq_zero_of_le_zero n (by omega)]
  · apply Nat.cast_injective (R := ℤ)
    rw [coe_rdcaMap_apply, show (1 : ℤ) - 1 = 0 from rfl, show (1 : ℤ) + 1 = 2 from rfl,
      hfwb_le1 0 (by omega), hfwb_le1 1 le_rfl, hfwb_ge2 2 le_rfl, diffFlux_self, hflux70,
      exHigherOrderW_apply, mkCoreProfile_pair_one]
    norm_num
  · rcases eq_or_lt_of_le (show (2 : ℤ) ≤ n by omega) with rfl | hn2
    · apply Nat.cast_injective (R := ℤ)
      rw [coe_rdcaMap_apply, show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) + 1 = 3 from rfl,
        hfwb_le1 1 le_rfl, hfwb_ge2 2 le_rfl, hfwb_ge2 3 (by omega), diffFlux_antisymm δ 7 0,
        hflux70, diffFlux_self, exHigherOrderW_apply, mkCoreProfile_pair_two]
      norm_num
    · rw [rdcaMap_apply, hfwb_ge2 (n - 1) (by omega), hfwb_ge2 n (by omega),
        hfwb_ge2 (n + 1) (by omega), localDiffusion_const, hw.eq_K_of_ge_N n (by omega)]

/-- Two RDCA steps with `maximalReaction 3 7` and any `δ ≥ 3` shift `exHigherOrderW` one site to
the left. -/
theorem exHigherOrder_two_step {δ : ℕ} (hδ : 3 ≤ δ) :
    (rdcaMap δ (maximalReaction 3 7))^[2] exHigherOrderW = fun n ↦ exHigherOrderW (n + 1) := by
  have hshift : (fun n : ℤ ↦ exHigherOrderWBar (n + 1)) =
      (Dynamics.twoSidedShift ℕ ^ (1 : ℤ)) exHigherOrderWBar :=
    funext fun n ↦ (Dynamics.twoSidedShift_zpow_apply _ _ _).symm
  rw [Function.iterate_succ_apply, Function.iterate_one, exHigherOrder_one_step hδ, hshift,
    rdcaMap_twoSidedShift_zpow, exHigherOrderWBar_one_step hδ]
  exact funext fun n ↦ Dynamics.twoSidedShift_zpow_apply _ _ _

/-- For every `δ ≥ 3`, `exHigherOrderW` is a higher-order `(-1, 2)`-traveling wave for
`maximalReaction 3 7` with average speed `-1 / 2`. -/
theorem exHigherOrder_isHigherOrderWave {δ : ℕ} (hδ : 3 ≤ δ) :
    IsHigherOrderWave δ 7 3 (maximalReaction 3 7) (-1) 2 exHigherOrderW ∧
      higherOrderSpeed (-1) 2 = -1 / 2 :=
  ⟨⟨by omega, isWaveProfile_exHigherOrderW, fun n ↦ by
      rw [exHigherOrder_two_step hδ, show n - (-1) = n + 1 by omega]⟩,
    by rw [higherOrderSpeed_def]; norm_num⟩

/-- For every `δ ≥ 3`, the intermediate profile `exHigherOrderWBar` is also a higher-order
`(-1, 2)`-traveling wave for `maximalReaction 3 7` with average speed `-1 / 2`. -/
theorem exHigherOrderWBar_isHigherOrderWave {δ : ℕ} (hδ : 3 ≤ δ) :
    IsHigherOrderWave δ 7 4 (maximalReaction 3 7) (-1) 2 exHigherOrderWBar ∧
      higherOrderSpeed (-1) 2 = -1 / 2 :=
  ⟨⟨by omega, isWaveProfile_exHigherOrderWBar, fun n ↦ by
      rw [Function.iterate_succ_apply, Function.iterate_one, exHigherOrderWBar_one_step hδ,
        exHigherOrder_one_step hδ, show n - (-1) = n + 1 by omega]⟩,
    by rw [higherOrderSpeed_def]; norm_num⟩

end ConcreteHigherOrderExample

/-! ### Sufficient conditions and boundary counterexamples for `(±1, 2)`-waves -/

section SufficientHigherOrder

/-- Under `0 < a`, `2 * a < K`, and `diffFlux δ K 0 = a`, the strict inequality
`a / 2 < diffFlux δ K a` holds if and only if `(K, a)` avoids the even boundary case
`K = 2 * a + 1 ∧ Even a`. -/
theorem diffFlux_gt_half_iff {δ a K : ℕ} (ha : 0 < a) (haK : 2 * a < K)
    (hflux0 : diffFlux δ K 0 = (a : ℤ)) :
    ((a / 2 : ℕ) : ℤ) < diffFlux δ K a ↔ ¬ (K = 2 * a + 1 ∧ Even a) := by
  rw [diffFlux_zero_right] at hflux0
  have hmin : min δ (K / 2) = a := Int.ofNat.inj hflux0
  rw [diffFlux_of_le (by omega), Nat.even_iff]
  omega

/-- Dual parity characterization for `a < K < 2 * a` and `diffFlux δ K 0 = K - a`: the strict
inequality `(K - a) / 2 < diffFlux δ a 0` holds if and only if `¬ (2 * a = K + 1 ∧ Even (K - a))`.
-/
theorem diffFlux_zero_right_gt_half_iff {δ a K : ℕ} (haK : a < K) (hKa : K < 2 * a)
    (hflux0 : diffFlux δ K 0 = ((K - a : ℕ) : ℤ)) :
    (((K - a) / 2 : ℕ) : ℤ) < diffFlux δ a 0 ↔ ¬ (2 * a = K + 1 ∧ Even (K - a)) := by
  have hcompl : diffFlux δ a 0 = diffFlux δ K (K - a) := by
    simpa using (diffFlux_sub_compl (δ := δ) (m := 0) (n := a) (K := K)
      (Nat.zero_le K) (le_of_lt haK)).symm
  rw [hcompl, diffFlux_gt_half_iff (by omega) (by omega) hflux0,
    show K = 2 * (K - a) + 1 ↔ 2 * a = K + 1 by omega]

/-- Sharp repaired sufficient condition for a left higher-order `(-1, 2)`-traveling wave under
`maximalReaction a K`: assuming `0 < a`, `2 * a < K`, `diffFlux δ K 0 = a`, and the strict flux
condition `(a / 2 : ℕ) < diffFlux δ K a`, the profile `mkCoreProfile K [a, K - a]` forms a
`(-1, 2)`-wave. -/
theorem sufHigherOrder_left_repaired {δ a K : ℕ} (ha : 0 < a) (haK : 2 * a < K)
    (hflux0 : diffFlux δ K 0 = (a : ℤ))
    (hfluxa : ((a / 2 : ℕ) : ℤ) < diffFlux δ K a) :
    IsHigherOrderWave δ K 3 (maximalReaction a K) (-1) 2 (mkCoreProfile K [a, K - a]) := by
  set w := mkCoreProfile K [a, K - a]
  have hw_prof : IsWaveProfile K 3 w := isWaveProfile_mkCoreProfile_pair ha (by omega) (by omega)
  have hw1 : w 1 = a := mkCoreProfile_pair_one K a (K - a)
  have hw2 : w 2 = K - a := mkCoreProfile_pair_two K a (K - a)
  have hfw_le0 : ∀ m : ℤ, m ≤ 0 → maximalReaction a K (w m) = 0 := fun m hm ↦ by
    rw [hw_prof.eq_zero_of_le_zero m hm, maximalReaction_of_lt ha]
  have hfw1 : maximalReaction a K (w 1) = a := by rw [hw1, maximalReaction_self]
  have hfw_ge2 : ∀ m : ℤ, 2 ≤ m → maximalReaction a K (w m) = K := fun m hm ↦ by
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [hw2, maximalReaction_of_gt (by omega)]
    · rw [hw_prof.eq_K_of_ge_N m (by omega), maximalReaction_of_gt (by omega)]
  have ha_le_δ : a ≤ δ := by have h := diffFlux_le_delta δ K 0; omega
  have hflux_a0 : diffFlux δ a 0 = ((a / 2 : ℕ) : ℤ) := by
    simpa using diffFlux_eq_div_two_of_le (δ := δ) (m := a) (n := 0) (Nat.zero_le a) (by omega)
  have hflux_0a : diffFlux δ 0 a = -((a / 2 : ℕ) : ℤ) := by rw [diffFlux_antisymm, hflux_a0]
  have hflux_0K : diffFlux δ 0 K = -(a : ℤ) := by rw [diffFlux_antisymm, hflux0]
  have hKa_bound : 2 * diffFlux δ K a ≤ (K : ℤ) - (a : ℤ) :=
    two_mul_diffFlux_le (δ := δ) (by omega)
  have hfF_le0 : ∀ m : ℤ, m ≤ 0 →
      maximalReaction a K (rdcaMap δ (maximalReaction a K) w m) = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [rdcaMap_apply, hfw_le0 (m - 1) (by omega), hfw_le0 m (by omega),
        hfw_le0 (m + 1) (by omega), localDiffusion_const, maximalReaction_of_lt ha]
    · have hcoe := coe_rdcaMap_apply δ (maximalReaction a K) w 0
      rw [show (0 : ℤ) - 1 = -1 from rfl, show (0 : ℤ) + 1 = 1 from rfl,
        hfw_le0 (-1) (by omega), hfw_le0 0 le_rfl, hfw1, diffFlux_self, hflux_a0] at hcoe
      exact maximalReaction_of_lt (by omega)
  have hfF_ge1 : ∀ m : ℤ, 1 ≤ m →
      maximalReaction a K (rdcaMap δ (maximalReaction a K) w m) = K := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hm1
    · have hcoe := coe_rdcaMap_apply δ (maximalReaction a K) w 1
      rw [show (1 : ℤ) - 1 = 0 from rfl, show (1 : ℤ) + 1 = 2 from rfl,
        hfw_le0 0 le_rfl, hfw1, hfw_ge2 2 le_rfl, hflux_0a] at hcoe
      exact maximalReaction_of_gt (by omega)
    · rcases eq_or_lt_of_le (show (2 : ℤ) ≤ m by omega) with rfl | hm2
      · have hcoe := coe_rdcaMap_apply δ (maximalReaction a K) w 2
        rw [show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) + 1 = 3 from rfl, hfw1,
          hfw_ge2 2 le_rfl, hfw_ge2 3 (by omega), diffFlux_self, diffFlux_antisymm δ K a] at hcoe
        exact maximalReaction_of_gt (by omega)
      · rw [rdcaMap_apply, hfw_ge2 (m - 1) (by omega), hfw_ge2 m (by omega),
          hfw_ge2 (m + 1) (by omega), localDiffusion_const, maximalReaction_of_gt (by omega)]
  refine ⟨by omega, hw_prof, fun n ↦ ?_⟩
  rw [Function.iterate_succ_apply, Function.iterate_one, show n - (-1) = n + 1 by omega]
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · rw [rdcaMap_apply, hfF_le0 (n - 1) (by omega), hfF_le0 n (by omega),
      hfF_le0 (n + 1) (by omega), localDiffusion_const,
      hw_prof.eq_zero_of_le_zero (n + 1) (by omega)]
  · apply Nat.cast_injective (R := ℤ)
    rw [coe_rdcaMap_apply, show (0 : ℤ) - 1 = -1 from rfl, show (0 : ℤ) + 1 = 1 from rfl,
      hfF_le0 (-1) (by omega), hfF_le0 0 le_rfl, hfF_ge1 1 le_rfl, diffFlux_self, hflux0, hw1]
    ring
  · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ n by omega) with rfl | hn1
    · apply Nat.cast_injective (R := ℤ)
      rw [coe_rdcaMap_apply, show (1 : ℤ) - 1 = 0 from rfl, show (1 : ℤ) + 1 = 2 from rfl,
        hfF_le0 0 le_rfl, hfF_ge1 1 le_rfl, hfF_ge1 2 (by omega), hflux_0K, diffFlux_self, hw2]
      have ha_le_K : a ≤ K := by omega
      omega
    · rw [rdcaMap_apply, hfF_ge1 (n - 1) (by omega), hfF_ge1 n (by omega),
        hfF_ge1 (n + 1) (by omega), localDiffusion_const, hw_prof.eq_K_of_ge_N (n + 1) (by omega)]

/-- Parity-form sufficient condition for a left `(-1, 2)`-wave under `maximalReaction a K`:
assuming `0 < a`, `2 * a < K`, `diffFlux δ K 0 = a`, and `¬ (K = 2 * a + 1 ∧ Even a)`,
`mkCoreProfile K [a, K - a]` is a higher-order `(-1, 2)`-traveling wave. -/
theorem sufHigherOrder_left_of_not_even_boundary {δ a K : ℕ} (ha : 0 < a) (haK : 2 * a < K)
    (hflux0 : diffFlux δ K 0 = (a : ℤ)) (hbdry : ¬ (K = 2 * a + 1 ∧ Even a)) :
    IsHigherOrderWave δ K 3 (maximalReaction a K) (-1) 2 (mkCoreProfile K [a, K - a]) :=
  sufHigherOrder_left_repaired ha haK hflux0 ((diffFlux_gt_half_iff ha haK hflux0).mpr hbdry)

/-- Counterexample showing that `1 < a < K / 2` and `diffFlux δ K 0 = a` alone do not guarantee a
`(-1, 2)`-traveling wave for `maximalReaction a K`: at `a = 2`, `K = 5`, `δ = 2`, all hypotheses
hold while `mkCoreProfile 5 [2, 3]` fails to form a `(-1, 2)`-wave. -/
theorem lemma_sufHigherOrder_left_counterexample :
    IsBistableReaction 2 5 (maximalReaction 2 5) ∧
      1 < 2 ∧ 2 * 2 < 5 ∧ diffFlux 2 5 0 = 2 ∧
      ¬ IsHigherOrderWave 2 5 3 (maximalReaction 2 5) (-1) 2 (mkCoreProfile 5 [2, 3]) := by
  refine ⟨isBistableReaction_maximalReaction (by omega) (by omega), by omega, by omega,
    by decide, ?_⟩
  intro hwave
  have h2 := ((isHigherOrderWave_def 2 5 3 (maximalReaction 2 5) (-1) 2
    (mkCoreProfile 5 [2, 3])).mp hwave).2.2 0
  rw [Function.iterate_succ_apply, Function.iterate_one] at h2
  set w := mkCoreProfile 5 [2, 3]
  have hw_le0 : ∀ m : ℤ, m ≤ 0 → w m = 0 := fun _ hm ↦ mkCoreProfile_of_le_zero hm
  have hw1 : w 1 = 2 := mkCoreProfile_pair_one 5 2 3
  have hw2 : w 2 = 3 := mkCoreProfile_pair_two 5 2 3
  have hFm1 : rdcaMap 2 (maximalReaction 2 5) w (-1) = 0 := by
    rw [rdcaMap_apply, hw_le0 _ (by omega), hw_le0 _ (by omega), hw_le0 _ (by omega)]; decide
  have hF0 : rdcaMap 2 (maximalReaction 2 5) w 0 = 1 := by
    rw [rdcaMap_apply, hw_le0 _ (by omega), hw_le0 _ le_rfl, show (0 : ℤ) + 1 = 1 from rfl, hw1]
    decide
  have hF1 : rdcaMap 2 (maximalReaction 2 5) w 1 = 2 := by
    rw [rdcaMap_apply, hw_le0 _ (by omega), hw1, show (1 : ℤ) + 1 = 2 from rfl, hw2]; decide
  have hFF0 : rdcaMap 2 (maximalReaction 2 5) (rdcaMap 2 (maximalReaction 2 5) w) 0 = 1 := by
    rw [rdcaMap_apply, show (0 : ℤ) - 1 = -1 from rfl, show (0 : ℤ) + 1 = 1 from rfl,
      hFm1, hF0, hF1]; decide
  rw [hFF0, show (0 : ℤ) - (-1) = 1 from rfl, hw1] at h2
  omega

/-- Whenever `K < 2 * a`, the flux condition `diffFlux δ K 0 = a` is impossible, since
`2 * diffFlux δ K 0 ≤ K < 2 * a`. -/
theorem lemma_sufHigherOrder_right_hyp_vacuous {δ a K : ℕ} (hKa : K < 2 * a) :
    diffFlux δ K 0 ≠ (a : ℤ) := by
  have h := two_mul_diffFlux_zero_right_le δ K
  omega

/-- Counterexample showing that even with the symmetric flux condition `diffFlux δ K 0 = K - a`,
the boundary case `a = 3`, `K = 5`, `δ = 2` fails to yield a `(1, 2)`-traveling wave for
`maximalReaction 3 5`. -/
theorem lemma_sufHigherOrder_right_counterexample :
    IsBistableReaction 3 5 (maximalReaction 3 5) ∧
      5 < 2 * 3 ∧ 3 + 1 < 5 ∧ diffFlux 2 5 0 = ((5 - 3 : ℕ) : ℤ) ∧
      ¬ IsHigherOrderWave 2 5 3 (maximalReaction 3 5) 1 2 (mkCoreProfile 5 [2, 3]) := by
  refine ⟨isBistableReaction_maximalReaction (by omega) (by omega), by omega, by omega,
    by decide, ?_⟩
  intro hwave
  have hprof : IsWaveProfile 5 3 (mkCoreProfile 5 [2, 3]) :=
    isWaveProfile_mkCoreProfile_pair (by omega) (by omega) (by omega)
  have hf25 : IsBistableReaction 2 5 (maximalReaction 2 5) :=
    isBistableReaction_maximalReaction (by omega) (by omega)
  have hdual := (isHigherOrderWave_left_iff_dual_right (δ := 2) (m := 2) hf25 hprof).mpr
  rw [dualReaction_maximalReaction (by omega), dualProfile_mkCoreProfile_pair] at hdual
  exact lemma_sufHigherOrder_left_counterexample.2.2.2.2 (hdual hwave)

/-- Sharp repaired sufficient condition for a right higher-order `(1, 2)`-traveling wave under
`maximalReaction a K`, deduced by complement-reflection duality from
`sufHigherOrder_left_repaired`. -/
theorem sufHigherOrder_right_repaired {δ a K : ℕ} (haK : a < K) (hKa : K < 2 * a)
    (hflux0 : diffFlux δ K 0 = ((K - a : ℕ) : ℤ))
    (hfluxa : (((K - a) / 2 : ℕ) : ℤ) < diffFlux δ a 0) :
    IsHigherOrderWave δ K 3 (maximalReaction a K) 1 2 (mkCoreProfile K [K - a, a]) := by
  have hcompl : diffFlux δ K (K - a) = diffFlux δ a 0 := by
    simpa using diffFlux_sub_compl (δ := δ) (m := 0) (n := a) (K := K)
      (Nat.zero_le K) (le_of_lt haK)
  have hleft := sufHigherOrder_left_repaired (δ := δ) (a := K - a) (K := K) (by omega)
    (by omega) hflux0 (by rwa [hcompl])
  have hsub : K - (K - a) = a := Nat.sub_sub_self (le_of_lt haK)
  have hf : IsBistableReaction (K - a) K (maximalReaction (K - a) K) :=
    isBistableReaction_maximalReaction (by omega) (by omega)
  have hright := (isHigherOrderWave_left_iff_dual_right hf hleft.2.1).mp hleft
  rw [dualReaction_maximalReaction (Nat.sub_le K a), dualProfile_mkCoreProfile_pair, hsub] at hright
  exact hright

/-- Parity-form sufficient condition for a right `(1, 2)`-wave under `maximalReaction a K`:
assuming `a < K`, `K < 2 * a`, `diffFlux δ K 0 = K - a`, and `¬ (2 * a = K + 1 ∧ Even (K - a))`,
`mkCoreProfile K [K - a, a]` is a higher-order `(1, 2)`-traveling wave. -/
theorem sufHigherOrder_right_of_not_even_boundary {δ a K : ℕ} (haK : a < K) (hKa : K < 2 * a)
    (hflux0 : diffFlux δ K 0 = ((K - a : ℕ) : ℤ))
    (hbdry : ¬ (2 * a = K + 1 ∧ Even (K - a))) :
    IsHigherOrderWave δ K 3 (maximalReaction a K) 1 2 (mkCoreProfile K [K - a, a]) :=
  sufHigherOrder_right_repaired haK hKa hflux0
    ((diffFlux_zero_right_gt_half_iff haK hKa hflux0).mpr hbdry)

end SufficientHigherOrder

/-! ### Complete classification for `maximalReaction a K` -/

section MaximalReactionClassification

private lemma maximalReaction68_values (u : ℕ) :
    maximalReaction 6 8 u = 0 ∨ maximalReaction 6 8 u = 6 ∨ maximalReaction 6 8 u = 8 := by
  rcases lt_trichotomy u 6 with hlt | rfl | hgt
  · exact Or.inl (maximalReaction_of_lt hlt)
  · exact Or.inr (Or.inl (maximalReaction_self 6 8))
  · exact Or.inr (Or.inr (maximalReaction_of_gt hgt))

private lemma maximalReaction68_localDiffusion_zero_left {y z : ℕ}
    (hy : y = 0 ∨ y = 6 ∨ y = 8) (hz : z = 0 ∨ z = 6 ∨ z = 8) :
    maximalReaction 6 8 (localDiffusion 6 0 y z) = 0 := by
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> decide

private lemma maximalReaction68_localDiffusion_ge6 {x y z : ℕ}
    (hx : x = 6 ∨ x = 8) (hy : y = 6 ∨ y = 8) (hz : z = 6 ∨ z = 8) :
    maximalReaction 6 8 (localDiffusion 6 x y z) = 6 ∨
      maximalReaction 6 8 (localDiffusion 6 x y z) = 8 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> decide

private def HasThreshold68 (p : ℤ) (v : ℤ → ℕ) : Prop :=
  (∀ n : ℤ, n < p → maximalReaction 6 8 (v n) = 0) ∧
    (∀ n : ℤ, p ≤ n → maximalReaction 6 8 (v n) = 6 ∨ maximalReaction 6 8 (v n) = 8)

private lemma hasThreshold68_step {p : ℤ} {v : ℤ → ℕ} (hv : HasThreshold68 p v) :
    HasThreshold68 (p + 1) (rdcaMap 6 (maximalReaction 6 8) v) := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [rdcaMap_apply, hv.1 (n - 1) (by omega)]
    exact maximalReaction68_localDiffusion_zero_left
      (maximalReaction68_values _) (maximalReaction68_values _)
  · rw [rdcaMap_apply]
    exact maximalReaction68_localDiffusion_ge6
      (hv.2 (n - 1) (by omega)) (hv.2 n (by omega)) (hv.2 (n + 1) (by omega))

private lemma hasThreshold68_of_waveProfile {N : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile 8 N w) :
    ∃ p : ℤ, HasThreshold68 p w := by
  classical
  have hex : ∃ k : ℕ, 0 < maximalReaction 6 8 (w (k : ℤ)) :=
    ⟨N, by rw [hw.map_N, maximalReaction_of_gt (by omega)]; omega⟩
  set p := Nat.find hex
  have hp_pos : 0 < maximalReaction 6 8 (w (p : ℤ)) := Nat.find_spec hex
  refine ⟨(p : ℤ), fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · by_cases hn0 : n ≤ 0
    · rw [hw.eq_zero_of_le_zero n hn0, maximalReaction_of_lt (by omega)]
    · have hmin := Nat.find_min hex (show n.toNat < p by omega)
      rw [Int.toNat_of_nonneg (by omega)] at hmin
      omega
  · have hmono : maximalReaction 6 8 (w (p : ℤ)) ≤ maximalReaction 6 8 (w n) :=
      (isBistableReaction_maximalReaction (a := 6) (K := 8) (by omega) (by omega)).mono (hw.mono hn)
    rcases maximalReaction68_values (w n) with h0 | h6 | h8
    · omega
    · exact Or.inl h6
    · exact Or.inr h8

/-- Universal counterexample to the uncorrected `δ = a` branch when `a > (K + 1) / 2`: for
`K = 8`, `a = 6`, and `δ = 6`, all standing hypotheses hold (`2 ≤ 6 ≤ 8 - 2`, `6 ≠ ⌊8 / 2⌋`,
`6 ≠ ⌈8 / 2⌉`), yet no wave profile of any length `N` forms a higher-order `(±1, 2)`-traveling
wave. -/
theorem charMaximal_case3a_counterexample :
    IsBistableReaction 6 8 (maximalReaction 6 8) ∧
      0 < 6 ∧ 2 ≤ 6 ∧ 6 + 2 ≤ 8 ∧ 6 ≠ 8 / 2 ∧ 6 ≠ (8 + 1) / 2 ∧
      ∀ N c w, (c = -1 ∨ c = 1) →
        ¬ IsHigherOrderWave 6 8 N (maximalReaction 6 8) c 2 w := by
  refine ⟨isBistableReaction_maximalReaction (by omega) (by omega),
    by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro N c w hc hwave
  obtain ⟨_, hprof, hstep⟩ := (isHigherOrderWave_def 6 8 N (maximalReaction 6 8) c 2 w).mp hwave
  obtain ⟨p, hp⟩ := hasThreshold68_of_waveProfile hprof
  have hp2 : HasThreshold68 (p + 2) ((rdcaMap 6 (maximalReaction 6 8))^[2] w) := by
    rw [Function.iterate_succ_apply, Function.iterate_one]
    simpa [add_assoc] using hasThreshold68_step (hasThreshold68_step hp)
  have hz1 := hp2.1 (p + 1) (by omega)
  rw [hstep (p + 1)] at hz1
  rcases hp.2 (p + 1 - c) (by omega) with h6 | h8 <;> omega

/-- Constructive pinned wave `mkCoreProfile K [δ, K - δ]` for `maximalReaction a K` whenever
`0 < δ` and `δ ≤ min (a - 1) (K - a - 1)`. -/
theorem isPinnedWave_maximalReaction_of_le_min {δ a K : ℕ} (hδ : 0 < δ)
    (hδ_le : δ ≤ min (a - 1) (K - a - 1)) :
    IsPinnedWave δ K 3 (maximalReaction a K) (mkCoreProfile K [δ, K - δ]) := by
  set w := mkCoreProfile K [δ, K - δ]
  have hprof : IsWaveProfile K 3 w := isWaveProfile_mkCoreProfile_pair hδ (by omega) (by omega)
  have hw1 : w 1 = δ := mkCoreProfile_pair_one K δ (K - δ)
  have hw2 : w 2 = K - δ := mkCoreProfile_pair_two K δ (K - δ)
  have hfw_le1 : ∀ m : ℤ, m ≤ 1 → maximalReaction a K (w m) = 0 := fun m hm ↦ by
    rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [hprof.eq_zero_of_le_zero m (by omega), maximalReaction_of_lt (by omega)]
    · rw [hw1, maximalReaction_of_lt (by omega)]
  have hfw_ge2 : ∀ m : ℤ, 2 ≤ m → maximalReaction a K (w m) = K := fun m hm ↦ by
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [hw2, maximalReaction_of_gt (by omega)]
    · rw [hprof.eq_K_of_ge_N m (by omega), maximalReaction_of_gt (by omega)]
  have hfluxK0 : diffFlux δ K 0 = (δ : ℤ) := diffFlux_eq_delta_of_ge (by omega)
  rw [isPinnedWave_iff, isTravelingWave_iff]
  refine ⟨hprof, fun n ↦ ?_⟩
  rw [sub_zero]
  rcases lt_trichotomy n 1 with hn0 | rfl | hn1
  · rw [rdcaMap_apply, hfw_le1 (n - 1) (by omega), hfw_le1 n (by omega),
      hfw_le1 (n + 1) (by omega), localDiffusion_const, hprof.eq_zero_of_le_zero n (by omega)]
  · apply Nat.cast_injective (R := ℤ)
    rw [coe_rdcaMap_apply, show (1 : ℤ) - 1 = 0 from rfl, show (1 : ℤ) + 1 = 2 from rfl,
      hfw_le1 0 (by omega), hfw_le1 1 le_rfl, hfw_ge2 2 le_rfl, diffFlux_self, hfluxK0, hw1]
    ring
  · rcases eq_or_lt_of_le (show (2 : ℤ) ≤ n by omega) with rfl | hn2
    · apply Nat.cast_injective (R := ℤ)
      rw [coe_rdcaMap_apply, show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) + 1 = 3 from rfl,
        hfw_le1 1 le_rfl, hfw_ge2 2 le_rfl, hfw_ge2 3 (by omega), diffFlux_antisymm δ K 0,
        hfluxK0, diffFlux_self, hw2]
      have hδK : δ ≤ K := by omega
      omega
    · rw [rdcaMap_apply, hfw_ge2 (n - 1) (by omega), hfw_ge2 n (by omega),
        hfw_ge2 (n + 1) (by omega), localDiffusion_const, hprof.eq_K_of_ge_N n (by omega)]

/-- Constructive pinned wave `mkCoreProfile K [K / 4, a, K - K / 4]` for `maximalReaction a K`
whenever `4 ≤ K`, `a ∈ {K / 2, (K + 1) / 2}`, `K % 4 ≠ 3`, and `K / 4 ≤ δ`. -/
theorem isPinnedWave_maximalReaction_balanced {δ a K : ℕ} (hK : 4 ≤ K)
    (hbal : a = K / 2 ∨ a = (K + 1) / 2) (hmod : K % 4 ≠ 3) (hδ : K / 4 ≤ δ) :
    IsPinnedWave δ K 4 (maximalReaction a K) (mkCoreProfile K [K / 4, a, K - K / 4]) := by
  set m := K / 4
  set w := mkCoreProfile K [m, a, K - m]
  have hprof : IsWaveProfile K 4 w :=
    isWaveProfile_mkCoreProfile_triple (by omega) (by omega) (by omega) (by omega)
  have hw1 : w 1 = m := mkCoreProfile_triple_one K m a (K - m)
  have hw2 : w 2 = a := mkCoreProfile_triple_two K m a (K - m)
  have hw3 : w 3 = K - m := mkCoreProfile_triple_three K m a (K - m)
  have hfw_le1 : ∀ j : ℤ, j ≤ 1 → maximalReaction a K (w j) = 0 := fun j hj ↦ by
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [hprof.eq_zero_of_le_zero j (by omega), maximalReaction_of_lt (by omega)]
    · rw [hw1, maximalReaction_of_lt (by omega)]
  have hfw2 : maximalReaction a K (w 2) = a := by rw [hw2, maximalReaction_self]
  have hfw_ge3 : ∀ j : ℤ, 3 ≤ j → maximalReaction a K (w j) = K := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | hgt
    · rw [hw3, maximalReaction_of_gt (by omega)]
    · rw [hprof.eq_K_of_ge_N j (by omega), maximalReaction_of_gt (by omega)]
  have hflux_a0 : diffFlux δ a 0 = (m : ℤ) := by
    have ha_div : a / 2 = m := by omega
    simpa [ha_div] using
      diffFlux_eq_div_two_of_le (δ := δ) (m := a) (n := 0) (Nat.zero_le a) (by omega)
  have hflux_Ka : diffFlux δ K a = (m : ℤ) := by
    have hKa_div : (K - a) / 2 = m := by omega
    simpa [hKa_div] using
      diffFlux_eq_div_two_of_le (δ := δ) (m := K) (n := a) (by omega) (by omega)
  rw [isPinnedWave_iff, isTravelingWave_iff]
  refine ⟨hprof, fun n ↦ ?_⟩
  rw [sub_zero]
  rcases lt_trichotomy n 1 with hn0 | rfl | hn1
  · rw [rdcaMap_apply, hfw_le1 (n - 1) (by omega), hfw_le1 n (by omega),
      hfw_le1 (n + 1) (by omega), localDiffusion_const, hprof.eq_zero_of_le_zero n (by omega)]
  · apply Nat.cast_injective (R := ℤ)
    rw [coe_rdcaMap_apply, show (1 : ℤ) - 1 = 0 from rfl, show (1 : ℤ) + 1 = 2 from rfl,
      hfw_le1 0 (by omega), hfw_le1 1 le_rfl, hfw2, diffFlux_self, hflux_a0, hw1]
    ring
  · rcases eq_or_lt_of_le (show (2 : ℤ) ≤ n by omega) with rfl | hn2
    · apply Nat.cast_injective (R := ℤ)
      rw [coe_rdcaMap_apply, show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) + 1 = 3 from rfl,
        hfw_le1 1 le_rfl, hfw2, hfw_ge3 3 le_rfl, diffFlux_antisymm δ a 0, hflux_a0, hflux_Ka, hw2]
      ring
    · rcases eq_or_lt_of_le (show (3 : ℤ) ≤ n by omega) with rfl | hn3
      · apply Nat.cast_injective (R := ℤ)
        rw [coe_rdcaMap_apply, show (3 : ℤ) - 1 = 2 from rfl, show (3 : ℤ) + 1 = 4 from rfl,
          hfw2, hfw_ge3 3 le_rfl, hfw_ge3 4 (by omega), diffFlux_antisymm δ K a, hflux_Ka,
          diffFlux_self, hw3]
        have hmK : m ≤ K := by omega
        omega
      · rw [rdcaMap_apply, hfw_ge3 (n - 1) (by omega), hfw_ge3 n (by omega),
          hfw_ge3 (n + 1) (by omega), localDiffusion_const, hprof.eq_K_of_ge_N n (by omega)]

/-- When the viability threshold is balanced or almost balanced (`a ∈ {K / 2, (K + 1) / 2}`), no
bistable RDCA with `0 < K` admits a moving traveling wave for any diffusion parameter `δ`. -/
theorem no_movingTravelingWave_of_balanced {δ a K : ℕ} {f : ℕ → ℕ} (hK : 0 < K)
    (hf : IsBistableReaction a K f) (hbal : a = K / 2 ∨ a = (K + 1) / 2) :
    ∀ N c w, ¬ IsMovingTravelingWave δ K N f c w := by
  intro N c w hmov
  have hex : ∃ N' w' c', IsMovingTravelingWave δ K N' f c' w' := ⟨N, w, c, hmov⟩
  rw [exists_movingTravelingWave_iff hK hf, exists_leftTravelingWave_iff hK hf,
    exists_rightTravelingWave_iff hK hf] at hex
  rcases hex with ⟨_, p, hp_gt, hpK, _, _⟩ | ⟨_, p, hpK, hp_lt, _, _⟩ <;> omega

/-- Complete repaired characterization of waves for `maximalReaction a K` with `0 < δ`, `2 ≤ a`,
and `a + 2 ≤ K`:
1. `δ ≤ min (a - 1) (K - a - 1)` admits a pinned wave.
2. `a ∈ {K / 2, (K + 1) / 2}` with `min a (K - a) ≤ δ` admits a `(±1, 2)`-wave if `K % 4 = 3` and
   a pinned wave if `K % 4 ≠ 3`.
3. `a ∉ {K / 2, (K + 1) / 2}` admits a `(±1, 2)`-wave at `δ = min a (K - a)` and a moving traveling
   wave for `min a (K - a) + 1 ≤ δ`. -/
theorem char_maximalReaction {δ a K : ℕ} (hδ : 0 < δ) (ha : 2 ≤ a) (haK : a + 2 ≤ K) :
    (δ ≤ min (a - 1) (K - a - 1) →
      ∃ N w, IsPinnedWave δ K N (maximalReaction a K) w) ∧
    ((a = K / 2 ∨ a = (K + 1) / 2) → min a (K - a) ≤ δ →
      (K % 4 = 3 →
        ∃ N c w, (c = -1 ∨ c = 1) ∧ IsHigherOrderWave δ K N (maximalReaction a K) c 2 w) ∧
      (K % 4 ≠ 3 →
        ∃ N w, IsPinnedWave δ K N (maximalReaction a K) w)) ∧
    ((a ≠ K / 2 ∧ a ≠ (K + 1) / 2) →
      (δ = min a (K - a) →
        ∃ N c w, (c = -1 ∨ c = 1) ∧ IsHigherOrderWave δ K N (maximalReaction a K) c 2 w) ∧
      (min a (K - a) + 1 ≤ δ →
        ∃ N c w, IsMovingTravelingWave δ K N (maximalReaction a K) c w)) := by
  refine ⟨fun hle ↦ ⟨3, mkCoreProfile K [δ, K - δ],
      isPinnedWave_maximalReaction_of_le_min hδ hle⟩, ?_, ?_⟩
  · intro hbal hδ_ge
    refine ⟨fun hmod ↦ ?_, fun hmod ↦
      ⟨4, mkCoreProfile K [K / 4, a, K - K / 4],
        isPinnedWave_maximalReaction_balanced (by omega) hbal hmod (by omega)⟩⟩
    rcases hbal with rfl | rfl
    · have hflux0 : diffFlux δ K 0 = ((K / 2 : ℕ) : ℤ) := by
        rw [diffFlux_zero_right, min_eq_right (by omega)]
      have hbdry : ¬ (K = 2 * (K / 2) + 1 ∧ Even (K / 2)) := by rw [Nat.even_iff]; omega
      exact ⟨3, -1, mkCoreProfile K [K / 2, K - K / 2], Or.inl rfl,
        sufHigherOrder_left_of_not_even_boundary (by omega) (by omega) hflux0 hbdry⟩
    · have hflux0 : diffFlux δ K 0 = ((K - (K + 1) / 2 : ℕ) : ℤ) := by
        rw [diffFlux_zero_right, show min δ (K / 2) = K - (K + 1) / 2 by omega]
      have hbdry : ¬ (2 * ((K + 1) / 2) = K + 1 ∧ Even (K - (K + 1) / 2)) := by
        rw [Nat.even_iff]; omega
      exact ⟨3, 1, mkCoreProfile K [K - (K + 1) / 2, (K + 1) / 2], Or.inr rfl,
        sufHigherOrder_right_of_not_even_boundary (by omega) (by omega) hflux0 hbdry⟩
  · rintro ⟨hne1, hne2⟩
    have hf : IsBistableReaction a K (maximalReaction a K) :=
      isBistableReaction_maximalReaction (by omega) (by omega)
    have hK : 0 < K := by omega
    refine ⟨fun hδ_eq ↦ ?_, fun hδ_ge ↦ ?_⟩
    · by_cases hlt : 2 * a < K
      · exact ⟨3, -1, mkCoreProfile K [a, K - a], Or.inl rfl,
          sufHigherOrder_left_of_not_even_boundary (by omega) hlt
            (by rw [diffFlux_zero_right, show min δ (K / 2) = a by omega]) (fun _ ↦ by omega)⟩
      · exact ⟨3, 1, mkCoreProfile K [K - a, a], Or.inr rfl,
          sufHigherOrder_right_of_not_even_boundary (by omega) (by omega)
            (by rw [diffFlux_zero_right, show min δ (K / 2) = K - a by omega]) (fun _ ↦ by omega)⟩
    · by_cases hlt : 2 * a < K
      · obtain ⟨N, w, hw⟩ := (exists_leftTravelingWave_iff (δ := δ) hK hf).mpr
          ⟨hlt, a + 1, by omega, by omega, by omega,
            by rw [maximalReaction_of_gt (by omega)]; omega⟩
        exact ⟨N, -1, w, (isMovingTravelingWave_iff _ _ _ _ _ _).mpr ⟨hw, by omega⟩⟩
      · obtain ⟨N, w, hw⟩ := (exists_rightTravelingWave_iff (δ := δ) hK hf).mpr
          ⟨by omega, a - 1, by omega, by omega, by omega,
            by rw [maximalReaction_of_lt (by omega)]; omega⟩
        exact ⟨N, 1, w, (isMovingTravelingWave_iff _ _ _ _ _ _).mpr ⟨hw, by omega⟩⟩

end MaximalReactionClassification

/-! ### Three qualitative capacity regimes (`K = 7`, `K = 8`, `K = 9`) -/

section ThreeCasesExamples

/-- Capacity `K = 7` (`K ≡ 3 (mod 4)`): for every `δ ≥ 3`, both balanced thresholds `a = 3` and
`a = 4` admit higher-order `(±1, 2)`-traveling waves (`(-1, 2)` and `(1, 2)` respectively),
yielding infinitely many higher-order wave parameter pairs `(a, δ)`. -/
theorem example_three_cases_K7 :
    ∀ δ ≥ 3,
      IsHigherOrderWave δ 7 3 (maximalReaction 3 7) (-1) 2 (mkCoreProfile 7 [3, 4]) ∧
        IsHigherOrderWave δ 7 3 (maximalReaction 4 7) 1 2 (mkCoreProfile 7 [3, 4]) := by
  intro δ hδ
  have hleft : IsHigherOrderWave δ 7 3 (maximalReaction 3 7) (-1) 2 (mkCoreProfile 7 [3, 4]) := by
    rw [← exHigherOrderW_def]
    exact (exHigherOrder_isHigherOrderWave hδ).1
  have hflux0 : diffFlux δ 7 0 = ((7 - 4 : ℕ) : ℤ) := by
    rw [diffFlux_zero_right, show min δ (7 / 2) = 7 - 4 by omega]
  have hbdry : ¬ (2 * 4 = 7 + 1 ∧ Even (7 - 4)) := by rw [Nat.even_iff]; omega
  exact ⟨hleft, sufHigherOrder_right_of_not_even_boundary (δ := δ) (a := 4) (K := 7) (by omega)
    (by omega) hflux0 hbdry⟩

private lemma unbalanced_higher_and_moving {a K : ℕ} (ha : 2 ≤ a) (haK : a + 2 ≤ K)
    (hne1 : a ≠ K / 2) (hne2 : a ≠ (K + 1) / 2) :
    (∃ N c w, (c = -1 ∨ c = 1) ∧
      IsHigherOrderWave (min a (K - a)) K N (maximalReaction a K) c 2 w) ∧
    (∀ δ ≥ min a (K - a) + 1,
      ∃ N c w, IsMovingTravelingWave δ K N (maximalReaction a K) c w) :=
  ⟨((char_maximalReaction (δ := min a (K - a)) (by omega) ha haK).2.2 ⟨hne1, hne2⟩).1 rfl,
    fun δ hδ ↦ ((char_maximalReaction (δ := δ) (by omega) ha haK).2.2 ⟨hne1, hne2⟩).2 hδ⟩

/-- Capacity `K = 8` (even): the balanced threshold `a = 4` admits a pinned wave for every `δ ≥ 1`
(explicitly `mkCoreProfile 8 [1, 7]` at `δ = 1` and `mkCoreProfile 8 [2, 4, 6]` for all `δ ≥ 2`)
and no moving traveling waves, while each unbalanced threshold `a ∈ {2, 3, 5, 6}` admits a
higher-order `(±1, 2)`-wave at `δ = min a (8 - a)` and a moving traveling wave for all
`δ ≥ min a (8 - a) + 1`. -/
theorem example_three_cases_K8 :
    (∀ δ ≥ 1, ∃ N w, IsPinnedWave δ 8 N (maximalReaction 4 8) w) ∧
    IsPinnedWave 1 8 3 (maximalReaction 4 8) (mkCoreProfile 8 [1, 7]) ∧
    (∀ δ ≥ 2, IsPinnedWave δ 8 4 (maximalReaction 4 8) (mkCoreProfile 8 [2, 4, 6])) ∧
    (∀ δ N c w, ¬ IsMovingTravelingWave δ 8 N (maximalReaction 4 8) c w) ∧
    (∀ a ∈ ({2, 3, 5, 6} : Set ℕ),
      (∃ N c w, (c = -1 ∨ c = 1) ∧
        IsHigherOrderWave (min a (8 - a)) 8 N (maximalReaction a 8) c 2 w) ∧
      (∀ δ ≥ min a (8 - a) + 1,
        ∃ N c w, IsMovingTravelingWave δ 8 N (maximalReaction a 8) c w)) := by
  have hpin1 : IsPinnedWave 1 8 3 (maximalReaction 4 8) (mkCoreProfile 8 [1, 7]) :=
    isPinnedWave_maximalReaction_of_le_min (δ := 1) (a := 4) (K := 8) (by omega) (by omega)
  have hpin2 : ∀ δ ≥ 2, IsPinnedWave δ 8 4 (maximalReaction 4 8) (mkCoreProfile 8 [2, 4, 6]) :=
    fun δ hδ ↦ isPinnedWave_maximalReaction_balanced (δ := δ) (a := 4) (K := 8)
      (by omega) (Or.inl rfl) (by omega) (by omega)
  refine ⟨fun δ hδ ↦ ?_, hpin1, hpin2, fun δ ↦ ?_, fun a ha ↦ ?_⟩
  · rcases eq_or_lt_of_le hδ with rfl | hgt
    · exact ⟨3, mkCoreProfile 8 [1, 7], hpin1⟩
    · exact ⟨4, mkCoreProfile 8 [2, 4, 6], hpin2 δ (by omega)⟩
  · exact no_movingTravelingWave_of_balanced (δ := δ) (a := 4) (K := 8) (by omega)
      (isBistableReaction_maximalReaction (by omega) (by omega)) (Or.inl rfl)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      exact unbalanced_higher_and_moving (by omega) (by omega) (by omega) (by omega)

/-- Capacity `K = 9` (`K ≡ 1 (mod 4)`): both balanced thresholds `a ∈ {4, 5}` admit a pinned wave
for every `δ ≥ 1` (explicitly `mkCoreProfile 9 [1, 8]` at `δ = 1` and `mkCoreProfile 9 [2, a, 7]`
for all `δ ≥ 2`) and no moving traveling waves, while each unbalanced threshold `a ∈ {2, 3, 6, 7}`
admits a higher-order `(±1, 2)`-wave at `δ = min a (9 - a)` and a moving traveling wave for all
`δ ≥ min a (9 - a) + 1`. -/
theorem example_three_cases_K9 :
    (∀ a ∈ ({4, 5} : Set ℕ),
      (∀ δ ≥ 1, ∃ N w, IsPinnedWave δ 9 N (maximalReaction a 9) w) ∧
      IsPinnedWave 1 9 3 (maximalReaction a 9) (mkCoreProfile 9 [1, 8]) ∧
      (∀ δ ≥ 2, IsPinnedWave δ 9 4 (maximalReaction a 9) (mkCoreProfile 9 [2, a, 7])) ∧
      (∀ δ N c w, ¬ IsMovingTravelingWave δ 9 N (maximalReaction a 9) c w)) ∧
    (∀ a ∈ ({2, 3, 6, 7} : Set ℕ),
      (∃ N c w, (c = -1 ∨ c = 1) ∧
        IsHigherOrderWave (min a (9 - a)) 9 N (maximalReaction a 9) c 2 w) ∧
      (∀ δ ≥ min a (9 - a) + 1,
        ∃ N c w, IsMovingTravelingWave δ 9 N (maximalReaction a 9) c w)) := by
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    have hbal : a = 9 / 2 ∨ a = (9 + 1) / 2 := by rcases ha with rfl | rfl <;> omega
    have hpin1 : IsPinnedWave 1 9 3 (maximalReaction a 9) (mkCoreProfile 9 [1, 8]) :=
      isPinnedWave_maximalReaction_of_le_min (δ := 1) (a := a) (K := 9) (by omega) (by omega)
    have hpin2 : ∀ δ ≥ 2, IsPinnedWave δ 9 4 (maximalReaction a 9) (mkCoreProfile 9 [2, a, 7]) :=
      fun δ hδ ↦ isPinnedWave_maximalReaction_balanced (δ := δ) (a := a) (K := 9)
        (by omega) hbal (by omega) (by omega)
    refine ⟨fun δ hδ ↦ ?_, hpin1, hpin2, fun δ ↦ ?_⟩
    · rcases eq_or_lt_of_le hδ with rfl | hgt
      · exact ⟨3, mkCoreProfile 9 [1, 8], hpin1⟩
      · exact ⟨4, mkCoreProfile 9 [2, a, 7], hpin2 δ (by omega)⟩
    · exact no_movingTravelingWave_of_balanced (δ := δ) (a := a) (K := 9) (by omega)
        (isBistableReaction_maximalReaction (by omega) (by omega)) hbal
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      exact unbalanced_higher_and_moving (by omega) (by omega) (by omega) (by omega)

end ThreeCasesExamples

end Papers.arxiv_2412_17441
