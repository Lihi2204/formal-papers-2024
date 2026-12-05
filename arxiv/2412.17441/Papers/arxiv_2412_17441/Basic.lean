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

public import PaperLib.Dynamics.CellularAutomaton.Basic

/-!
# Foundations for Bistable Reaction-Diffusion Cellular Automata

This module introduces the discrete-state diffusion flux, local diffusion operator, diffusion
cellular automaton, bistable reaction functions, reaction-diffusion cellular automaton (RDCA),
duality and maximal reactions, monotone wave profiles and cores, traveling wave equations, and
higher-order `(c, m)`-traveling waves with complete definitional and algebraic APIs.

## Main declarations

* `Papers.arxiv_2412_17441.diffFlux`: signed discrete-state diffusion flux `h_δ(m, n)` clamped to
  `[-δ, δ]`, together with its truncated-division characterization, symmetry, monotonicity,
  interval evaluation, and complement identities.
* `Papers.arxiv_2412_17441.localDiffusion`: local three-site diffusion update `d_δ(m, n, p)` on `ℕ`,
  with integer-cast identity, symmetry, interval preservation, and complement duality.
* `Papers.arxiv_2412_17441.diffusionCA`: one-dimensional radius-`1` diffusion cellular automaton on
  `ℤ → ℕ`, with continuity and shift commutation.
* `Papers.arxiv_2412_17441.IsBistableReaction`: discrete bistable reaction predicate with equilibria
  `0`, `a`, and `K`, together with monotonicity and boundary-value lemmas.
* `Papers.arxiv_2412_17441.rdcaMap`: bistable reaction-diffusion cellular automaton `F` obtained by
  composing reaction and radius-`1` diffusion, with continuity, shift commutation, finite-window
  congruence, and `[0, K]` invariance.
* `Papers.arxiv_2412_17441.dualReaction`, `Papers.arxiv_2412_17441.maximalReaction`: complement-dual
  reaction and maximal Heaviside-like bistable reaction `f^{a,K}_{\mathrm{max}}`.
* `Papers.arxiv_2412_17441.IsWaveProfile`, `Papers.arxiv_2412_17441.waveCore`,
  `Papers.arxiv_2412_17441.waveCoreLength`, `Papers.arxiv_2412_17441.mkCoreProfile`: monotone wave
  profiles connecting `0` to `K`, wave cores, and list-based profile construction.
* `Papers.arxiv_2412_17441.IsWaveEquation`, `Papers.arxiv_2412_17441.IsTravelingWave`,
  `Papers.arxiv_2412_17441.IsLeftTravelingWave`, `Papers.arxiv_2412_17441.IsRightTravelingWave`,
  `Papers.arxiv_2412_17441.IsPinnedWave`, `Papers.arxiv_2412_17441.IsMovingTravelingWave`: traveling
  wave equations, classification by speed sign, shift/recurrence/ansatz equivalences, and the
  non-degeneracy bound `2 ≤ N`.
* `Papers.arxiv_2412_17441.IsHigherOrderWave`, `Papers.arxiv_2412_17441.higherOrderSpeed`:
  higher-order `(c, m)`-traveling waves and average wave speed `c / m`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.17441v1`):

- Section 2 (`\label{s:preliminaries}`), `\eqref{e:h_delta}`: `Papers.arxiv_2412_17441.diffFlux`
  and its algebraic/interval API.
- Section 2 (`\label{s:preliminaries}`), `\eqref{e:d_delta}`:
  `Papers.arxiv_2412_17441.localDiffusion`.
- Section 2 (`\label{s:preliminaries}`), `\eqref{e:diffusion:automaton}`:
  `Papers.arxiv_2412_17441.diffusionCA`.
- Section 2 (`\label{s:preliminaries}`), `\eqref{e:bistable}`:
  `Papers.arxiv_2412_17441.IsBistableReaction`.
- Section 2 (`\label{s:preliminaries}`), `\eqref{e:RDCA:F}`–`\eqref{e:RDCA:DDS}`:
  `Papers.arxiv_2412_17441.rdcaMap`.
- Section 3 (`\label{s:traveling}`), `\eqref{e:wave:ansatz}`–`\eqref{e:recurrence:general}`:
  `Papers.arxiv_2412_17441.IsWaveProfile`, `Papers.arxiv_2412_17441.waveCore`,
  `Papers.arxiv_2412_17441.waveCoreLength`, `Papers.arxiv_2412_17441.IsWaveEquation`,
  `Papers.arxiv_2412_17441.IsTravelingWave`, `Papers.arxiv_2412_17441.IsLeftTravelingWave`,
  `Papers.arxiv_2412_17441.IsRightTravelingWave`, `Papers.arxiv_2412_17441.IsPinnedWave`,
  `Papers.arxiv_2412_17441.IsMovingTravelingWave`, and `Papers.arxiv_2412_17441.dualReaction`.
- Section 5 (`\label{s:higher}`), Definition and `\eqref{e:gamma}`, `\eqref{e:maximal:reaction}`:
  `Papers.arxiv_2412_17441.IsHigherOrderWave`, `Papers.arxiv_2412_17441.higherOrderSpeed`, and
  `Papers.arxiv_2412_17441.maximalReaction`.
-/

@[expose] public section

namespace Papers.arxiv_2412_17441

/-! ### Discrete-state diffusion flux -/

section DiffFlux

/-- Signed discrete-state diffusion flux `h_δ(m, n)` clamped to `[-δ, δ]`, given by
`min δ ((m - n) / 2)` when `n ≤ m` and `-min δ ((n - m) / 2)` when `m < n`. -/
def diffFlux (δ m n : ℕ) : ℤ :=
  if n ≤ m then ((min δ ((m - n) / 2) : ℕ) : ℤ) else -((min δ ((n - m) / 2) : ℕ) : ℤ)

/-- Definitional expansion of `diffFlux`. -/
theorem diffFlux_def (δ m n : ℕ) :
    diffFlux δ m n =
      if n ≤ m then ((min δ ((m - n) / 2) : ℕ) : ℤ) else -((min δ ((n - m) / 2) : ℕ) : ℤ) :=
  rfl

/-- Evaluation of `diffFlux δ m n` when `n ≤ m`. -/
theorem diffFlux_of_le {δ m n : ℕ} (h : n ≤ m) :
    diffFlux δ m n = ((min δ ((m - n) / 2) : ℕ) : ℤ) :=
  ite_eq_left h

/-- Evaluation of `diffFlux δ m n` when `m < n`. -/
theorem diffFlux_of_lt {δ m n : ℕ} (h : m < n) :
    diffFlux δ m n = -((min δ ((n - m) / 2) : ℕ) : ℤ) :=
  ite_eq_right (not_le.mpr h)

/-- Closed-form characterization of `diffFlux δ m n` via truncated integer division by `2` clamped
to `[-(δ : ℤ), (δ : ℤ)]`. -/
theorem diffFlux_eq_tdiv (δ m n : ℕ) :
    diffFlux δ m n = max (-(δ : ℤ)) (min (δ : ℤ) (Int.tdiv ((m : ℤ) - (n : ℤ)) 2)) := by
  by_cases h : n ≤ m
  · rw [diffFlux_of_le h]
    have hsub : (m : ℤ) - (n : ℤ) = ((m - n : ℕ) : ℤ) := by omega
    have htdiv : Int.tdiv ((m : ℤ) - (n : ℤ)) 2 = (((m - n) / 2 : ℕ) : ℤ) := by
      rw [hsub]
      rfl
    rw [htdiv]
    omega
  · have hlt : m < n := not_le.mp h
    rw [diffFlux_of_lt hlt]
    have hsub : (m : ℤ) - (n : ℤ) = -((n - m : ℕ) : ℤ) := by omega
    have htdiv : Int.tdiv ((m : ℤ) - (n : ℤ)) 2 = -(((n - m) / 2 : ℕ) : ℤ) := by
      rw [hsub, Int.neg_tdiv]
      rfl
    rw [htdiv]
    omega

/-- The diffusion flux between equal states vanishes. -/
@[simp, grind =]
theorem diffFlux_self (δ n : ℕ) : diffFlux δ n n = 0 := by
  rw [diffFlux_of_le le_rfl]
  simp

/-- The diffusion flux is antisymmetric: `diffFlux δ n m = -diffFlux δ m n`. -/
theorem diffFlux_antisymm (δ m n : ℕ) : diffFlux δ n m = -diffFlux δ m n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [diffFlux_of_le (le_of_lt hlt), diffFlux_of_lt hlt, neg_neg]
  · simp
  · rw [diffFlux_of_lt hgt, diffFlux_of_le (le_of_lt hgt)]

/-- Saturation at the upper bound `δ` whenever `2 * δ + n ≤ m`. -/
theorem diffFlux_eq_delta_of_ge {δ m n : ℕ} (h : 2 * δ + n ≤ m) :
    diffFlux δ m n = (δ : ℤ) := by
  rw [diffFlux_of_le (by omega)]
  have hmin : min δ ((m - n) / 2) = δ := min_eq_left (by omega)
  rw [hmin]

/-- Saturation at the lower bound `-δ` whenever `2 * δ + m ≤ n`. -/
theorem diffFlux_eq_neg_delta_of_ge {δ m n : ℕ} (h : 2 * δ + m ≤ n) :
    diffFlux δ m n = -(δ : ℤ) := by
  rw [← neg_neg (diffFlux δ m n), ← diffFlux_antisymm, diffFlux_eq_delta_of_ge h]

/-- Adjacent or equal states produce zero diffusion flux. -/
theorem diffFlux_eq_zero_of_abs_le_one {δ m n : ℕ} (h : |(m : ℤ) - (n : ℤ)| ≤ 1) :
    diffFlux δ m n = 0 := by
  have habs := abs_le.mp h
  by_cases hle : n ≤ m
  · rw [diffFlux_of_le hle]
    have hdiv : (m - n) / 2 = 0 := by omega
    rw [hdiv, min_zero, Nat.cast_zero]
  · rw [diffFlux_of_lt (not_le.mp hle)]
    have hdiv : (n - m) / 2 = 0 := by omega
    rw [hdiv, min_zero, Nat.cast_zero, neg_zero]

/-- Positive piecewise interval branch: for `k < δ`, `m - n ∈ {2k, 2k + 1}` gives flux `k`. -/
theorem diffFlux_eq_of_interval {δ m n k : ℕ} (hk : k < δ)
    (h : m = n + 2 * k ∨ m = n + 2 * k + 1) : diffFlux δ m n = (k : ℤ) := by
  rw [diffFlux_of_le (by omega)]
  have hdiv : (m - n) / 2 = k := by omega
  rw [hdiv, min_eq_right (le_of_lt hk)]

/-- Negative piecewise interval branch: for `k < δ`, `n - m ∈ {2k, 2k + 1}` gives flux `-k`. -/
theorem diffFlux_eq_neg_of_interval {δ m n k : ℕ} (hk : k < δ)
    (h : n = m + 2 * k ∨ n = m + 2 * k + 1) : diffFlux δ m n = -(k : ℤ) := by
  rw [← neg_neg (diffFlux δ m n), ← diffFlux_antisymm, diffFlux_eq_of_interval hk h]

/-- Upper bound `diffFlux δ m n ≤ δ`. -/
theorem diffFlux_le_delta (δ m n : ℕ) : diffFlux δ m n ≤ (δ : ℤ) := by
  by_cases h : n ≤ m
  · rw [diffFlux_of_le h]
    exact_mod_cast min_le_left δ ((m - n) / 2)
  · rw [diffFlux_of_lt (not_le.mp h)]
    omega

/-- Lower bound `-δ ≤ diffFlux δ m n`. -/
theorem neg_delta_le_diffFlux (δ m n : ℕ) : -(δ : ℤ) ≤ diffFlux δ m n := by
  have h := diffFlux_le_delta δ n m
  rw [diffFlux_antisymm] at h
  omega

/-- Absolute-value bound `|diffFlux δ m n| ≤ δ`. -/
theorem abs_diffFlux_le_delta (δ m n : ℕ) : |diffFlux δ m n| ≤ (δ : ℤ) :=
  abs_le.mpr ⟨neg_delta_le_diffFlux δ m n, diffFlux_le_delta δ m n⟩

/-- Nonnegativity of `diffFlux δ m n` when `n ≤ m`. -/
theorem diffFlux_nonneg_of_le {δ m n : ℕ} (h : n ≤ m) : 0 ≤ diffFlux δ m n := by
  rw [diffFlux_of_le h]
  exact Nat.cast_nonneg _

/-- Nonpositivity of `diffFlux δ m n` when `m ≤ n`. -/
theorem diffFlux_nonpos_of_le {δ m n : ℕ} (h : m ≤ n) : diffFlux δ m n ≤ 0 := by
  have h' := diffFlux_nonneg_of_le (δ := δ) h
  rw [diffFlux_antisymm] at h'
  omega

/-- Half-gap bound `2 * diffFlux δ m n ≤ m - n` when `n ≤ m`. -/
theorem two_mul_diffFlux_le {δ m n : ℕ} (h : n ≤ m) :
    2 * diffFlux δ m n ≤ (m : ℤ) - (n : ℤ) := by
  rw [diffFlux_of_le h]
  have hle : min δ ((m - n) / 2) ≤ (m - n) / 2 := min_le_right _ _
  omega

/-- Evaluation of `diffFlux` with right argument `0`. -/
theorem diffFlux_zero_right (δ m : ℕ) : diffFlux δ m 0 = ((min δ (m / 2) : ℕ) : ℤ) := by
  rw [diffFlux_of_le (Nat.zero_le m), Nat.sub_zero]

/-- Half-state bound `2 * diffFlux δ m 0 ≤ m`. -/
theorem two_mul_diffFlux_zero_right_le (δ m : ℕ) : 2 * diffFlux δ m 0 ≤ (m : ℤ) := by
  have h := two_mul_diffFlux_le (δ := δ) (Nat.zero_le m)
  simpa using h

/-- Monotonicity of `diffFlux δ m n` in its left state argument `m`. -/
theorem diffFlux_mono_left {δ m₁ m₂ n : ℕ} (h : m₁ ≤ m₂) :
    diffFlux δ m₁ n ≤ diffFlux δ m₂ n := by
  by_cases h₁ : n ≤ m₁
  · rw [diffFlux_of_le h₁, diffFlux_of_le (le_trans h₁ h)]
    have hdiv : (m₁ - n) / 2 ≤ (m₂ - n) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_right h n)
    exact_mod_cast min_le_min_left δ hdiv
  · by_cases h₂ : n ≤ m₂
    · exact le_trans (diffFlux_nonpos_of_le (le_of_lt (not_le.mp h₁))) (diffFlux_nonneg_of_le h₂)
    · rw [diffFlux_of_lt (not_le.mp h₁), diffFlux_of_lt (not_le.mp h₂)]
      have hdiv : (n - m₂) / 2 ≤ (n - m₁) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_left h n)
      have hmin : min δ ((n - m₂) / 2) ≤ min δ ((n - m₁) / 2) := min_le_min_left δ hdiv
      omega

/-- Antitonicity of `diffFlux δ m n` in its right state argument `n`. -/
theorem diffFlux_anti_right {δ m n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    diffFlux δ m n₂ ≤ diffFlux δ m n₁ := by
  have h' := diffFlux_mono_left (δ := δ) (n := m) h
  rw [diffFlux_antisymm δ m n₁, diffFlux_antisymm δ m n₂] at h'
  omega

/-- Complement symmetry `diffFlux δ (K - m) (K - n) = diffFlux δ n m` for `m, n ≤ K`. -/
theorem diffFlux_sub_compl {δ m n K : ℕ} (hm : m ≤ K) (hn : n ≤ K) :
    diffFlux δ (K - m) (K - n) = diffFlux δ n m := by
  by_cases h : m ≤ n
  · rw [diffFlux_of_le (Nat.sub_le_sub_left h K), diffFlux_of_le h]
    have hsub : (K - m) - (K - n) = n - m := by omega
    rw [hsub]
  · have hlt : n < m := not_le.mp h
    rw [diffFlux_of_lt (by omega), diffFlux_of_lt hlt]
    have hsub : (K - n) - (K - m) = m - n := by omega
    rw [hsub]

/-- For positive `δ`, `diffFlux δ m n = 0` iff `|m - n| ≤ 1`. -/
theorem diffFlux_eq_zero_iff_of_pos {δ m n : ℕ} (hδ : 0 < δ) :
    diffFlux δ m n = 0 ↔ |(m : ℤ) - (n : ℤ)| ≤ 1 := by
  refine ⟨fun h0 ↦ ?_, diffFlux_eq_zero_of_abs_le_one⟩
  by_cases hle : n ≤ m
  · rw [diffFlux_of_le hle] at h0
    have hmin : min δ ((m - n) / 2) = 0 := Int.ofNat.inj h0
    have hdiv : (m - n) / 2 = 0 := by omega
    exact abs_le.mpr ⟨by omega, by omega⟩
  · rw [diffFlux_of_lt (not_le.mp hle)] at h0
    have hmin : min δ ((n - m) / 2) = 0 := by omega
    have hdiv : (n - m) / 2 = 0 := by omega
    exact abs_le.mpr ⟨by omega, by omega⟩

/-- For positive `δ`, `diffFlux δ m n > 0` iff `n + 2 ≤ m`. -/
theorem diffFlux_pos_iff_of_pos {δ m n : ℕ} (hδ : 0 < δ) :
    0 < diffFlux δ m n ↔ n + 2 ≤ m := by
  constructor
  · intro hpos
    by_cases hle : n ≤ m
    · rw [diffFlux_of_le hle] at hpos
      have hmin : 0 < min δ ((m - n) / 2) := by omega
      omega
    · have hnp := diffFlux_nonpos_of_le (δ := δ) (le_of_lt (not_le.mp hle))
      omega
  · intro hge
    rw [diffFlux_of_le (by omega)]
    have hdiv : 1 ≤ (m - n) / 2 := by omega
    have hmin : 0 < min δ ((m - n) / 2) := lt_min hδ (by omega)
    exact_mod_cast hmin

/-- Unsaturated evaluation `diffFlux δ m n = (m - n) / 2` when `n ≤ m` and `(m - n) / 2 ≤ δ`. -/
theorem diffFlux_eq_div_two_of_le {δ m n : ℕ} (h : n ≤ m) (hδ : (m - n) / 2 ≤ δ) :
    diffFlux δ m n = (((m - n) / 2 : ℕ) : ℤ) := by
  rw [diffFlux_of_le h, min_eq_right hδ]

/-- Monotonicity of `diffFlux δ m n` in the diffusion strength `δ` when `n ≤ m`. -/
theorem diffFlux_mono_delta {δ₁ δ₂ m n : ℕ} (h : n ≤ m) (hδ : δ₁ ≤ δ₂) :
    diffFlux δ₁ m n ≤ diffFlux δ₂ m n := by
  rw [diffFlux_of_le h, diffFlux_of_le h]
  exact_mod_cast min_le_min_right ((m - n) / 2) hδ

end DiffFlux

/-! ### Local discrete-state diffusion -/

section LocalDiffusion

private lemma sub_le_two_mul_diffFlux_of_le {δ m n L : ℕ} (hLm : L ≤ m) (hLn : L ≤ n) :
    (L : ℤ) - (n : ℤ) ≤ 2 * diffFlux δ m n := by
  by_cases h : n ≤ m
  · have hnn := diffFlux_nonneg_of_le (δ := δ) h
    omega
  · have hlt : m < n := not_le.mp h
    have hle := two_mul_diffFlux_le (δ := δ) (le_of_lt hlt)
    rw [diffFlux_antisymm] at hle
    omega

private lemma two_mul_diffFlux_le_sub_of_le {δ m n U : ℕ} (hmU : m ≤ U) (hnU : n ≤ U) :
    2 * diffFlux δ m n ≤ (U : ℤ) - (n : ℤ) := by
  by_cases h : n ≤ m
  · have hle := two_mul_diffFlux_le (δ := δ) h
    omega
  · have hnp := diffFlux_nonpos_of_le (δ := δ) (le_of_lt (not_le.mp h))
    omega

/-- The integer expression `n + h_δ(m, n) + h_δ(p, n)` defining local diffusion is nonnegative. -/
theorem localDiffusion_int_nonneg (δ m n p : ℕ) :
    0 ≤ (n : ℤ) + diffFlux δ m n + diffFlux δ p n := by
  have hm := sub_le_two_mul_diffFlux_of_le (δ := δ) (Nat.zero_le m) (Nat.zero_le n)
  have hp := sub_le_two_mul_diffFlux_of_le (δ := δ) (Nat.zero_le p) (Nat.zero_le n)
  omega

/-- Local discrete-state diffusion operator `d_δ(m, n, p) = n + h_δ(m, n) + h_δ(p, n)` on `ℕ`. -/
def localDiffusion (δ m n p : ℕ) : ℕ :=
  ((n : ℤ) + diffFlux δ m n + diffFlux δ p n).toNat

/-- Definitional expansion of `localDiffusion`. -/
theorem localDiffusion_def (δ m n p : ℕ) :
    localDiffusion δ m n p = ((n : ℤ) + diffFlux δ m n + diffFlux δ p n).toNat :=
  rfl

/-- Cast of `localDiffusion δ m n p` to `ℤ` equals `n + diffFlux δ m n + diffFlux δ p n`. -/
@[simp]
theorem coe_localDiffusion (δ m n p : ℕ) :
    (localDiffusion δ m n p : ℤ) = (n : ℤ) + diffFlux δ m n + diffFlux δ p n :=
  Int.toNat_of_nonneg (localDiffusion_int_nonneg δ m n p)

/-- Left-right symmetry of `localDiffusion`: `d_δ(m, n, p) = d_δ(p, n, m)`. -/
theorem localDiffusion_comm (δ m n p : ℕ) :
    localDiffusion δ m n p = localDiffusion δ p n m := by
  apply Nat.cast_injective (R := ℤ)
  simp only [coe_localDiffusion]
  ring

/-- Local diffusion leaves constant triples unchanged: `d_δ(n, n, n) = n`. -/
@[simp, grind =]
theorem localDiffusion_const (δ n : ℕ) : localDiffusion δ n n n = n := by
  apply Nat.cast_injective (R := ℤ)
  simp

/-- Local diffusion is bounded below by the minimum of its three input states. -/
theorem min_le_localDiffusion (δ m n p : ℕ) :
    min (min m n) p ≤ localDiffusion δ m n p := by
  set L := min (min m n) p
  have hLm : L ≤ m := le_trans (min_le_left _ _) (min_le_left _ _)
  have hLn : L ≤ n := le_trans (min_le_left _ _) (min_le_right _ _)
  have hLp : L ≤ p := min_le_right _ _
  have hm := sub_le_two_mul_diffFlux_of_le (δ := δ) hLm hLn
  have hp := sub_le_two_mul_diffFlux_of_le (δ := δ) hLp hLn
  have hcoe := coe_localDiffusion δ m n p
  omega

/-- Local diffusion is bounded above by the maximum of its three input states. -/
theorem localDiffusion_le_max (δ m n p : ℕ) :
    localDiffusion δ m n p ≤ max (max m n) p := by
  set U := max (max m n) p
  have hmU : m ≤ U := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnU : n ≤ U := le_trans (le_max_right _ _) (le_max_left _ _)
  have hpU : p ≤ U := le_max_right _ _
  have hm := two_mul_diffFlux_le_sub_of_le (δ := δ) hmU hnU
  have hp := two_mul_diffFlux_le_sub_of_le (δ := δ) hpU hnU
  have hcoe := coe_localDiffusion δ m n p
  omega

/-- Upper-bound preservation for `localDiffusion`. -/
theorem localDiffusion_le_of_le {δ m n p K : ℕ} (hm : m ≤ K) (hn : n ≤ K) (hp : p ≤ K) :
    localDiffusion δ m n p ≤ K :=
  le_trans (localDiffusion_le_max δ m n p) (max_le (max_le hm hn) hp)

/-- Complement duality for `localDiffusion` on `[0, K]`. -/
theorem localDiffusion_sub_compl {δ m n p K : ℕ} (hm : m ≤ K) (hn : n ≤ K) (hp : p ≤ K) :
    localDiffusion δ (K - m) (K - n) (K - p) = K - localDiffusion δ m n p := by
  have hle : localDiffusion δ m n p ≤ K := localDiffusion_le_of_le hm hn hp
  apply Nat.cast_injective (R := ℤ)
  rw [coe_localDiffusion, diffFlux_sub_compl hm hn, diffFlux_sub_compl hp hn,
    diffFlux_antisymm δ m n, diffFlux_antisymm δ p n]
  have hcoe := coe_localDiffusion δ m n p
  omega

end LocalDiffusion

/-! ### Diffusion cellular automaton -/

section DiffusionCA

/-- One-dimensional radius-`1` diffusion cellular automaton `D : (ℤ → ℕ) → (ℤ → ℕ)`. -/
def diffusionCA (δ : ℕ) : (ℤ → ℕ) → (ℤ → ℕ) :=
  Dynamics.twoSidedCA 1 (fun v ↦ localDiffusion δ (v 0) (v 1) (v 2))

/-- Definitional expansion of `diffusionCA`. -/
theorem diffusionCA_def (δ : ℕ) :
    diffusionCA δ = Dynamics.twoSidedCA 1 (fun v ↦ localDiffusion δ (v 0) (v 1) (v 2)) :=
  rfl

/-- Pointwise evaluation of `diffusionCA δ u` at site `i : ℤ`. -/
@[simp, grind =]
theorem diffusionCA_apply (δ : ℕ) (u : ℤ → ℕ) (i : ℤ) :
    diffusionCA δ u i = localDiffusion δ (u (i - 1)) (u i) (u (i + 1)) := by
  change localDiffusion δ (u (i - (1 : ℕ) + ((0 : Fin 3).1 : ℤ)))
    (u (i - (1 : ℕ) + ((1 : Fin 3).1 : ℤ)))
    (u (i - (1 : ℕ) + ((2 : Fin 3).1 : ℤ))) = _
  congr 1 <;> apply congrArg u <;> omega

/-- Continuity of `diffusionCA δ` for the product topology on `ℤ → ℕ`. -/
theorem continuous_diffusionCA (δ : ℕ) : Continuous (diffusionCA δ) :=
  Dynamics.continuous_twoSidedCA 1 (fun v ↦ localDiffusion δ (v 0) (v 1) (v 2))

/-- `diffusionCA δ` commutes with every integer power of `Dynamics.twoSidedShift ℕ`. -/
theorem diffusionCA_twoSidedShift_zpow (δ : ℕ) (k : ℤ) (u : ℤ → ℕ) :
    diffusionCA δ ((Dynamics.twoSidedShift ℕ ^ k) u) =
      (Dynamics.twoSidedShift ℕ ^ k) (diffusionCA δ u) :=
  Dynamics.twoSidedCA_twoSidedShift_zpow 1 (fun v ↦ localDiffusion δ (v 0) (v 1) (v 2)) k u

end DiffusionCA

/-! ### Discrete-state bistable reaction function -/

section BistableReaction

/-- Predicate characterizing a discrete-state bistable reaction function `f : ℕ → ℕ` with
viability threshold `a` and carrying capacity `K`. -/
structure IsBistableReaction (a K : ℕ) (f : ℕ → ℕ) : Prop where
  /-- The reaction function is nondecreasing. -/
  mono : Monotone f
  /-- Extinction equilibrium `f 0 = 0`. -/
  map_zero : f 0 = 0
  /-- Viability threshold equilibrium `f a = a`. -/
  map_a : f a = a
  /-- Carrying capacity equilibrium `f K = K`. -/
  map_K : f K = K
  /-- Sub-threshold decay: `f u < u` for `0 < u < a`. -/
  lt_of_lt_a : ∀ u, 0 < u → u < a → f u < u
  /-- Super-threshold growth capped at `K`: `u < f u ≤ K` for `a < u < K`. -/
  gt_and_le_of_a_lt_lt_K : ∀ u, a < u → u < K → u < f u ∧ f u ≤ K
  /-- Over-capacity decay toward `K`: `K ≤ f u < u` for `K < u`. -/
  ge_and_lt_of_K_lt : ∀ u, K < u → K ≤ f u ∧ f u < u

/-- Characterization of `IsBistableReaction a K f` as a conjunction of its defining properties. -/
theorem isBistableReaction_iff {a K : ℕ} {f : ℕ → ℕ} :
    IsBistableReaction a K f ↔
      Monotone f ∧ f 0 = 0 ∧ f a = a ∧ f K = K ∧
        (∀ u, 0 < u → u < a → f u < u) ∧
        (∀ u, a < u → u < K → u < f u ∧ f u ≤ K) ∧
        (∀ u, K < u → K ≤ f u ∧ f u < u) :=
  ⟨fun h ↦ ⟨h.mono, h.map_zero, h.map_a, h.map_K, h.lt_of_lt_a,
      h.gt_and_le_of_a_lt_lt_K, h.ge_and_lt_of_K_lt⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- A bistable reaction preserves the upper bound `K`: `u ≤ K → f u ≤ K`. -/
theorem IsBistableReaction.le_K_of_le {a K : ℕ} {f : ℕ → ℕ}
    (hf : IsBistableReaction a K f) {u : ℕ} (hu : u ≤ K) : f u ≤ K :=
  calc
    f u ≤ f K := hf.mono hu
    _ = K := hf.map_K

/-- When `2 ≤ a`, a bistable reaction maps `1` to `0`. -/
theorem IsBistableReaction.map_one_eq_zero {a K : ℕ} {f : ℕ → ℕ}
    (hf : IsBistableReaction a K f) (ha : 2 ≤ a) : f 1 = 0 := by
  have hlt := hf.lt_of_lt_a 1 (by omega) (by omega)
  omega

/-- When `a + 2 ≤ K`, a bistable reaction maps `K - 1` to `K`. -/
theorem IsBistableReaction.map_sub_one_eq_K {a K : ℕ} {f : ℕ → ℕ}
    (hf : IsBistableReaction a K f) (haK : a + 2 ≤ K) : f (K - 1) = K := by
  have ⟨hgt, hle⟩ := hf.gt_and_le_of_a_lt_lt_K (K - 1) (by omega) (by omega)
  omega

/-- Below or at the threshold `a`, a bistable reaction satisfies `f u ≤ u`. -/
theorem IsBistableReaction.le_self_of_le_a {a K : ℕ} {f : ℕ → ℕ}
    (hf : IsBistableReaction a K f) {u : ℕ} (hu : u ≤ a) : f u ≤ u := by
  rcases eq_or_lt_of_le (Nat.zero_le u) with rfl | hpos
  · rw [hf.map_zero]
  · rcases eq_or_lt_of_le hu with rfl | hlt
    · rw [hf.map_a]
    · exact le_of_lt (hf.lt_of_lt_a u hpos hlt)

/-- Between `a` and `K` inclusive, a bistable reaction satisfies `u ≤ f u`. -/
theorem IsBistableReaction.self_le_of_a_le_le_K {a K : ℕ} {f : ℕ → ℕ}
    (hf : IsBistableReaction a K f) {u : ℕ} (hau : a ≤ u) (huK : u ≤ K) : u ≤ f u := by
  rcases eq_or_lt_of_le hau with rfl | hgt
  · rw [hf.map_a]
  · rcases eq_or_lt_of_le huK with rfl | hlt
    · rw [hf.map_K]
    · exact le_of_lt (hf.gt_and_le_of_a_lt_lt_K u hgt hlt).1

end BistableReaction

/-! ### Reaction-diffusion cellular automaton -/

section RDCAMap

/-- Reaction-diffusion cellular automaton `F : (ℤ → ℕ) → (ℤ → ℕ)` composing local reaction `f`
with radius-`1` diffusion `localDiffusion δ`. -/
def rdcaMap (δ : ℕ) (f : ℕ → ℕ) : (ℤ → ℕ) → (ℤ → ℕ) :=
  Dynamics.twoSidedCA 1 (fun v ↦ localDiffusion δ (f (v 0)) (f (v 1)) (f (v 2)))

/-- Definitional expansion of `rdcaMap`. -/
theorem rdcaMap_def (δ : ℕ) (f : ℕ → ℕ) :
    rdcaMap δ f = Dynamics.twoSidedCA 1 (fun v ↦ localDiffusion δ (f (v 0)) (f (v 1)) (f (v 2))) :=
  rfl

/-- Pointwise evaluation of `rdcaMap δ f u` at site `i : ℤ`. -/
@[simp, grind =]
theorem rdcaMap_apply (δ : ℕ) (f : ℕ → ℕ) (u : ℤ → ℕ) (i : ℤ) :
    rdcaMap δ f u i = localDiffusion δ (f (u (i - 1))) (f (u i)) (f (u (i + 1))) := by
  change localDiffusion δ (f (u (i - (1 : ℕ) + ((0 : Fin 3).1 : ℤ))))
    (f (u (i - (1 : ℕ) + ((1 : Fin 3).1 : ℤ))))
    (f (u (i - (1 : ℕ) + ((2 : Fin 3).1 : ℤ)))) = _
  congr 1 <;> apply congrArg (fun x ↦ f (u x)) <;> omega

/-- Integer-cast expansion of `rdcaMap δ f u i` into reaction plus left and right fluxes. -/
theorem coe_rdcaMap_apply (δ : ℕ) (f : ℕ → ℕ) (u : ℤ → ℕ) (i : ℤ) :
    (rdcaMap δ f u i : ℤ) =
      (f (u i) : ℤ) + diffFlux δ (f (u (i - 1))) (f (u i)) +
        diffFlux δ (f (u (i + 1))) (f (u i)) := by
  rw [rdcaMap_apply, coe_localDiffusion]

/-- Factorization of `rdcaMap δ f` as `diffusionCA δ` composed with pointwise reaction `f`. -/
theorem rdcaMap_eq_diffusionCA_comp (δ : ℕ) (f : ℕ → ℕ) (u : ℤ → ℕ) :
    rdcaMap δ f u = diffusionCA δ (f ∘ u) := by
  funext i
  simp only [rdcaMap_apply, diffusionCA_apply, Function.comp_apply]

/-- Continuity of `rdcaMap δ f` for the product topology on `ℤ → ℕ`. -/
theorem continuous_rdcaMap (δ : ℕ) (f : ℕ → ℕ) : Continuous (rdcaMap δ f) :=
  Dynamics.continuous_twoSidedCA 1 (fun v ↦ localDiffusion δ (f (v 0)) (f (v 1)) (f (v 2)))

/-- `rdcaMap δ f` commutes with every integer power of `Dynamics.twoSidedShift ℕ`. -/
theorem rdcaMap_twoSidedShift_zpow (δ : ℕ) (f : ℕ → ℕ) (k : ℤ) (u : ℤ → ℕ) :
    rdcaMap δ f ((Dynamics.twoSidedShift ℕ ^ k) u) =
      (Dynamics.twoSidedShift ℕ ^ k) (rdcaMap δ f u) :=
  Dynamics.twoSidedCA_twoSidedShift_zpow 1
    (fun v ↦ localDiffusion δ (f (v 0)) (f (v 1)) (f (v 2))) k u

/-- Every iterate `(rdcaMap δ f)^[t]` commutes with integer powers of `Dynamics.twoSidedShift ℕ`. -/
theorem rdcaMap_iterate_twoSidedShift_zpow (δ : ℕ) (f : ℕ → ℕ) (t : ℕ) (k : ℤ) (u : ℤ → ℕ) :
    (rdcaMap δ f)^[t] ((Dynamics.twoSidedShift ℕ ^ k) u) =
      (Dynamics.twoSidedShift ℕ ^ k) ((rdcaMap δ f)^[t] u) :=
  Dynamics.twoSidedCA_iterate_twoSidedShift_zpow 1
    (fun v ↦ localDiffusion δ (f (v 0)) (f (v 1)) (f (v 2))) t k u

/-- Pointwise congruence for `rdcaMap δ f` when two configurations agree on `{i - 1, i, i + 1}`. -/
theorem rdcaMap_apply_congr (δ : ℕ) (f : ℕ → ℕ) {u v : ℤ → ℕ} {i : ℤ}
    (h₁ : u (i - 1) = v (i - 1)) (h₂ : u i = v i) (h₃ : u (i + 1) = v (i + 1)) :
    rdcaMap δ f u i = rdcaMap δ f v i := by
  simp only [rdcaMap_apply, h₁, h₂, h₃]

/-- Interval invariance `[0, K]` under one step of a bistable RDCA. -/
theorem rdcaMap_le_K_of_le {δ a K : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    {u : ℤ → ℕ} (hu : ∀ j, u j ≤ K) (i : ℤ) : rdcaMap δ f u i ≤ K := by
  rw [rdcaMap_apply]
  exact localDiffusion_le_of_le (hf.le_K_of_le (hu (i - 1))) (hf.le_K_of_le (hu i))
    (hf.le_K_of_le (hu (i + 1)))

/-- Interval invariance `[0, K]` under arbitrary iterates of a bistable RDCA. -/
theorem rdcaMap_iterate_le_K_of_le {δ a K : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    {u : ℤ → ℕ} (hu : ∀ j, u j ≤ K) (t : ℕ) (i : ℤ) : (rdcaMap δ f)^[t] u i ≤ K := by
  induction t generalizing i with
  | zero => exact hu i
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact rdcaMap_le_K_of_le hf ih i

/-- One-step interval congruence for `rdcaMap δ f`: agreement on `[l - 1, r + 1]` implies agreement
of `rdcaMap δ f` on `[l, r]`. -/
theorem rdcaMap_congr_on_Icc (δ : ℕ) (f : ℕ → ℕ) {u v : ℤ → ℕ} {l r : ℤ}
    (h : ∀ j, l - 1 ≤ j → j ≤ r + 1 → u j = v j) {i : ℤ} (hl : l ≤ i) (hr : i ≤ r) :
    rdcaMap δ f u i = rdcaMap δ f v i :=
  rdcaMap_apply_congr δ f
    (h (i - 1) (by omega) (by omega))
    (h i (by omega) (by omega))
    (h (i + 1) (by omega) (by omega))

/-- Finite-speed-of-propagation congruence for `(rdcaMap δ f)^[t]`: agreement on `[l - t, r + t]`
implies agreement of the `t`-th iterate on `[l, r]`. -/
theorem rdcaMap_iterate_congr_on_Icc (δ : ℕ) (f : ℕ → ℕ) {u v : ℤ → ℕ} {t : ℕ} {l r : ℤ}
    (h : ∀ j, l - (t : ℤ) ≤ j → j ≤ r + (t : ℤ) → u j = v j) {i : ℤ} (hl : l ≤ i) (hr : i ≤ r) :
    (rdcaMap δ f)^[t] u i = (rdcaMap δ f)^[t] v i := by
  induction t generalizing l r i with
  | zero =>
    exact h i (by omega) (by omega)
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine rdcaMap_congr_on_Icc δ f (fun j hjl hjr ↦ ?_) hl hr
    exact ih (l := l - 1) (r := r + 1) (fun k hkl hkr ↦ h k (by omega) (by omega)) hjl hjr

end RDCAMap

/-! ### Dual reaction and maximal bistable reaction -/

section DualAndMaximalReaction

/-- Complement-dual reaction `\widehat{f}(u) = K - f(K - u)` on `[0, K]`, capped at `K` above `K`.
-/
def dualReaction (K : ℕ) (f : ℕ → ℕ) (u : ℕ) : ℕ :=
  if u ≤ K then K - f (K - u) else K

/-- Definitional expansion of `dualReaction`. -/
theorem dualReaction_def (K : ℕ) (f : ℕ → ℕ) (u : ℕ) :
    dualReaction K f u = if u ≤ K then K - f (K - u) else K :=
  rfl

/-- Evaluation of `dualReaction K f u` for `u ≤ K`. -/
theorem dualReaction_of_le {K : ℕ} {f : ℕ → ℕ} {u : ℕ} (hu : u ≤ K) :
    dualReaction K f u = K - f (K - u) :=
  ite_eq_left hu

/-- Evaluation of `dualReaction K f u` for `K < u`. -/
theorem dualReaction_of_gt {K : ℕ} {f : ℕ → ℕ} {u : ℕ} (hu : K < u) :
    dualReaction K f u = K :=
  ite_eq_right (not_le.mpr hu)

/-- `dualReaction K f 0 = 0` whenever `f K = K`. -/
theorem dualReaction_zero {K : ℕ} {f : ℕ → ℕ} (hK : f K = K) :
    dualReaction K f 0 = 0 := by
  rw [dualReaction_of_le (Nat.zero_le K), Nat.sub_zero, hK, Nat.sub_self]

/-- `dualReaction K f K = K` whenever `f 0 = 0`. -/
theorem dualReaction_K {K : ℕ} {f : ℕ → ℕ} (h0 : f 0 = 0) :
    dualReaction K f K = K := by
  rw [dualReaction_of_le le_rfl, Nat.sub_self, h0, Nat.sub_zero]

/-- On `[0, K]`, taking `dualReaction K` twice recovers any bistable reaction `f`. -/
theorem dualReaction_dualReaction_of_le {a K : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    {u : ℕ} (hu : u ≤ K) : dualReaction K (dualReaction K f) u = f u := by
  rw [dualReaction_of_le hu, dualReaction_of_le (Nat.sub_le K u)]
  have hsub : K - (K - u) = u := Nat.sub_sub_self hu
  have hle : f u ≤ K := hf.le_K_of_le hu
  rw [hsub]
  omega

/-- The complement-dual of a bistable reaction with threshold `a ≤ K` is bistable with threshold
`K - a`. -/
theorem isBistableReaction_dualReaction {a K : ℕ} {f : ℕ → ℕ} (ha : a ≤ K)
    (hf : IsBistableReaction a K f) : IsBistableReaction (K - a) K (dualReaction K f) where
  mono := by
    intro u v huv
    by_cases hv : v ≤ K
    · rw [dualReaction_of_le (le_trans huv hv), dualReaction_of_le hv]
      exact Nat.sub_le_sub_left (hf.mono (Nat.sub_le_sub_left huv K)) K
    · by_cases hu : u ≤ K
      · rw [dualReaction_of_le hu, dualReaction_of_gt (not_le.mp hv)]
        exact Nat.sub_le K _
      · rw [dualReaction_of_gt (not_le.mp hu), dualReaction_of_gt (not_le.mp hv)]
  map_zero := dualReaction_zero hf.map_K
  map_a := by
    rw [dualReaction_of_le (Nat.sub_le K a), Nat.sub_sub_self ha, hf.map_a]
  map_K := dualReaction_K hf.map_zero
  lt_of_lt_a := by
    intro u hpos hlt
    rw [dualReaction_of_le (by omega)]
    have ⟨hgt, hle⟩ := hf.gt_and_le_of_a_lt_lt_K (K - u) (by omega) (by omega)
    omega
  gt_and_le_of_a_lt_lt_K := by
    intro u hgt hlt
    rw [dualReaction_of_le (le_of_lt hlt)]
    have hlt' := hf.lt_of_lt_a (K - u) (by omega) (by omega)
    omega
  ge_and_lt_of_K_lt := by
    intro u hgt
    rw [dualReaction_of_gt hgt]
    exact ⟨le_rfl, hgt⟩

/-- Duality of `rdcaMap` under reflection and state complementation on `[0, K]`. -/
theorem rdcaMap_dual_apply {δ a K : ℕ} {f : ℕ → ℕ} (hf : IsBistableReaction a K f)
    {u : ℤ → ℕ} (hu : ∀ j, u j ≤ K) (N : ℕ) (i : ℤ) :
    rdcaMap δ (dualReaction K f) (fun n ↦ K - u ((N : ℤ) - n)) i =
      K - rdcaMap δ f u ((N : ℤ) - i) := by
  rw [rdcaMap_apply, rdcaMap_apply]
  have hL : (N : ℤ) - (i - 1) = (N : ℤ) - i + 1 := by omega
  have hR : (N : ℤ) - (i + 1) = (N : ℤ) - i - 1 := by omega
  rw [hL, hR]
  have hd1 : dualReaction K f (K - u ((N : ℤ) - i + 1)) = K - f (u ((N : ℤ) - i + 1)) := by
    rw [dualReaction_of_le (Nat.sub_le K _), Nat.sub_sub_self (hu _)]
  have hd2 : dualReaction K f (K - u ((N : ℤ) - i)) = K - f (u ((N : ℤ) - i)) := by
    rw [dualReaction_of_le (Nat.sub_le K _), Nat.sub_sub_self (hu _)]
  have hd3 : dualReaction K f (K - u ((N : ℤ) - i - 1)) = K - f (u ((N : ℤ) - i - 1)) := by
    rw [dualReaction_of_le (Nat.sub_le K _), Nat.sub_sub_self (hu _)]
  rw [hd1, hd2, hd3, localDiffusion_sub_compl (hf.le_K_of_le (hu _)) (hf.le_K_of_le (hu _))
    (hf.le_K_of_le (hu _)), localDiffusion_comm]

/-- Maximal (Heaviside-like) bistable reaction `f^{a,K}_{\mathrm{max}}`: `0` below `a`, `a` at `a`,
and `K` above `a`. -/
def maximalReaction (a K : ℕ) (u : ℕ) : ℕ :=
  if u < a then 0 else if u = a then a else K

/-- Definitional expansion of `maximalReaction`. -/
theorem maximalReaction_def (a K u : ℕ) :
    maximalReaction a K u = if u < a then 0 else if u = a then a else K :=
  rfl

/-- Evaluation of `maximalReaction a K u` for `u < a`. -/
theorem maximalReaction_of_lt {a K u : ℕ} (h : u < a) :
    maximalReaction a K u = 0 :=
  ite_eq_left h

/-- Evaluation of `maximalReaction a K a`. -/
theorem maximalReaction_self (a K : ℕ) : maximalReaction a K a = a := by
  rw [maximalReaction_def, ite_eq_right (lt_irrefl a), ite_eq_left rfl]

/-- Evaluation of `maximalReaction a K u` for `a < u`. -/
theorem maximalReaction_of_gt {a K u : ℕ} (h : a < u) :
    maximalReaction a K u = K := by
  rw [maximalReaction_def, ite_eq_right (not_lt_of_gt h), ite_eq_right (ne_of_gt h)]

/-- `maximalReaction a K` is a bistable reaction whenever `0 < a < K`. -/
theorem isBistableReaction_maximalReaction {a K : ℕ} (ha : 0 < a) (haK : a < K) :
    IsBistableReaction a K (maximalReaction a K) where
  mono := by
    intro u v huv
    rcases lt_trichotomy u a with hu | rfl | hu
    · rw [maximalReaction_of_lt hu]
      exact Nat.zero_le _
    · rw [maximalReaction_self]
      rcases eq_or_lt_of_le huv with rfl | hv
      · rw [maximalReaction_self]
      · rw [maximalReaction_of_gt hv]
        exact le_of_lt haK
    · rw [maximalReaction_of_gt hu, maximalReaction_of_gt (lt_of_lt_of_le hu huv)]
  map_zero := maximalReaction_of_lt ha
  map_a := maximalReaction_self a K
  map_K := maximalReaction_of_gt haK
  lt_of_lt_a := by
    intro u hpos hlt
    rw [maximalReaction_of_lt hlt]
    exact hpos
  gt_and_le_of_a_lt_lt_K := by
    intro u hgt hlt
    rw [maximalReaction_of_gt hgt]
    exact ⟨hlt, le_rfl⟩
  ge_and_lt_of_K_lt := by
    intro u hgt
    rw [maximalReaction_of_gt (lt_trans haK hgt)]
    exact ⟨le_rfl, hgt⟩

/-- On `[0, K]`, the complement-dual of `maximalReaction a K` is `maximalReaction (K - a) K`. -/
theorem dualReaction_maximalReaction_of_le {a K u : ℕ} (ha : a ≤ K) (hu : u ≤ K) :
    dualReaction K (maximalReaction a K) u = maximalReaction (K - a) K u := by
  rw [dualReaction_of_le hu]
  rcases lt_trichotomy u (K - a) with hlt | heq | hgt
  · rw [maximalReaction_of_lt hlt, maximalReaction_of_gt (by omega), Nat.sub_self]
  · subst heq
    rw [maximalReaction_self, Nat.sub_sub_self ha, maximalReaction_self]
  · rw [maximalReaction_of_gt hgt, maximalReaction_of_lt (by omega), Nat.sub_zero]

end DualAndMaximalReaction

/-! ### Wave profiles, cores, traveling waves, and higher-order waves -/

section WaveProfiles

/-- Monotone discrete wave profile `w : ℤ → ℕ` connecting `0` (for `n ≤ 0`) to `K` (for `n ≥ N`)
with strictly interior core values `0 < w n < K` on `(0, N) ∩ ℤ`. -/
structure IsWaveProfile (K N : ℕ) (w : ℤ → ℕ) : Prop where
  /-- The profile transition length `N` is positive. -/
  pos_len : 0 < N
  /-- The profile is nondecreasing. -/
  mono : Monotone w
  /-- Left plateau: `w n = 0` for all `n ≤ 0`. -/
  eq_zero_of_le_zero : ∀ n : ℤ, n ≤ 0 → w n = 0
  /-- Right plateau: `w n = K` for all `n ≥ N`. -/
  eq_K_of_ge_N : ∀ n : ℤ, (N : ℤ) ≤ n → w n = K
  /-- Strict core bounds: `0 < w n < K` for `0 < n < N`. -/
  core_bounds : ∀ n : ℤ, 0 < n → n < (N : ℤ) → 0 < w n ∧ w n < K

/-- Characterization of `IsWaveProfile K N w` as a conjunction of its fields. -/
theorem isWaveProfile_iff {K N : ℕ} {w : ℤ → ℕ} :
    IsWaveProfile K N w ↔
      0 < N ∧ Monotone w ∧ (∀ n : ℤ, n ≤ 0 → w n = 0) ∧
        (∀ n : ℤ, (N : ℤ) ≤ n → w n = K) ∧
        (∀ n : ℤ, 0 < n → n < (N : ℤ) → 0 < w n ∧ w n < K) :=
  ⟨fun h ↦ ⟨h.pos_len, h.mono, h.eq_zero_of_le_zero, h.eq_K_of_ge_N, h.core_bounds⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Every value of a wave profile connecting `0` to `K` is bounded above by `K`. -/
theorem IsWaveProfile.le_K {K N : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile K N w) (n : ℤ) :
    w n ≤ K := by
  by_cases h : (N : ℤ) ≤ n
  · rw [hw.eq_K_of_ge_N n h]
  · calc
      w n ≤ w (N : ℤ) := hw.mono (le_of_not_ge h)
      _ = K := hw.eq_K_of_ge_N (N : ℤ) le_rfl

/-- A wave profile vanishes at `0`. -/
theorem IsWaveProfile.map_zero {K N : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile K N w) : w 0 = 0 :=
  hw.eq_zero_of_le_zero 0 le_rfl

/-- A wave profile takes value `K` at `N`. -/
theorem IsWaveProfile.map_N {K N : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile K N w) :
    w (N : ℤ) = K :=
  hw.eq_K_of_ge_N (N : ℤ) le_rfl

/-- Every core value `w n` (`0 < n < N`) of a wave profile is positive. -/
theorem IsWaveProfile.core_pos {K N : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile K N w)
    {n : ℤ} (h0 : 0 < n) (hN : n < (N : ℤ)) : 0 < w n :=
  (hw.core_bounds n h0 hN).1

/-- Every core value `w n` (`0 < n < N`) of a wave profile is strictly below `K`. -/
theorem IsWaveProfile.core_lt_K {K N : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile K N w)
    {n : ℤ} (h0 : 0 < n) (hN : n < (N : ℤ)) : w n < K :=
  (hw.core_bounds n h0 hN).2

/-- Reflected complement profile `n ↦ K - w (N - n)` of a wave profile `w`. -/
theorem IsWaveProfile.dual {K N : ℕ} {w : ℤ → ℕ} (hw : IsWaveProfile K N w) :
    IsWaveProfile K N (fun n ↦ K - w ((N : ℤ) - n)) where
  pos_len := hw.pos_len
  mono := fun _ _ hmn ↦ Nat.sub_le_sub_left (hw.mono (by omega)) K
  eq_zero_of_le_zero := fun n hn ↦ by
    rw [hw.eq_K_of_ge_N ((N : ℤ) - n) (by omega), Nat.sub_self]
  eq_K_of_ge_N := fun n hn ↦ by
    rw [hw.eq_zero_of_le_zero ((N : ℤ) - n) (by omega), Nat.sub_zero]
  core_bounds := fun n h0 hN ↦ by
    have ⟨hpos, hlt⟩ := hw.core_bounds ((N : ℤ) - n) (by omega) (by omega)
    omega

/-- The wave core `w^{\mathcal{C}} = (w_1, \ldots, w_{N-1})` of a profile `w`. -/
def waveCore (N : ℕ) (w : ℤ → ℕ) (i : Fin (N - 1)) : ℕ :=
  w ((i.1 : ℤ) + 1)

/-- Definitional expansion of `waveCore`. -/
theorem waveCore_def (N : ℕ) (w : ℤ → ℕ) :
    waveCore N w = fun i : Fin (N - 1) ↦ w ((i.1 : ℤ) + 1) :=
  rfl

/-- Pointwise evaluation of `waveCore N w` at `i : Fin (N - 1)`. -/
@[simp, grind =]
theorem waveCore_apply (N : ℕ) (w : ℤ → ℕ) (i : Fin (N - 1)) :
    waveCore N w i = w ((i.1 : ℤ) + 1) :=
  rfl

/-- The wave core length `N - 1` associated to transition index `N`. -/
def waveCoreLength (N : ℕ) : ℕ :=
  N - 1

/-- Definitional expansion of `waveCoreLength`. -/
theorem waveCoreLength_def (N : ℕ) : waveCoreLength N = N - 1 :=
  rfl

/-- Build a wave profile `ℤ → ℕ` from a capacity `K` and finite core list `core : List ℕ`,
returning `0` on `n ≤ 0`, `core.getD (n.toNat - 1) K` on `1 ≤ n ≤ core.length`, and `K` on
`n > core.length`. -/
def mkCoreProfile (K : ℕ) (core : List ℕ) (n : ℤ) : ℕ :=
  if n ≤ 0 then 0 else if n ≤ (core.length : ℤ) then core.getD (n.toNat - 1) K else K

/-- Definitional expansion of `mkCoreProfile`. -/
theorem mkCoreProfile_def (K : ℕ) (core : List ℕ) (n : ℤ) :
    mkCoreProfile K core n =
      if n ≤ 0 then 0 else if n ≤ (core.length : ℤ) then core.getD (n.toNat - 1) K else K :=
  rfl

/-- Evaluation of `mkCoreProfile K core` on the left plateau `n ≤ 0`. -/
theorem mkCoreProfile_of_le_zero {K : ℕ} {core : List ℕ} {n : ℤ} (hn : n ≤ 0) :
    mkCoreProfile K core n = 0 :=
  ite_eq_left hn

/-- Evaluation of `mkCoreProfile K core` on the right plateau `core.length < n`. -/
theorem mkCoreProfile_of_gt {K : ℕ} {core : List ℕ} {n : ℤ} (hn : (core.length : ℤ) < n) :
    mkCoreProfile K core n = K := by
  rw [mkCoreProfile_def, ite_eq_right (by omega), ite_eq_right (not_le.mpr hn)]

/-- Evaluation of `mkCoreProfile K core` inside the core `0 < n ≤ core.length`. -/
theorem mkCoreProfile_core {K : ℕ} {core : List ℕ} {n : ℤ} (h0 : 0 < n)
    (hn : n ≤ (core.length : ℤ)) :
    mkCoreProfile K core n = core.getD (n.toNat - 1) K := by
  rw [mkCoreProfile_def, ite_eq_right (not_le.mpr h0), ite_eq_left hn]

private lemma list_getD_eq_getElem {l : List ℕ} {i d : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- Evaluation of `mkCoreProfile K core` at a core index `(i : ℤ) + 1` with `i < core.length`. -/
theorem mkCoreProfile_core_succ {K : ℕ} {core : List ℕ} {i : ℕ} (hi : i < core.length) :
    mkCoreProfile K core ((i : ℤ) + 1) = core[i] := by
  rw [mkCoreProfile_core (by omega) (by omega)]
  have hidx : ((i : ℤ) + 1).toNat - 1 = i := by omega
  rw [hidx, list_getD_eq_getElem hi]

/-- A nondecreasing list `core` with entries strictly in `(0, K)` yields a valid wave profile of
length `core.length + 1`. -/
theorem isWaveProfile_mkCoreProfile {K : ℕ} {core : List ℕ}
    (hpair : core.Pairwise (· ≤ ·)) (hbounds : ∀ x ∈ core, 0 < x ∧ x < K) :
    IsWaveProfile K (core.length + 1) (mkCoreProfile K core) where
  pos_len := Nat.succ_pos _
  mono := by
    intro m n hmn
    by_cases hm0 : m ≤ 0
    · rw [mkCoreProfile_of_le_zero hm0]
      exact Nat.zero_le _
    · have hm_pos : 0 < m := not_le.mp hm0
      by_cases hmL : m ≤ (core.length : ℤ)
      · rw [mkCoreProfile_core hm_pos hmL]
        have hm_idx : m.toNat - 1 < core.length := by omega
        rw [list_getD_eq_getElem hm_idx]
        by_cases hnL : n ≤ (core.length : ℤ)
        · rw [mkCoreProfile_core (lt_of_lt_of_le hm_pos hmn) hnL]
          have hn_idx : n.toNat - 1 < core.length := by omega
          rw [list_getD_eq_getElem hn_idx]
          rcases eq_or_lt_of_le (show m.toNat - 1 ≤ n.toNat - 1 by omega) with heq | hlt
          · simp [heq]
          · exact List.pairwise_iff_getElem.mp hpair (m.toNat - 1) (n.toNat - 1)
              hm_idx hn_idx hlt
        · rw [mkCoreProfile_of_gt (not_le.mp hnL)]
          exact le_of_lt (hbounds _ (List.getElem_mem hm_idx)).2
      · rw [mkCoreProfile_of_gt (not_le.mp hmL),
          mkCoreProfile_of_gt (lt_of_lt_of_le (not_le.mp hmL) hmn)]
  eq_zero_of_le_zero := fun _ hn ↦ mkCoreProfile_of_le_zero hn
  eq_K_of_ge_N := fun _ hn ↦ mkCoreProfile_of_gt (by omega)
  core_bounds := fun n h0 hN ↦ by
    have hnL : n ≤ (core.length : ℤ) := by omega
    rw [mkCoreProfile_core h0 hnL]
    have hidx : n.toNat - 1 < core.length := by omega
    rw [list_getD_eq_getElem hidx]
    exact hbounds _ (List.getElem_mem hidx)

end WaveProfiles

section TravelingWaves

/-- Traveling wave equation `F(w)_n = w_{n - c}` for all `n ∈ ℤ`. -/
def IsWaveEquation (δ : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) : Prop :=
  ∀ n : ℤ, rdcaMap δ f w n = w (n - c)

/-- Definitional expansion of `IsWaveEquation`. -/
theorem isWaveEquation_def (δ : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsWaveEquation δ f c w ↔ ∀ n : ℤ, rdcaMap δ f w n = w (n - c) :=
  Iff.rfl

/-- Shift-operator formulation `F(w) = σ^{-c}(w)` of the traveling wave equation. -/
theorem isWaveEquation_iff_shift (δ : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsWaveEquation δ f c w ↔ rdcaMap δ f w = (Dynamics.twoSidedShift ℕ ^ (-c)) w := by
  constructor
  · intro h
    funext n
    rw [h n, Dynamics.twoSidedShift_zpow_apply, sub_eq_add_neg]
  · intro h n
    have hn := congrFun h n
    rw [Dynamics.twoSidedShift_zpow_apply, ← sub_eq_add_neg] at hn
    exact hn

/-- Explicit recurrence formulation of the traveling wave equation in terms of `f` and `diffFlux`.
-/
theorem isWaveEquation_iff_recurrence (δ : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsWaveEquation δ f c w ↔
      ∀ n : ℤ, (w (n - c) : ℤ) =
        (f (w n) : ℤ) + diffFlux δ (f (w (n - 1))) (f (w n)) +
          diffFlux δ (f (w (n + 1))) (f (w n)) := by
  constructor
  · intro h n
    rw [← coe_rdcaMap_apply, h n]
  · intro h n
    apply Nat.cast_injective (R := ℤ)
    rw [coe_rdcaMap_apply, ← h n]

/-- Equivalence of `IsWaveEquation` with the full time-evolution ansatz
`F^[t](w)_n = w_{n - c * t}` for all `t : ℕ` and `n : ℤ`. -/
theorem isWaveEquation_iff_ansatz (δ : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsWaveEquation δ f c w ↔
      ∀ t : ℕ, ∀ n : ℤ, (rdcaMap δ f)^[t] w n = w (n - c * (t : ℤ)) := by
  constructor
  · intro hw t
    have hshift := (isWaveEquation_iff_shift δ f c w).mp hw
    induction t with
    | zero =>
      intro n
      simp
    | succ t ih =>
      intro n
      calc
        (rdcaMap δ f)^[t + 1] w n
            = (rdcaMap δ f)^[t] (rdcaMap δ f w) n := by rw [Function.iterate_succ_apply]
        _ = (rdcaMap δ f)^[t] ((Dynamics.twoSidedShift ℕ ^ (-c)) w) n := by rw [hshift]
        _ = ((Dynamics.twoSidedShift ℕ ^ (-c)) ((rdcaMap δ f)^[t] w)) n := by
              rw [rdcaMap_iterate_twoSidedShift_zpow]
        _ = (rdcaMap δ f)^[t] w (n + -c) := Dynamics.twoSidedShift_zpow_apply _ _ _
        _ = w (n + -c - c * (t : ℤ)) := ih (n + -c)
        _ = w (n - c * ((t + 1 : ℕ) : ℤ)) := by
              congr 1
              push_cast
              ring
  · intro h n
    have h1 := h 1 n
    simpa using h1

/-- A traveling wave of speed `c` and length `N` is a wave profile satisfying the wave equation. -/
def IsTravelingWave (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) : Prop :=
  IsWaveProfile K N w ∧ IsWaveEquation δ f c w

/-- Definitional expansion of `IsTravelingWave`. -/
theorem isTravelingWave_def (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsTravelingWave δ K N f c w ↔ IsWaveProfile K N w ∧ IsWaveEquation δ f c w :=
  Iff.rfl

/-- Unfolding characterization of `IsTravelingWave`. -/
theorem isTravelingWave_iff (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsTravelingWave δ K N f c w ↔ IsWaveProfile K N w ∧ IsWaveEquation δ f c w :=
  Iff.rfl

/-- A left traveling wave is a traveling wave with negative speed `c < 0`. -/
def IsLeftTravelingWave (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) : Prop :=
  IsTravelingWave δ K N f c w ∧ c < 0

/-- Definitional expansion of `IsLeftTravelingWave`. -/
theorem isLeftTravelingWave_def (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsLeftTravelingWave δ K N f c w ↔ IsTravelingWave δ K N f c w ∧ c < 0 :=
  Iff.rfl

/-- Unfolding characterization of `IsLeftTravelingWave`. -/
theorem isLeftTravelingWave_iff (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsLeftTravelingWave δ K N f c w ↔ IsTravelingWave δ K N f c w ∧ c < 0 :=
  Iff.rfl

/-- A right traveling wave is a traveling wave with positive speed `c > 0`. -/
def IsRightTravelingWave (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) : Prop :=
  IsTravelingWave δ K N f c w ∧ 0 < c

/-- Definitional expansion of `IsRightTravelingWave`. -/
theorem isRightTravelingWave_def (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsRightTravelingWave δ K N f c w ↔ IsTravelingWave δ K N f c w ∧ 0 < c :=
  Iff.rfl

/-- Unfolding characterization of `IsRightTravelingWave`. -/
theorem isRightTravelingWave_iff (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsRightTravelingWave δ K N f c w ↔ IsTravelingWave δ K N f c w ∧ 0 < c :=
  Iff.rfl

/-- A pinned traveling wave is a traveling wave with speed `c = 0`. -/
def IsPinnedWave (δ K N : ℕ) (f : ℕ → ℕ) (w : ℤ → ℕ) : Prop :=
  IsTravelingWave δ K N f 0 w

/-- Definitional expansion of `IsPinnedWave`. -/
theorem isPinnedWave_def (δ K N : ℕ) (f : ℕ → ℕ) (w : ℤ → ℕ) :
    IsPinnedWave δ K N f w ↔ IsTravelingWave δ K N f 0 w :=
  Iff.rfl

/-- Unfolding characterization of `IsPinnedWave`. -/
theorem isPinnedWave_iff (δ K N : ℕ) (f : ℕ → ℕ) (w : ℤ → ℕ) :
    IsPinnedWave δ K N f w ↔ IsTravelingWave δ K N f 0 w :=
  Iff.rfl

/-- A moving traveling wave is either a left (`c < 0`) or a right (`c > 0`) traveling wave. -/
def IsMovingTravelingWave (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) : Prop :=
  IsLeftTravelingWave δ K N f c w ∨ IsRightTravelingWave δ K N f c w

/-- Definitional expansion of `IsMovingTravelingWave`. -/
theorem isMovingTravelingWave_def (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsMovingTravelingWave δ K N f c w ↔
      IsLeftTravelingWave δ K N f c w ∨ IsRightTravelingWave δ K N f c w :=
  Iff.rfl

/-- A moving traveling wave is equivalently a traveling wave with nonzero speed `c ≠ 0`. -/
theorem isMovingTravelingWave_iff (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsMovingTravelingWave δ K N f c w ↔ IsTravelingWave δ K N f c w ∧ c ≠ 0 := by
  constructor
  · rintro (⟨hw, hlt⟩ | ⟨hw, hgt⟩)
    · exact ⟨hw, ne_of_lt hlt⟩
    · exact ⟨hw, ne_of_gt hgt⟩
  · rintro ⟨hw, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hw, hlt⟩
    · exact Or.inr ⟨hw, hgt⟩

/-- Every traveling wave of a bistable RDCA with `0 < δ`, `2 ≤ a`, and `a + 2 ≤ K` has nontrivial
core, i.e., `2 ≤ N`. -/
theorem IsTravelingWave.two_le_N {δ a K N : ℕ} {f : ℕ → ℕ} {c : ℤ} {w : ℤ → ℕ}
    (hw : IsTravelingWave δ K N f c w) (hδ : 0 < δ) (ha : 2 ≤ a) (haK : a + 2 ≤ K)
    (hf : IsBistableReaction a K f) : 2 ≤ N := by
  by_contra hlt
  have hN : N = 1 := by
    have hpos := hw.1.pos_len
    omega
  have hm1 : w (-1) = 0 := hw.1.eq_zero_of_le_zero (-1) (by omega)
  have h0 : w 0 = 0 := hw.1.map_zero
  have h1 : w 1 = K := hw.1.eq_K_of_ge_N 1 (by omega)
  have heq : (w (0 - c) : ℤ) = ((min δ (K / 2) : ℕ) : ℤ) := by
    have hstep := hw.2 0
    have hcoe := coe_rdcaMap_apply δ f w 0
    rw [hstep] at hcoe
    have hz1 : (0 : ℤ) - 1 = -1 := by omega
    have hz2 : (0 : ℤ) + 1 = 1 := by omega
    rw [hz1, hz2, hm1, h0, h1, hf.map_zero, hf.map_K, diffFlux_self, diffFlux_zero_right] at hcoe
    omega
  have hval : w (0 - c) = min δ (K / 2) := Int.ofNat.inj heq
  have hpos : 0 < w (0 - c) := by
    rw [hval]
    exact lt_min hδ (by omega)
  have hltK : w (0 - c) < K := by
    rw [hval]
    exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  by_cases hc : 0 - c ≤ 0
  · have hzero := hw.1.eq_zero_of_le_zero (0 - c) hc
    omega
  · have hK := hw.1.eq_K_of_ge_N (0 - c) (by omega)
    omega

end TravelingWaves

section HigherOrderWaves

/-- Higher-order `(c, m)`-traveling wave: a wave profile `w` with positive period `m > 0`
satisfying `F^[m](w)_n = w_{n - c}` for all `n ∈ ℤ`. -/
def IsHigherOrderWave (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (m : ℕ) (w : ℤ → ℕ) : Prop :=
  0 < m ∧ IsWaveProfile K N w ∧ ∀ n : ℤ, (rdcaMap δ f)^[m] w n = w (n - c)

/-- Definitional expansion of `IsHigherOrderWave`. -/
theorem isHigherOrderWave_def (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (m : ℕ) (w : ℤ → ℕ) :
    IsHigherOrderWave δ K N f c m w ↔
      0 < m ∧ IsWaveProfile K N w ∧ ∀ n : ℤ, (rdcaMap δ f)^[m] w n = w (n - c) :=
  Iff.rfl

/-- Shift-operator formulation of `IsHigherOrderWave`: `F^[m](w) = σ^{-c}(w)`. -/
theorem isHigherOrderWave_iff_shift (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (m : ℕ) (w : ℤ → ℕ) :
    IsHigherOrderWave δ K N f c m w ↔
      0 < m ∧ IsWaveProfile K N w ∧
        (rdcaMap δ f)^[m] w = (Dynamics.twoSidedShift ℕ ^ (-c)) w := by
  constructor
  · rintro ⟨hm, hprof, heq⟩
    refine ⟨hm, hprof, funext fun n ↦ ?_⟩
    rw [heq n, Dynamics.twoSidedShift_zpow_apply, sub_eq_add_neg]
  · rintro ⟨hm, hprof, hshift⟩
    refine ⟨hm, hprof, fun n ↦ ?_⟩
    have hn := congrFun hshift n
    rw [Dynamics.twoSidedShift_zpow_apply, ← sub_eq_add_neg] at hn
    exact hn

/-- After `t` full periods of length `m`, a higher-order `(c, m)`-traveling wave repeats its
profile shifted by `c * t`. -/
theorem isHigherOrderWave_iterate {δ K N : ℕ} {f : ℕ → ℕ} {c : ℤ} {m : ℕ} {w : ℤ → ℕ}
    (hw : IsHigherOrderWave δ K N f c m w) (t : ℕ) (n : ℤ) :
    (rdcaMap δ f)^[m * t] w n = w (n - c * (t : ℤ)) := by
  have hshift := ((isHigherOrderWave_iff_shift δ K N f c m w).mp hw).2.2
  induction t generalizing n with
  | zero =>
    simp
  | succ t ih =>
    have hmul : m * (t + 1) = m * t + m := by ring
    calc
      (rdcaMap δ f)^[m * (t + 1)] w n
          = (rdcaMap δ f)^[m * t] ((rdcaMap δ f)^[m] w) n := by
              rw [hmul, Function.iterate_add_apply]
      _ = (rdcaMap δ f)^[m * t] ((Dynamics.twoSidedShift ℕ ^ (-c)) w) n := by rw [hshift]
      _ = ((Dynamics.twoSidedShift ℕ ^ (-c)) ((rdcaMap δ f)^[m * t] w)) n := by
            rw [rdcaMap_iterate_twoSidedShift_zpow]
      _ = (rdcaMap δ f)^[m * t] w (n + -c) := Dynamics.twoSidedShift_zpow_apply _ _ _
      _ = w (n + -c - c * (t : ℤ)) := ih (n + -c)
      _ = w (n - c * ((t + 1 : ℕ) : ℤ)) := by
            congr 1
            push_cast
            ring

/-- A higher-order `(c, 1)`-traveling wave is equivalent to an ordinary traveling wave of speed `c`.
-/
theorem isHigherOrderWave_one_iff (δ K N : ℕ) (f : ℕ → ℕ) (c : ℤ) (w : ℤ → ℕ) :
    IsHigherOrderWave δ K N f c 1 w ↔ IsTravelingWave δ K N f c w := by
  simp only [isHigherOrderWave_def, isTravelingWave_def, isWaveEquation_def, Function.iterate_one]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨Nat.one_pos, h1, h2⟩⟩

/-- Average wave speed `γ = c / m` of a higher-order `(c, m)`-traveling wave. -/
def higherOrderSpeed (c : ℤ) (m : ℕ) : ℚ :=
  (c : ℚ) / (m : ℚ)

/-- Definitional expansion of `higherOrderSpeed`. -/
theorem higherOrderSpeed_def (c : ℤ) (m : ℕ) :
    higherOrderSpeed c m = (c : ℚ) / (m : ℚ) :=
  rfl

end HigherOrderWaves

end Papers.arxiv_2412_17441
