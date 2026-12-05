module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power Sumsets and Exponential Density

This module formalizes the $k$-th power sumset $\mathscr{B}_k(\mathscr{A})$ and the exponential
density $\delta(\mathscr{A})$ introduced in Section 1 of Jörg Brüdern and Simon L. Rydin Myerson,
*"Expander estimates for cubes"* (`arXiv:2409.16795`), together with lower-frequency,
upper-envelope, trivial sumset upper-bound, and benchmark evaluations.

## Main declarations

- `Papers.«arxiv-2409.16795».powerSumset`: the $k$-th power sumset
  $\{x^k + a : x \ge 1,\, a \in \mathscr{A}\}$.
- `Papers.«arxiv-2409.16795».countUpTo`: positive counting function $\#(\mathscr{A} \cap [1, N])$.
- `Papers.«arxiv-2409.16795».expDensity`: exponential density $\delta(\mathscr{A})$.
- `Papers.«arxiv-2409.16795».frequently_countUpTo_ge_rpow_of_lt`,
  `Papers.«arxiv-2409.16795».eventually_countUpTo_le_rpow_of_pos`,
  `Papers.«arxiv-2409.16795».le_expDensity_of_frequently`: asymptotic characterizations of
  exponential density.
- `Papers.«arxiv-2409.16795».expDensity_powerSumset_le`: trivial upper bound
  $\delta(\mathscr{B}_k(\mathscr{A})) \le \delta(\mathscr{A}) + 1/k$.
- `Papers.«arxiv-2409.16795».expDensity_empty`, `Papers.«arxiv-2409.16795».expDensity_Ici_one`:
  non-vacuity benchmark evaluations.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\label{11}`, lines 226–252,
  1075–1081): `powerSumset`, `countUpTo`, `expDensity`, `frequently_countUpTo_ge_rpow_of_lt`,
  `eventually_countUpTo_le_rpow_of_pos`, `expDensity_powerSumset_le`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open Filter
open scoped ENNReal

/-- The $k$-th power sumset
$\mathscr{B}_k(\mathscr{A}) = \{x^k + a : x \ge 1,\, a \in \mathscr{A}\}$
associated to a subset $\mathscr{A} \subseteq \mathbb{N}$ with positive $k$-th power summands
$x \ge 1$ (`\eqref{11}`). -/
def powerSumset (k : ℕ) (A : Set ℕ) : Set ℕ :=
  {n : ℕ | ∃ x ≥ 1, ∃ a ∈ A, x ^ k + a = n}

/-- Definitional equality for `powerSumset`. -/
theorem powerSumset_def (k : ℕ) (A : Set ℕ) :
    powerSumset k A = {n : ℕ | ∃ x ≥ 1, ∃ a ∈ A, x ^ k + a = n} :=
  rfl

/-- Membership characterization for `powerSumset`. -/
@[simp, grind =]
theorem mem_powerSumset_iff {k : ℕ} {A : Set ℕ} {n : ℕ} :
    n ∈ powerSumset k A ↔ ∃ x ≥ 1, ∃ a ∈ A, x ^ k + a = n :=
  Iff.rfl

/-- Monotonicity of `powerSumset` with respect to set inclusion. -/
theorem powerSumset_mono {k : ℕ} {A₁ A₂ : Set ℕ} (h : A₁ ⊆ A₂) :
    powerSumset k A₁ ⊆ powerSumset k A₂ := by
  rintro n ⟨x, hx, a, ha, rfl⟩
  exact ⟨x, hx, a, h ha, rfl⟩

/-- Counting function $\#(\mathscr{A} \cap [1, N])$ of positive elements of $A \subseteq \mathbb{N}$
not exceeding $N$ (line 232). -/
noncomputable def countUpTo (A : Set ℕ) (N : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 N).ncard

/-- Definitional equality for `countUpTo`. -/
theorem countUpTo_def (A : Set ℕ) (N : ℕ) :
    countUpTo A N = (A ∩ Set.Icc 1 N).ncard :=
  rfl

/-- Finset-filter representation of `countUpTo` when membership in $A$ is decidable. -/
theorem countUpTo_eq_card_filter (A : Set ℕ) (N : ℕ) [DecidablePred (· ∈ A)] :
    countUpTo A N = ((Finset.Icc 1 N).filter (· ∈ A)).card := by
  rw [countUpTo_def]
  have hset : A ∩ Set.Icc 1 N = (((Finset.Icc 1 N).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_Icc,
      Set.mem_ofPred_eq]
    tauto
  rw [hset, Set.ncard_coe_finset]

/-- At $N = 0$, the positive counting function vanishes. -/
@[simp, grind =]
theorem countUpTo_zero (A : Set ℕ) : countUpTo A 0 = 0 := by
  simp [countUpTo_def]

/-- The counting function of the empty set vanishes for all $N$. -/
@[simp, grind =]
theorem countUpTo_empty (N : ℕ) : countUpTo ∅ N = 0 := by
  simp [countUpTo_def]

/-- Monotonicity of `countUpTo` in the cutoff $N$. -/
theorem countUpTo_mono {A : Set ℕ} {M N : ℕ} (h : M ≤ N) :
    countUpTo A M ≤ countUpTo A N :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right h))
    ((Set.finite_Icc 1 N).subset Set.inter_subset_right)

/-- Monotonicity of `countUpTo` with respect to set inclusion. -/
theorem countUpTo_mono_set {A₁ A₂ : Set ℕ} (h : A₁ ⊆ A₂) (N : ℕ) :
    countUpTo A₁ N ≤ countUpTo A₂ N :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
    ((Set.finite_Icc 1 N).subset Set.inter_subset_right)

/-- For every set $A \subseteq \mathbb{N}$ and every $N \in \mathbb{N}$, `countUpTo A N ≤ N`. -/
theorem countUpTo_le_self (A : Set ℕ) (N : ℕ) : countUpTo A N ≤ N := by
  classical
  rw [countUpTo_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Exponential density $\delta(\mathscr{A})$ of a subset $A \subseteq \mathbb{N}$, defined as the
supremum of $t \ge 0$ for which $\limsup_{N \to \infty} N^{-t} \#(A \cap [1, N]) > 0$ in
$\mathbb{R}_{\ge 0}^\infty$ (lines 230–234). -/
noncomputable def expDensity (A : Set ℕ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧
    0 < Filter.limsup
      (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (-t) * (countUpTo A N : ℝ)))
      Filter.atTop}

/-- Definitional equality for `expDensity`. -/
theorem expDensity_def (A : Set ℕ) :
    expDensity A =
      sSup {t : ℝ | 0 ≤ t ∧
        0 < Filter.limsup
          (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (-t) * (countUpTo A N : ℝ)))
          Filter.atTop} :=
  rfl

/-- Positivity of $\limsup_{N \to \infty} N^{-t} \#(A \cap [1, N])$ in $\mathbb{R}_{\ge 0}^\infty$
is equivalent to the existence of $c > 0$ such that $\#(A \cap [1, N]) \ge c N^t$ for infinitely
many $N$. -/
theorem pos_limsup_countUpTo_iff {A : Set ℕ} {t : ℝ} :
    0 < Filter.limsup
        (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (-t) * (countUpTo A N : ℝ)))
        Filter.atTop ↔
      ∃ c > (0 : ℝ), ∃ᶠ N : ℕ in Filter.atTop, c * (N : ℝ) ^ t ≤ (countUpTo A N : ℝ) := by
  set f : ℕ → ENNReal :=
    fun N ↦ ENNReal.ofReal ((N : ℝ) ^ (-t) * (countUpTo A N : ℝ))
  constructor
  · intro hpos
    set m : ENNReal := min (Filter.limsup f Filter.atTop) 1
    have hm_pos : 0 < m := lt_min hpos zero_lt_one
    have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hm_real_pos : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' hm_ne_top
    set c : ℝ := m.toReal / 2
    have hc_pos : 0 < c := half_pos hm_real_pos
    have hc_lt : ENNReal.ofReal c < Filter.limsup f Filter.atTop := by
      have hlt_m : ENNReal.ofReal c < ENNReal.ofReal m.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hm_real_pos).mpr (half_lt_self hm_real_pos)
      rw [ENNReal.ofReal_toReal hm_ne_top] at hlt_m
      exact hlt_m.trans_le (min_le_left _ _)
    have hfreq_enn : ∃ᶠ N : ℕ in Filter.atTop, ENNReal.ofReal c ≤ f N := by
      rw [Filter.frequently_iff]
      by_contra hnot
      push Not at hnot
      obtain ⟨s, hs, hs_lt⟩ := hnot
      have hev : ∀ᶠ N : ℕ in Filter.atTop, f N ≤ ENNReal.ofReal c :=
        Filter.mem_of_superset hs fun N hN ↦ (hs_lt N hN).le
      have hle : Filter.limsup f Filter.atTop ≤ ENNReal.ofReal c := by
        rw [Filter.limsup_eq]; exact sInf_le hev
      exact hc_lt.not_ge hle
    refine ⟨c, hc_pos, (hfreq_enn.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
    rintro N ⟨hN_enn, hN1⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hle_real : c ≤ (N : ℝ) ^ (-t) * (countUpTo A N : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hN_enn
    calc c * (N : ℝ) ^ t
        ≤ ((N : ℝ) ^ (-t) * (countUpTo A N : ℝ)) * (N : ℝ) ^ t :=
          mul_le_mul_of_nonneg_right hle_real (by positivity)
      _ = ((N : ℝ) ^ (-t) * (N : ℝ) ^ t) * (countUpTo A N : ℝ) := by ring
      _ = (countUpTo A N : ℝ) := by
          rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  · rintro ⟨c, hc_pos, hfreq⟩
    have hfreq_enn : ∃ᶠ N : ℕ in Filter.atTop, ENNReal.ofReal c ≤ f N := by
      refine (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_
      rintro N ⟨hN, hN1⟩
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hle : c ≤ (N : ℝ) ^ (-t) * (countUpTo A N : ℝ) := by
        calc c = (c * (N : ℝ) ^ t) * (N : ℝ) ^ (-t) := by
              rw [mul_assoc, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, mul_one]
          _ ≤ (countUpTo A N : ℝ) * (N : ℝ) ^ (-t) :=
              mul_le_mul_of_nonneg_right hN (by positivity)
          _ = (N : ℝ) ^ (-t) * (countUpTo A N : ℝ) := mul_comm _ _
      exact ENNReal.ofReal_le_ofReal hle
    refine (ENNReal.ofReal_pos.mpr hc_pos).trans_le ?_
    rw [Filter.limsup_eq]
    refine le_sInf fun a ha ↦ ?_
    by_contra hlt
    push Not at hlt
    have hev_lt : ∀ᶠ N : ℕ in Filter.atTop, f N < ENNReal.ofReal c :=
      ha.mono fun N hN ↦ hN.trans_lt hlt
    exact hfreq_enn (hev_lt.mono fun _ h ↦ h.not_ge)

private lemma expDensitySet_le_one {A : Set ℕ} {t : ℝ}
    (ht : t ∈ {t : ℝ | 0 ≤ t ∧
      0 < Filter.limsup
        (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (-t) * (countUpTo A N : ℝ)))
        Filter.atTop}) :
    t ≤ 1 := by
  by_contra ht1
  push Not at ht1
  rcases pos_limsup_countUpTo_iff.mp ht.2 with ⟨c, hc_pos, hfreq⟩
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (t - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ht1)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N ∧ c⁻¹ < (N : ℝ) ^ (t - 1) :=
    (Filter.eventually_ge_atTop 1).and (hlim.eventually_gt_atTop c⁻¹)
  rcases (hfreq.and_eventually hev).exists with ⟨N, hN_ge, hN1, hN_gt⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hcount_le : (countUpTo A N : ℝ) ≤ N := by exact_mod_cast countUpTo_le_self A N
  have hgt_N : (N : ℝ) < c * (N : ℝ) ^ t := by
    have hmul : c * c⁻¹ < c * (N : ℝ) ^ (t - 1) := mul_lt_mul_of_pos_left hN_gt hc_pos
    rw [mul_inv_cancel₀ hc_pos.ne'] at hmul
    calc (N : ℝ) = 1 * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one, one_mul]
      _ < (c * (N : ℝ) ^ (t - 1)) * (N : ℝ) ^ (1 : ℝ) :=
          mul_lt_mul_of_pos_right hmul (by positivity)
      _ = c * ((N : ℝ) ^ (t - 1) * (N : ℝ) ^ (1 : ℝ)) := by ring
      _ = c * (N : ℝ) ^ t := by rw [← Real.rpow_add hN_pos, sub_add_cancel]
  linarith

/-- If $t \ge 0$, $c > 0$, and $\#(A \cap [1, N]) \ge c N^t$ for infinitely many $N$, then
$t \le \delta(A)$. -/
theorem le_expDensity_of_frequently {A : Set ℕ} {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop, c * (N : ℝ) ^ t ≤ (countUpTo A N : ℝ)) :
    t ≤ expDensity A :=
  le_csSup ⟨1, fun _ h ↦ expDensitySet_le_one h⟩ ⟨ht, pos_limsup_countUpTo_iff.mpr ⟨c, hc, hfreq⟩⟩

/-- The exponential density of every set $A \subseteq \mathbb{N}$ is nonnegative. -/
theorem expDensity_nonneg (A : Set ℕ) : 0 ≤ expDensity A := by
  rw [expDensity_def]
  exact Real.sSup_nonneg fun _ ht ↦ ht.1

/-- The exponential density of every set $A \subseteq \mathbb{N}$ is at most $1$. -/
theorem expDensity_le_one (A : Set ℕ) : expDensity A ≤ 1 := by
  rw [expDensity_def]
  set S := {t : ℝ | 0 ≤ t ∧
    0 < Filter.limsup
      (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (-t) * (countUpTo A N : ℝ)))
      Filter.atTop}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]; exact zero_le_one
  · exact csSup_le hS fun _ ht ↦ expDensitySet_le_one ht

/-- If $0 < \delta' < \delta(A)$, then $\#(A \cap [1, N]) \ge N^{\delta'}$ for infinitely many
$N \in \mathbb{N}$. -/
theorem frequently_countUpTo_ge_rpow_of_lt {A : Set ℕ} {δ' : ℝ}
    (hδ'_pos : 0 < δ') (hδ'_lt : δ' < expDensity A) :
    ∃ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ δ' ≤ (countUpTo A N : ℝ) := by
  rw [expDensity_def] at hδ'_lt
  obtain ⟨t, ht, ht_gt⟩ := exists_lt_of_lt_csSup
    (by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Real.sSup_empty] at hδ'_lt
      linarith)
    hδ'_lt
  rcases pos_limsup_countUpTo_iff.mp ht.2 with ⟨c, hc_pos, hfreq⟩
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (t - δ')) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ht_gt)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N ∧ c⁻¹ ≤ (N : ℝ) ^ (t - δ') :=
    (Filter.eventually_ge_atTop 1).and (hlim.eventually_ge_atTop c⁻¹)
  refine (hfreq.and_eventually hev).mono ?_
  rintro N ⟨hN_ge, hN1, hN_pow⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hmul : 1 ≤ c * (N : ℝ) ^ (t - δ') := by
    have := mul_le_mul_of_nonneg_left hN_pow hc_pos.le
    rwa [mul_inv_cancel₀ hc_pos.ne'] at this
  calc (N : ℝ) ^ δ' = 1 * (N : ℝ) ^ δ' := (one_mul _).symm
    _ ≤ (c * (N : ℝ) ^ (t - δ')) * (N : ℝ) ^ δ' :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = c * ((N : ℝ) ^ (t - δ') * (N : ℝ) ^ δ') := by ring
    _ = c * (N : ℝ) ^ t := by rw [← Real.rpow_add hN_pos, sub_add_cancel]
    _ ≤ (countUpTo A N : ℝ) := hN_ge

/-- For every $\varepsilon > 0$, eventually $\#(A \cap [1, N]) \le N^{\delta(A) + \varepsilon}$. -/
theorem eventually_countUpTo_le_rpow_of_pos {A : Set ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (countUpTo A N : ℝ) ≤ (N : ℝ) ^ (expDensity A + ε) := by
  set t : ℝ := expDensity A + ε
  have ht_pos : 0 < t := add_pos_of_nonneg_of_pos (expDensity_nonneg A) hε
  have hnot_lim : ¬ (0 < Filter.limsup
      (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (-t) * (countUpTo A N : ℝ)))
      Filter.atTop) := by
    intro hpos
    have hle : t ≤ expDensity A :=
      le_csSup ⟨1, fun _ h ↦ expDensitySet_le_one h⟩ ⟨ht_pos.le, hpos⟩
    linarith
  have hnot_freq : ¬ (∃ᶠ N : ℕ in Filter.atTop, (1 : ℝ) * (N : ℝ) ^ t ≤ (countUpTo A N : ℝ)) :=
    fun hfreq ↦ hnot_lim (pos_limsup_countUpTo_iff.mpr ⟨1, zero_lt_one, hfreq⟩)
  rw [Filter.not_frequently] at hnot_freq
  exact hnot_freq.mono fun N hN ↦ by linarith

/-- Trivial upper bound $\delta(\mathscr{B}_k(\mathscr{A})) \le \delta(\mathscr{A}) + 1/k$
for $k \ge 1$ (`\eqref{14}` upper bound, lines 251–252). -/
theorem expDensity_powerSumset_le {k : ℕ} (hk : 1 ≤ k) (A : Set ℕ) :
    expDensity (powerSumset k A) ≤ expDensity A + 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [expDensity_def]
  set S := {t : ℝ | 0 ≤ t ∧
    0 < Filter.limsup
      (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (-t) * (countUpTo (powerSumset k A) N : ℝ)))
      Filter.atTop}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]
    have := expDensity_nonneg A
    positivity
  · refine csSup_le hS fun t ht ↦ ?_
    by_contra! hgt
    set ε : ℝ := (t - (expDensity A + 1 / (k : ℝ))) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    rcases pos_limsup_countUpTo_iff.mp ht.2 with ⟨c, hc_pos, hfreq⟩
    have hev_A := eventually_countUpTo_le_rpow_of_pos (A := A) hε
    have hlim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ε) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N ∧ 2 / c < (N : ℝ) ^ ε :=
      (Filter.eventually_ge_atTop 1).and (hlim.eventually_gt_atTop (2 / c))
    rcases (hfreq.and_eventually (hev_A.and hev)).exists with ⟨N, hN_ge, hA_le, hN1, hN_eps⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hcount_B : (countUpTo (powerSumset k A) N : ℝ) ≤
        (N : ℝ) ^ (1 / (k : ℝ)) * ((countUpTo A N : ℝ) + 1) := by
      classical
      rw [countUpTo_eq_card_filter, countUpTo_eq_card_filter]
      set X : Finset ℕ := Finset.Icc 1 ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊
      set Y : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A)
      have hx_mem_X : ∀ {x : ℕ}, 1 ≤ x → x ^ k ≤ N → x ∈ X := by
        intro x hx1 hxkN
        refine Finset.mem_Icc.mpr ⟨hx1, Nat.le_floor ?_⟩
        have hxk : (x : ℝ) ^ k ≤ N := by exact_mod_cast hxkN
        calc (x : ℝ) = ((x : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
              rw [← Real.rpow_natCast (x : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg x),
                mul_one_div_cancel hk_pos.ne', Real.rpow_one]
          _ ≤ (N : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (by positivity) hxk (by positivity)
      have hsub : (Finset.Icc 1 N).filter (· ∈ powerSumset k A) ⊆
          (X.image (· ^ k)) ∪ ((X ×ˢ Y).image (fun p ↦ p.1 ^ k + p.2)) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, mem_powerSumset_iff] at hn
        rcases hn with ⟨⟨_, hnN⟩, x, hx1, a, ha, rfl⟩
        rw [Finset.mem_union]
        rcases eq_or_ne a 0 with rfl | ha0
        · left
          rw [Finset.mem_image]
          exact ⟨x, hx_mem_X hx1 (by omega), by simp⟩
        · right
          rw [Finset.mem_image]
          have hxkN : x ^ k ≤ N := by omega
          refine ⟨(x, a), Finset.mem_product.mpr ⟨hx_mem_X hx1 hxkN,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ha⟩⟩, rfl⟩
      have hcard : ((Finset.Icc 1 N).filter (· ∈ powerSumset k A)).card ≤
          X.card + X.card * Y.card :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (add_le_add Finset.card_image_le
            ((Finset.card_image_le).trans (Finset.card_product X Y).le)))
      have hX_le : (X.card : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ)) := by
        dsimp [X]
        rw [Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.floor_le (by positivity)
      calc (((Finset.Icc 1 N).filter (· ∈ powerSumset k A)).card : ℝ)
          ≤ (X.card : ℝ) + (X.card : ℝ) * (Y.card : ℝ) := by exact_mod_cast hcard
        _ = (X.card : ℝ) * ((Y.card : ℝ) + 1) := by ring
        _ ≤ (N : ℝ) ^ (1 / (k : ℝ)) * ((Y.card : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hX_le (by positivity)
    have hB_lt : (countUpTo (powerSumset k A) N : ℝ) < c * (N : ℝ) ^ t := by
      have hmul : 2 < c * (N : ℝ) ^ ε := by
        have h1 := (div_lt_iff₀ hc_pos).mp hN_eps
        linarith [show (N : ℝ) ^ ε * c = c * (N : ℝ) ^ ε by ring]
      have hA1 : (countUpTo A N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (expDensity A + ε) := by
        have hexp_nn : 0 ≤ expDensity A + ε := add_nonneg (expDensity_nonneg A) hε.le
        have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (expDensity A + ε) :=
          Real.one_le_rpow (by exact_mod_cast hN1) hexp_nn
        linarith
      have ht_eq : (1 / (k : ℝ) + (expDensity A + ε)) + ε = t := by dsimp [ε]; ring
      calc (countUpTo (powerSumset k A) N : ℝ)
          ≤ (N : ℝ) ^ (1 / (k : ℝ)) * ((countUpTo A N : ℝ) + 1) := hcount_B
        _ ≤ (N : ℝ) ^ (1 / (k : ℝ)) * (2 * (N : ℝ) ^ (expDensity A + ε)) :=
            mul_le_mul_of_nonneg_left hA1 (by positivity)
        _ = 2 * ((N : ℝ) ^ (1 / (k : ℝ)) * (N : ℝ) ^ (expDensity A + ε)) := by ring
        _ = 2 * (N : ℝ) ^ (1 / (k : ℝ) + (expDensity A + ε)) := by rw [← Real.rpow_add hN_pos]
        _ < (c * (N : ℝ) ^ ε) * (N : ℝ) ^ (1 / (k : ℝ) + (expDensity A + ε)) :=
            mul_lt_mul_of_pos_right hmul (by positivity)
        _ = c * ((N : ℝ) ^ (1 / (k : ℝ) + (expDensity A + ε)) * (N : ℝ) ^ ε) := by ring
        _ = c * (N : ℝ) ^ t := by rw [← Real.rpow_add hN_pos, ht_eq]
    linarith

/-- Benchmark evaluation: `expDensity ∅ = 0`. -/
theorem expDensity_empty : expDensity ∅ = 0 := by
  refine le_antisymm ?_ (expDensity_nonneg ∅)
  rw [expDensity_def]
  have hemp : {t : ℝ | 0 ≤ t ∧
      0 < Filter.limsup
        (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (-t) * (countUpTo ∅ N : ℝ)))
        Filter.atTop} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    simp
  rw [hemp, Real.sSup_empty]

/-- Benchmark evaluation: `expDensity (Set.Ici 1) = 1`. -/
theorem expDensity_Ici_one : expDensity (Set.Ici 1) = 1 := by
  refine le_antisymm (expDensity_le_one _) ?_
  refine le_expDensity_of_frequently zero_le_one zero_lt_one ?_
  refine (Filter.eventually_ge_atTop 1).frequently.mono fun N _ ↦ ?_
  have hcard : countUpTo (Set.Ici 1) N = N := by
    rw [countUpTo_def]
    have hinter : Set.Ici (1 : ℕ) ∩ Set.Icc 1 N = Set.Icc 1 N :=
      Set.inter_eq_right.mpr fun _ hx ↦ Set.mem_Ici.mpr hx.1
    rw [hinter, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]
  simp [hcard]

end Papers.arxiv_2409_16795
