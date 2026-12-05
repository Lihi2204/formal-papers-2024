module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Lenoir, "Isomorphisms between random
   $d$-hypergraphs", arXiv:2405.04670 (v1), https://arxiv.org/abs/2405.04670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04670.FirstMoment

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2405_04670.Overlap

/-!
# Second-Moment Asymptotic Bound and Lower-Tail Concentration for Random $d$-Hypergraphs

This module formalizes the second-moment asymptotic upper bound and the Paley–Zygmund lower-tail
concentration bound for Théo Lenoir, *Isomorphisms between random $d$-hypergraphs*,
`arXiv:2405.04670v1`, under standard Lean axioms:

1. **Discrete convexity and geometric-series helpers**:
   endpoint maximization on integer intervals for functions with monotone nondecreasing first
   differences, applied to the overlap exponent $j \mapsto -2 j \log N + \binom{j}{d} \log 2$,
   together with finite geometric-series tail bounds in ratio $\ell^2 / N_1$.
2. **Second-moment asymptotic upper bound (`second_moment_upper_bound`)**:
   combining the combinatorial overlap inequality from `Overlap.lean` with first-moment ratio
   estimates and discrete convexity on $\{1, \dots, \ell_{N_1}\}$ yields positive constants
   $K, K' > 0$ (with $K' = d - 1$), a sequence $o_{N_1} \to 0$, and an error sequence
   $R_{N_1} = O((\log N)^{(d - 2)/(d - 1)} \log \log N)$ bounding $\mathbb{E}[W^2]$ for all
   $N_1 \ge 1$.
3. **Paley–Zygmund bridge and lower-bound concentration**:
   specializing `ProbabilityTheory.paley_zygmund_pos` to `commonTupleCount` yields
   `div_integral_sq_le_pairMeasure_hasCommonInducedSubgraph`, from which the second-moment method
   gives `tendsto_prob_hasCommonInducedSubgraph_lower_one` and
   `tendsto_prob_largestCommonInducedSize_ge_floor_sub` whenever $\varepsilon_{N_1}$ is bounded,
   $\varepsilon_{N_1} \gg (\log \log N) / (\log N)^{1/(d - 1)}$, and
   $\lfloor x_{N_1} - \varepsilon_{N_1} \rfloor \le N_2(N_1)$ eventually.

## Main declarations

- `Papers.arxiv_2405_04670.second_moment_upper_bound`
- `Papers.arxiv_2405_04670.div_integral_sq_le_pairMeasure_hasCommonInducedSubgraph`
- `Papers.arxiv_2405_04670.tendsto_prob_hasCommonInducedSubgraph_lower_one`
- `Papers.arxiv_2405_04670.tendsto_prob_largestCommonInducedSize_ge_floor_sub`

## Source correspondence

- `main.tex`, second-moment section (lines 296–431):
  - Lines 298–300 and 365–402 (asymptotic upper bound on $\mathbb{E}[W^2]$):
    `second_moment_upper_bound`.
  - Lines 405–430 (Paley–Zygmund lower bound $\mathbb{P}(W > 0) \ge \mathbb{E}[W]^2 /
    \mathbb{E}[W^2]$ and high-probability lower concentration at
    $\lfloor x_{N_1} - \varepsilon_{N_1} \rfloor$):
    `div_integral_sq_le_pairMeasure_hasCommonInducedSubgraph`,
    `tendsto_prob_hasCommonInducedSubgraph_lower_one`,
    `tendsto_prob_largestCommonInducedSize_ge_floor_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04670

open Asymptotics Bornology Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### 1. Discrete convexity, overlap exponent, and geometric-series helpers -/

private theorem sum_Ico_sub_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : m ∉ Finset.Ico a m := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIco, Finset.sum_insert hnot, ih]
    ring

private theorem diff_mono_of_step {f : ℕ → ℝ}
    (hconv : ∀ k, f (k + 1) - f k ≤ f (k + 2) - f (k + 1)) {k m : ℕ} (hkm : k ≤ m) :
    f (k + 1) - f k ≤ f (m + 1) - f m := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (hconv n)

private theorem le_max_endpoints_of_mono_diff {f : ℕ → ℝ}
    (hconv : ∀ k, f (k + 1) - f k ≤ f (k + 2) - f (k + 1)) {a j b : ℕ}
    (haj : a ≤ j) (hjb : j ≤ b) :
    f j ≤ max (f a) (f b) := by
  by_cases hall : ∀ k ∈ Finset.Ico a j, f (k + 1) - f k ≤ 0
  · have hsum : ∑ k ∈ Finset.Ico a j, (f (k + 1) - f k) ≤ 0 := Finset.sum_nonpos hall
    rw [sum_Ico_sub_eq f haj] at hsum
    exact (by linarith : f j ≤ f a).trans (le_max_left _ _)
  · push Not at hall
    rcases hall with ⟨k₀, hk₀_mem, hk₀_pos⟩
    have hk₀_lt : k₀ < j := (Finset.mem_Ico.mp hk₀_mem).2
    have hnonneg : 0 ≤ ∑ m ∈ Finset.Ico j b, (f (m + 1) - f m) :=
      Finset.sum_nonneg fun m hm ↦ by
        have hjm : j ≤ m := (Finset.mem_Ico.mp hm).1
        exact hk₀_pos.le.trans (diff_mono_of_step hconv (by omega : k₀ ≤ m))
    rw [sum_Ico_sub_eq f hjb] at hnonneg
    exact (by linarith : f j ≤ f b).trans (le_max_right _ _)

private noncomputable def overlapExp (d : ℕ) (L : ℝ) (j : ℕ) : ℝ :=
  -2 * (j : ℝ) * L + (j.choose d : ℝ) * Real.log 2

private theorem overlapExp_succ_sub {d : ℕ} (hd : 1 ≤ d) (L : ℝ) (k : ℕ) :
    overlapExp d L (k + 1) - overlapExp d L k =
      -2 * L + (k.choose (d - 1) : ℝ) * Real.log 2 := by
  have hch : (k + 1).choose d = k.choose (d - 1) + k.choose d := by
    have h0 := Nat.choose_succ_succ k (d - 1)
    have hd1 : (d - 1).succ = d := Nat.sub_add_cancel hd
    rwa [hd1] at h0
  dsimp only [overlapExp]
  rw [hch]
  push_cast
  ring

private theorem overlapExp_mono_diff {d : ℕ} (hd : 1 ≤ d) (L : ℝ) (k : ℕ) :
    overlapExp d L (k + 1) - overlapExp d L k ≤
      overlapExp d L (k + 2) - overlapExp d L (k + 1) := by
  rw [overlapExp_succ_sub hd, overlapExp_succ_sub hd]
  have hle : (k.choose (d - 1) : ℝ) ≤ ((k + 1).choose (d - 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (d - 1) (Nat.le_succ k)
  nlinarith [Real.log_pos one_lt_two]

private theorem exp_overlapExp_le_add {d ℓ j : ℕ} (hd : 1 ≤ d) (L : ℝ)
    (hj : j ∈ Finset.Icc 1 ℓ) :
    Real.exp (overlapExp d L j) ≤
      Real.exp (overlapExp d L 1) + Real.exp (overlapExp d L (ℓ / 2)) +
        Real.exp (overlapExp d L ℓ) := by
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjℓ⟩
  have he1 : 0 ≤ Real.exp (overlapExp d L 1) := (Real.exp_pos _).le
  have hea : 0 ≤ Real.exp (overlapExp d L (ℓ / 2)) := (Real.exp_pos _).le
  have heℓ : 0 ≤ Real.exp (overlapExp d L ℓ) := (Real.exp_pos _).le
  rcases le_total j (ℓ / 2) with hja | haj
  · have hmax := le_max_endpoints_of_mono_diff (overlapExp_mono_diff hd L) hj1 hja
    rcases le_max_iff.mp hmax with h | h
    · have hexp := Real.exp_le_exp.mpr h
      linarith
    · have hexp := Real.exp_le_exp.mpr h
      linarith
  · have hmax := le_max_endpoints_of_mono_diff (overlapExp_mono_diff hd L) haj hjℓ
    rcases le_max_iff.mp hmax with h | h
    · have hexp := Real.exp_le_exp.mpr h
      linarith
    · have hexp := Real.exp_le_exp.mpr h
      linarith

private theorem overlapExp_one {d : ℕ} (hd : 3 ≤ d) (L : ℝ) :
    overlapExp d L 1 = -2 * L := by
  dsimp only [overlapExp]
  rw [Nat.choose_eq_zero_of_lt (by omega : 1 < d)]
  simp

private theorem overlapExp_eq_neg_mul_exponentU (d N₁ N₂ j : ℕ) (hd : 1 ≤ d) :
    overlapExp d (Real.log (geomMeanSize N₁ N₂)) j =
      -((j : ℝ) * exponentU d N₁ N₂ j 1) := by
  have h := mul_exponentU_one_eq (d := d) (N₁ := N₁) (N₂ := N₂) (j := j) hd
  dsimp only [overlapExp]
  linarith

private theorem one_sub_mul_sum_Icc_pow (r : ℝ) {j ℓ : ℕ} (hjℓ : j ≤ ℓ) :
    (1 - r) * ∑ m ∈ Finset.Icc j ℓ, r ^ m = r ^ j - r ^ (ℓ + 1) := by
  induction ℓ, hjℓ using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    ring
  | succ k hk ih =>
    have hIcc : Finset.Icc j (k + 1) = insert (k + 1) (Finset.Icc j k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc j k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    ring

private theorem sum_Icc_pow_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (j ℓ : ℕ) :
    ∑ m ∈ Finset.Icc j ℓ, r ^ m ≤ 2 * r ^ j := by
  rcases lt_or_ge ℓ j with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc j ℓ, r ^ m :=
      Finset.sum_nonneg fun m _ ↦ pow_nonneg hr0 m
    have hpow_nn : 0 ≤ r ^ (ℓ + 1) := pow_nonneg hr0 (ℓ + 1)
    have hid := one_sub_mul_sum_Icc_pow r hge
    nlinarith

/-! ### 2. Asymptotic control of the midpoint exponent and subleading factors -/

private theorem eventually_overlapExp_half_le {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) {ℓ : ℕ → ℕ} {β : ℕ → ℝ}
    (hβ : IsBounded (Set.range β))
    (hℓ : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁) :
    ∀ᶠ N₁ in atTop,
      overlapExp d (Real.log (geomMeanSize N₁ (N₂ N₁))) (ℓ N₁ / 2) ≤
        -2 * Real.log (geomMeanSize N₁ (N₂ N₁)) := by
  rcases hβ.subset_closedBall 0 with ⟨B_raw, hB_raw⟩
  let B : ℝ := max B_raw 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB_bound : ∀ N₁, |β N₁| ≤ B := fun N₁ ↦ by
    have h0 : |β N₁| ≤ B_raw := by simpa [Real.dist_eq] using hB_raw (Set.mem_range_self N₁)
    exact h0.trans (le_max_left _ _)
  have hell_ge_six : ∀ᶠ N₁ in atTop, 6 ≤ ℓ N₁ :=
    (eventually_tendsto_ell_atTop hd hN₂_pos hβ hℓ).eventually_ge_atTop 6
  have hlog_atTop := tendsto_log_geomMeanSize_atTop hN₂_pos
  have hd_sub1_pos : 0 < (d : ℝ) - 1 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hu_atTop : Tendsto
      (fun N₁ ↦ (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)))
      atTop atTop :=
    (tendsto_rpow_atTop (div_pos one_pos hd_sub1_pos)).comp
      (Filter.Tendsto.const_mul_atTop (scaleConst_pos d) hlog_atTop)
  have hdf_pos : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr d.factorial_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [hℓ, hell_ge_six, hlog_atTop.eventually_ge_atTop 1,
    hu_atTop.eventually_ge_atTop (2 * B + 1)] with N₁ hN₁ hell6 hL1 hu_ge
  let L := Real.log (geomMeanSize N₁ (N₂ N₁))
  let u := (scaleConst d * L) ^ (1 / ((d : ℝ) - 1))
  let a : ℕ := ℓ N₁ / 2
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have ha_three : 3 ≤ a := by omega
  have ha_le_half : (a : ℝ) ≤ (ℓ N₁ : ℝ) / 2 := by
    have hmul : 2 * a ≤ ℓ N₁ := Nat.mul_div_le (ℓ N₁) 2
    have hcast : (2 : ℝ) * (a : ℝ) ≤ (ℓ N₁ : ℝ) := by exact_mod_cast hmul
    linarith
  have hβ_le : β N₁ ≤ (1 / 2 : ℝ) * u := by
    have hb : β N₁ ≤ B := le_of_abs_le (hB_bound N₁)
    change 2 * B + 1 ≤ u at hu_ge
    linarith
  have ha_le_u : (a : ℝ) ≤ (3 / 4 : ℝ) * u := by
    have hell_le : (ℓ N₁ : ℝ) ≤ (3 / 2 : ℝ) * u := by
      rw [hN₁]
      change u + β N₁ ≤ (3 / 2 : ℝ) * u
      linarith
    linarith
  have hu_pow : u ^ (d - 1) = scaleConst d * L := by
    dsimp only [u]
    have haL0 : 0 ≤ scaleConst d * L := mul_nonneg (scaleConst_pos d).le hL0
    rw [← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul haL0]
    have hexp : 1 / ((d : ℝ) - 1) * ((d - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      exact one_div_mul_cancel hd_sub1_pos.ne'
    rw [hexp, Real.rpow_one]
  have hpow_34 : (3 / 4 : ℝ) ^ (d - 1) ≤ 9 / 16 := by
    calc (3 / 4 : ℝ) ^ (d - 1)
        ≤ (3 / 4 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ d - 1)
      _ = 9 / 16 := by norm_num
  have ha_pow_le : (a : ℝ) ^ (d - 1) ≤ (9 / 16 : ℝ) * (scaleConst d * L) := by
    calc (a : ℝ) ^ (d - 1)
        ≤ ((3 / 4 : ℝ) * u) ^ (d - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le_u (d - 1)
      _ = (3 / 4 : ℝ) ^ (d - 1) * u ^ (d - 1) := mul_pow _ _ _
      _ ≤ (9 / 16 : ℝ) * (scaleConst d * L) := by
          rw [hu_pow]
          exact mul_le_mul_of_nonneg_right hpow_34 (mul_nonneg (scaleConst_pos d).le hL0)
  have hchoose_nat : a.choose d * d.factorial ≤ a * a ^ (d - 1) := by
    have h1 : d.factorial * a.choose d = a.descFactorial d :=
      (Nat.descFactorial_eq_factorial_mul_choose a d).symm
    have h2 : a.descFactorial d ≤ a ^ d := Nat.descFactorial_le_pow a d
    have h3 : a ^ d = a * a ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [pow_succ']
    linarith
  have hchoose_real :
      (a.choose d : ℝ) * Real.log 2 ≤ (9 / 8 : ℝ) * (a : ℝ) * L := by
    have hcast : (a.choose d : ℝ) * (d.factorial : ℝ) ≤ (a : ℝ) * (a : ℝ) ^ (d - 1) := by
      exact_mod_cast hchoose_nat
    have hdiv : (a.choose d : ℝ) ≤ (a : ℝ) * (a : ℝ) ^ (d - 1) / (d.factorial : ℝ) :=
      (le_div_iff₀ hdf_pos).mpr hcast
    calc (a.choose d : ℝ) * Real.log 2
        ≤ ((a : ℝ) * (a : ℝ) ^ (d - 1) / (d.factorial : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hdiv hlog2_pos.le
      _ = (a : ℝ) * ((a : ℝ) ^ (d - 1) * (Real.log 2 / (d.factorial : ℝ))) := by ring
      _ ≤ (a : ℝ) * (((9 / 16 : ℝ) * (scaleConst d * L)) *
            (Real.log 2 / (d.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ha_pow_le (div_pos hlog2_pos hdf_pos).le)
            (Nat.cast_nonneg a)
      _ = (9 / 8 : ℝ) * (a : ℝ) * L := by
          rw [scaleConst_def]
          field_simp [hlog2_pos.ne', hdf_pos.ne']
          ring
  have ha_real_three : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_three
  dsimp only [overlapExp]
  change -2 * (a : ℝ) * L + (a.choose d : ℝ) * Real.log 2 ≤ -2 * L
  nlinarith

private theorem ell_log_factor_isBigO_and_isLittleO {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) {ℓ : ℕ → ℕ} {β : ℕ → ℝ}
    (hβ : IsBounded (Set.range β))
    (hℓ : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁) :
    ((fun N₁ ↦ 2 * (ℓ N₁ : ℝ) + (4 * (ℓ N₁ : ℝ) + 1) * Real.log (ℓ N₁ : ℝ)) =O[atTop]
      fun N₁ ↦
        (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) *
          Real.log (Real.log (geomMeanSize N₁ (N₂ N₁)))) ∧
    ((fun N₁ ↦ 2 * (ℓ N₁ : ℝ) + (4 * (ℓ N₁ : ℝ) + 1) * Real.log (ℓ N₁ : ℝ)) =o[atTop]
      fun N₁ ↦ Real.log (geomMeanSize N₁ (N₂ N₁))) := by
  have hell_O := ell_isBigO_rpow_log hd hN₂_pos hβ hℓ
  rcases hell_O.exists_nonneg with ⟨C₀, hC₀_nn, hC₀⟩
  rw [isBigOWith_iff] at hC₀
  let C : ℝ := C₀ + 1
  have hC_ge1 : 1 ≤ C := by dsimp only [C]; linarith
  have hell_ge1 : ∀ᶠ N₁ in atTop, 1 ≤ ℓ N₁ :=
    (eventually_tendsto_ell_atTop hd hN₂_pos hβ hℓ).eventually_ge_atTop 1
  have hlog_atTop := tendsto_log_geomMeanSize_atTop hN₂_pos
  have hL_ge_exp1 : ∀ᶠ N₁ in atTop, Real.exp 1 ≤ Real.log (geomMeanSize N₁ (N₂ N₁)) :=
    hlog_atTop.eventually_ge_atTop (Real.exp 1)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp_le_d2 : 1 / ((d : ℝ) - 1) ≤ ((d : ℝ) - 2) / ((d : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hexp_le_one : 1 / ((d : ℝ) - 1) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hlog_ell_le : ∀ᶠ N₁ in atTop,
      0 ≤ Real.log (ℓ N₁ : ℝ) ∧
        Real.log (ℓ N₁ : ℝ) ≤
          (Real.log C + 1) * Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))) ∧
        (ℓ N₁ : ℝ) ≤ C * (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) := by
    filter_upwards [hell_ge1, hL_ge_exp1, hC₀] with N₁ hℓ1 hLe hC₀_N
    let L := Real.log (geomMeanSize N₁ (N₂ N₁))
    have hL1 : 1 ≤ L := (Real.one_le_exp zero_le_one).trans hLe
    have hL_pos : 0 < L := zero_lt_one.trans_le hL1
    have hlogL1 : 1 ≤ Real.log L := by
      have h := Real.log_le_log (Real.exp_pos 1) hLe
      rwa [Real.log_exp] at h
    have hrpow0 : 0 ≤ L ^ (1 / ((d : ℝ) - 1)) := Real.rpow_nonneg hL_pos.le _
    have h_ell_C₀ : (ℓ N₁ : ℝ) ≤ C₀ * L ^ (1 / ((d : ℝ) - 1)) := by
      rw [Real.norm_natCast, Real.norm_of_nonneg hrpow0] at hC₀_N
      exact hC₀_N
    have h_ell_C : (ℓ N₁ : ℝ) ≤ C * L ^ (1 / ((d : ℝ) - 1)) := by
      dsimp only [C]
      linarith
    have h_ell_CL : (ℓ N₁ : ℝ) ≤ C * L := by
      have hrpow_L : L ^ (1 / ((d : ℝ) - 1)) ≤ L := by
        simpa using Real.rpow_le_rpow_of_exponent_le hL1 hexp_le_one
      exact h_ell_C.trans (mul_le_mul_of_nonneg_left hrpow_L (zero_le_one.trans hC_ge1))
    have hℓ_real1 : (1 : ℝ) ≤ (ℓ N₁ : ℝ) := by exact_mod_cast hℓ1
    have hlog_nn : 0 ≤ Real.log (ℓ N₁ : ℝ) := Real.log_nonneg hℓ_real1
    have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
    have hlog_ub : Real.log (ℓ N₁ : ℝ) ≤ (Real.log C + 1) * Real.log L := by
      calc Real.log (ℓ N₁ : ℝ)
          ≤ Real.log (C * L) := Real.log_le_log (zero_lt_one.trans_le hℓ_real1) h_ell_CL
        _ = Real.log C + Real.log L := Real.log_mul hC_pos.ne' hL_pos.ne'
        _ ≤ Real.log C * Real.log L + Real.log L :=
            add_le_add_left (le_mul_of_one_le_right (Real.log_nonneg hC_ge1) hlogL1) _
        _ = (Real.log C + 1) * Real.log L := by ring
    exact ⟨hlog_nn, hlog_ub, h_ell_C⟩
  have hBigO :
      (fun N₁ ↦ 2 * (ℓ N₁ : ℝ) + (4 * (ℓ N₁ : ℝ) + 1) * Real.log (ℓ N₁ : ℝ)) =O[atTop]
        fun N₁ ↦
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) *
            Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))) := by
    refine IsBigO.of_bound (2 * C + (4 * C + 1) * (Real.log C + 1)) ?_
    filter_upwards [hL_ge_exp1, hlog_ell_le] with N₁ hLe ⟨hlog_nn, hlog_ub, hell_ub⟩
    let L := Real.log (geomMeanSize N₁ (N₂ N₁))
    have hL1 : 1 ≤ L := (Real.one_le_exp zero_le_one).trans hLe
    have hlogL1 : 1 ≤ Real.log L := by
      have h := Real.log_le_log (Real.exp_pos 1) hLe
      rwa [Real.log_exp] at h
    have hrpow1_ge1 : 1 ≤ L ^ (1 / ((d : ℝ) - 1)) := by
      have hexp0 : 0 ≤ 1 / ((d : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      simpa using Real.rpow_le_rpow zero_le_one hL1 hexp0
    have hrpow_mono : L ^ (1 / ((d : ℝ) - 1)) ≤ L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hexp_le_d2
    have hrpow2_ge1 : 1 ≤ L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := hrpow1_ge1.trans hrpow_mono
    have h4ell1 : 4 * (ℓ N₁ : ℝ) + 1 ≤ (4 * C + 1) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
      have h1 : 4 * (ℓ N₁ : ℝ) + 1 ≤ (4 * C + 1) * L ^ (1 / ((d : ℝ) - 1)) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hrpow_mono (by positivity))
    have h2ell : 2 * (ℓ N₁ : ℝ) ≤
        2 * C * (L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L) := by
      have h1 : 2 * (ℓ N₁ : ℝ) ≤ 2 * C * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
        calc 2 * (ℓ N₁ : ℝ) ≤ 2 * (C * L ^ (1 / ((d : ℝ) - 1))) := by linarith
          _ ≤ 2 * (C * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hrpow_mono (zero_le_one.trans hC_ge1)) two_pos.le
          _ = 2 * C * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by ring
      have h2 : L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) ≤
          L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L :=
        le_mul_of_one_le_right (zero_le_one.trans hrpow2_ge1) hlogL1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hprod :
        (4 * (ℓ N₁ : ℝ) + 1) * Real.log (ℓ N₁ : ℝ) ≤
          (4 * C + 1) * (Real.log C + 1) *
            (L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L) := by
      calc (4 * (ℓ N₁ : ℝ) + 1) * Real.log (ℓ N₁ : ℝ)
          ≤ ((4 * C + 1) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))) *
              ((Real.log C + 1) * Real.log L) :=
            mul_le_mul h4ell1 hlog_ub hlog_nn (by positivity)
        _ = (4 * C + 1) * (Real.log C + 1) *
              (L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L) := by ring
    have hlhs_nn : 0 ≤ 2 * (ℓ N₁ : ℝ) + (4 * (ℓ N₁ : ℝ) + 1) * Real.log (ℓ N₁ : ℝ) :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) hlog_nn)
    have hrhs_nn : 0 ≤ L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L :=
      mul_nonneg (zero_le_one.trans hrpow2_ge1) (zero_le_one.trans hlogL1)
    rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
    linarith
  refine ⟨hBigO, ?_⟩
  let δ : ℝ := 1 - ((d : ℝ) - 2) / ((d : ℝ) - 1)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hpos : 0 < (d : ℝ) - 1 := by linarith
    rw [sub_pos, div_lt_one hpos]
    linarith
  have hlog_little_real : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x ^ δ :=
    isLittleO_log_rpow_atTop hδ_pos
  have hlog_little :
      (fun N₁ ↦ Real.log (Real.log (geomMeanSize N₁ (N₂ N₁)))) =o[atTop]
        fun N₁ ↦ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ δ :=
    hlog_little_real.comp_tendsto hlog_atTop
  have hrpow_bigO :
      (fun N₁ ↦ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))) =O[atTop]
        fun N₁ ↦ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) :=
    isBigO_refl _ _
  have hprod_little := hBigO.trans_isLittleO (hrpow_bigO.mul_isLittleO hlog_little)
  refine hprod_little.congr' EventuallyEq.rfl ?_
  filter_upwards [hlog_atTop.eventually_gt_atTop 0] with N₁ hL_pos
  rw [← Real.rpow_add hL_pos]
  have hexp : ((d : ℝ) - 2) / ((d : ℝ) - 1) + δ = 1 := by
    dsimp only [δ]
    ring
  rw [hexp, Real.rpow_one]

private theorem tendsto_exp_two_ell_mul_sq_div_zero {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    {ℓ : ℕ → ℕ} {β : ℕ → ℝ} (hβ : IsBounded (Set.range β))
    (hℓ : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁) :
    Tendsto (fun N₁ ↦ 2 * Real.exp (2 * (ℓ N₁ : ℝ)) * ((ℓ N₁ : ℝ) ^ 2 / (N₁ : ℝ)))
      atTop (𝓝 0) := by
  have h_little := (ell_log_factor_isBigO_and_isLittleO hd hN₂_pos hβ hℓ).2
  have h_half := h_little.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hell_ge1 : ∀ᶠ N₁ in atTop, 1 ≤ ℓ N₁ :=
    (eventually_tendsto_ell_atTop hd hN₂_pos hβ hℓ).eventually_ge_atTop 1
  have hlogN1_atBot : Tendsto (fun N₁ : ℕ ↦ -(1 / 2 : ℝ) * Real.log (N₁ : ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)).mpr
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hupper_zero :
      Tendsto (fun N₁ : ℕ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * Real.log (N₁ : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlogN1_atBot)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hupper_zero
  filter_upwards [eventually_ge_atTop 1, hell_ge1, h_half,
    (tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_ge_atTop 0] with N₁ hN1 hℓ1 hbound hL0
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ N₁ : ℝ) := by exact_mod_cast hℓ1
  have hℓ_pos : 0 < (ℓ N₁ : ℝ) := zero_lt_one.trans_le hℓ_ge1
  have hN1_pos : 0 < (N₁ : ℝ) := Nat.cast_pos.mpr hN1
  have hlog_ell_nn : 0 ≤ Real.log (ℓ N₁ : ℝ) := Real.log_nonneg hℓ_ge1
  have hlhs_nn : 0 ≤ 2 * (ℓ N₁ : ℝ) + (4 * (ℓ N₁ : ℝ) + 1) * Real.log (ℓ N₁ : ℝ) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hlog_ell_nn)
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hL0] at hbound
  have hlog_le : Real.log (geomMeanSize N₁ (N₂ N₁)) ≤ Real.log (N₁ : ℝ) :=
    Real.log_le_log (geomMeanSize_pos hN1 (hN₂_pos N₁ hN1)) (geomMeanSize_le_left (hN₂_le N₁ hN1))
  have h2log_le : 2 * (ℓ N₁ : ℝ) + 2 * Real.log (ℓ N₁ : ℝ) ≤ (1 / 2 : ℝ) * Real.log (N₁ : ℝ) := by
    have hcoeff : 2 * Real.log (ℓ N₁ : ℝ) ≤ (4 * (ℓ N₁ : ℝ) + 1) * Real.log (ℓ N₁ : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_ell_nn
    linarith
  have hexp_ident :
      Real.exp (2 * (ℓ N₁ : ℝ)) * ((ℓ N₁ : ℝ) ^ 2 / (N₁ : ℝ)) =
        Real.exp (2 * (ℓ N₁ : ℝ) + 2 * Real.log (ℓ N₁ : ℝ) - Real.log (N₁ : ℝ)) := by
    have hsq : (ℓ N₁ : ℝ) ^ 2 = Real.exp (2 * Real.log (ℓ N₁ : ℝ)) := by
      rw [← Real.rpow_natCast (ℓ N₁ : ℝ) 2, Real.rpow_def_of_pos hℓ_pos]
      push_cast
      ring_nf
    have hN1_exp : (N₁ : ℝ) = Real.exp (Real.log (N₁ : ℝ)) := (Real.exp_log hN1_pos).symm
    conv_lhs => rw [hsq, hN1_exp]
    rw [← Real.exp_sub, ← Real.exp_add, add_sub_assoc]
  rw [mul_assoc, hexp_ident]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) two_pos.le

/-! ### 3. Second-moment asymptotic upper bound -/

/-- **Second-moment asymptotic upper bound**: let $d \ge 3$, $1 \le N_2(N_1) \le N_1$, and
$\ell_{N_1} = (a \log N)^{1/(d - 1)} + \beta_{N_1}$ eventually for a bounded sequence
$(\beta_{N_1})$, where $N = \sqrt{N_1 N_2(N_1)}$ and $a = \frac{2}{\log 2} d!$. Then there exist
constants $K > 0$ and $K' > 0$, a sequence $o_{N_1} \to 0$, and an error sequence
$R_{N_1} = O\bigl((\log N)^{(d - 2)/(d - 1)} \log \log N\bigr)$ such that for every $N_1 \ge 1$,
$$\mathbb{E}[W^2] \le (1 + o_{N_1}) \, \mathbb{E}[W]^2
  \Bigl(1 + K \exp\bigl(-K' (d - 2 \beta_{N_1}) \log N + R_{N_1}\bigr)\Bigr).$$ -/
theorem second_moment_upper_bound {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    {ℓ : ℕ → ℕ} {β : ℕ → ℝ} (hβ : IsBounded (Set.range β))
    (hℓ : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁) :
    ∃ K > 0, ∃ K' > 0, ∃ o R : ℕ → ℝ,
      Tendsto o atTop (𝓝 0) ∧
      R =O[atTop]
        (fun N₁ ↦
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) *
            Real.log (Real.log (geomMeanSize N₁ (N₂ N₁)))) ∧
      ∀ N₁, 1 ≤ N₁ →
        ∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ^ 2 ∂(pairMeasure d N₁ (N₂ N₁)) ≤
          (1 + o N₁) *
            (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))) ^ 2 *
            (1 + K * Real.exp (-K' * ((d : ℝ) - 2 * β N₁) *
              Real.log (geomMeanSize N₁ (N₂ N₁)) + R N₁)) := by
  let R_U : ℕ → ℝ := fun N₁ ↦
    (ℓ N₁ : ℝ) * exponentU d N₁ (N₂ N₁) (ℓ N₁) 1 -
      ((d : ℝ) - 1) * ((d : ℝ) - 2 * β N₁) * Real.log (geomMeanSize N₁ (N₂ N₁))
  let F_log : ℕ → ℝ := fun N₁ ↦
    2 * (ℓ N₁ : ℝ) + (4 * (ℓ N₁ : ℝ) + 1) * Real.log (ℓ N₁ : ℝ)
  let R : ℕ → ℝ := fun N₁ ↦ -R_U N₁ + F_log N₁
  have hF_both := ell_log_factor_isBigO_and_isLittleO hd hN₂_pos hβ hℓ
  have hRU_O_base := mul_exponentU_one_asymptotic hd hN₂_pos hβ hℓ
  have hlog_atTop := tendsto_log_geomMeanSize_atTop hN₂_pos
  have hR_O : R =O[atTop]
      fun N₁ ↦
        (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) *
          Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))) := by
    have hnegRU_O : (fun N₁ ↦ -R_U N₁) =O[atTop]
        fun N₁ ↦
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) *
            Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))) := by
      refine hRU_O_base.neg_left.trans (Eventually.isBigO ?_)
      filter_upwards [hlog_atTop.eventually_ge_atTop (Real.exp 1)] with N₁ hLe
      let L := Real.log (geomMeanSize N₁ (N₂ N₁))
      have hL0 : 0 ≤ L := (Real.exp_pos 1).le.trans hLe
      have hlogL1 : 1 ≤ Real.log L := by
        have h := Real.log_le_log (Real.exp_pos 1) hLe
        rwa [Real.log_exp] at h
      have hrpow0 : 0 ≤ L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := Real.rpow_nonneg hL0 _
      rw [Real.norm_of_nonneg hrpow0]
      exact le_mul_of_one_le_right hrpow0 hlogL1
    exact hnegRU_O.add hF_both.1
  have hell_tendsto := eventually_tendsto_ell_atTop hd hN₂_pos hβ hℓ
  have hell_ge1 : ∀ᶠ N₁ in atTop, 1 ≤ ℓ N₁ := hell_tendsto.eventually_ge_atTop 1
  have hsq_tendsto := tendsto_ell_sq_div_left_zero hd hN₂_pos hN₂_le hβ hℓ
  have hsq_half : ∀ᶠ N₁ in atTop, (ℓ N₁ : ℝ) ^ 2 / (N₁ : ℝ) ≤ 1 / 2 :=
    hsq_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let q₁ : ℕ → ℝ := fun N₁ ↦ (N₁.descFactorial (ℓ N₁) : ℝ) / (N₁ : ℝ) ^ (ℓ N₁)
  have hq₁_one : Tendsto q₁ atTop (𝓝 1) :=
    tendsto_descFactorial_div_pow_one hell_ge1 hsq_tendsto
  let δ₁ : ℕ → ℝ := fun N₁ ↦ 2 * Real.exp (2 * (ℓ N₁ : ℝ)) * ((ℓ N₁ : ℝ) ^ 2 / (N₁ : ℝ))
  have hδ₁_zero : Tendsto δ₁ atTop (𝓝 0) :=
    tendsto_exp_two_ell_mul_sq_div_zero hd hN₂_pos hN₂_le hβ hℓ
  let δ₂ : ℕ → ℝ := fun N₁ ↦
    2 * Real.exp (F_log N₁) *
      (Real.exp (overlapExp d (Real.log (geomMeanSize N₁ (N₂ N₁))) 1) +
        Real.exp (overlapExp d (Real.log (geomMeanSize N₁ (N₂ N₁))) (ℓ N₁ / 2)))
  have hδ₂_zero : Tendsto δ₂ atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun N₁ ↦ 4 * Real.exp (-Real.log (geomMeanSize N₁ (N₂ N₁)))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        tendsto_const_nhds.mul
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlog_atTop))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hupper
    filter_upwards [hell_ge1, hF_both.2.bound one_pos,
      eventually_overlapExp_half_le hd hN₂_pos hβ hℓ,
      hlog_atTop.eventually_ge_atTop 0] with N₁ hℓ1 hF_le hhalf hL0
    let L := Real.log (geomMeanSize N₁ (N₂ N₁))
    have hF_nn : 0 ≤ F_log N₁ := by
      dsimp only [F_log]
      have hlog_nn : 0 ≤ Real.log (ℓ N₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hℓ1)
      positivity
    rw [Real.norm_of_nonneg hF_nn, Real.norm_of_nonneg hL0, one_mul] at hF_le
    have he1 : Real.exp (overlapExp d L 1) = Real.exp (-2 * L) := by
      rw [overlapExp_one hd L]
    have hea : Real.exp (overlapExp d L (ℓ N₁ / 2)) ≤ Real.exp (-2 * L) :=
      Real.exp_le_exp.mpr hhalf
    dsimp only [δ₂]
    calc 2 * Real.exp (F_log N₁) *
          (Real.exp (overlapExp d L 1) + Real.exp (overlapExp d L (ℓ N₁ / 2)))
        ≤ 2 * Real.exp L * (Real.exp (-2 * L) + Real.exp (-2 * L)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hF_le) two_pos.le)
            (by rw [he1]; linarith) (by positivity) (by positivity)
      _ = 4 * (Real.exp L * Real.exp (-2 * L)) := by ring
      _ = 4 * Real.exp (-L) := by rw [← Real.exp_add]; ring_nf
  let o₀ : ℕ → ℝ := fun N₁ ↦ (q₁ N₁ ^ 2)⁻¹ * (1 + δ₁ N₁ + δ₂ N₁) - 1
  have ho₀_zero : Tendsto o₀ atTop (𝓝 0) := by
    have hq₁_sq : Tendsto (fun N₁ ↦ (q₁ N₁ ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using (hq₁_one.pow 2).inv₀ (by norm_num)
    have hsum : Tendsto (fun N₁ ↦ 1 + δ₁ N₁ + δ₂ N₁) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add hδ₁_zero).add hδ₂_zero
    simpa [o₀] using (hq₁_sq.mul hsum).sub_const 1
  let K' : ℝ := (d : ℝ) - 1
  have hK'_pos : 0 < K' := by
    dsimp only [K']
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hev_bound : ∀ᶠ N₁ in atTop, 1 ≤ N₁ →
      ∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ^ 2 ∂(pairMeasure d N₁ (N₂ N₁)) ≤
        (1 + o₀ N₁) *
          (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))) ^ 2 *
          (1 + 2 * Real.exp (-K' * ((d : ℝ) - 2 * β N₁) *
            Real.log (geomMeanSize N₁ (N₂ N₁)) + R N₁)) := by
    filter_upwards [hell_ge1, hsq_half] with N₁ hℓ1 hr_half hN₁_pos
    rcases lt_or_ge (N₂ N₁) (ℓ N₁) with hlt | hℓ_N₂
    · have hW0 : ∀ p, commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p = 0 :=
        commonTupleCount_eq_zero_of_lt_right hlt
      simp [hW0]
    · have hN₂_N₁ : N₂ N₁ ≤ N₁ := hN₂_le N₁ hN₁_pos
      have hℓ_N₁ : ℓ N₁ ≤ N₁ := hℓ_N₂.trans hN₂_N₁
      have hN₂_ge1 : 1 ≤ N₂ N₁ := hℓ1.trans hℓ_N₂
      have halg := integral_commonTupleCount_sq_le_algebraic (d := d) (by omega : 1 ≤ d)
        hℓ1 hℓ_N₂ hN₂_N₁
      let r : ℝ := (ℓ N₁ : ℝ) ^ 2 / (N₁ : ℝ)
      have hr0 : 0 ≤ r := by positivity
      let q₂ : ℝ := ((N₂ N₁).descFactorial (ℓ N₁) : ℝ) / (N₂ N₁ : ℝ) ^ (ℓ N₁)
      have hq₁_pos : 0 < q₁ N₁ :=
        (Real.exp_pos _).trans_le (descFactorial_div_pow_bounds hℓ1 hℓ_N₁).1
      have hq₂_bounds := descFactorial_div_pow_bounds hℓ1 hℓ_N₂
      have hq₂_pos : 0 < q₂ := (Real.exp_pos _).trans_le hq₂_bounds.1
      have hq₂_inv_sq_le : (q₂ ^ 2)⁻¹ ≤ Real.exp (2 * (ℓ N₁ : ℝ)) := by
        have hexp_sq : Real.exp (-2 * (ℓ N₁ : ℝ)) ≤ q₂ ^ 2 := by
          calc Real.exp (-2 * (ℓ N₁ : ℝ))
              = Real.exp (-(ℓ N₁ : ℝ)) ^ 2 := by
                rw [← Real.exp_nat_mul]
                congr 1
                push_cast
                ring
            _ ≤ q₂ ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hq₂_bounds.1 2
        calc (q₂ ^ 2)⁻¹ ≤ (Real.exp (-2 * (ℓ N₁ : ℝ)))⁻¹ :=
              inv_anti₀ (Real.exp_pos _) hexp_sq
          _ = Real.exp (2 * (ℓ N₁ : ℝ)) := by
              rw [← Real.exp_neg]
              congr 1
              ring
      let pref : ℝ := geomMeanSize N₁ (N₂ N₁) ^ (4 * ℓ N₁) *
        (((2 : ℝ) ^ (ℓ N₁).choose d)⁻¹) ^ 2
      have hμ₁_sq_eq :
          (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))) ^ 2 =
            q₁ N₁ ^ 2 * (pref * q₂ ^ 2) := by
        rw [integral_commonTupleCount_eq]
        dsimp only [q₁, q₂, pref]
        have hN₁_ne : (N₁ : ℝ) ^ ℓ N₁ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
        have hN₂_ne : (N₂ N₁ : ℝ) ^ ℓ N₁ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
        have hgeom4 : geomMeanSize N₁ (N₂ N₁) ^ (4 * ℓ N₁) =
            ((N₁ : ℝ) ^ ℓ N₁) ^ 2 * ((N₂ N₁ : ℝ) ^ ℓ N₁) ^ 2 := by
          have h4 : 4 * ℓ N₁ = 2 * (2 * ℓ N₁) := by ring
          rw [geomMeanSize_def, h4, pow_mul,
            Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), mul_pow,
            pow_mul' (N₁ : ℝ), pow_mul' (N₂ N₁ : ℝ)]
        rw [hgeom4]
        field_simp [hN₁_ne, hN₂_ne]
      -- Bound the j = 0 geometric sum S_A
      have hSA_le : ∑ m ∈ Finset.Icc 1 (ℓ N₁), r ^ m ≤ 2 * r := by
        simpa using sum_Icc_pow_le_two_mul hr0 hr_half 1 (ℓ N₁)
      have hq₂_SA_le : (q₂ ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 (ℓ N₁), r ^ m ≤ δ₁ N₁ := by
        dsimp only [δ₁]
        calc (q₂ ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 (ℓ N₁), r ^ m
            ≤ Real.exp (2 * (ℓ N₁ : ℝ)) * (2 * r) :=
              mul_le_mul hq₂_inv_sq_le hSA_le
                (Finset.sum_nonneg fun m _ ↦ pow_nonneg hr0 m) (Real.exp_pos _).le
          _ = 2 * Real.exp (2 * (ℓ N₁ : ℝ)) * r := by ring
      -- Bound each j ∈ Icc 1 (ℓ N₁) term in S_B
      let L := Real.log (geomMeanSize N₁ (N₂ N₁))
      have hgeom_pos : 0 < geomMeanSize N₁ (N₂ N₁) := geomMeanSize_pos hN₁_pos hN₂_ge1
      have hSB_term : ∀ j ∈ Finset.Icc 1 (ℓ N₁),
          (∑ m ∈ Finset.Icc j (ℓ N₁),
            r ^ m * (2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j)) ≤
          2 * (ℓ N₁ : ℝ) ^ (4 * ℓ N₁) *
            (Real.exp (overlapExp d L 1) + Real.exp (overlapExp d L (ℓ N₁ / 2)) +
              Real.exp (overlapExp d L (ℓ N₁))) := by
        intro j hj
        have hj_le : j ≤ ℓ N₁ := (Finset.mem_Icc.mp hj).2
        have hfactor :
            (∑ m ∈ Finset.Icc j (ℓ N₁),
              r ^ m * (2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j)) =
            (∑ m ∈ Finset.Icc j (ℓ N₁), r ^ m) *
              ((2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hfactor]
        have hgeom_j :
            r ^ j * ((2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j)) =
              (ℓ N₁ : ℝ) ^ (4 * j) * Real.exp (overlapExp d L j) := by
          have hN₁j_ne : (N₁ : ℝ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr (by omega))
          have hN₂j_ne : (N₂ N₁ : ℝ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr (by omega))
          have hgeom_2j : geomMeanSize N₁ (N₂ N₁) ^ (2 * j) =
              (N₁ : ℝ) ^ j * (N₂ N₁ : ℝ) ^ j := by
            rw [geomMeanSize_def, pow_mul,
              Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), mul_pow]
          have hexp_j :
              (geomMeanSize N₁ (N₂ N₁) ^ (2 * j))⁻¹ * (2 : ℝ) ^ j.choose d =
                Real.exp (overlapExp d L j) := by
            have h1 : (geomMeanSize N₁ (N₂ N₁) ^ (2 * j))⁻¹ = Real.exp (-2 * (j : ℝ) * L) := by
              rw [← Real.rpow_natCast _ (2 * j), Real.rpow_def_of_pos hgeom_pos, ← Real.exp_neg]
              dsimp only [L]
              push_cast
              ring_nf
            have h2 : (2 : ℝ) ^ j.choose d = Real.exp ((j.choose d : ℝ) * Real.log 2) := by
              rw [← Real.rpow_natCast 2 (j.choose d), Real.rpow_def_of_pos two_pos]
              ring_nf
            rw [h1, h2, ← Real.exp_add]
            rfl
          rw [← hexp_j, hgeom_2j]
          dsimp only [r]
          rw [div_pow, ← pow_mul, mul_inv]
          have h4j : 2 * j + 2 * j = 4 * j := by omega
          rw [← h4j, pow_add]
          ring
        have hpow_ell : (ℓ N₁ : ℝ) ^ (4 * j) ≤ (ℓ N₁ : ℝ) ^ (4 * ℓ N₁) :=
          pow_le_pow_right₀ (by exact_mod_cast hℓ1) (by omega)
        calc (∑ m ∈ Finset.Icc j (ℓ N₁), r ^ m) *
              ((2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j))
            ≤ (2 * r ^ j) *
                ((2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j)) :=
              mul_le_mul_of_nonneg_right (sum_Icc_pow_le_two_mul hr0 hr_half j (ℓ N₁))
                (by positivity)
          _ = 2 * ((ℓ N₁ : ℝ) ^ (4 * j) * Real.exp (overlapExp d L j)) := by
              rw [← hgeom_j]; ring
          _ ≤ 2 * ((ℓ N₁ : ℝ) ^ (4 * ℓ N₁) *
                (Real.exp (overlapExp d L 1) + Real.exp (overlapExp d L (ℓ N₁ / 2)) +
                  Real.exp (overlapExp d L (ℓ N₁)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hpow_ell (exp_overlapExp_le_add (by omega : 1 ≤ d) L hj)
                  (Real.exp_pos _).le (by positivity))
                two_pos.le
          _ = 2 * (ℓ N₁ : ℝ) ^ (4 * ℓ N₁) *
                (Real.exp (overlapExp d L 1) + Real.exp (overlapExp d L (ℓ N₁ / 2)) +
                  Real.exp (overlapExp d L (ℓ N₁))) := by ring
      have hSB_sum :
          (q₂ ^ 2)⁻¹ *
            (∑ j ∈ Finset.Icc 1 (ℓ N₁), ∑ m ∈ Finset.Icc j (ℓ N₁),
              r ^ m * (2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j)) ≤
          δ₂ N₁ + 2 * Real.exp (-K' * ((d : ℝ) - 2 * β N₁) * L + R N₁) := by
        have hcard_Icc : (#(Finset.Icc 1 (ℓ N₁)) : ℝ) = (ℓ N₁ : ℝ) := by
          rw [Nat.card_Icc]
          have : ℓ N₁ + 1 - 1 = ℓ N₁ := by omega
          simp [this]
        have hF_ident :
            Real.exp (2 * (ℓ N₁ : ℝ)) * ((ℓ N₁ : ℝ) * (ℓ N₁ : ℝ) ^ (4 * ℓ N₁)) =
              Real.exp (F_log N₁) := by
          have hℓ_pos : 0 < (ℓ N₁ : ℝ) := by exact_mod_cast hℓ1
          have hpow41 : (ℓ N₁ : ℝ) * (ℓ N₁ : ℝ) ^ (4 * ℓ N₁) =
              Real.exp ((4 * (ℓ N₁ : ℝ) + 1) * Real.log (ℓ N₁ : ℝ)) := by
            rw [← pow_succ', ← Real.rpow_natCast _ (4 * ℓ N₁ + 1), Real.rpow_def_of_pos hℓ_pos]
            push_cast
            ring_nf
          rw [hpow41, ← Real.exp_add]
        have hℓ_exp_ident :
            Real.exp (F_log N₁) * Real.exp (overlapExp d L (ℓ N₁)) =
              Real.exp (-K' * ((d : ℝ) - 2 * β N₁) * L + R N₁) := by
          rw [← Real.exp_add, overlapExp_eq_neg_mul_exponentU d N₁ (N₂ N₁) (ℓ N₁)
            (by omega : 1 ≤ d)]
          congr 1
          dsimp only [R, R_U, K', L]
          ring
        have hsum1 := (Finset.sum_le_sum hSB_term).trans_eq (by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc])
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (ℓ N₁), ∑ m ∈ Finset.Icc j (ℓ N₁),
            r ^ m * (2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
        calc (q₂ ^ 2)⁻¹ *
              (∑ j ∈ Finset.Icc 1 (ℓ N₁), ∑ m ∈ Finset.Icc j (ℓ N₁),
                r ^ m * (2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j))
            ≤ Real.exp (2 * (ℓ N₁ : ℝ)) *
                ((ℓ N₁ : ℝ) * (2 * (ℓ N₁ : ℝ) ^ (4 * ℓ N₁) *
                  (Real.exp (overlapExp d L 1) + Real.exp (overlapExp d L (ℓ N₁ / 2)) +
                    Real.exp (overlapExp d L (ℓ N₁))))) :=
              mul_le_mul hq₂_inv_sq_le hsum1 hsum_nn (Real.exp_pos _).le
          _ = 2 * (Real.exp (2 * (ℓ N₁ : ℝ)) * ((ℓ N₁ : ℝ) * (ℓ N₁ : ℝ) ^ (4 * ℓ N₁))) *
                (Real.exp (overlapExp d L 1) + Real.exp (overlapExp d L (ℓ N₁ / 2))) +
              2 * ((Real.exp (2 * (ℓ N₁ : ℝ)) * ((ℓ N₁ : ℝ) * (ℓ N₁ : ℝ) ^ (4 * ℓ N₁))) *
                Real.exp (overlapExp d L (ℓ N₁))) := by ring
          _ = δ₂ N₁ + 2 * Real.exp (-K' * ((d : ℝ) - 2 * β N₁) * L + R N₁) := by
              rw [hF_ident, hℓ_exp_ident]
      -- Combine halg with hμ₁_sq_eq, hq₂_SA_le, and hSB_sum
      let E_term := 2 * Real.exp (-K' * ((d : ℝ) - 2 * β N₁) * L + R N₁)
      have hE_nn : 0 ≤ E_term := by positivity
      have hδ1_nn : 0 ≤ δ₁ N₁ := by positivity
      have hδ2_nn : 0 ≤ δ₂ N₁ := by positivity
      have hq₁_ne : q₁ N₁ ^ 2 ≠ 0 := pow_ne_zero 2 hq₁_pos.ne'
      have hq₂_ne : q₂ ^ 2 ≠ 0 := pow_ne_zero 2 hq₂_pos.ne'
      have hpref_factor :
          pref * (q₂ ^ 2 + (∑ m ∈ Finset.Icc 1 (ℓ N₁), r ^ m) +
            ∑ j ∈ Finset.Icc 1 (ℓ N₁), ∑ m ∈ Finset.Icc j (ℓ N₁),
              r ^ m * (2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j)) =
          (q₁ N₁ ^ 2)⁻¹ *
            (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))) ^ 2 *
            (1 + (q₂ ^ 2)⁻¹ * (∑ m ∈ Finset.Icc 1 (ℓ N₁), r ^ m) +
              (q₂ ^ 2)⁻¹ * (∑ j ∈ Finset.Icc 1 (ℓ N₁), ∑ m ∈ Finset.Icc j (ℓ N₁),
                r ^ m * (2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ *
                  (ℓ N₁ : ℝ) ^ (2 * j))) := by
        rw [hμ₁_sq_eq]
        field_simp [hq₁_ne, hq₂_ne]
      have hprod_le :
          1 + δ₁ N₁ + (δ₂ N₁ + E_term) ≤ (1 + δ₁ N₁ + δ₂ N₁) * (1 + E_term) := by
        nlinarith
      have h1o₀ : 1 + o₀ N₁ = (q₁ N₁ ^ 2)⁻¹ * (1 + δ₁ N₁ + δ₂ N₁) := by
        dsimp only [o₀]
        ring
      refine halg.trans ?_
      change pref * (q₂ ^ 2 + (∑ m ∈ Finset.Icc 1 (ℓ N₁), r ^ m) +
          ∑ j ∈ Finset.Icc 1 (ℓ N₁), ∑ m ∈ Finset.Icc j (ℓ N₁),
            r ^ m * (2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j)) ≤
        (1 + o₀ N₁) *
          (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))) ^ 2 *
          (1 + E_term)
      rw [hpref_factor, h1o₀]
      have houter_nn : 0 ≤ (q₁ N₁ ^ 2)⁻¹ *
          (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))) ^ 2 :=
        by positivity
      calc (q₁ N₁ ^ 2)⁻¹ *
            (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))) ^ 2 *
            (1 + (q₂ ^ 2)⁻¹ * (∑ m ∈ Finset.Icc 1 (ℓ N₁), r ^ m) +
              (q₂ ^ 2)⁻¹ * (∑ j ∈ Finset.Icc 1 (ℓ N₁), ∑ m ∈ Finset.Icc j (ℓ N₁),
                r ^ m * (2 : ℝ) ^ j.choose d * ((N₂ N₁ : ℝ) ^ j)⁻¹ * (ℓ N₁ : ℝ) ^ (2 * j)))
          ≤ (q₁ N₁ ^ 2)⁻¹ *
              (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))) ^ 2 *
              (1 + δ₁ N₁ + (δ₂ N₁ + E_term)) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hq₂_SA_le) hSB_sum) houter_nn
        _ ≤ (q₁ N₁ ^ 2)⁻¹ *
              (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))) ^ 2 *
              ((1 + δ₁ N₁ + δ₂ N₁) * (1 + E_term)) :=
            mul_le_mul_of_nonneg_left hprod_le houter_nn
        _ = (q₁ N₁ ^ 2)⁻¹ * (1 + δ₁ N₁ + δ₂ N₁) *
              (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))) ^ 2 *
              (1 + E_term) := by ring
  -- Patch finitely many indices 1 ≤ N₁ < M₀ so the inequality holds for all N₁ ≥ 1
  rcases eventually_atTop.mp hev_bound with ⟨M₀, hM₀⟩
  let o : ℕ → ℝ := fun N₁ ↦
    if N₁ < M₀ then
      if N₂ N₁ < ℓ N₁ then 0
      else
        (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ^ 2 ∂(pairMeasure d N₁ (N₂ N₁))) /
          (∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))) ^ 2
    else o₀ N₁
  have ho_eq : o =ᶠ[atTop] o₀ := by
    filter_upwards [eventually_ge_atTop M₀] with N₁ hge
    have hnot : ¬ N₁ < M₀ := not_lt.mpr hge
    dsimp only [o]
    rw [ite_eq_right hnot]
  refine ⟨2, two_pos, K', hK'_pos, o, R, ho₀_zero.congr' ho_eq.symm, hR_O, ?_⟩
  intro N₁ hN₁
  by_cases hlt_M : N₁ < M₀
  · dsimp only [o]
    rw [ite_eq_left hlt_M]
    split_ifs with hlt_ℓ
    · have hW0 : ∀ p, commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p = 0 :=
        commonTupleCount_eq_zero_of_lt_right hlt_ℓ
      simp [hW0]
    · have hℓ_N₂ : ℓ N₁ ≤ N₂ N₁ := not_lt.mp hlt_ℓ
      have hℓ_N₁ : ℓ N₁ ≤ N₁ := hℓ_N₂.trans (hN₂_le N₁ hN₁)
      have hμ₁_pos :
          0 < ∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁)) := by
        rw [integral_commonTupleCount_eq]
        have h1 : 0 < (N₁.descFactorial (ℓ N₁) : ℝ) :=
          Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hℓ_N₁)
        have h2 : 0 < ((N₂ N₁).descFactorial (ℓ N₁) : ℝ) :=
          Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hℓ_N₂)
        positivity
      let μ₁ := ∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))
      let μ₂ := ∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ^ 2 ∂(pairMeasure d N₁ (N₂ N₁))
      have hμ₂_nn : 0 ≤ μ₂ := integral_nonneg fun _ ↦ sq_nonneg _
      have hμ₁_sq_ne : μ₁ ^ 2 ≠ 0 := pow_ne_zero 2 hμ₁_pos.ne'
      have h1 : μ₂ ≤ (1 + μ₂ / μ₁ ^ 2) * μ₁ ^ 2 := by
        calc μ₂ = (μ₂ / μ₁ ^ 2) * μ₁ ^ 2 := (div_mul_cancel₀ μ₂ hμ₁_sq_ne).symm
          _ ≤ (1 + μ₂ / μ₁ ^ 2) * μ₁ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg μ₁)
      have h2 : 1 ≤ 1 + 2 * Real.exp (-K' * ((d : ℝ) - 2 * β N₁) *
          Real.log (geomMeanSize N₁ (N₂ N₁)) + R N₁) :=
        le_add_of_nonneg_right (by positivity)
      calc μ₂ ≤ (1 + μ₂ / μ₁ ^ 2) * μ₁ ^ 2 * 1 := by linarith
        _ ≤ (1 + μ₂ / μ₁ ^ 2) * μ₁ ^ 2 *
              (1 + 2 * Real.exp (-K' * ((d : ℝ) - 2 * β N₁) *
                Real.log (geomMeanSize N₁ (N₂ N₁)) + R N₁)) :=
            mul_le_mul_of_nonneg_left h2 (hμ₂_nn.trans h1)
  · dsimp only [o]
    rw [ite_eq_right hlt_M]
    exact hM₀ N₁ (not_lt.mp hlt_M) hN₁

/-! ### 4. Paley–Zygmund bridge and lower-bound concentration -/

/-- **Paley–Zygmund second-moment bridge for `commonTupleCount`**: whenever $\mathbb{E}[W] > 0$,
$$\frac{\mathbb{E}[W]^2}{\mathbb{E}[W^2]} \le \mathbb{P}(\Gamma_1 \text{ and } \Gamma_2
  \text{ share a common induced subhypergraph of size } \ell).$$ -/
theorem div_integral_sq_le_pairMeasure_hasCommonInducedSubgraph {d N₁ N₂ ℓ : ℕ}
    (hpos : 0 < ∫ p, (commonTupleCount d N₁ N₂ ℓ p : ℝ) ∂(pairMeasure d N₁ N₂)) :
    (∫ p, (commonTupleCount d N₁ N₂ ℓ p : ℝ) ∂(pairMeasure d N₁ N₂)) ^ 2 /
      (∫ p, (commonTupleCount d N₁ N₂ ℓ p : ℝ) ^ 2 ∂(pairMeasure d N₁ N₂)) ≤
      (pairMeasure d N₁ N₂).real {p | HasCommonInducedSubgraph p.1 p.2 ℓ} := by
  have hpz := ProbabilityTheory.paley_zygmund_gt
    (memLp_commonTupleCount d N₁ N₂ ℓ 2)
    (Eventually.of_forall fun p ↦ Nat.cast_nonneg (commonTupleCount d N₁ N₂ ℓ p))
    hpos le_rfl zero_le_one
  have hev : {p : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂) |
      (0 : ℝ) * ∫ x, (commonTupleCount d N₁ N₂ ℓ x : ℝ) ∂(pairMeasure d N₁ N₂) <
        (commonTupleCount d N₁ N₂ ℓ p : ℝ)} =
      {p | HasCommonInducedSubgraph p.1 p.2 ℓ} := by
    ext p
    simp
  rw [hev] at hpz
  simpa using hpz

/-- **Second-moment lower bound**: let $d \ge 3$, $1 \le N_2(N_1) \le N_1$, and let
$(\varepsilon_{N_1})$ be a bounded sequence satisfying
$\varepsilon_{N_1} \gg \frac{\log \log N}{(\log N)^{1/(d - 1)}}$ as $N_1 \to \infty$, where
$N = \sqrt{N_1 N_2(N_1)}$. If $\lfloor x_{N_1} - \varepsilon_{N_1} \rfloor \le N_2(N_1)$
eventually, then
$$\mathbb{P}\bigl(\exists (I, J) \in
  \mathcal{A}_{N_1, \lfloor x_{N_1} - \varepsilon_{N_1}\rfloor}
  \times \mathcal{A}_{N_2(N_1), \lfloor x_{N_1} - \varepsilon_{N_1}\rfloor},\;
  \Gamma_{1, I} = \Gamma_{2, J}\bigr) \longrightarrow 1.$$ -/
theorem tendsto_prob_hasCommonInducedSubgraph_lower_one {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    {ε : ℕ → ℝ} (hε_bdd : IsBounded (Set.range ε))
    (hε_gg : Tendsto
      (fun N₁ ↦ ε N₁ /
        (Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))) /
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))))
      atTop atTop)
    (hN₂_ge : ∀ᶠ N₁ in atTop, ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋ ≤ (N₂ N₁ : ℤ)) :
    Tendsto
      (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
        {p | ∃ (I : Fin ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋.toNat ↪ Fin N₁)
          (J : Fin ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋.toNat ↪ Fin (N₂ N₁)),
          induceTuple p.1 I = induceTuple p.2 J})
      atTop (𝓝 1) := by
  let ℓ : ℕ → ℕ := fun N₁ ↦ ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋.toNat
  let β : ℕ → ℝ := fun N₁ ↦
    (⌊(scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) +
      (d : ℝ) / 2 - ε N₁⌋ : ℝ) -
      (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))
  rcases hε_bdd.subset_closedBall 0 with ⟨E_raw, hE_raw⟩
  let E : ℝ := max E_raw 0
  have hE0 : 0 ≤ E := le_max_right _ _
  have hE_bound : ∀ N₁, |ε N₁| ≤ E := fun N₁ ↦ by
    have h0 : |ε N₁| ≤ E_raw := by simpa [Real.dist_eq] using hE_raw (Set.mem_range_self N₁)
    exact h0.trans (le_max_left _ _)
  have hβ_bdd : IsBounded (Set.range β) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(d : ℝ) / 2 + E + 2, ?_⟩
    rintro _ ⟨N₁, rfl⟩
    let u := (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))
    have hfl_le : (⌊u + (d : ℝ) / 2 - ε N₁⌋ : ℝ) ≤ u + (d : ℝ) / 2 - ε N₁ := Int.floor_le _
    have hfl_gt : u + (d : ℝ) / 2 - ε N₁ - 1 < (⌊u + (d : ℝ) / 2 - ε N₁⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have hβ_le : β N₁ ≤ (d : ℝ) / 2 - ε N₁ := by dsimp only [β]; linarith
    have hβ_gt : (d : ℝ) / 2 - 1 - ε N₁ < β N₁ := by dsimp only [β]; linarith
    have hε_low : -E ≤ ε N₁ := neg_le_of_abs_le (hE_bound N₁)
    have hε_high : ε N₁ ≤ E := le_of_abs_le (hE_bound N₁)
    have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hd1_pos : 0 < (d : ℝ) - 1 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hlog_atTop := tendsto_log_geomMeanSize_atTop hN₂_pos
  have hu_atTop : Tendsto
      (fun N₁ ↦ (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)))
      atTop atTop :=
    (tendsto_rpow_atTop (div_pos one_pos hd1_pos)).comp
      (Filter.Tendsto.const_mul_atTop (scaleConst_pos d) hlog_atTop)
  have hfl_nonneg_ev : ∀ᶠ N₁ in atTop, 0 ≤ ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋ := by
    filter_upwards [eventually_ge_atTop 1, hu_atTop.eventually_ge_atTop (E + 1)] with N₁ hN1 hu_ge
    have htx := rpow_scaleConst_mul_log_add_eq_targetX d hN1 (hN₂_pos N₁ hN1)
    have hε_high : ε N₁ ≤ E := le_of_abs_le (hE_bound N₁)
    have hd0 : 0 ≤ (d : ℝ) / 2 := by positivity
    refine Int.floor_nonneg.mpr ?_
    rw [← htx]
    linarith
  have hℓ_ev : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁ := by
    filter_upwards [eventually_ge_atTop 1, hfl_nonneg_ev] with N₁ hN1 hfl0
    have htx := rpow_scaleConst_mul_log_add_eq_targetX d hN1 (hN₂_pos N₁ hN1)
    dsimp only [ℓ, β]
    have hcast : (⌊targetX d N₁ (N₂ N₁) - ε N₁⌋.toNat : ℝ) =
        (⌊targetX d N₁ (N₂ N₁) - ε N₁⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl0
    rw [hcast]
    have harg : (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) +
        (d : ℝ) / 2 - ε N₁ = targetX d N₁ (N₂ N₁) - ε N₁ := by rw [htx]
    rw [harg]
    ring
  have hℓ_le_N₂_ev : ∀ᶠ N₁ in atTop, ℓ N₁ ≤ N₂ N₁ := by
    filter_upwards [hfl_nonneg_ev, hN₂_ge] with N₁ hfl0 hge
    dsimp only [ℓ]
    have hcast : (⌊targetX d N₁ (N₂ N₁) - ε N₁⌋.toNat : ℤ) =
        ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋ := Int.toNat_of_nonneg hfl0
    omega
  rcases second_moment_upper_bound hd hN₂_pos hN₂_le hβ_bdd hℓ_ev with
    ⟨K, hK_pos, K', hK'_pos, o, R, ho_zero, hR_O, hsm⟩
  rcases hR_O.exists_nonneg with ⟨C_R, _, hCR⟩
  rw [isBigOWith_iff] at hCR
  have hd_2β : ∀ N₁, 2 * ε N₁ ≤ (d : ℝ) - 2 * β N₁ := fun N₁ ↦ by
    let u := (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))
    have hfl_le : (⌊u + (d : ℝ) / 2 - ε N₁⌋ : ℝ) ≤ u + (d : ℝ) / 2 - ε N₁ := Int.floor_le _
    have hβ_le : β N₁ ≤ (d : ℝ) / 2 - ε N₁ := by dsimp only [β]; linarith
    linarith
  have hexp_zero : Tendsto
      (fun N₁ ↦ Real.exp (-K' * ((d : ℝ) - 2 * β N₁) *
        Real.log (geomMeanSize N₁ (N₂ N₁)) + R N₁))
      atTop (𝓝 0) := by
    let Q : ℕ → ℝ := fun N₁ ↦
      ε N₁ / (Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))) /
        (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)))
    have hfactor_atBot : Tendsto (fun N₁ ↦ -2 * K' * Q N₁ + C_R) atTop atBot :=
      tendsto_atBot_add_const_right atTop C_R
        (tendsto_const_mul_atBot_of_neg (by linarith) |>.mpr hε_gg)
    have hΦ_atTop : Tendsto
        (fun N₁ ↦
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) *
            Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))))
        atTop atTop := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hrpow_top : Tendsto
          (fun N₁ ↦ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)))
          atTop atTop :=
        (tendsto_rpow_atTop (div_pos (by linarith) hd1_pos)).comp hlog_atTop
      exact hrpow_top.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hlog_atTop)
    have hprod_atBot := hfactor_atBot.atBot_mul_atTop₀ hΦ_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
      (Real.tendsto_exp_atBot.comp hprod_atBot)
    filter_upwards [hCR, hlog_atTop.eventually_ge_atTop (Real.exp 1)] with N₁ hCR_N hLe
    refine Real.exp_le_exp.mpr ?_
    let L := Real.log (geomMeanSize N₁ (N₂ N₁))
    have hL_pos : 0 < L := (Real.exp_pos 1).trans_le hLe
    have hlogL1 : 1 ≤ Real.log L := by
      have h := Real.log_le_log (Real.exp_pos 1) hLe
      rwa [Real.log_exp] at h
    have hlogL_pos : 0 < Real.log L := zero_lt_one.trans_le hlogL1
    have hΦ_nn : 0 ≤ L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L :=
      mul_nonneg (Real.rpow_nonneg hL_pos.le _) hlogL_pos.le
    have hR_le : R N₁ ≤ C_R * (L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L) := by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hΦ_nn] at hCR_N
      exact (le_abs_self _).trans hCR_N
    have hmain_le : -K' * ((d : ℝ) - 2 * β N₁) * L ≤ -2 * K' * ε N₁ * L := by
      have h1 : -K' * ((d : ℝ) - 2 * β N₁) ≤ -2 * K' * ε N₁ := by
        nlinarith [hd_2β N₁]
      exact mul_le_mul_of_nonneg_right h1 hL_pos.le
    have hQ_ident :
        Q N₁ * (L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L) = ε N₁ * L := by
      dsimp only [Q]
      have hrpow_pos : 0 < L ^ (1 / ((d : ℝ) - 1)) := Real.rpow_pos_of_pos hL_pos _
      have hrpow_sum : L ^ (1 / ((d : ℝ) - 1)) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) = L := by
        rw [← Real.rpow_add hL_pos]
        have hexp : 1 / ((d : ℝ) - 1) + ((d : ℝ) - 2) / ((d : ℝ) - 1) = 1 := by
          field_simp [hd1_pos.ne']
          ring
        rw [hexp, Real.rpow_one]
      calc (ε N₁ / (Real.log L / L ^ (1 / ((d : ℝ) - 1)))) *
            (L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L)
          = ε N₁ * (L ^ (1 / ((d : ℝ) - 1)) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))) *
              (Real.log L / Real.log L) := by
              field_simp [hlogL_pos.ne', hrpow_pos.ne']
        _ = ε N₁ * L := by rw [hrpow_sum, div_self hlogL_pos.ne', mul_one]
    calc -K' * ((d : ℝ) - 2 * β N₁) * L + R N₁
        ≤ -2 * K' * ε N₁ * L + C_R * (L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L) :=
          add_le_add hmain_le hR_le
      _ = -2 * K' * (ε N₁ * L) +
            C_R * (L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L) := by ring
      _ = (-2 * K' * Q N₁ + C_R) * (L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log L) := by
          rw [← hQ_ident]
          ring
  let A : ℕ → ℝ := fun N₁ ↦
    (1 + o N₁) *
      (1 + K * Real.exp (-K' * ((d : ℝ) - 2 * β N₁) *
        Real.log (geomMeanSize N₁ (N₂ N₁)) + R N₁))
  have hA_one : Tendsto A atTop (𝓝 1) := by
    have h1 : Tendsto (fun N₁ ↦ 1 + o N₁) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ho_zero
    have h2 : Tendsto
        (fun N₁ ↦ 1 + K * Real.exp (-K' * ((d : ℝ) - 2 * β N₁) *
          Real.log (geomMeanSize N₁ (N₂ N₁)) + R N₁))
        atTop (𝓝 1) := by
      have hKexp : Tendsto
          (fun N₁ ↦ K * Real.exp (-K' * ((d : ℝ) - 2 * β N₁) *
            Real.log (geomMeanSize N₁ (N₂ N₁)) + R N₁))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hexp_zero
      simpa using tendsto_const_nhds.add hKexp
    simpa [A] using h1.mul h2
  have hA_inv_one : Tendsto (fun N₁ ↦ (A N₁)⁻¹) atTop (𝓝 1) := by
    simpa using hA_one.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA_inv_one tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 1, hℓ_le_N₂_ev,
    hA_one.eventually (lt_mem_nhds zero_lt_one)] with N₁ hN1 hℓ_N₂ hA_pos
  have hℓ_N₁ : ℓ N₁ ≤ N₁ := hℓ_N₂.trans (hN₂_le N₁ hN1)
  let μ₁ := ∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁))
  let μ₂ := ∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ^ 2 ∂(pairMeasure d N₁ (N₂ N₁))
  have hμ₁_pos : 0 < μ₁ := by
    dsimp only [μ₁]
    rw [integral_commonTupleCount_eq]
    have h1 : 0 < (N₁.descFactorial (ℓ N₁) : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hℓ_N₁)
    have h2 : 0 < ((N₂ N₁).descFactorial (ℓ N₁) : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hℓ_N₂)
    positivity
  have hμ₂_pos : 0 < μ₂ :=
    ProbabilityTheory.integral_sq_pos_of_integral_pos
      (memLp_commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) 2) hμ₁_pos
  have hsm_N : μ₂ ≤ μ₁ ^ 2 * A N₁ := by
    have h := hsm N₁ hN1
    dsimp only [μ₁, μ₂, A] at h ⊢
    linarith
  have hinv_le : (A N₁)⁻¹ ≤ μ₁ ^ 2 / μ₂ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hA_pos hμ₂_pos]
    linarith
  exact hinv_le.trans (div_integral_sq_le_pairMeasure_hasCommonInducedSubgraph hμ₁_pos)

/-- **High-probability lower bound on `largestCommonInducedSize`**: under the hypotheses of
`tendsto_prob_hasCommonInducedSubgraph_lower_one`, the largest common induced subhypergraph of
$\Gamma_1$ and $\Gamma_2$ has size at least $\lfloor x_{N_1} - \varepsilon_{N_1} \rfloor$ with
probability tending to $1$ as $N_1 \to \infty$. -/
theorem tendsto_prob_largestCommonInducedSize_ge_floor_sub {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    {ε : ℕ → ℝ} (hε_bdd : IsBounded (Set.range ε))
    (hε_gg : Tendsto
      (fun N₁ ↦ ε N₁ /
        (Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))) /
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))))
      atTop atTop)
    (hN₂_ge : ∀ᶠ N₁ in atTop, ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋ ≤ (N₂ N₁ : ℤ)) :
    Tendsto
      (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
        {p | ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋ ≤ (largestCommonInducedSize p.1 p.2 : ℤ)})
      atTop (𝓝 1) := by
  have hone := tendsto_prob_hasCommonInducedSubgraph_lower_one hd hN₂_pos hN₂_le hε_bdd hε_gg hN₂_ge
  rcases hε_bdd.subset_closedBall 0 with ⟨E_raw, hE_raw⟩
  let E : ℝ := max E_raw 0
  have hE_bound : ∀ N₁, |ε N₁| ≤ E := fun N₁ ↦ by
    have h0 : |ε N₁| ≤ E_raw := by simpa [Real.dist_eq] using hE_raw (Set.mem_range_self N₁)
    exact h0.trans (le_max_left _ _)
  have hd1_pos : 0 < (d : ℝ) - 1 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hu_atTop : Tendsto
      (fun N₁ ↦ (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)))
      atTop atTop :=
    (tendsto_rpow_atTop (div_pos one_pos hd1_pos)).comp
      (Filter.Tendsto.const_mul_atTop (scaleConst_pos d) (tendsto_log_geomMeanSize_atTop hN₂_pos))
  refine hone.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hu_atTop.eventually_ge_atTop (E + 1)] with N₁ hN1 hu_ge
  have htx := rpow_scaleConst_mul_log_add_eq_targetX d hN1 (hN₂_pos N₁ hN1)
  have hε_high : ε N₁ ≤ E := le_of_abs_le (hE_bound N₁)
  have hd0 : 0 ≤ (d : ℝ) / 2 := by positivity
  have hfl0 : 0 ≤ ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋ := by
    refine Int.floor_nonneg.mpr ?_
    rw [← htx]
    linarith
  let k : ℕ := ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋.toNat
  have hk_int : (k : ℤ) = ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋ := Int.toNat_of_nonneg hfl0
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, ← hasCommonInducedSubgraph_iff,
    ← le_largestCommonInducedSize_iff (by omega : 1 ≤ d)]
  omega

end Papers.arxiv_2405_04670
