module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman Robin Goswami, "Decomposition of
   Approximately Monotone and Convex Sequences", arXiv:2404.15362 (v1),
   https://arxiv.org/abs/2404.15362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2404_15362.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximation and Decomposition of Approximately Monotone and Convex Sequences

Formalization of the main sequence approximation and decomposition theorems in Section 1 of
Angshuman Robin Goswami, *Decomposition of Approximately Monotone and Convex Sequences*
(`arXiv:2404.15362v1`), including a self-contained proof of Páles's `ε`-monotone approximation
lemma under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.15362».pales_epsMonotoneOn_decomp`: Páles's `ε`-monotone function
  approximation on arbitrary `s : Set ℝ` (`main.tex:249`).
- `Papers.«arxiv-2404.15362».thm3_epsMonotoneSeq_interp_and_approx`: Theorem 3 (`T3`), piecewise
  linear `ε`-monotone interpolation and monotone sequence approximation within `ε / 2`.
- `Papers.«arxiv-2404.15362».prop6_cauchySeq_isEpsMonotoneSeq`: Proposition 6 (`P6`), every Cauchy
  sequence is `ε`-monotone for some `ε ≥ 0`.
- `Papers.«arxiv-2404.15362».cor33_cauchySeq_monotone_tendsto`: Corollary 33 (`C33`), monotone
  sequence sharing the limit of a real Cauchy sequence.
- `Papers.«arxiv-2404.15362».thm15_convexSeq_iff_convexOn_interp`: Theorem 15 (`T15`),
  equivalence between convex sequences and convex functions on `[0, ∞)` via piecewise-linear
  interpolation.
- `Papers.«arxiv-2404.15362».prop20000_add_isEpsConvexSeq`: Proposition 20000 (`P20000`), sum of
  a convex sequence and an `(ε / 2)`-Hölder sequence is `ε`-convex.
- `Papers.«arxiv-2404.15362».thm9_epsConvexSeq_interp_and_decomp`: Theorem 9 (`T9`), `ε`-convex
  interpolation and decomposition of an `ε`-convex sequence into a convex sequence plus a
  Lipschitz sequence of modulus at most `ε`.
- `Papers.«arxiv-2404.15362».thm9999_comp_convexSeq`: Theorem 9999 (`T9999`), composition of a
  non-decreasing convex function on `[0, ∞)` with a non-decreasing non-negative convex sequence.

## Source correspondence

- `T3` (`main.tex:220`): `pales_epsMonotoneOn_decomp`, `thm3_epsMonotoneSeq_interp_and_approx`.
- `P6` (`main.tex:259`): `prop6_cauchySeq_isEpsMonotoneSeq`.
- `C33` (`main.tex:279`): `cor33_cauchySeq_monotone_tendsto`.
- `T15` (`main.tex:325`): `thm15_convexSeq_iff_convexOn_interp`.
- `P20000` (`main.tex:403`): `prop20000_add_isEpsConvexSeq`.
- `T9` (`main.tex:422`): `thm9_epsConvexSeq_interp_and_decomp`.
- `T9999` (`main.tex:464`): `thm9999_comp_convexSeq`.
-/

@[expose] public section

namespace Papers.arxiv_2404_15362

open Set Filter MeasureTheory

/-! ### Páles's `ε`-monotone function approximation and Theorem 3 -/

/-- **Páles's `ε`-monotone approximation lemma (`main.tex:249`)**: Any `ε`-monotone function
`f : ℝ → ℝ` on `s : Set ℝ` (`0 ≤ ε`) is uniformly approximated within `ε / 2` on `s` by a
non-decreasing function `g` on `s`. -/
theorem pales_epsMonotoneOn_decomp {ε : ℝ} (hε : 0 ≤ ε) {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsEpsMonotoneOn ε s f) :
    ∃ g : ℝ → ℝ, MonotoneOn g s ∧ ∀ x ∈ s, |f x - g x| ≤ ε / 2 := by
  let S : ℝ → Set ℝ := fun x ↦ f '' {t ∈ s | t ≤ x}
  have hSne : ∀ x ∈ s, (S x).Nonempty := fun x hx ↦ ⟨f x, x, ⟨hx, le_rfl⟩, rfl⟩
  have hSbdd : ∀ x ∈ s, BddAbove (S x) := by
    intro x hx
    refine ⟨f x + ε, ?_⟩
    rintro _ ⟨t, ⟨ht, htx⟩, rfl⟩
    rcases eq_or_lt_of_le htx with rfl | hlt
    · linarith
    · exact hf t ht x hx hlt
  refine ⟨fun x ↦ sSup (S x) - ε / 2, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub : S x ⊆ S y := image_mono fun t ⟨ht, htx⟩ ↦ ⟨ht, htx.trans hxy⟩
    exact sub_le_sub_right (csSup_le_csSup (hSbdd y hy) (hSne x hx) hsub) _
  · have hlow : f x ≤ sSup (S x) := le_csSup (hSbdd x hx) ⟨x, ⟨hx, le_rfl⟩, rfl⟩
    have hhigh : sSup (S x) ≤ f x + ε := by
      refine csSup_le (hSne x hx) ?_
      rintro _ ⟨t, ⟨ht, htx⟩, rfl⟩
      rcases eq_or_lt_of_le htx with rfl | hlt
      · linarith
      · exact hf t ht x hx hlt
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma pwlInterp_mem_Icc_endpoints (u : ℕ → ℝ) {n : ℕ} {x : ℝ}
    (hx : x ∈ Icc (n : ℝ) (n + 1)) :
    min (u n) (u (n + 1)) ≤ pwlInterp u x ∧ pwlInterp u x ≤ max (u n) (u (n + 1)) := by
  rw [pwlInterp_eq_of_mem_Icc u hx]
  have ha : 0 ≤ (n + 1 : ℝ) - x := by linarith [hx.2]
  have hb : 0 ≤ x - (n : ℝ) := by linarith [hx.1]
  have hsum : ((n + 1 : ℝ) - x) + (x - (n : ℝ)) = 1 := by ring
  constructor
  · calc min (u n) (u (n + 1))
        = (((n + 1 : ℝ) - x) + (x - (n : ℝ))) * min (u n) (u (n + 1)) := by rw [hsum, one_mul]
      _ = ((n + 1 : ℝ) - x) * min (u n) (u (n + 1)) +
            (x - (n : ℝ)) * min (u n) (u (n + 1)) := add_mul _ _ _
      _ ≤ ((n + 1 : ℝ) - x) * u n + (x - (n : ℝ)) * u (n + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  · calc ((n + 1 : ℝ) - x) * u n + (x - (n : ℝ)) * u (n + 1)
        ≤ ((n + 1 : ℝ) - x) * max (u n) (u (n + 1)) +
            (x - (n : ℝ)) * max (u n) (u (n + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (((n + 1 : ℝ) - x) + (x - (n : ℝ))) * max (u n) (u (n + 1)) := (add_mul _ _ _).symm
      _ = max (u n) (u (n + 1)) := by rw [hsum, one_mul]

/-- **Theorem 3 (`T3`)**: Let `0 ≤ ε` and `u : ℕ → ℝ` be an `ε`-monotone sequence. Then:
1. There exists `f : ℝ → ℝ` continuous on `[0, ∞)`, differentiable almost everywhere on `[0, ∞)`,
   `ε`-monotone on `[0, ∞)`, and satisfying `f n = u n` for all `n : ℕ`;
2. There exists a non-decreasing sequence `v : ℕ → ℝ` satisfying `|u n - v n| ≤ ε / 2` for all
   `n : ℕ`. -/
theorem thm3_epsMonotoneSeq_interp_and_approx {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ}
    (hu : IsEpsMonotoneSeq ε u) :
    (∃ f : ℝ → ℝ, ContinuousOn f (Ici (0 : ℝ)) ∧
      (∀ᵐ x ∂(volume.restrict (Ici (0 : ℝ))), DifferentiableAt ℝ f x) ∧
      IsEpsMonotoneOn ε (Ici (0 : ℝ)) f ∧
      ∀ n : ℕ, f n = u n) ∧
    (∃ v : ℕ → ℝ, Monotone v ∧ ∀ n : ℕ, |u n - v n| ≤ ε / 2) := by
  have hfeps : IsEpsMonotoneOn ε (Ici (0 : ℝ)) (pwlInterp u) := by
    intro x hx0 y hy0 hxy
    set n₁ := ⌊x⌋₊
    set n₂ := ⌊y⌋₊
    have hxIcc : x ∈ Icc (n₁ : ℝ) (n₁ + 1) := ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
    have hyIcc : y ∈ Icc (n₂ : ℝ) (n₂ + 1) := ⟨Nat.floor_le hy0, (Nat.lt_floor_add_one y).le⟩
    have hn12 : n₁ ≤ n₂ := Nat.floor_mono hxy.le
    rcases eq_or_lt_of_le hn12 with h_eq | h_lt
    · rw [← h_eq] at hyIcc
      rw [pwlInterp_eq_of_mem_Icc u hxIcc, pwlInterp_eq_of_mem_Icc u hyIcc]
      have hdiff : ((n₁ + 1 : ℝ) - x) * u n₁ + (x - (n₁ : ℝ)) * u (n₁ + 1) -
          (((n₁ + 1 : ℝ) - y) * u n₁ + (y - (n₁ : ℝ)) * u (n₁ + 1)) =
          (y - x) * (u n₁ - u (n₁ + 1)) := by ring
      have hstep : u n₁ - u (n₁ + 1) ≤ ε := by
        linarith [hu n₁ (n₁ + 1) (Nat.lt_succ_self n₁)]
      have hyx0 : 0 ≤ y - x := sub_nonneg.mpr hxy.le
      have hyx1 : y - x ≤ 1 := by linarith [hyIcc.2, hxIcc.1]
      have hmul : (y - x) * (u n₁ - u (n₁ + 1)) ≤ ε := by
        rcases le_or_gt (u n₁ - u (n₁ + 1)) 0 with hle0 | hgt0
        · exact (mul_nonpos_of_nonneg_of_nonpos hyx0 hle0).trans hε
        · calc (y - x) * (u n₁ - u (n₁ + 1)) ≤ 1 * (u n₁ - u (n₁ + 1)) :=
                mul_le_mul_of_nonneg_right hyx1 hgt0.le
            _ ≤ ε := by linarith
      linarith
    · have hxmax := (pwlInterp_mem_Icc_endpoints u hxIcc).2
      have hymin := (pwlInterp_mem_Icc_endpoints u hyIcc).1
      have hpair : ∀ a ∈ ({n₁, n₁ + 1} : Finset ℕ), ∀ b ∈ ({n₂, n₂ + 1} : Finset ℕ),
          u a ≤ u b + ε := by
        intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        have ha_le : a ≤ n₁ + 1 := by rcases ha with rfl | rfl <;> omega
        have hb_ge : n₂ ≤ b := by rcases hb with rfl | rfl <;> omega
        rcases eq_or_lt_of_le (show a ≤ b by omega) with rfl | hab
        · linarith
        · exact hu a b hab
      have hmax_le : max (u n₁) (u (n₁ + 1)) ≤ min (u n₂) (u (n₂ + 1)) + ε := by
        rw [← min_add_add_right]
        refine max_le (le_min ?_ ?_) (le_min ?_ ?_)
        · exact hpair n₁ (by simp) n₂ (by simp)
        · exact hpair n₁ (by simp) (n₂ + 1) (by simp)
        · exact hpair (n₁ + 1) (by simp) n₂ (by simp)
        · exact hpair (n₁ + 1) (by simp) (n₂ + 1) (by simp)
      linarith
  refine ⟨⟨pwlInterp u, continuousOn_pwlInterp u, ae_differentiableOn_pwlInterp u,
    hfeps, pwlInterp_natCast u⟩, ?_⟩
  obtain ⟨g, hg_mon, hg_approx⟩ := pales_epsMonotoneOn_decomp hε hfeps
  refine ⟨fun n ↦ g n, fun m n hmn ↦ hg_mon (Nat.cast_nonneg m) (Nat.cast_nonneg n)
    (Nat.cast_le.mpr hmn), fun n ↦ ?_⟩
  simpa using hg_approx n (Nat.cast_nonneg n)

/-! ### Cauchy sequences and approximate monotonicity (`P6`, `C33`) -/

/-- **Proposition 6 (`P6`)**: Every Cauchy sequence `u : ℕ → ℝ` is `ε`-monotone for some
`ε ≥ 0`. -/
theorem prop6_cauchySeq_isEpsMonotoneSeq {u : ℕ → ℝ} (hu : CauchySeq u) :
    ∃ ε : ℝ, 0 ≤ ε ∧ IsEpsMonotoneSeq ε u := by
  obtain ⟨r, hr⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  let γ : ℝ := ∑ k ∈ Finset.range (r + 1), |u k|
  have hγ : 0 ≤ γ := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hbound : ∀ p : ℕ, p ≤ r → |u p| ≤ γ := fun p hp ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
  refine ⟨2 * γ + 1, by linarith, fun m n hmn ↦ ?_⟩
  rcases le_or_gt n r with hnr | hrn
  · have hm := le_abs_self (u m)
    have hn := neg_le_abs (u n)
    have h1 := hbound m (hmn.le.trans hnr)
    have h2 := hbound n hnr
    linarith
  · rcases le_or_gt r m with hrm | hmr
    · have hdist : |u m - u n| ≤ 1 := by
        simpa [Real.dist_eq] using (hr m hrm n (hrm.trans hmn.le)).le
      have h1 := (abs_le.mp hdist).2
      linarith
    · have hdist : |u r - u n| ≤ 1 := by
        simpa [Real.dist_eq] using (hr r le_rfl n hrn.le).le
      have h1 := le_abs_self (u m)
      have h2 := neg_le_abs (u r)
      have h3 := hbound m hmr.le
      have h4 := hbound r le_rfl
      have h5 := (abs_le.mp hdist).2
      linarith

/-- **Corollary 33 (`C33`)**: For every Cauchy sequence `u : ℕ → ℝ`, there exists a
non-decreasing sequence `v : ℕ → ℝ` converging to the same limit as `u`. -/
theorem cor33_cauchySeq_monotone_tendsto {u : ℕ → ℝ} (hu : CauchySeq u) :
    ∃ v : ℕ → ℝ, Monotone v ∧ ∀ l : ℝ, Tendsto u atTop (nhds l) → Tendsto v atTop (nhds l) := by
  obtain ⟨l₀, hl₀⟩ := cauchySeq_tendsto_of_complete hu
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hl₀ 1 zero_lt_one
  have hu_bdd : BddBelow (range u) := by
    refine ⟨min (l₀ - 1) (-(∑ k ∈ Finset.range N₀, |u k|)), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases le_or_gt N₀ n with hn | hn
    · have hdist : |u n - l₀| < 1 := by simpa [Real.dist_eq] using hN₀ n hn
      exact (min_le_left _ _).trans (by linarith [(abs_lt.mp hdist).1])
    · have hle : |u n| ≤ ∑ k ∈ Finset.range N₀, |u k| :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) (Finset.mem_range.mpr hn)
      exact (min_le_right _ _).trans (by linarith [neg_le_abs (u n)])
  let v : ℕ → ℝ := fun n ↦ sInf (u '' Ici n)
  have hNe : ∀ n : ℕ, (u '' Ici n).Nonempty := fun n ↦ ⟨u n, n, mem_Ici.mpr le_rfl, rfl⟩
  have hBdd : ∀ n : ℕ, BddBelow (u '' Ici n) := fun n ↦ hu_bdd.mono (image_subset_range _ _)
  have hv_mon : Monotone v := fun m n hmn ↦
    csInf_le_csInf (hBdd m) (hNe n) (image_mono (Ici_subset_Ici.mpr hmn))
  refine ⟨v, hv_mon, fun l hl ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hl ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hl (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hupper : v n ≤ u n := csInf_le (hBdd n) ⟨n, mem_Ici.mpr le_rfl, rfl⟩
  have hlower : l - ε / 2 ≤ v n := by
    refine le_csInf (hNe n) ?_
    rintro _ ⟨k, hk, rfl⟩
    have hdist : |u k - l| < ε / 2 := by
      simpa [Real.dist_eq] using hN k (hn.trans hk)
    linarith [(abs_lt.mp hdist).1]
  have hdist_n : |u n - l| < ε / 2 := by
    simpa [Real.dist_eq] using hN n hn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [(abs_lt.mp hdist_n).2]⟩

/-! ### Slope bounds for piecewise-linear interpolation and Theorems 15 & 9 -/

private lemma pwlInterp_sub_of_mem_Icc (u : ℕ → ℝ) {n : ℕ} {x y : ℝ}
    (hx : x ∈ Icc (n : ℝ) (n + 1)) (hy : y ∈ Icc (n : ℝ) (n + 1)) :
    pwlInterp u y - pwlInterp u x = (y - x) * (u (n + 1) - u n) := by
  rw [pwlInterp_eq_of_mem_Icc u hx, pwlInterp_eq_of_mem_Icc u hy]
  ring

private lemma pwlInterp_secant_bounds (u : ℕ → ℝ) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) :
    ∃ i ∈ Icc ⌊x⌋₊ ⌊y⌋₊, ∃ j ∈ Icc ⌊x⌋₊ ⌊y⌋₊,
      u (i + 1) - u i ≤ (pwlInterp u y - pwlInterp u x) / (y - x) ∧
      (pwlInterp u y - pwlInterp u x) / (y - x) ≤ u (j + 1) - u j := by
  set n₁ := ⌊x⌋₊
  set n₂ := ⌊y⌋₊
  have hy0 : 0 ≤ y := hx0.trans hxy.le
  have hxIcc : x ∈ Icc (n₁ : ℝ) (n₁ + 1) := ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
  have hyIcc : y ∈ Icc (n₂ : ℝ) (n₂ + 1) := ⟨Nat.floor_le hy0, (Nat.lt_floor_add_one y).le⟩
  have hn12 : n₁ ≤ n₂ := Nat.floor_mono hxy.le
  rcases eq_or_lt_of_le hn12 with h_eq | h_lt
  · refine ⟨n₁, ⟨le_rfl, hn12⟩, n₁, ⟨le_rfl, hn12⟩, ?_, ?_⟩
    · have hyIcc' : y ∈ Icc (n₁ : ℝ) (n₁ + 1) := h_eq ▸ hyIcc
      rw [pwlInterp_sub_of_mem_Icc u hxIcc hyIcc', mul_div_cancel_left₀ _ (sub_ne_zero.mpr hxy.ne')]
    · have hyIcc' : y ∈ Icc (n₁ : ℝ) (n₁ + 1) := h_eq ▸ hyIcc
      rw [pwlInterp_sub_of_mem_Icc u hxIcc hyIcc', mul_div_cancel_left₀ _ (sub_ne_zero.mpr hxy.ne')]
  · set m := n₂ - n₁
    have hm1 : 1 ≤ m := by omega
    have hn2_eq : n₁ + m = n₂ := by omega
    let pt : ℕ → ℝ := fun k ↦ if k = 0 then x else (n₁ + k : ℕ)
    have hpt_step : ∀ k ∈ Finset.range m,
        pt k ∈ Icc ((n₁ + k : ℕ) : ℝ) ((n₁ + k : ℕ) + 1) ∧
        pt (k + 1) ∈ Icc ((n₁ + k : ℕ) : ℝ) ((n₁ + k : ℕ) + 1) ∧
        pt k < pt (k + 1) := by
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      cases k with
      | zero =>
        simp only [pt, ↓reduceIte, Nat.add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.cast_zero, Nat.cast_add, Nat.cast_one]
        exact ⟨⟨hxIcc.1, by linarith [hxIcc.2]⟩, ⟨by linarith, by linarith⟩,
          by linarith [Nat.lt_floor_add_one x]⟩
      | succ k =>
        simp only [pt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
          Nat.cast_one]
        exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
    rcases eq_or_lt_of_le hyIcc.1 with hyn2 | hyn2_lt
    · let a : ℕ → ℝ := fun k ↦ pwlInterp u (pt (k + 1)) - pwlInterp u (pt k)
      let b : ℕ → ℝ := fun k ↦ pt (k + 1) - pt k
      have hb_pos : ∀ k ∈ Finset.range m, 0 < b k := fun k hk ↦
        sub_pos.mpr (hpt_step k hk).2.2
      have hsum_a : ∑ k ∈ Finset.range m, a k = pwlInterp u y - pwlInterp u x := by
        rw [Finset.sum_range_sub (fun k ↦ pwlInterp u (pt k)) m]
        have hpt0 : pt 0 = x := rfl
        have hptm : pt m = y := by
          simp only [pt, show m ≠ 0 by omega, ↓reduceIte, hn2_eq, ← hyn2]
        rw [hpt0, hptm]
      have hsum_b : ∑ k ∈ Finset.range m, b k = y - x := by
        rw [Finset.sum_range_sub pt m]
        have hpt0 : pt 0 = x := rfl
        have hptm : pt m = y := by
          simp only [pt, show m ≠ 0 by omega, ↓reduceIte, hn2_eq, ← hyn2]
        rw [hpt0, hptm]
      obtain ⟨k₁, hk₁, k₂, hk₂, hmin, hmax⟩ := lemma22_mediant_le hm1 a b hb_pos
      rw [hsum_a, hsum_b] at hmin hmax
      have hratio : ∀ k ∈ Finset.range m, a k / b k = u (n₁ + k + 1) - u (n₁ + k) := by
        intro k hk
        obtain ⟨h1, h2, hlt⟩ := hpt_step k hk
        dsimp only [a, b]
        rw [pwlInterp_sub_of_mem_Icc u h1 h2, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hratio k₁ hk₁] at hmin
      rw [hratio k₂ hk₂] at hmax
      have hk₁m := Finset.mem_range.mp hk₁
      have hk₂m := Finset.mem_range.mp hk₂
      exact ⟨n₁ + k₁, ⟨by omega, by omega⟩, n₁ + k₂, ⟨by omega, by omega⟩, hmin, hmax⟩
    · let a : ℕ → ℝ := fun k ↦
        if k < m then pwlInterp u (pt (k + 1)) - pwlInterp u (pt k)
        else pwlInterp u y - pwlInterp u (n₂ : ℝ)
      let b : ℕ → ℝ := fun k ↦
        if k < m then pt (k + 1) - pt k else y - (n₂ : ℝ)
      have hb_pos : ∀ k ∈ Finset.range (m + 1), 0 < b k := by
        intro k hk
        by_cases hkm : k < m
        · simp only [b, hkm, ↓reduceIte]
          exact sub_pos.mpr (hpt_step k (Finset.mem_range.mpr hkm)).2.2
        · simp only [b, hkm, ↓reduceIte]
          exact sub_pos.mpr hyn2_lt
      have hsum_a : ∑ k ∈ Finset.range (m + 1), a k = pwlInterp u y - pwlInterp u x := by
        rw [Finset.sum_range_succ]
        have hinit : ∑ k ∈ Finset.range m, a k = pwlInterp u (n₂ : ℝ) - pwlInterp u x := by
          have hcongr : ∑ k ∈ Finset.range m, a k =
              ∑ k ∈ Finset.range m, (pwlInterp u (pt (k + 1)) - pwlInterp u (pt k)) :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp only [a, Finset.mem_range.mp hk, ↓reduceIte]
          rw [hcongr, Finset.sum_range_sub (fun k ↦ pwlInterp u (pt k)) m]
          have hpt0 : pt 0 = x := rfl
          have hptm : pt m = (n₂ : ℝ) := by
            simp only [pt, show m ≠ 0 by omega, ↓reduceIte, hn2_eq]
          rw [hpt0, hptm]
        have hlast : a m = pwlInterp u y - pwlInterp u (n₂ : ℝ) := by
          simp only [a, lt_irrefl, ↓reduceIte]
        rw [hinit, hlast]
        ring
      have hsum_b : ∑ k ∈ Finset.range (m + 1), b k = y - x := by
        rw [Finset.sum_range_succ]
        have hinit : ∑ k ∈ Finset.range m, b k = (n₂ : ℝ) - x := by
          have hcongr : ∑ k ∈ Finset.range m, b k =
              ∑ k ∈ Finset.range m, (pt (k + 1) - pt k) :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp only [b, Finset.mem_range.mp hk, ↓reduceIte]
          rw [hcongr, Finset.sum_range_sub pt m]
          have hpt0 : pt 0 = x := rfl
          have hptm : pt m = (n₂ : ℝ) := by
            simp only [pt, show m ≠ 0 by omega, ↓reduceIte, hn2_eq]
          rw [hpt0, hptm]
        have hlast : b m = y - (n₂ : ℝ) := by
          simp only [b, lt_irrefl, ↓reduceIte]
        rw [hinit, hlast]
        ring
      obtain ⟨k₁, hk₁, k₂, hk₂, hmin, hmax⟩ :=
        lemma22_mediant_le (by omega : 1 ≤ m + 1) a b hb_pos
      rw [hsum_a, hsum_b] at hmin hmax
      have hratio : ∀ k ∈ Finset.range (m + 1), a k / b k = u (n₁ + k + 1) - u (n₁ + k) := by
        intro k hk
        by_cases hkm : k < m
        · simp only [a, b, hkm, ↓reduceIte]
          obtain ⟨h1, h2, hlt⟩ := hpt_step k (Finset.mem_range.mpr hkm)
          rw [pwlInterp_sub_of_mem_Icc u h1 h2, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hlt.ne')]
        · have hkm_eq : k = m := by have := Finset.mem_range.mp hk; omega
          subst hkm_eq
          simp only [a, b, lt_irrefl, ↓reduceIte, hn2_eq]
          rw [pwlInterp_sub_of_mem_Icc u ⟨le_rfl, by linarith⟩ hyIcc,
            mul_div_cancel_left₀ _ (sub_ne_zero.mpr hyn2_lt.ne')]
      rw [hratio k₁ hk₁] at hmin
      rw [hratio k₂ hk₂] at hmax
      have hk₁m := Finset.mem_range.mp hk₁
      have hk₂m := Finset.mem_range.mp hk₂
      exact ⟨n₁ + k₁, ⟨by omega, by omega⟩, n₁ + k₂, ⟨by omega, by omega⟩, hmin, hmax⟩

/-- **Theorem 15 (`T15`)**:
1. For any convex sequence `u : ℕ → ℝ`, there exists a continuous, almost everywhere
   differentiable convex function `f : ℝ → ℝ` on `[0, ∞)` satisfying `f n = u n` for all `n : ℕ`;
2. Conversely, if `f : ℝ → ℝ` is convex on `[0, ∞)`, then `n ↦ f n` is a convex sequence. -/
theorem thm15_convexSeq_iff_convexOn_interp :
    (∀ u : ℕ → ℝ, IsConvexSeq u →
      ∃ f : ℝ → ℝ, ContinuousOn f (Ici (0 : ℝ)) ∧
        (∀ᵐ x ∂(volume.restrict (Ici (0 : ℝ))), DifferentiableAt ℝ f x) ∧
        ConvexOn ℝ (Ici (0 : ℝ)) f ∧
        ∀ n : ℕ, f n = u n) ∧
    (∀ f : ℝ → ℝ, ConvexOn ℝ (Ici (0 : ℝ)) f → IsConvexSeq (fun n : ℕ ↦ f n)) := by
  refine ⟨fun u hu ↦ ?_, fun f hf n hn ↦ ?_⟩
  · refine ⟨pwlInterp u, continuousOn_pwlInterp u, ae_differentiableOn_pwlInterp u, ?_,
      pwlInterp_natCast u⟩
    refine convexOn_of_slope_mono_adjacent (convex_Ici (0 : ℝ)) fun {x y z} hx0 hz0 hxy hyz ↦ ?_
    have hy0 : y ∈ Ici (0 : ℝ) := le_trans hx0 hxy.le
    obtain ⟨_, _, j, hj, _, hmax⟩ := pwlInterp_secant_bounds u hx0 hxy
    obtain ⟨i, hi, _, _, hmin, _⟩ := pwlInterp_secant_bounds u hy0 hyz
    have hmon := isConvexSeq_iff_monotone_diff.mp hu
    have hji : j ≤ i := hj.2.trans hi.1
    exact hmax.trans ((hmon hji).trans hmin)
  · have h1 : ((n - 1 : ℕ) : ℝ) ∈ Ici (0 : ℝ) := Nat.cast_nonneg _
    have h2 : ((n + 1 : ℕ) : ℝ) ∈ Ici (0 : ℝ) := Nat.cast_nonneg _
    have hmid : (1 / 2 : ℝ) • ((n - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) • ((n + 1 : ℕ) : ℝ) = (n : ℝ) := by
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - (1 : ℕ) := Nat.cast_sub hn
      push_cast at hsub ⊢
      rw [hsub]
      ring
    have hconv : f ((1 / 2 : ℝ) • ((n - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) • ((n + 1 : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) • f ((n - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) • f ((n + 1 : ℕ) : ℝ) :=
      hf.2 h1 h2 (by norm_num) (by norm_num) (by norm_num)
    rw [hmid, smul_eq_mul, smul_eq_mul] at hconv
    dsimp only
    linarith

/-! ### Approximately convex sequences and decomposition (`P20000`, `T9`, `T9999`) -/

/-- **Proposition 20000 (`P20000`)**: If `u : ℕ → ℝ` is convex and `v : ℕ → ℝ` is
`(ε / 2)`-Hölder (`0 ≤ ε`), then `u + v` is `ε`-convex. -/
theorem prop20000_add_isEpsConvexSeq {ε : ℝ} (hε : 0 ≤ ε) {u v : ℕ → ℝ}
    (hu : IsConvexSeq u) (hv : IsEpsHolderSeq (ε / 2) v) :
    IsEpsConvexSeq ε (u + v) := by
  intro i j hi hij
  have hu_le := hu.isEpsConvexSeq le_rfl i j hi hij
  have hv_abs := (isEpsHolderSeq_iff_abs (div_nonneg hε zero_le_two)).mp hv
  have hv1 : v i - v (i - 1) ≤ ε / 2 := (abs_le.mp (hv_abs (i - 1) i)).2
  have hv2 : -(v j - v (j - 1)) ≤ ε / 2 := by
    have := (abs_le.mp (hv_abs (j - 1) j)).1
    linarith
  simp only [Pi.add_apply]
  linarith

/-- **Theorem 9 (`T9`)**: Let `0 ≤ ε` and let `u : ℕ → ℝ` be an `ε`-convex sequence. Then:
1. There exists an `ε`-convex function `f : ℝ → ℝ` on `[0, ∞)` satisfying `f n = u n` for all
   `n : ℕ`;
2. There exists a convex sequence `v : ℕ → ℝ` such that `u - v` is a Lipschitz sequence with
   Lipschitz modulus `seqLipModulus (u - v) ≤ ε`. -/
theorem thm9_epsConvexSeq_interp_and_decomp {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ}
    (hu : IsEpsConvexSeq ε u) :
    (∃ f : ℝ → ℝ, IsEpsConvexOn ε (Ici (0 : ℝ)) f ∧ ∀ n : ℕ, f n = u n) ∧
    (∃ v : ℕ → ℝ, IsConvexSeq v ∧ IsLipschitzSeq (u - v) ∧ seqLipModulus (u - v) ≤ ε) := by
  refine ⟨⟨pwlInterp u, fun x hx0 y hy0 z hz0 hxy hyz ↦ ?_, pwlInterp_natCast u⟩, ?_⟩
  · obtain ⟨_, _, j, hj, _, hmax⟩ := pwlInterp_secant_bounds u hx0 hxy
    obtain ⟨i, hi, _, _, hmin, _⟩ := pwlInterp_secant_bounds u hy0 hyz
    have hji : j ≤ i := hj.2.trans hi.1
    have hdiff_le : u (j + 1) - u j ≤ u (i + 1) - u i + ε := by
      rcases eq_or_lt_of_le hji with rfl | hlt
      · linarith
      · simpa using hu (j + 1) (i + 1) (by omega) (by omega)
    exact sub_le_iff_le_add.mpr (by linarith)
  · let d : ℕ → ℝ := fun k ↦ u (k + 1) - u k
    have hd_eps : IsEpsMonotoneSeq ε d := fun k₁ k₂ hk ↦ by
      simpa [d] using hu (k₁ + 1) (k₂ + 1) (by omega) (by omega)
    obtain ⟨_, d', hd'_mon, hd'_approx⟩ := thm3_epsMonotoneSeq_interp_and_approx hε hd_eps
    let v : ℕ → ℝ := fun n ↦ u 0 + ∑ k ∈ Finset.range n, d' k
    have hv_step : ∀ n : ℕ, v (n + 1) - v n = d' n := fun n ↦ by
      simp only [v, Finset.sum_range_succ]
      ring
    have hv_conv : IsConvexSeq v := isConvexSeq_iff_monotone_diff.mpr fun m n hmn ↦ by
      dsimp only
      rw [hv_step m, hv_step n]
      exact hd'_mon hmn
    have hstep_bound : ∀ k : ℕ, |(u - v) (k + 1) - (u - v) k| ≤ ε := fun k ↦ by
      have heq : (u - v) (k + 1) - (u - v) k = d k - d' k := by
        simp only [Pi.sub_apply, d]
        linarith [hv_step k]
      rw [heq]
      exact (hd'_approx k).trans (by linarith)
    have hlip_bound : ∀ m n : ℕ, |(u - v) n - (u - v) m| ≤ ε * |(n : ℝ) - (m : ℝ)| := by
      have hfwd : ∀ a b : ℕ, a ≤ b → |(u - v) b - (u - v) a| ≤ ε * ((b : ℝ) - (a : ℝ)) := by
        intro a b hab
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 := ih (by omega)
          have h2 := hstep_bound (a + k)
          have htri : |(u - v) (a + (k + 1)) - (u - v) a| ≤
              |(u - v) (a + k + 1) - (u - v) (a + k)| + |(u - v) (a + k) - (u - v) a| := by
            have : a + (k + 1) = a + k + 1 := by omega
            rw [this]
            exact abs_sub_le ((u - v) (a + k + 1)) ((u - v) (a + k)) ((u - v) a)
          push_cast at h1 ⊢
          linarith
      intro m n
      rcases le_total m n with hmn | hnm
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmn))]
        exact hfwd m n hmn
      · rw [abs_sub_comm, abs_sub_comm (n : ℝ) (m : ℝ),
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm))]
        exact hfwd n m hnm
    exact ⟨v, hv_conv, ⟨ε, hε, hlip_bound⟩, seqLipModulus_le hε hlip_bound⟩

/-- **Theorem 9999 (`T9999`)**: Let `f : ℝ → ℝ` be non-decreasing and convex on `[0, ∞)`.
Then for any non-decreasing, non-negative convex sequence `u : ℕ → ℝ`, the composite sequence
`n ↦ f (u n)` is convex. -/
theorem thm9999_comp_convexSeq {f : ℝ → ℝ} (hf_mon : MonotoneOn f (Ici (0 : ℝ)))
    (hf_conv : ConvexOn ℝ (Ici (0 : ℝ)) f) {u : ℕ → ℝ} (hu_nonneg : ∀ n : ℕ, 0 ≤ u n)
    (hu_mon : Monotone u) (hu_conv : IsConvexSeq u) :
    IsConvexSeq (fun n : ℕ ↦ f (u n)) := by
  intro n hn
  have h1 : u (n - 1) ≤ u n := hu_mon (Nat.sub_le n 1)
  have h2 : u n ≤ u (n + 1) := hu_mon (Nat.le_succ n)
  have hu_step : u n - u (n - 1) ≤ u (n + 1) - u n := by linarith [hu_conv n hn]
  rcases eq_or_lt_of_le h1 with heq | hlt1
  · have hfn : f (u (n - 1)) = f (u n) := congrArg f heq
    have hfn2 : f (u n) ≤ f (u (n + 1)) := hf_mon (hu_nonneg n) (hu_nonneg (n + 1)) h2
    dsimp only
    linarith
  · have hlt2 : u n < u (n + 1) := by linarith
    have hslope := hf_conv.slope_mono_adjacent (hu_nonneg (n - 1)) (hu_nonneg (n + 1)) hlt1 hlt2
    have hd1 : 0 < u n - u (n - 1) := sub_pos.mpr hlt1
    have hd2 : 0 < u (n + 1) - u n := sub_pos.mpr hlt2
    have hdiff_nonneg : 0 ≤ f (u n) - f (u (n - 1)) :=
      sub_nonneg.mpr (hf_mon (hu_nonneg (n - 1)) (hu_nonneg n) hlt1.le)
    rw [div_le_div_iff₀ hd1 hd2] at hslope
    dsimp only
    nlinarith

end Papers.arxiv_2404_15362
