module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etan Basser, Nicholas Ovenhouse, and Anuj
   Sakarda, "Some Aspects of Higher Continued Fractions", arXiv:2401.12859,
   https://arxiv.org/abs/2401.12859. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12859.Monotonicity

import Mathlib.Topology.Sequences

/-!
# Continuity of Higher Continued Fractions on $\mathbb{R}$

Formalizes Section 3 and Corollary 4 of Section 4 of Basser, Ovenhouse, and Sakarda
(`paper.tex`, lines 346–406 and 483–492):

1. **Continuity of partial quotients (Lemma 5)**: convergence of continued-fraction partial
   quotients along convergent sequences at irrational and rational limits.
2. **Continuity at integers and on $\mathbb{R}$ (Lemma 6, Theorem 2, Corollary 4)**: continuity of
   $r_{i,m}$ at every integer, on $[1, \infty)$, and globally on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2401_12859.tendsto_cfDigit_of_irrational`,
  `Papers.arxiv_2401_12859.tendsto_cfDigit_of_rational`: convergence of partial quotients
  (Lemma `\ref{lemma5}`).
- `Papers.arxiv_2401_12859.continuousAt_higherCF`,
  `Papers.arxiv_2401_12859.continuousAt_higherCF_int`,
  `Papers.arxiv_2401_12859.continuousAt_higherCF_nat`: continuity of $r_{i,m}$ at every real
  number, at integers, and at natural numbers (Lemma `\ref{lemma6}`).
- `Papers.arxiv_2401_12859.continuousOn_higherCF_Ici_one`,
  `Papers.arxiv_2401_12859.continuous_higherCF`: continuity of $r_{i,m}$ on $[1, \infty)$
  (Theorem `\ref{thm2}`) and globally on $\mathbb{R}$ (Corollary `\ref{cor4}`).

## Source correspondence

From `paper.tex`:
- Section 3 (`\label{lemma5}`, lines 346–406).
- Section 4 (`\label{cor4}`, lines 483–492).

## Formalization Notes

None.
-/

@[expose] public section

open Filter GenContFract Set Topology

namespace Papers.arxiv_2401_12859

/-! ### Convergence of Partial Quotients (Lemma 5) -/

section DigitConvergence

private lemma floor_eq_of_mem_Ioo {z x : ℝ} (hx : x ∈ Ioo ((⌊z⌋ : ℝ)) ((⌊z⌋ : ℝ) + 1)) :
    ⌊x⌋ = ⌊z⌋ :=
  Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩

private lemma floor_mem_pair_of_mem_Ioo {z x : ℝ}
    (hx : x ∈ Ioo ((⌊z⌋ : ℝ) - 1) ((⌊z⌋ : ℝ) + 1)) :
    ⌊x⌋ = ⌊z⌋ ∨ ⌊x⌋ = ⌊z⌋ - 1 := by
  have h1 : ⌊z⌋ - 1 ≤ ⌊x⌋ := Int.floor_le_floor hx.1.le |> fun h ↦ by
    simpa [Int.floor_sub_one] using h
  have h2 : ⌊x⌋ ≤ ⌊z⌋ := by
    have : ⌊x⌋ < ⌊z⌋ + 1 := Int.floor_lt.mpr (by exact_mod_cast hx.2)
    omega
  omega

private lemma cfTailLen_gaussMap_fract {z : ℝ} (hz : ¬ Irrational z) (hL : 1 ≤ cfTailLen z) :
    ¬ Irrational (Int.fract z)⁻¹ ∧
      cfTailLen (Int.fract z)⁻¹ = cfTailLen z - 1 ∧
      ∀ j : ℕ, cfDigit (Int.fract (Int.fract z)⁻¹) (j + 1) = cfDigit (Int.fract z) (j + 2) := by
  have hpos : 0 < Int.fract z := by
    by_contra hle
    have h0 : Int.fract z = 0 := le_antisymm (not_lt.mp hle) (Int.fract_nonneg z)
    have hzint : z = (⌊z⌋ : ℝ) := by
      have h := Int.floor_add_fract z
      rw [h0, add_zero] at h
      exact h.symm
    rw [hzint] at hL
    have hnil : cfTail (⌊z⌋ : ℝ) = [] := cfTail_int ⌊z⌋
    rw [cfTail_def, List.map_eq_nil_iff, List.range_eq_nil] at hnil
    omega
  have hirr_inv : ¬ Irrational (Int.fract z)⁻¹ := fun hirr ↦ hz (by
    have h1 : Irrational (Int.fract z) := by simpa using hirr.inv
    exact irrational_sub_intCast_iff.mp h1)
  have hdig : ∀ j : ℕ,
      cfDigit (Int.fract (Int.fract z)⁻¹) (j + 1) = cfDigit (Int.fract z) (j + 2) := fun j ↦ by
    rw [← gaussMap_eq_fract_inv, cfDigit_gaussMap]
  have hlen : cfTailLen (Int.fract z)⁻¹ = cfTailLen z - 1 := by
    classical
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hL
    rw [hm, Nat.add_sub_cancel]
    have hspec := iterate_gaussMap_cfTailLen_eq_zero hz
    rw [hm, Function.iterate_succ_apply, gaussMap_eq_fract_inv] at hspec
    have hzero : cfDigit (Int.fract (Int.fract z)⁻¹) (m + 1) = 0 := by
      have hidx : m + 2 = cfTailLen z + 1 := by omega
      rw [hdig m, hidx]
      have hnot := (one_le_cfDigit_succ_iff ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩
        (cfTailLen z)).not.mpr (by rw [iterate_gaussMap_cfTailLen_eq_zero hz]; exact lt_irrefl 0)
      omega
    rw [cfTailLen_def, dite_eq_right_of_eq_false (eq_false hirr_inv), Nat.find_eq_iff]
    refine ⟨hzero, fun k hk ↦ ?_⟩
    rw [hdig k]
    rw [cfTailLen_def, dite_eq_right_of_eq_false (eq_false hz)] at hm
    exact Nat.find_min (exists_cfDigit_eq_zero_of_not_irrational hz) (by omega)
  exact ⟨hirr_inv, hlen, hdig⟩

/-- **Section 3, Lemma 5(a)**: if `z` is irrational and `u n → z`, then for any
depth `k`, eventually `⌊u n⌋ = ⌊z⌋` and the first `k` partial quotients of `Int.fract (u n)` agree
with those of `Int.fract z`. -/
theorem tendsto_cfDigit_of_irrational {z : ℝ} (hz : Irrational z) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 z)) :
    ∀ k : ℕ, ∀ᶠ n in atTop,
      ⌊u n⌋ = ⌊z⌋ ∧ ∀ j, 1 ≤ j → j ≤ k → cfDigit (Int.fract (u n)) j = cfDigit (Int.fract z) j := by
  intro k
  induction k generalizing z u with
  | zero =>
    have hnot_int : ∀ m : ℤ, z ≠ (m : ℝ) := fun m h ↦ Int.not_irrational m (h ▸ hz)
    have hlt1 : (⌊z⌋ : ℝ) < z :=
      lt_of_le_of_ne (Int.floor_le z) (Ne.symm (hnot_int ⌊z⌋))
    have hlt2 : z < (⌊z⌋ : ℝ) + 1 := Int.lt_floor_add_one z
    have hfloor : ∀ᶠ n in atTop, ⌊u n⌋ = ⌊z⌋ :=
      (hu.eventually (Ioo_mem_nhds hlt1 hlt2)).mono fun n hn ↦ floor_eq_of_mem_Ioo hn
    exact hfloor.mono fun n hn ↦ ⟨hn, fun j hj1 hj0 ↦ by omega⟩
  | succ k ih =>
    have hnot_int : ∀ m : ℤ, z ≠ (m : ℝ) := fun m h ↦ Int.not_irrational m (h ▸ hz)
    have hlt1 : (⌊z⌋ : ℝ) < z :=
      lt_of_le_of_ne (Int.floor_le z) (Ne.symm (hnot_int ⌊z⌋))
    have hlt2 : z < (⌊z⌋ : ℝ) + 1 := Int.lt_floor_add_one z
    have hfloor : ∀ᶠ n in atTop, ⌊u n⌋ = ⌊z⌋ :=
      (hu.eventually (Ioo_mem_nhds hlt1 hlt2)).mono fun n hn ↦ floor_eq_of_mem_Ioo hn
    have hfr_pos : 0 < Int.fract z := by
      rw [Int.fract, sub_pos]; exact hlt1
    have hirr_fr : Irrational (Int.fract z) := irrational_sub_intCast_iff.mpr hz
    have hirr_inv : Irrational (Int.fract z)⁻¹ := hirr_fr.inv
    have hfr_tendsto : Tendsto (fun n ↦ Int.fract (u n)) atTop (𝓝 (Int.fract z)) := by
      have hsub : Tendsto (fun n ↦ u n - (⌊z⌋ : ℝ)) atTop (𝓝 (z - (⌊z⌋ : ℝ))) :=
        hu.sub tendsto_const_nhds
      refine hsub.congr' (hfloor.mono fun n hn ↦ ?_)
      simp [Int.fract, hn]
    have hinv_tendsto : Tendsto (fun n ↦ (Int.fract (u n))⁻¹) atTop (𝓝 (Int.fract z)⁻¹) :=
      hfr_tendsto.inv₀ hfr_pos.ne'
    have hih := ih hirr_inv (u := fun n ↦ (Int.fract (u n))⁻¹) hinv_tendsto
    have hfr_pos_ev : ∀ᶠ n in atTop, 0 < Int.fract (u n) :=
      hfr_tendsto.eventually (Ioi_mem_nhds hfr_pos)
    refine (hfloor.and (hfr_pos_ev.and hih)).mono fun n ⟨hfl_n, hpos_n, hfl_inv, hdig_inv⟩ ↦ ?_
    refine ⟨hfl_n, fun j hj1 hjk ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    cases r with
    | zero =>
      rw [zero_add, cfDigit_succ, cfDigit_succ, Function.iterate_zero_apply,
        Function.iterate_zero_apply, gaussDigit_eq_floor_inv, gaussDigit_eq_floor_inv, hfl_inv]
    | succ r =>
      have hr1 : 1 ≤ r + 1 := by omega
      have hrk : r + 1 ≤ k := by omega
      have h1 := hdig_inv (r + 1) hr1 hrk
      rw [← gaussMap_eq_fract_inv, cfDigit_gaussMap] at h1
      have h2 : cfDigit (Int.fract (Int.fract z)⁻¹) (r + 1) = cfDigit (Int.fract z) (r + 2) := by
        rw [← gaussMap_eq_fract_inv, cfDigit_gaussMap]
      rw [h2] at h1
      simpa [Nat.add_assoc] using h1

/-- **Section 3, Lemma 5(b)**: if `z` is rational (`¬ Irrational z`) with
`L = cfTailLen z` and `u n → z`, then:
- when `L = 0` (`z ∈ ℤ`), eventually `⌊u n⌋ ∈ {⌊z⌋, ⌊z⌋ - 1}`;
- when `1 ≤ L`, eventually `⌊u n⌋ = ⌊z⌋`, `cfDigit (Int.fract (u n)) j = cfDigit (Int.fract z) j`
  for `1 ≤ j < L`, and
  `cfDigit (Int.fract (u n)) L ∈ {cfDigit (Int.fract z) L, cfDigit (Int.fract z) L - 1}`. -/
theorem tendsto_cfDigit_of_rational {z : ℝ} (hz : ¬ Irrational z) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 z)) :
    (cfTailLen z = 0 → ∀ᶠ n in atTop, ⌊u n⌋ = ⌊z⌋ ∨ ⌊u n⌋ = ⌊z⌋ - 1) ∧
    (1 ≤ cfTailLen z → ∀ᶠ n in atTop,
      ⌊u n⌋ = ⌊z⌋ ∧
      (∀ j, 1 ≤ j → j < cfTailLen z → cfDigit (Int.fract (u n)) j = cfDigit (Int.fract z) j) ∧
      (cfDigit (Int.fract (u n)) (cfTailLen z) = cfDigit (Int.fract z) (cfTailLen z) ∨
       cfDigit (Int.fract (u n)) (cfTailLen z) = cfDigit (Int.fract z) (cfTailLen z) - 1)) := by
  suffices hmain : ∀ (L : ℕ) {z : ℝ} (hz : ¬ Irrational z) (hL : cfTailLen z = L) {u : ℕ → ℝ}
      (hu : Tendsto u atTop (𝓝 z)),
      (L = 0 → ∀ᶠ n in atTop, ⌊u n⌋ = ⌊z⌋ ∨ ⌊u n⌋ = ⌊z⌋ - 1) ∧
      (1 ≤ L → ∀ᶠ n in atTop,
        ⌊u n⌋ = ⌊z⌋ ∧
        (∀ j, 1 ≤ j → j < L → cfDigit (Int.fract (u n)) j = cfDigit (Int.fract z) j) ∧
        (cfDigit (Int.fract (u n)) L = cfDigit (Int.fract z) L ∨
         cfDigit (Int.fract (u n)) L = cfDigit (Int.fract z) L - 1)) by
    exact hmain (cfTailLen z) hz rfl hu
  intro L
  induction L with
  | zero =>
    intro z _ _ u hu
    refine ⟨fun _ ↦ ?_, fun h1 ↦ by omega⟩
    have hlt1 : (⌊z⌋ : ℝ) - 1 < z := by linarith [Int.floor_le z]
    have hlt2 : z < (⌊z⌋ : ℝ) + 1 := Int.lt_floor_add_one z
    exact (hu.eventually (Ioo_mem_nhds hlt1 hlt2)).mono fun n hn ↦ floor_mem_pair_of_mem_Ioo hn
  | succ L ih =>
    intro z hz hL u hu
    refine ⟨fun h0 ↦ by omega, fun _ ↦ ?_⟩
    have hpos : 0 < Int.fract z := by
      have h1 : 1 ≤ cfDigit (Int.fract z) 1 := by
        have hne : cfDigit (Int.fract z) 1 ≠ 0 := by
          classical
          rw [cfTailLen_def, dite_eq_right_of_eq_false (eq_false hz)] at hL
          exact Nat.find_min (exists_cfDigit_eq_zero_of_not_irrational hz) (by omega)
        omega
      exact (one_le_cfDigit_succ_iff ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩ 0).mp h1
    have hlt1 : (⌊z⌋ : ℝ) < z := by
      rw [Int.fract, sub_pos] at hpos; exact hpos
    have hlt2 : z < (⌊z⌋ : ℝ) + 1 := Int.lt_floor_add_one z
    have hfloor : ∀ᶠ n in atTop, ⌊u n⌋ = ⌊z⌋ :=
      (hu.eventually (Ioo_mem_nhds hlt1 hlt2)).mono fun n hn ↦ floor_eq_of_mem_Ioo hn
    have hfr_tendsto : Tendsto (fun n ↦ Int.fract (u n)) atTop (𝓝 (Int.fract z)) := by
      have hsub : Tendsto (fun n ↦ u n - (⌊z⌋ : ℝ)) atTop (𝓝 (z - (⌊z⌋ : ℝ))) :=
        hu.sub tendsto_const_nhds
      refine hsub.congr' (hfloor.mono fun n hn ↦ ?_)
      simp [Int.fract, hn]
    have hinv_tendsto : Tendsto (fun n ↦ (Int.fract (u n))⁻¹) atTop (𝓝 (Int.fract z)⁻¹) :=
      hfr_tendsto.inv₀ hpos.ne'
    obtain ⟨hirr_inv, hlen_inv, hdig_inv⟩ := cfTailLen_gaussMap_fract hz (by omega)
    rw [hL, Nat.add_sub_cancel] at hlen_inv
    obtain ⟨ih0, ih1⟩ := ih hirr_inv hlen_inv hinv_tendsto
    cases L with
    | zero =>
      refine (hfloor.and (ih0 rfl)).mono fun n ⟨hfl_n, hfl_inv⟩ ↦ ?_
      refine ⟨hfl_n, fun j hj1 hj0 ↦ by omega, ?_⟩
      have h0_n : 0 ≤ ⌊(Int.fract (u n))⁻¹⌋ := Int.floor_nonneg.mpr (by positivity)
      have h0_z : 0 ≤ ⌊(Int.fract z)⁻¹⌋ := Int.floor_nonneg.mpr (by positivity)
      have hdig_n : (cfDigit (Int.fract (u n)) 1 : ℤ) = ⌊(Int.fract (u n))⁻¹⌋ := by
        rw [cfDigit_succ, Function.iterate_zero_apply, gaussDigit_eq_floor_inv,
          Int.toNat_of_nonneg h0_n]
      have hdig_z : (cfDigit (Int.fract z) 1 : ℤ) = ⌊(Int.fract z)⁻¹⌋ := by
        rw [cfDigit_succ, Function.iterate_zero_apply, gaussDigit_eq_floor_inv,
          Int.toNat_of_nonneg h0_z]
      simp only [zero_add]
      rcases hfl_inv with h | h
      · left; omega
      · right; omega
    | succ L' =>
      refine (hfloor.and (ih1 (by omega))).mono fun n ⟨hfl_n, hfl_inv, hpre_inv, hlast_inv⟩ ↦ ?_
      have hdig1 : cfDigit (Int.fract (u n)) 1 = cfDigit (Int.fract z) 1 := by
        have h0_n : 0 ≤ ⌊(Int.fract (u n))⁻¹⌋ := Int.floor_nonneg.mpr (by positivity)
        have h0_z : 0 ≤ ⌊(Int.fract z)⁻¹⌋ := Int.floor_nonneg.mpr (by positivity)
        have hdig_n : (cfDigit (Int.fract (u n)) 1 : ℤ) = ⌊(Int.fract (u n))⁻¹⌋ := by
          rw [cfDigit_succ, Function.iterate_zero_apply, gaussDigit_eq_floor_inv,
            Int.toNat_of_nonneg h0_n]
        have hdig_z : (cfDigit (Int.fract z) 1 : ℤ) = ⌊(Int.fract z)⁻¹⌋ := by
          rw [cfDigit_succ, Function.iterate_zero_apply, gaussDigit_eq_floor_inv,
            Int.toNat_of_nonneg h0_z]
        omega
      refine ⟨hfl_n, fun j hj1 hjL ↦ ?_, ?_⟩
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj1
        cases r with
        | zero => simpa using hdig1
        | succ r =>
          have h := hpre_inv (r + 1) (by omega) (by omega)
          rw [← gaussMap_eq_fract_inv, cfDigit_gaussMap, hdig_inv] at h
          simpa [Nat.add_assoc] using h
      · rw [← gaussMap_eq_fract_inv, cfDigit_gaussMap, hdig_inv] at hlast_inv
        simpa [Nat.add_assoc] using hlast_inv

end DigitConvergence

/-! ### Continuity at Integers and on $\mathbb{R}$ (Lemma 6, Theorem 2, Corollary 4) -/

section Continuity

private lemma tendsto_finset_sum_nhds {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_nat_multichoose_div_self {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun b : ℕ ↦ (Nat.multichoose b (k - 1) : ℝ) / (Nat.multichoose b k : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  have heq : ∀ᶠ b : ℕ in atTop,
      (Nat.multichoose b r : ℝ) / (Nat.multichoose b (r + 1) : ℝ) =
        ((r + 1 : ℕ) : ℝ) / ((b + r : ℕ) : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun b hb ↦ ?_⟩
    have hid : ((r + 1 : ℕ) : ℝ) * (Nat.multichoose b (r + 1) : ℝ) =
        ((b + r : ℕ) : ℝ) * (Nat.multichoose b r : ℝ) := by
      exact_mod_cast nat_succ_mul_multichoose_succ b r
    have hmc_ne : (Nat.multichoose b (r + 1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (nat_multichoose_pos hb (r + 1))).ne'
    have hbr_ne : ((b + r : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hmc_ne hbr_ne]
    linarith [hid]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hden : Tendsto (fun b : ℕ ↦ (b : ℝ) + (r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun b : ℕ ↦ ((r + 1 : ℕ) : ℝ) / ((b : ℝ) + (r : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine h1.congr fun b ↦ ?_
  push_cast; rfl

private lemma tendsto_nat_multichoose_ratio {j m : ℕ} (hj : j ≤ m) :
    Tendsto (fun b : ℕ ↦ (Nat.multichoose b (m - j) : ℝ) / (Nat.multichoose b m : ℝ))
      atTop (𝓝 (if j = 0 then 1 else 0)) := by
  induction j with
  | zero =>
    simp only [Nat.sub_zero, ite_true]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun b hb ↦ ?_⟩)
    have hne : (Nat.multichoose b m : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (nat_multichoose_pos hb m)).ne'
    exact (div_self hne).symm
  | succ j ih =>
    simp only [Nat.succ_ne_zero, ite_false]
    have hih := ih (by omega)
    have hsub : m - j - 1 = m - (j + 1) := by omega
    have hstep := tendsto_nat_multichoose_div_self (k := m - j) (by omega)
    rw [hsub] at hstep
    have hmul : Tendsto (fun b : ℕ ↦
        ((Nat.multichoose b (m - (j + 1)) : ℝ) / (Nat.multichoose b (m - j) : ℝ)) *
        ((Nat.multichoose b (m - j) : ℝ) / (Nat.multichoose b m : ℝ))) atTop
        (𝓝 (0 * (if j = 0 then 1 else 0))) :=
      hstep.mul hih
    rw [zero_mul] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun b hb ↦ ?_⟩)
    have hne : (Nat.multichoose b (m - j) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (nat_multichoose_pos hb (m - j))).ne'
    field_simp [hne]

theorem higherCF_two_term_formula (i m a b : ℕ) (hb : 1 ≤ b) (hi : i ≤ m) :
    higherCF i m ((a : ℝ) + (b : ℝ)⁻¹) =
      ∑ j ∈ Finset.range (i + 1),
        (Nat.multichoose a (i - j) : ℝ) *
          ((Nat.multichoose b (m - j) : ℝ) / (Nat.multichoose b m : ℝ)) := by
  have hfin : finEvalList (a : ℤ) [b] = (a : ℝ) + (b : ℝ)⁻¹ := by
    simp [finEvalList_cons]
  rw [← hfin, higherCF_finEvalList i m (a : ℤ) (fun c hc ↦ by simp at hc; omega)]
  simp only [rList_def, hi, dite_true, cfVecList_def, cfMatrixList_def, prodLambdaMatrix_cons,
    prodLambdaMatrix_nil, Matrix.mul_one, Matrix.map_apply, Int.coe_castRingHom]
  have hden : ((lambdaMatrix m (a : ℤ) * lambdaMatrix m (b : ℤ)) (Fin.last m) 0 : ℝ) =
      (Nat.multichoose b m : ℝ) := by
    rw [Matrix.mul_apply]
    have hs : (∑ k : Fin (m + 1),
        lambdaMatrix m (a : ℤ) (Fin.last m) k * lambdaMatrix m (b : ℤ) k 0) =
        ∑ k : Fin (m + 1), if k = 0 then Int.multichoose (b : ℤ) m else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lambdaMatrix_last_row, lambdaMatrix_col_zero]
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [hs, Finset.sum_ite_eq']
    simp [int_multichoose_natCast]
  have hnum : ((lambdaMatrix m (a : ℤ) * lambdaMatrix m (b : ℤ)) ⟨m - i, by omega⟩ 0 : ℝ) =
      ∑ j ∈ Finset.range (i + 1),
        (Nat.multichoose a (i - j) : ℝ) * (Nat.multichoose b (m - j) : ℝ) := by
    have hcast : (((lambdaMatrix m (a : ℤ) * lambdaMatrix m (b : ℤ)) ⟨m - i, by omega⟩ 0 : ℤ) : ℝ) =
        ∑ k : Fin (m + 1), if m - i + k.val ≤ m then
          (Int.multichoose (a : ℤ) (m - (m - i + k.val)) : ℝ) *
            (Int.multichoose (b : ℤ) (m - k.val) : ℝ) else 0 := by
      rw [Matrix.mul_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lambdaMatrix_apply, lambdaMatrix_col_zero]
      split_ifs <;> simp
    have hbi : ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ m - i + k.val ≤ m),
        (Int.multichoose (a : ℤ) (m - (m - i + k.val)) : ℝ) *
          (Int.multichoose (b : ℤ) (m - k.val) : ℝ) =
        ∑ j ∈ Finset.range (i + 1),
          (Nat.multichoose a (i - j) : ℝ) * (Nat.multichoose b (m - j) : ℝ) := by
      refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_range]; omega
      · intro k₁ _ k₂ _ heq; ext; exact heq
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨⟨j, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [int_multichoose_natCast, int_multichoose_natCast, Int.cast_natCast, Int.cast_natCast]
        have hsub : m - (m - i + k.val) = i - k.val := by omega
        rw [hsub]
    rw [hcast, ← Finset.sum_filter, hbi]
  rw [hnum, hden, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_div_assoc]

private lemma higherCF_three_term_formula (i m a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : i ≤ m) :
    higherCF i m ((a : ℝ) - ((b : ℝ) + 1)⁻¹) =
      ∑ j ∈ Finset.range (i + 1),
        (Nat.multichoose (a - 1) (i - j) : ℝ) *
          ((∑ k ∈ Finset.Ico j (m + 1), (Nat.multichoose b k : ℝ)) /
           (∑ k ∈ Finset.range (m + 1), (Nat.multichoose b k : ℝ))) := by
  have hfin : finEvalList ((a - 1 : ℕ) : ℤ) [1, b] = (a : ℝ) - ((b : ℝ) + 1)⁻¹ := by
    have ha1 : (((a - 1 : ℕ) : ℤ) : ℝ) = (a : ℝ) - 1 := by
      simp only [Int.cast_natCast]
      have hcast : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel ha
      linarith
    simp only [finEvalList_cons, finEvalList_nil, Nat.cast_one, ha1]
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    have hb1_ne : (b : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hb_ne, hb1_ne]
    push_cast; ring
  rw [← hfin, higherCF_finEvalList i m ((a - 1 : ℕ) : ℤ) (fun c hc ↦ by simp at hc; omega)]
  have hcol : ∀ r : Fin (m + 1),
      (prodLambdaMatrix m [1, b]) r 0 =
        ∑ k ∈ Finset.Ico r.val (m + 1), Int.multichoose (b : ℤ) k := by
    intro r
    have hrlt : (r : ℕ) < m + 1 := r.isLt
    simp only [prodLambdaMatrix_cons, prodLambdaMatrix_nil, Matrix.mul_one, Matrix.mul_apply]
    have hbi : ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) ↦ r.val + c.val ≤ m),
        Int.multichoose (b : ℤ) (m - c.val) =
        ∑ k ∈ Finset.Ico r.val (m + 1), Int.multichoose (b : ℤ) k := by
      refine Finset.sum_bij (fun c _ ↦ m - c.val) ?_ ?_ ?_ ?_
      · intro c hc
        have hclt : (c : ℕ) < m + 1 := c.isLt
        have hrc : (r : ℕ) + (c : ℕ) ≤ m := (Finset.mem_filter.mp hc).2
        simp only [Finset.mem_Ico]
        change (r : ℕ) ≤ m - (c : ℕ) ∧ m - (c : ℕ) < m + 1
        omega
      · intro c₁ _ c₂ _ heq
        have hc1 : (c₁ : ℕ) < m + 1 := c₁.isLt
        have hc2 : (c₂ : ℕ) < m + 1 := c₂.isLt
        ext
        omega
      · intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
        refine ⟨⟨m - k, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · simp only; omega
      · intro _ _; rfl
    rw [← hbi, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lambdaMatrix_apply, lambdaMatrix_col_zero, Nat.cast_one, int_multichoose_one]
    split_ifs <;> simp
  simp only [rList_def, hi, dite_true, cfVecList_def, cfMatrixList_def, Matrix.map_apply,
    Int.coe_castRingHom]
  have hden : ((lambdaMatrix m ((a - 1 : ℕ) : ℤ) * prodLambdaMatrix m [1, b]) (Fin.last m) 0 : ℝ) =
      ∑ k ∈ Finset.range (m + 1), (Nat.multichoose b k : ℝ) := by
    rw [Matrix.mul_apply]
    have hs : (∑ c : Fin (m + 1),
        lambdaMatrix m ((a - 1 : ℕ) : ℤ) (Fin.last m) c * prodLambdaMatrix m [1, b] c 0) =
        ∑ k ∈ Finset.range (m + 1), Int.multichoose (b : ℤ) k := by
      have hs' : (∑ c : Fin (m + 1),
          lambdaMatrix m ((a - 1 : ℕ) : ℤ) (Fin.last m) c * prodLambdaMatrix m [1, b] c 0) =
          ∑ c : Fin (m + 1), if c = 0 then prodLambdaMatrix m [1, b] 0 0 else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [lambdaMatrix_last_row]
        split_ifs with hc
        · subst hc; simp
        · simp
      rw [hs', Finset.sum_ite_eq']
      simp [hcol 0, Nat.Ico_zero_eq_range]
    rw [hs, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [int_multichoose_natCast, Int.cast_natCast]
  have hnum :
      ((lambdaMatrix m ((a - 1 : ℕ) : ℤ) * prodLambdaMatrix m [1, b]) ⟨m - i, by omega⟩ 0 : ℝ) =
      ∑ j ∈ Finset.range (i + 1),
        (Nat.multichoose (a - 1) (i - j) : ℝ) *
          ∑ k ∈ Finset.Ico j (m + 1), (Nat.multichoose b k : ℝ) := by
    rw [Matrix.mul_apply, Int.cast_sum]
    have hbi : ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) ↦ m - i + c.val ≤ m),
        ((lambdaMatrix m ((a - 1 : ℕ) : ℤ) ⟨m - i, by omega⟩ c *
          prodLambdaMatrix m [1, b] c 0 : ℤ) : ℝ) =
        ∑ j ∈ Finset.range (i + 1),
          (Nat.multichoose (a - 1) (i - j) : ℝ) *
            ∑ k ∈ Finset.Ico j (m + 1), (Nat.multichoose b k : ℝ) := by
      refine Finset.sum_bij (fun c _ ↦ c.val) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only [Finset.mem_range]; omega
      · intro c₁ _ c₂ _ heq; ext; exact heq
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨⟨j, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [Int.cast_mul, lambdaMatrix_apply, hcol c]
        simp only [hc, ite_true, int_multichoose_natCast, Int.cast_natCast, Int.cast_sum]
        have hsub : m - (m - i + c.val) = i - c.val := by omega
        rw [hsub]
    rw [← hbi, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lambdaMatrix_apply]
    split_ifs <;> simp
  rw [hnum, hden, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_div_assoc]

private lemma tendsto_higherCF_nat_right (i m a : ℕ) (hi : i ≤ m) :
    Tendsto (fun b : ℕ ↦ higherCF i m ((a : ℝ) + (b : ℝ)⁻¹)) atTop (𝓝 (higherCF i m (a : ℝ))) := by
  have hlim : Tendsto (fun b : ℕ ↦ ∑ j ∈ Finset.range (i + 1),
      (Nat.multichoose a (i - j) : ℝ) *
        ((Nat.multichoose b (m - j) : ℝ) / (Nat.multichoose b m : ℝ))) atTop
      (𝓝 (∑ j ∈ Finset.range (i + 1),
        (Nat.multichoose a (i - j) : ℝ) * (if j = 0 then 1 else 0))) := by
    refine tendsto_finset_sum_nhds _ fun j hj ↦ ?_
    have hj_le : j ≤ m := by have := Finset.mem_range.mp hj; omega
    exact tendsto_const_nhds.mul (tendsto_nat_multichoose_ratio hj_le)
  have heval : (∑ j ∈ Finset.range (i + 1),
      (Nat.multichoose a (i - j) : ℝ) * (if j = 0 then 1 else 0)) = higherCF i m (a : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, ite_true, mul_one]
      rw [← Int.cast_natCast a, higherCF_int i m (a : ℤ) hi, int_multichoose_natCast,
        Int.cast_natCast]
    · intro j _ hj0; simp [hj0]
    · intro h0; simp at h0
  rw [heval] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun b hb ↦ ?_⟩)
  exact (higherCF_two_term_formula i m a b hb hi).symm

private lemma tendsto_higherCF_nat_left (i m a : ℕ) (ha : 1 ≤ a) (hi : i ≤ m) :
    Tendsto (fun b : ℕ ↦ higherCF i m ((a : ℝ) - ((b : ℝ) + 1)⁻¹)) atTop
      (𝓝 (higherCF i m (a : ℝ))) := by
  have hratio : ∀ j : ℕ, j ≤ m →
      Tendsto (fun b : ℕ ↦
        (∑ k ∈ Finset.Ico j (m + 1), (Nat.multichoose b k : ℝ)) /
        (∑ k ∈ Finset.range (m + 1), (Nat.multichoose b k : ℝ))) atTop (𝓝 1) := by
    intro j hj
    have hsplit : ∀ b : ℕ,
        (∑ k ∈ Finset.range (m + 1), (Nat.multichoose b k : ℝ)) =
          (∑ k ∈ Finset.range j, (Nat.multichoose b k : ℝ)) +
            ∑ k ∈ Finset.Ico j (m + 1), (Nat.multichoose b k : ℝ) := fun b ↦
      (Finset.sum_range_add_sum_Ico _ (by omega : j ≤ m + 1)).symm
    have hrem_zero : Tendsto (fun b : ℕ ↦
        (∑ k ∈ Finset.range j, (Nat.multichoose b k : ℝ)) /
        (∑ k ∈ Finset.range (m + 1), (Nat.multichoose b k : ℝ))) atTop (𝓝 0) := by
      have hnonneg : ∀ᶠ b : ℕ in atTop,
          0 ≤ (∑ k ∈ Finset.range j, (Nat.multichoose b k : ℝ)) /
              (∑ k ∈ Finset.range (m + 1), (Nat.multichoose b k : ℝ)) :=
        Eventually.of_forall fun _ ↦ by positivity
      have hupper : ∀ᶠ b : ℕ in atTop,
          (∑ k ∈ Finset.range j, (Nat.multichoose b k : ℝ)) /
            (∑ k ∈ Finset.range (m + 1), (Nat.multichoose b k : ℝ)) ≤
            ∑ k ∈ Finset.range j,
              (Nat.multichoose b k : ℝ) / (Nat.multichoose b m : ℝ) := by
        refine eventually_atTop.mpr ⟨1, fun b hb ↦ ?_⟩
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hm_pos : 0 < (Nat.multichoose b m : ℝ) :=
          Nat.cast_pos.mpr (nat_multichoose_pos hb m)
        have hden_ge : (Nat.multichoose b m : ℝ) ≤
            ∑ r ∈ Finset.range (m + 1), (Nat.multichoose b r : ℝ) :=
          Finset.single_le_sum (fun r _ ↦ Nat.cast_nonneg _)
            (Finset.mem_range.mpr (by omega))
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_pos hden_ge
      have hsum_zero : Tendsto (fun b : ℕ ↦
          ∑ k ∈ Finset.range j,
            (Nat.multichoose b k : ℝ) / (Nat.multichoose b m : ℝ)) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∑ _ ∈ Finset.range j, (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_finset_sum_nhds _ fun k hk ↦ ?_
        have hkj : k < j := Finset.mem_range.mp hk
        have hmk : m - (m - k) = k := by omega
        have hne : m - k ≠ 0 := by omega
        have h := tendsto_nat_multichoose_ratio (j := m - k) (m := m) (by omega)
        simp only [hne, ite_false, hmk] at h
        exact h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero hnonneg hupper
    have hdiff : ∀ᶠ b : ℕ in atTop,
        (∑ k ∈ Finset.Ico j (m + 1), (Nat.multichoose b k : ℝ)) /
          (∑ k ∈ Finset.range (m + 1), (Nat.multichoose b k : ℝ)) =
        1 - (∑ k ∈ Finset.range j, (Nat.multichoose b k : ℝ)) /
          (∑ k ∈ Finset.range (m + 1), (Nat.multichoose b k : ℝ)) := by
      refine eventually_atTop.mpr ⟨1, fun b hb ↦ ?_⟩
      have hden_pos : 0 < ∑ k ∈ Finset.range (m + 1), (Nat.multichoose b k : ℝ) :=
        lt_of_lt_of_le (Nat.cast_pos.mpr (nat_multichoose_pos hb 0))
          (Finset.single_le_sum (fun r _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega)))
      rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← hsplit b, div_self hden_pos.ne']
    refine Tendsto.congr' (EventuallyEq.symm hdiff) ?_
    simpa using tendsto_const_nhds.sub hrem_zero
  have hlim : Tendsto (fun b : ℕ ↦ ∑ j ∈ Finset.range (i + 1),
      (Nat.multichoose (a - 1) (i - j) : ℝ) *
        ((∑ k ∈ Finset.Ico j (m + 1), (Nat.multichoose b k : ℝ)) /
         (∑ k ∈ Finset.range (m + 1), (Nat.multichoose b k : ℝ)))) atTop
      (𝓝 (∑ j ∈ Finset.range (i + 1), (Nat.multichoose (a - 1) (i - j) : ℝ) * 1)) := by
    refine tendsto_finset_sum_nhds _ fun j hj ↦ ?_
    have hj_le : j ≤ m := by have := Finset.mem_range.mp hj; omega
    exact tendsto_const_nhds.mul (hratio j hj_le)
  have heval : (∑ j ∈ Finset.range (i + 1), (Nat.multichoose (a - 1) (i - j) : ℝ) * 1) =
      higherCF i m (a : ℝ) := by
    simp only [mul_one]
    have hbi : ∑ j ∈ Finset.range (i + 1), (Nat.multichoose (a - 1) (i - j) : ℝ) =
        ∑ r ∈ Finset.range (i + 1), (Nat.multichoose (a - 1) r : ℝ) := by
      refine Finset.sum_bij (fun j _ ↦ i - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_range] at hj₁ hj₂; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨i - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbi, ← Int.cast_natCast a, higherCF_int i m (a : ℤ) hi]
    have hsum := sum_range_int_multichoose ((a - 1 : ℕ) : ℤ) i
    have ha_sub : ((a - 1 : ℕ) : ℤ) + 1 = (a : ℤ) := by omega
    rw [ha_sub] at hsum
    have hcast : (∑ r ∈ Finset.range (i + 1), (Nat.multichoose (a - 1) r : ℝ)) =
        ((∑ r ∈ Finset.range (i + 1), Int.multichoose ((a - 1 : ℕ) : ℤ) r : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [int_multichoose_natCast, Int.cast_natCast]
    rw [hcast, hsum]
  rw [heval] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun b hb ↦ ?_⟩)
  exact (higherCF_three_term_formula i m a b ha hb hi).symm

private lemma continuousAt_higherCF_nat_ge_two (i m a : ℕ) (ha : 2 ≤ a) (hi : i ≤ m) :
    ContinuousAt (higherCF i m) (a : ℝ) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have hconst : higherCF 0 m = fun _ ↦ (1 : ℝ) := funext (higherCF_zero m)
    rw [hconst]
    exact continuousAt_const
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hleft := Metric.tendsto_atTop.mp (tendsto_higherCF_nat_left i m a (by omega) hi) ε hε
    have hright := Metric.tendsto_atTop.mp (tendsto_higherCF_nat_right i m a hi) ε hε
    obtain ⟨B₁, hB₁⟩ := hleft
    obtain ⟨B₂, hB₂⟩ := hright
    let B : ℕ := max (max B₁ B₂) 2
    have hB_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    refine ⟨((B : ℝ) + 1)⁻¹, inv_pos.mpr hB_pos, fun {x} hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hB1_le : B₁ ≤ B := le_trans (le_max_left B₁ B₂) (le_max_left _ 2)
    have hB2_le : B₂ ≤ B := le_trans (le_max_right B₁ B₂) (le_max_left _ 2)
    have h2_le : 2 ≤ B := le_max_right _ 2
    have hl_eps : |higherCF i m ((a : ℝ) - ((B : ℝ) + 1)⁻¹) - higherCF i m (a : ℝ)| < ε := by
      simpa [Real.dist_eq] using hB₁ B hB1_le
    have hr_eps : |higherCF i m ((a : ℝ) + (B : ℝ)⁻¹) - higherCF i m (a : ℝ)| < ε := by
      simpa [Real.dist_eq] using hB₂ B hB2_le
    have hx_lo : (a : ℝ) - ((B : ℝ) + 1)⁻¹ ≤ x := by
      linarith [(abs_lt.mp hx).1]
    have hx_hi : x ≤ (a : ℝ) + (B : ℝ)⁻¹ := by
      have hinv : ((B : ℝ) + 1)⁻¹ ≤ (B : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      linarith [(abs_lt.mp hx).2]
    have hl_ge1 : (1 : ℝ) ≤ (a : ℝ) - ((B : ℝ) + 1)⁻¹ := by
      have ha_real : (2 : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr ha
      have hB_real : (2 : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr h2_le
      have hinv : ((B : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have hx_ge1 : (1 : ℝ) ≤ x := le_trans hl_ge1 hx_lo
    have hr_ge1 : (1 : ℝ) ≤ (a : ℝ) + (B : ℝ)⁻¹ := le_trans hx_ge1 hx_hi
    have hmono := higherCF_strictMonoOn_Ici_one m hi0 hi
    have hfl_le : higherCF i m ((a : ℝ) - ((B : ℝ) + 1)⁻¹) ≤ higherCF i m x :=
      hmono.monotoneOn hl_ge1 hx_ge1 hx_lo
    have hfr_le : higherCF i m x ≤ higherCF i m ((a : ℝ) + (B : ℝ)⁻¹) :=
      hmono.monotoneOn hx_ge1 hr_ge1 hx_hi
    rw [abs_lt] at hl_eps hr_eps ⊢
    constructor <;> linarith

private lemma continuousAt_higherCFVec_nat_ge_two (m a : ℕ) (ha : 2 ≤ a) :
    ContinuousAt (higherCFVec m) (a : ℝ) := by
  rw [continuousAt_pi]
  intro k
  have hklt := k.isLt
  exact continuousAt_higherCF_nat_ge_two (m - k.val) m a ha (by omega)

private lemma higherCFVec_prefix_rec (m : ℕ) (a₀ : ℤ) :
    ∀ (l : List ℕ) {x h : ℝ},
      (∀ b ∈ l, 1 ≤ b) →
      1 < h →
      x = finEvalTail (l.map (Nat.cast : ℕ → ℝ) ++ [h]) + (a₀ : ℝ) →
      higherCFVec m x =
        (((cfMatrixList m a₀ l).mulVec (higherCFVec m h)) (Fin.last m))⁻¹ •
          ((cfMatrixList m a₀ l).mulVec (higherCFVec m h))
  | [], x, h, _, hh1, hx => by
    simp only [List.map_nil, List.nil_append, finEvalTail_cons, finEvalTail_nil,
      gaussBranch_zero_right] at hx
    have hh_pos : 0 < h := by linarith
    have hinv_pos : 0 < h⁻¹ := inv_pos.mpr hh_pos
    have hinv_lt : h⁻¹ < 1 := inv_lt_one_of_one_lt₀ hh1
    have hfl : ⌊x⌋ = a₀ := by
      rw [hx, add_comm, Int.floor_eq_iff]
      exact ⟨by linarith, by linarith⟩
    have hfr : Int.fract x = h⁻¹ := by
      rw [Int.fract, hfl, hx]; ring
    have hfr_ne : Int.fract x ≠ 0 := by rw [hfr]; exact hinv_pos.ne'
    have hfr_inv : (Int.fract x)⁻¹ = h := by rw [hfr, inv_inv]
    have hrec := higherCFVec_rec m hfr_ne
    dsimp only at hrec
    rw [hfl, hfr_inv] at hrec
    have hden : ((cfMatrixList m a₀ []).mulVec (higherCFVec m h)) (Fin.last m) =
        higherCF m m h := by
      simp only [cfMatrixList_nil, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
      have hs : (∑ k : Fin (m + 1),
          (lambdaMatrix m a₀ (Fin.last m) k : ℝ) * higherCFVec m h k) =
          ∑ k : Fin (m + 1), if k = 0 then higherCFVec m h 0 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lambdaMatrix_last_row]
        split_ifs with hk
        · subst hk; simp
        · simp
      rw [hs, Finset.sum_ite_eq']
      simp [higherCFVec_def]
    rw [hden, cfMatrixList_nil]
    exact hrec
  | b :: rest, x, h, hl, hh1, hx => by
    have hb : 1 ≤ b := hl b List.mem_cons_self
    have hrest : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦ hl c (List.mem_cons_of_mem b hc)
    let y : ℝ := finEvalTail (rest.map (Nat.cast : ℕ → ℝ) ++ [h]) + (b : ℝ)
    have hy_gt1 : 1 < y := by
      have ht_pos : 0 < finEvalTail (rest.map (Nat.cast : ℕ → ℝ) ++ [h]) := by
        refine finEvalTail_pos_of_ne_nil (by simp) fun c hc ↦ ?_
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc
        rcases hc with ⟨d, hd, rfl⟩ | rfl
        · exact Nat.cast_pos.mpr (hrest d hd)
        · linarith
      have hb_real : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
      dsimp [y]; linarith
    have hx_eq : x = (a₀ : ℝ) + y⁻¹ := by
      rw [hx, List.map_cons, List.cons_append, finEvalTail_cons, gaussBranch_eq_inv]
      dsimp [y]; ring
    have hfl : ⌊x⌋ = a₀ := by
      rw [hx_eq, Int.floor_eq_iff]
      have hy_pos : 0 < y := by linarith
      exact ⟨by linarith [inv_pos.mpr hy_pos], by linarith [inv_lt_one_of_one_lt₀ hy_gt1]⟩
    have hfr : Int.fract x = y⁻¹ := by
      rw [Int.fract, hfl, hx_eq]; ring
    have hfr_ne : Int.fract x ≠ 0 := by rw [hfr]; positivity
    have hfr_inv : (Int.fract x)⁻¹ = y := by rw [hfr, inv_inv]
    have hrec := higherCFVec_rec m hfr_ne
    dsimp only at hrec
    rw [hfl, hfr_inv] at hrec
    have ih := higherCFVec_prefix_rec m (b : ℤ) rest hrest hh1 rfl
    change higherCFVec m y = _ at ih
    set v : Fin (m + 1) → ℝ := (cfMatrixList m (b : ℤ) rest).mulVec (higherCFVec m h)
    set A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      (lambdaMatrix m a₀).map (Int.castRingHom ℝ)
    have hAv_last : (A.mulVec v) (Fin.last m) = v 0 := by
      simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
      have hs : (∑ k : Fin (m + 1), (lambdaMatrix m a₀ (Fin.last m) k : ℝ) * v k) =
          ∑ k : Fin (m + 1), if k = 0 then v 0 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lambdaMatrix_last_row]
        split_ifs with hk
        · subst hk; simp
        · simp
      rw [hs, Finset.sum_ite_eq']
      simp
    have hv_last_pos : 0 < v (Fin.last m) := by
      have hmul : v (Fin.last m) =
          ∑ k : Fin (m + 1), cfMatrixList m (b : ℤ) rest (Fin.last m) k * higherCFVec m h k := by
        simp only [v, Matrix.mulVec, dotProduct]
      rw [hmul]
      have h0 : 0 < cfMatrixList m (b : ℤ) rest (Fin.last m) 0 * higherCFVec m h 0 := by
        refine mul_pos (cfMatrixList_last_zero_pos m (b : ℤ) hrest) ?_
        simp only [higherCFVec_def]
        exact higherCF_pos_of_one_le m m hh1.le le_rfl
      have hnn : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
          0 ≤ cfMatrixList m (b : ℤ) rest (Fin.last m) k * higherCFVec m h k := fun k _ ↦ by
        have hklt := k.isLt
        refine mul_nonneg ?_ (higherCF_pos_of_one_le (m - k.val) m hh1.le (by omega)).le
        rw [cfMatrixList_def, Matrix.map_apply, Int.coe_castRingHom, Matrix.mul_apply]
        have hsum_nn : (0 : ℤ) ≤ ∑ x : Fin (m + 1),
            lambdaMatrix m (b : ℤ) (Fin.last m) x * prodLambdaMatrix m rest x k := by
          refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ?_ (prodLambdaMatrix_nonneg m hrest x k)
          simp only [lambdaMatrix_apply]
          split_ifs <;> simp
        have hcast_nn : ((0 : ℤ) : ℝ) ≤ ((∑ x : Fin (m + 1),
            lambdaMatrix m (b : ℤ) (Fin.last m) x * prodLambdaMatrix m rest x k : ℤ) : ℝ) :=
          Int.cast_le.mpr hsum_nn
        simpa using hcast_nn
      exact lt_of_lt_of_le h0 (Finset.single_le_sum hnn (Finset.mem_univ (0 : Fin (m + 1))))
    have hv0_pos : 0 < v 0 := by
      have hy0 : 0 < higherCF m m y := higherCF_pos_of_one_le m m hy_gt1.le le_rfl
      have h0 := congrFun ih 0
      simp only [higherCFVec_def, Fin.val_zero, tsub_zero, Pi.smul_apply, smul_eq_mul] at h0
      rw [eq_inv_mul_iff_mul_eq₀ hv_last_pos.ne'] at h0
      rw [← h0]
      exact mul_pos hv_last_pos hy0
    have hrm_y : higherCF m m y = (v (Fin.last m))⁻¹ * v 0 := by
      have h0 := congrFun ih 0
      simpa [higherCFVec_def, Pi.smul_apply, smul_eq_mul] using h0
    have hmat_eq : cfMatrixList m a₀ (b :: rest) = A * cfMatrixList m (b : ℤ) rest :=
      cfMatrixList_cons m a₀ b rest
    rw [hmat_eq, ← Matrix.mulVec_mulVec]
    change higherCFVec m x = (((A.mulVec v) (Fin.last m))⁻¹) • (A.mulVec v)
    rw [hAv_last, hrec, ih, hrm_y, Matrix.mulVec_smul, smul_smul]
    congr 1
    field_simp [hv_last_pos.ne', hv0_pos.ne']

private lemma continuousAt_higherCF_of_gt_one (i m : ℕ) {z : ℝ} (hz : 1 < z) (hi : i ≤ m) :
    ContinuousAt (higherCF i m) z := by
  by_cases hirr : Irrational z
  · rw [ContinuousAt, tendsto_iff_seq_tendsto]
    intro u hu
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hconv := tendsto_higherCF_convergents (i := i) (m := m) hirr
    have hev_conv := Metric.tendsto_atTop.mp hconv ε hε
    obtain ⟨N₀, hN₀⟩ := hev_conv
    let n := N₀ + 1
    have hfl_pos : 1 ≤ ⌊z⌋ := Int.le_floor.mpr (by exact_mod_cast hz.le)
    have hfr_irr : Irrational (Int.fract z) := irrational_sub_intCast_iff.mpr hirr
    have ha : ∀ k, 1 ≤ k → 1 ≤ cfDigit (Int.fract z) k :=
      (irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩).mp hfr_irr
    have hdig_ev := tendsto_cfDigit_of_irrational hirr hu (2 * n + 1)
    have hgt1_ev : ∀ᶠ k in atTop, 1 < u k := hu.eventually (Ioi_mem_nhds hz)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hdig_ev.and hgt1_ev)
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨⟨hfl_k, hdig_k⟩, huk_gt1⟩ := hK k hk
    let z_lo := finEvalInt ⌊z⌋ (cfDigit (Int.fract z)) (2 * n)
    let z_hi := finEvalInt ⌊z⌋ (cfDigit (Int.fract z)) (2 * n + 1)
    have hlo_lt_z : z_lo < z := by
      have h0 := finEvalInt_even_lt_infEvalInt ⌊z⌋ ha (k := n)
      have hx_eq : infEvalInt ⌊z⌋ (cfDigit (Int.fract z)) = z := by
        have h1 : Int.fract z = infEvalInt 0 (cfDigit (Int.fract z)) :=
          eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩ ha
        have h2 := infEvalInt_eq_add ⌊z⌋ ha
        rw [← h1, Int.floor_add_fract] at h2
        exact h2
      rwa [hx_eq] at h0
    have hz_lt_hi : z < z_hi := by
      have h0 := infEvalInt_lt_finEvalInt_odd ⌊z⌋ ha n
      have hx_eq : infEvalInt ⌊z⌋ (cfDigit (Int.fract z)) = z := by
        have h1 : Int.fract z = infEvalInt 0 (cfDigit (Int.fract z)) :=
          eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩ ha
        have h2 := infEvalInt_eq_add ⌊z⌋ ha
        rw [← h1, Int.floor_add_fract] at h2
        exact h2
      rwa [hx_eq] at h0
    have hlo_ge1 : (1 : ℝ) ≤ z_lo := by
      change (1 : ℝ) ≤ finEvalInt ⌊z⌋ (cfDigit (Int.fract z)) (2 * n)
      rw [finEvalInt_def, finEvalList_def]
      have hnn : 0 ≤ finEvalTail (((List.range (2 * n)).map fun j ↦
          cfDigit (Int.fract z) (j + 1)).map (Nat.cast : ℕ → ℝ)) :=
        finEvalTail_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
          exact Nat.cast_pos.mpr (ha (j + 1) (by omega))
      have hfl_r : (1 : ℝ) ≤ (⌊z⌋ : ℝ) := by exact_mod_cast hfl_pos
      linarith
    have hlo_le_uk : z_lo ≤ u k := by
      by_cases hirr_k : Irrational (u k)
      · have hfr_k : Irrational (Int.fract (u k)) := irrational_sub_intCast_iff.mpr hirr_k
        have ha_k : ∀ j, 1 ≤ j → 1 ≤ cfDigit (Int.fract (u k)) j :=
          (irrational_iff_forall_one_le_cfDigit
            ⟨Int.fract_nonneg (u k), Int.fract_lt_one (u k)⟩).mp hfr_k
        have h0 := finEvalInt_even_lt_infEvalInt ⌊z⌋ ha_k (k := n)
        have hcongr : finEvalInt ⌊z⌋ (cfDigit (Int.fract (u k))) (2 * n) = z_lo :=
          finEvalInt_congr ⌊z⌋ fun j hj1 hj2 ↦ hdig_k j hj1 (by omega)
        have huk_eq : infEvalInt ⌊z⌋ (cfDigit (Int.fract (u k))) = u k := by
          have h1 : Int.fract (u k) = infEvalInt 0 (cfDigit (Int.fract (u k))) :=
            eq_infEvalInt_of_one_le_cfDigit
              ⟨Int.fract_nonneg (u k), Int.fract_lt_one (u k)⟩ ha_k
          have h2 := infEvalInt_eq_add ⌊z⌋ ha_k
          conv_rhs at h2 => rw [← h1, ← hfl_k, Int.floor_add_fract]
          exact h2
        rw [hcongr, huk_eq] at h0
        exact h0.le
      · have hL_ge : 2 * n + 1 ≤ cfTailLen (u k) := by
          by_contra hlt
          have hle : cfTailLen (u k) < 2 * n + 1 := by omega
          have h0 : cfDigit (Int.fract (u k)) (cfTailLen (u k) + 1) = 0 := by
            classical
            rw [cfTailLen_def, dite_eq_right_of_eq_false (eq_false hirr_k)]
            exact Nat.find_spec (exists_cfDigit_eq_zero_of_not_irrational hirr_k)
          rw [hdig_k (cfTailLen (u k) + 1) (by omega) (by omega)] at h0
          have := ha (cfTailLen (u k) + 1) (by omega)
          omega
        let rest := (List.range (cfTailLen (u k) - 2 * n)).map
          fun j ↦ cfDigit (Int.fract (u k)) (2 * n + j + 1)
        have hrest_ne : rest ≠ [] := by
          dsimp [rest]
          simp only [List.map_eq_nil_iff, List.range_eq_nil]
          omega
        have htail_split : cfTail (u k) =
            ((List.range (2 * n)).map fun j ↦ cfDigit (Int.fract z) (j + 1)) ++ rest := by
          rw [cfTail_def]
          have hlen_eq : cfTailLen (u k) = 2 * n + (cfTailLen (u k) - 2 * n) := by omega
          conv_lhs => rw [hlen_eq, List.range_add, List.map_append]
          congr 1
          · refine List.map_congr_left fun j hj ↦ ?_
            rw [List.mem_range] at hj
            exact hdig_k (j + 1) (by omega) (by omega)
          · dsimp [rest]
            rw [List.map_map]
            refine List.map_congr_left fun j _ ↦ ?_
            dsimp only [Function.comp_apply]
        have huk_eq : u k = finEvalList ⌊z⌋ (cfTail (u k)) := by
          rw [← hfl_k, finEvalList_cfTail_eq hirr_k]
        rw [huk_eq, htail_split]
        have hpref_pos : ∀ c ∈ (List.range (2 * n)).map
            (fun j ↦ cfDigit (Int.fract z) (j + 1)), 1 ≤ c := fun c hc ↦ by
          rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
          exact ha (j + 1) (by omega)
        have heven : Even ((List.range (2 * n)).map
            (fun j ↦ cfDigit (Int.fract z) (j + 1))).length := by
          rw [List.length_map, List.length_range]
          exact ⟨n, two_mul n⟩
        have hlt := (finEvalList_lt_append_iff ⌊z⌋ hpref_pos hrest_ne fun c hc ↦ by
          rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj
          have hmem : cfDigit (Int.fract (u k)) (2 * n + j + 1) ∈ cfTail (u k) := by
            rw [cfTail_def]
            refine List.mem_map.mpr ⟨2 * n + j, List.mem_range.mpr (by omega), ?_⟩
            congr 1
          exact cfTail_pos hirr_k _ hmem).mpr heven
        change finEvalInt ⌊z⌋ (cfDigit (Int.fract z)) (2 * n) ≤ _
        rw [finEvalInt_def]
        exact hlt.le
    have huk_le_hi : u k ≤ z_hi := by
      by_cases hirr_k : Irrational (u k)
      · have hfr_k : Irrational (Int.fract (u k)) := irrational_sub_intCast_iff.mpr hirr_k
        have ha_k : ∀ j, 1 ≤ j → 1 ≤ cfDigit (Int.fract (u k)) j :=
          (irrational_iff_forall_one_le_cfDigit
            ⟨Int.fract_nonneg (u k), Int.fract_lt_one (u k)⟩).mp hfr_k
        have h0 := infEvalInt_lt_finEvalInt_odd ⌊z⌋ ha_k n
        have hcongr : finEvalInt ⌊z⌋ (cfDigit (Int.fract (u k))) (2 * n + 1) = z_hi :=
          finEvalInt_congr ⌊z⌋ fun j hj1 hj2 ↦ hdig_k j hj1 (by omega)
        have huk_eq : infEvalInt ⌊z⌋ (cfDigit (Int.fract (u k))) = u k := by
          have h1 : Int.fract (u k) = infEvalInt 0 (cfDigit (Int.fract (u k))) :=
            eq_infEvalInt_of_one_le_cfDigit
              ⟨Int.fract_nonneg (u k), Int.fract_lt_one (u k)⟩ ha_k
          have h2 := infEvalInt_eq_add ⌊z⌋ ha_k
          conv_rhs at h2 => rw [← h1, ← hfl_k, Int.floor_add_fract]
          exact h2
        rw [hcongr, huk_eq] at h0
        exact h0.le
      · have hL_ge : 2 * n + 1 ≤ cfTailLen (u k) := by
          by_contra hlt
          have hle : cfTailLen (u k) < 2 * n + 1 := by omega
          have h0 : cfDigit (Int.fract (u k)) (cfTailLen (u k) + 1) = 0 := by
            classical
            rw [cfTailLen_def, dite_eq_right_of_eq_false (eq_false hirr_k)]
            exact Nat.find_spec (exists_cfDigit_eq_zero_of_not_irrational hirr_k)
          rw [hdig_k (cfTailLen (u k) + 1) (by omega) (by omega)] at h0
          have := ha (cfTailLen (u k) + 1) (by omega)
          omega
        let rest := (List.range (cfTailLen (u k) - (2 * n + 1))).map
          fun j ↦ cfDigit (Int.fract (u k)) (2 * n + 1 + j + 1)
        have htail_split : cfTail (u k) =
            ((List.range (2 * n + 1)).map fun j ↦ cfDigit (Int.fract z) (j + 1)) ++ rest := by
          rw [cfTail_def]
          have hlen_eq : cfTailLen (u k) = 2 * n + 1 + (cfTailLen (u k) - (2 * n + 1)) := by omega
          conv_lhs => rw [hlen_eq, List.range_add, List.map_append]
          congr 1
          · refine List.map_congr_left fun j hj ↦ ?_
            rw [List.mem_range] at hj
            exact hdig_k (j + 1) (by omega) (by omega)
          · dsimp [rest]
            rw [List.map_map]
            refine List.map_congr_left fun j _ ↦ ?_
            dsimp only [Function.comp_apply]
        have huk_eq : u k = finEvalList ⌊z⌋ (cfTail (u k)) := by
          rw [← hfl_k, finEvalList_cfTail_eq hirr_k]
        rw [huk_eq, htail_split]
        change _ ≤ finEvalInt ⌊z⌋ (cfDigit (Int.fract z)) (2 * n + 1)
        rw [finEvalInt_def]
        by_cases hrest_nil : rest = []
        · rw [hrest_nil, List.append_nil]
        · have hpref_pos : ∀ c ∈ (List.range (2 * n + 1)).map
              (fun j ↦ cfDigit (Int.fract z) (j + 1)), 1 ≤ c := fun c hc ↦ by
            rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
            exact ha (j + 1) (by omega)
          have hodd : ¬ Even ((List.range (2 * n + 1)).map
              (fun j ↦ cfDigit (Int.fract z) (j + 1))).length := by
            rw [List.length_map, List.length_range]
            exact Nat.not_even_bit1 n
          have hlt := mt (finEvalList_lt_append_iff ⌊z⌋ hpref_pos hrest_nil fun c hc ↦ by
            rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
            rw [List.mem_range] at hj
            have hmem : cfDigit (Int.fract (u k)) (2 * n + 1 + j + 1) ∈ cfTail (u k) := by
              rw [cfTail_def]
              refine List.mem_map.mpr ⟨2 * n + 1 + j, List.mem_range.mpr (by omega), ?_⟩
              congr 1
            exact cfTail_pos hirr_k _ hmem).mp hodd
          exact not_lt.mp hlt
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [hε]
    · have hmono := (higherCF_strictMonoOn_Ici_one m hi0 hi).monotoneOn
      have hlo_r : higherCF i m z_lo ≤ higherCF i m (u k) :=
        hmono hlo_ge1 huk_gt1.le hlo_le_uk
      have hhi_r : higherCF i m (u k) ≤ higherCF i m z_hi :=
        hmono huk_gt1.le (le_trans hz.le hz_lt_hi.le) huk_le_hi
      have hd1 : |higherCF i m z_lo - higherCF i m z| < ε := by
        simpa [Real.dist_eq] using hN₀ (2 * n) (by omega)
      have hd2 : |higherCF i m z_hi - higherCF i m z| < ε := by
        simpa [Real.dist_eq] using hN₀ (2 * n + 1) (by omega)
      dsimp only [Function.comp_apply]
      rw [Real.dist_eq]
      rw [abs_lt] at hd1 hd2 ⊢
      constructor <;> linarith
  · by_cases hL0 : cfTailLen z = 0
    · have hz_int : z = (⌊z⌋ : ℝ) := by
        have h := finEvalList_cfTail_eq hirr
        simp only [cfTail_def, hL0, List.range_zero, List.map_nil, finEvalList_nil] at h
        exact h.symm
      have hfl2 : (2 : ℤ) ≤ ⌊z⌋ := by
        have h1 : ((1 : ℤ) : ℝ) < (⌊z⌋ : ℝ) := by simpa using (hz_int ▸ hz : (1 : ℝ) < (⌊z⌋ : ℝ))
        have h2 : (1 : ℤ) < ⌊z⌋ := Int.cast_lt.mp h1
        omega
      have ha_eq : ((⌊z⌋.toNat : ℕ) : ℝ) = z := by
        have : ((⌊z⌋.toNat : ℕ) : ℤ) = ⌊z⌋ := Int.toNat_of_nonneg (by omega)
        calc ((⌊z⌋.toNat : ℕ) : ℝ) = (((⌊z⌋.toNat : ℕ) : ℤ) : ℝ) := by norm_cast
          _ = (⌊z⌋ : ℝ) := by rw [this]
          _ = z := hz_int.symm
      rw [← ha_eq]
      exact continuousAt_higherCF_nat_ge_two i m ⌊z⌋.toNat (by omega) hi
    · have hL1 : 1 ≤ cfTailLen z := by omega
      let L := cfTailLen z
      have hL_eq : L = Nat.find (exists_cfDigit_eq_zero_of_not_irrational hirr) := by
        dsimp [L]
        rw [cfTailLen_def, dite_eq_right_of_eq_false (eq_false hirr)]
      let pref := (List.range (L - 1)).map fun j ↦ cfDigit (Int.fract z) (j + 1)
      let cL := cfDigit (Int.fract z) L
      have hpref_pos : ∀ c ∈ pref, 1 ≤ c := fun c hc ↦ by
        rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj
        have hne : cfDigit (Int.fract z) (j + 1) ≠ 0 :=
          Nat.find_min (exists_cfDigit_eq_zero_of_not_irrational hirr)
            (by rw [← hL_eq]; omega)
        omega
      have hcL_ge2 : 2 ≤ cL := by
        have hcL_ge1 : 1 ≤ cL := by
          have hne : cfDigit (Int.fract z) L ≠ 0 := by
            have hL_lt : L - 1 < Nat.find (exists_cfDigit_eq_zero_of_not_irrational hirr) := by
              omega
            have hmin := Nat.find_min (exists_cfDigit_eq_zero_of_not_irrational hirr) hL_lt
            have hsucc : L - 1 + 1 = L := by omega
            rwa [hsucc] at hmin
          change 1 ≤ cfDigit (Int.fract z) L
          omega
        by_contra hlt2
        have hcL_eq1 : cL = 1 := by omega
        have hg_prev_pos : 0 < gaussMap^[L - 1] (Int.fract z) :=
          (one_le_cfDigit_succ_iff ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩ (L - 1)).mp
            (by rw [show L - 1 + 1 = L by omega]; dsimp [cL] at hcL_eq1; omega)
        have hg_lt1 : gaussMap^[L - 1] (Int.fract z) < 1 :=
          (iterate_gaussMap_mem_Ico ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩ (L - 1)).2
        have hfl_inv : ⌊(gaussMap^[L - 1] (Int.fract z))⁻¹⌋ = 1 := by
          have hd := cfDigit_succ (Int.fract z) (L - 1)
          have hsucc_eq : L - 1 + 1 = L := by omega
          rw [hsucc_eq, gaussDigit_eq_floor_inv] at hd
          have h1 : (cfDigit (Int.fract z) L : ℤ) = ⌊(gaussMap^[L - 1] (Int.fract z))⁻¹⌋ := by
            rw [hd, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
          have hcL_def : cfDigit (Int.fract z) L = cL := rfl
          rw [hcL_def, hcL_eq1] at h1
          omega
        have hinv_ge1 : (1 : ℝ) ≤ (gaussMap^[L - 1] (Int.fract z))⁻¹ :=
          (one_le_inv₀ hg_prev_pos).mpr hg_lt1.le
        have hinv_lt2 : (gaussMap^[L - 1] (Int.fract z))⁻¹ < 2 := by
          have := Int.lt_floor_add_one (gaussMap^[L - 1] (Int.fract z))⁻¹
          rw [hfl_inv] at this
          linarith
        have hgt1 : 1 < (gaussMap^[L - 1] (Int.fract z))⁻¹ :=
          (one_lt_inv₀ hg_prev_pos).mpr hg_lt1
        have hgm : gaussMap^[L] (Int.fract z) = 0 := iterate_gaussMap_cfTailLen_eq_zero hirr
        have hL_succ : L = (L - 1) + 1 := by omega
        conv_lhs at hgm =>
          rw [hL_succ, Function.iterate_succ_apply', gaussMap_eq_fract_inv, Int.fract,
            hfl_inv, Int.cast_one]
        linarith
      have hz_tail_eq : cfTail z = pref ++ [cL] := by
        change (List.range L).map (fun k ↦ cfDigit (Int.fract z) (k + 1)) = pref ++ [cL]
        have hL_succ : L = (L - 1) + 1 := by omega
        conv_lhs => rw [hL_succ, List.range_succ, List.map_append, List.map_singleton]
        dsimp [cL]
        congr 3; omega
      have hz_form : z = finEvalTail (pref.map (Nat.cast : ℕ → ℝ) ++ [(cL : ℝ)]) + (⌊z⌋ : ℝ) := by
        have h1 := finEvalList_cfTail_eq hirr
        rw [hz_tail_eq, finEvalList_def, List.map_append, List.map_singleton] at h1
        linarith
      rw [ContinuousAt, tendsto_iff_seq_tendsto]
      intro u hu
      have hev := (tendsto_cfDigit_of_rational hirr hu).2 hL1
      let h : ℕ → ℝ := fun n ↦ (gaussMap^[L - 1] (Int.fract (u n)))⁻¹
      have hh_tendsto : Tendsto h atTop (𝓝 (cL : ℝ)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let lR : List ℝ := pref.map (Nat.cast : ℕ → ℝ)
        have hlR_pos : ∀ c ∈ lR, 0 < c := fun c hc ↦ by
          rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
          exact Nat.cast_pos.mpr (hpref_pos d hd)
        let C₀ : ℝ := continuantMatrix lR 0 0
        let C₁ : ℝ := continuantMatrix lR 0 1
        have hC₀_pos : 0 < C₀ := by
          change 0 < continuantMatrix lR 0 0
          simpa using continuant_pos_of_pos hlR_pos
        have hC₁_nonneg : 0 ≤ C₁ :=
          continuantMatrix_nonneg (fun c hc ↦ (hlR_pos c hc).le) 0 1
        let M_bound : ℝ := (((cL + 1 : ℕ) : ℝ) * C₀ + C₁) * ((cL : ℝ) * C₀ + C₁)
        have hM_pos : 0 < M_bound := by
          have hcL_pos : (0 : ℝ) < (cL : ℝ) := by positivity
          have hcL1_pos : (0 : ℝ) < ((cL + 1 : ℕ) : ℝ) := by positivity
          dsimp [M_bound]
          positivity
        have hu_close := Metric.tendsto_atTop.mp hu (ε / M_bound) (div_pos hε hM_pos)
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
        change ∀ b ≥ N₁, ⌊u b⌋ = ⌊z⌋ ∧
          (∀ j, 1 ≤ j → j < L → cfDigit (Int.fract (u b)) j = cfDigit (Int.fract z) j) ∧
          (cfDigit (Int.fract (u b)) L = cL ∨ cfDigit (Int.fract (u b)) L = cL - 1) at hN₁
        obtain ⟨N₂, hN₂⟩ := hu_close
        refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        obtain ⟨hfl_n, hpre_n, hlast_n⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
        have hun_close : dist (u n) z < ε / M_bound := hN₂ n (le_trans (le_max_right _ _) hn)
        have hdigL_pos : 1 ≤ cfDigit (Int.fract (u n)) L := by
          rcases hlast_n with h1 | h2 <;> omega
        have hg_pos : 0 < gaussMap^[L - 1] (Int.fract (u n)) :=
          (one_le_cfDigit_succ_iff ⟨Int.fract_nonneg (u n), Int.fract_lt_one (u n)⟩ (L - 1)).mp
            (by rw [show L - 1 + 1 = L by omega]; exact hdigL_pos)
        have hg_lt1 : gaussMap^[L - 1] (Int.fract (u n)) < 1 :=
          (iterate_gaussMap_mem_Ico ⟨Int.fract_nonneg (u n), Int.fract_lt_one (u n)⟩ (L - 1)).2
        have hhn_gt1 : 1 < h n := (one_lt_inv₀ hg_pos).mpr hg_lt1
        have hhn_le : h n ≤ ((cL + 1 : ℕ) : ℝ) := by
          have hd := cfDigit_succ (Int.fract (u n)) (L - 1)
          have hsucc_eq : L - 1 + 1 = L := by omega
          rw [hsucc_eq, gaussDigit_eq_floor_inv] at hd
          have hfl_h : ⌊h n⌋ = (cfDigit (Int.fract (u n)) L : ℤ) := by
            dsimp [h]
            rw [hd, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
          have hlt1 : h n < (⌊h n⌋ : ℝ) + 1 := Int.lt_floor_add_one (h n)
          rw [hfl_h] at hlt1
          have hlt1' : h n < (cfDigit (Int.fract (u n)) L : ℝ) + 1 := by simpa using hlt1
          have hdig_le : (cfDigit (Int.fract (u n)) L : ℤ) ≤ (cL : ℤ) := by
            rcases hlast_n with h1 | h2 <;> omega
          have hdig_le_r : (cfDigit (Int.fract (u n)) L : ℝ) ≤ (cL : ℝ) := Int.cast_le.mpr hdig_le
          push_cast; linarith
        have hun_form : u n = finEvalTail (lR ++ [h n]) + (⌊z⌋ : ℝ) := by
          have hfold := eq_foldr_gaussBranch_cfDigit
            ⟨Int.fract_nonneg (u n), Int.fract_lt_one (u n)⟩ (L - 1)
          have hmap_eq : ((List.range (L - 1)).map fun j ↦
              (cfDigit (Int.fract (u n)) (j + 1) : ℝ)) = lR := by
            dsimp [lR, pref]
            rw [List.map_map]
            refine List.map_congr_left fun j hj ↦ ?_
            rw [List.mem_range] at hj
            dsimp only [Function.comp_apply]
            congr 1
            exact hpre_n (j + 1) (by omega) (by omega)
          rw [hmap_eq] at hfold
          have htail_eq : lR.foldr gaussBranch (gaussMap^[L - 1] (Int.fract (u n))) =
              finEvalTail (lR ++ [h n]) := by
            rw [finEvalTail_append, finEvalTail_cons, finEvalTail_nil, gaussBranch_zero_right]
            dsimp [h]; rw [inv_inv]
          rw [htail_eq] at hfold
          have hfl_add := Int.floor_add_fract (u n)
          rw [hfl_n, hfold] at hfl_add
          linarith
        have hdiff_eval : |u n - z| =
            |h n - (cL : ℝ)| / (continuant (lR ++ [h n]) * continuant (lR ++ [(cL : ℝ)])) := by
          have hsub : u n - z = finEvalTail (lR ++ [h n]) - finEvalTail (lR ++ [(cL : ℝ)]) := by
            calc u n - z = (finEvalTail (lR ++ [h n]) + (⌊z⌋ : ℝ)) -
                  (finEvalTail (lR ++ [(cL : ℝ)]) + (⌊z⌋ : ℝ)) := by
                  rw [hun_form]
                  congr 1
              _ = finEvalTail (lR ++ [h n]) - finEvalTail (lR ++ [(cL : ℝ)]) := by ring
          rw [hsub, abs_finEvalTail_append_singleton_sub hlR_pos (by linarith) (by positivity)]
        have hcont1_le : continuant (lR ++ [h n]) ≤ ((cL + 1 : ℕ) : ℝ) * C₀ + C₁ := by
          change continuant (lR ++ [h n]) ≤
            ((cL + 1 : ℕ) : ℝ) * continuantMatrix lR 0 0 + continuantMatrix lR 0 1
          rw [continuant_append_singleton_eq_linear]
          nlinarith
        have hcont2_eq : continuant (lR ++ [(cL : ℝ)]) = (cL : ℝ) * C₀ + C₁ :=
          continuant_append_singleton_eq_linear lR (cL : ℝ)
        have hcont1_pos : 0 < continuant (lR ++ [h n]) := by
          rw [continuant_append_singleton_eq_linear]
          positivity
        have hcont2_pos : 0 < continuant (lR ++ [(cL : ℝ)]) := by
          rw [hcont2_eq]; positivity
        have hprod_le : continuant (lR ++ [h n]) * continuant (lR ++ [(cL : ℝ)]) ≤ M_bound := by
          rw [hcont2_eq] at hcont2_pos ⊢
          exact mul_le_mul_of_nonneg_right hcont1_le hcont2_pos.le
        rw [Real.dist_eq] at hun_close ⊢
        have hbound : |h n - (cL : ℝ)| ≤ |u n - z| * M_bound := by
          rw [hdiff_eval, div_mul_eq_mul_div,
            le_div_iff₀ (mul_pos hcont1_pos hcont2_pos)]
          exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
        calc |h n - (cL : ℝ)| ≤ |u n - z| * M_bound := hbound
          _ < (ε / M_bound) * M_bound := mul_lt_mul_of_pos_right hun_close hM_pos
          _ = ε := div_mul_cancel₀ ε hM_pos.ne'
      let M_mat := cfMatrixList m ⌊z⌋ pref
      let F : (Fin (m + 1) → ℝ) → ℝ :=
        fun v ↦ ((M_mat.mulVec v) (Fin.last m))⁻¹ * (M_mat.mulVec v) ⟨m - i, by omega⟩
      have hF_cont : ContinuousAt F (higherCFVec m (cL : ℝ)) := by
        have hmul_cont : ∀ r : Fin (m + 1),
            Continuous (fun v : Fin (m + 1) → ℝ ↦ (M_mat.mulVec v) r) := by
          intro r
          simp only [Matrix.mulVec, dotProduct]
          have hsum_cont : ∀ s : Finset (Fin (m + 1)),
              Continuous (fun v : Fin (m + 1) → ℝ ↦ ∑ c ∈ s, M_mat r c * v c) := by
            intro s; classical
            induction s using Finset.induction_on with
            | empty => simp [continuous_const]
            | @insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              exact (continuous_const.mul (continuous_apply a)).add ih
          exact hsum_cont Finset.univ
        have hden_ne : (M_mat.mulVec (higherCFVec m (cL : ℝ))) (Fin.last m) ≠ 0 := by
          have hmul : (M_mat.mulVec (higherCFVec m (cL : ℝ))) (Fin.last m) =
              ∑ k : Fin (m + 1), M_mat (Fin.last m) k * higherCFVec m (cL : ℝ) k := by
            simp only [Matrix.mulVec, dotProduct]
          rw [hmul]
          have h0 : 0 < M_mat (Fin.last m) 0 * higherCFVec m (cL : ℝ) 0 := by
            refine mul_pos (cfMatrixList_last_zero_pos m ⌊z⌋ hpref_pos) ?_
            simp only [higherCFVec_def]
            exact higherCF_pos_of_one_le m m (by exact_mod_cast (by omega : 1 ≤ cL)) le_rfl
          have hnn : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
              0 ≤ M_mat (Fin.last m) k * higherCFVec m (cL : ℝ) k := fun k _ ↦ by
            have hklt := k.isLt
            refine mul_nonneg ?_ (higherCF_pos_of_one_le (m - k.val) m
              (by exact_mod_cast (by omega : 1 ≤ cL)) (by omega)).le
            dsimp [M_mat]
            rw [cfMatrixList_def, Matrix.map_apply, Int.coe_castRingHom, Matrix.mul_apply]
            have hsum_nn : (0 : ℤ) ≤ ∑ x : Fin (m + 1),
                lambdaMatrix m ⌊z⌋ (Fin.last m) x * prodLambdaMatrix m pref x k := by
              refine Finset.sum_nonneg fun x _ ↦
                mul_nonneg ?_ (prodLambdaMatrix_nonneg m hpref_pos x k)
              simp only [lambdaMatrix_apply]
              split_ifs <;> simp
            have hcast_nn : ((0 : ℤ) : ℝ) ≤ ((∑ x : Fin (m + 1),
                lambdaMatrix m ⌊z⌋ (Fin.last m) x * prodLambdaMatrix m pref x k : ℤ) : ℝ) :=
              Int.cast_le.mpr hsum_nn
            simpa using hcast_nn
          have hsum_pos := lt_of_lt_of_le h0
            (Finset.single_le_sum hnn (Finset.mem_univ (0 : Fin (m + 1))))
          exact hsum_pos.ne'
        exact ((hmul_cont (Fin.last m)).continuousAt.inv₀ hden_ne).mul
          (hmul_cont ⟨m - i, by omega⟩).continuousAt
      have hvec_cont : ContinuousAt (higherCFVec m) (cL : ℝ) :=
        continuousAt_higherCFVec_nat_ge_two m cL hcL_ge2
      have hcomp : Tendsto (fun n ↦ F (higherCFVec m (h n))) atTop
          (𝓝 (F (higherCFVec m (cL : ℝ)))) :=
        (hF_cont.comp hvec_cont).tendsto.comp hh_tendsto
      have hFz : F (higherCFVec m (cL : ℝ)) = higherCF i m z := by
        have hrec_z := higherCFVec_prefix_rec m ⌊z⌋ pref hpref_pos
          (by exact_mod_cast (by omega : 1 < cL)) hz_form
        have hcomp_i := congrFun hrec_z ⟨m - i, by omega⟩
        simp only [higherCFVec_def,
          show m - (⟨m - i, by omega⟩ : Fin (m + 1)).val = i by simp; omega,
          Pi.smul_apply, smul_eq_mul] at hcomp_i
        exact hcomp_i.symm
      rw [hFz] at hcomp
      change ∀ᶠ n in atTop, ⌊u n⌋ = ⌊z⌋ ∧
        (∀ j, 1 ≤ j → j < L → cfDigit (Int.fract (u n)) j = cfDigit (Int.fract z) j) ∧
        (cfDigit (Int.fract (u n)) L = cL ∨ cfDigit (Int.fract (u n)) L = cL - 1) at hev
      refine hcomp.congr' (hev.mono fun n ⟨hfl_n, hpre_n, hlast_n⟩ ↦ ?_)
      have hdigL_pos : 1 ≤ cfDigit (Int.fract (u n)) L := by
        rcases hlast_n with h1 | h2 <;> omega
      have hg_pos : 0 < gaussMap^[L - 1] (Int.fract (u n)) :=
        (one_le_cfDigit_succ_iff ⟨Int.fract_nonneg (u n), Int.fract_lt_one (u n)⟩ (L - 1)).mp
          (by rw [show L - 1 + 1 = L by omega]; exact hdigL_pos)
      have hg_lt1 : gaussMap^[L - 1] (Int.fract (u n)) < 1 :=
        (iterate_gaussMap_mem_Ico ⟨Int.fract_nonneg (u n), Int.fract_lt_one (u n)⟩ (L - 1)).2
      have hhn_gt1 : 1 < h n := (one_lt_inv₀ hg_pos).mpr hg_lt1
      have hun_form : u n = finEvalTail (pref.map (Nat.cast : ℕ → ℝ) ++ [h n]) + (⌊z⌋ : ℝ) := by
        have hfold := eq_foldr_gaussBranch_cfDigit
          ⟨Int.fract_nonneg (u n), Int.fract_lt_one (u n)⟩ (L - 1)
        have hmap_eq : ((List.range (L - 1)).map fun j ↦
            (cfDigit (Int.fract (u n)) (j + 1) : ℝ)) = pref.map (Nat.cast : ℕ → ℝ) := by
          dsimp [pref]
          rw [List.map_map]
          refine List.map_congr_left fun j hj ↦ ?_
          rw [List.mem_range] at hj
          dsimp only [Function.comp_apply]
          congr 1
          exact hpre_n (j + 1) (by omega) (by omega)
        rw [hmap_eq] at hfold
        have htail_eq : (pref.map (Nat.cast : ℕ → ℝ)).foldr gaussBranch
            (gaussMap^[L - 1] (Int.fract (u n))) =
            finEvalTail (pref.map (Nat.cast : ℕ → ℝ) ++ [h n]) := by
          rw [finEvalTail_append, finEvalTail_cons, finEvalTail_nil, gaussBranch_zero_right]
          dsimp [h]; rw [inv_inv]
        rw [htail_eq] at hfold
        have hfl_add := Int.floor_add_fract (u n)
        rw [hfl_n, hfold] at hfl_add
        linarith
      have hrec_u := higherCFVec_prefix_rec m ⌊z⌋ pref hpref_pos hhn_gt1 hun_form
      have hcomp_i := congrFun hrec_u ⟨m - i, by omega⟩
      simp only [higherCFVec_def, show m - (⟨m - i, by omega⟩ : Fin (m + 1)).val = i by simp; omega,
        Pi.smul_apply, smul_eq_mul] at hcomp_i
      exact hcomp_i.symm

/-- Global continuity of `r_{i,m}` at every point `z : ℝ` for `i ≤ m`. -/
theorem continuousAt_higherCF (i m : ℕ) (z : ℝ) (hi : i ≤ m) :
    ContinuousAt (higherCF i m) z := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 < z + (N : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 - z)
    exact ⟨n, by linarith⟩
  have hzero_shift : ∀ (k : ℕ) (w : ℝ),
      backwardShift (fun r u ↦ higherCF r m u) k 0 w = 1 := by
    intro k
    induction k with
    | zero => intro w; rw [backwardShift_zero]; exact higherCF_zero m w
    | succ k ih => intro w; rw [backwardShift_succ_zero]; exact ih (w - 1)
  have hshift : ∀ (n : ℕ) (j : ℕ) (y : ℝ), j ≤ m → 1 < y + (n : ℝ) →
      ContinuousAt (fun x ↦ backwardShift (fun r w ↦ higherCF r m w) n j (x + (n : ℝ))) y := by
    intro n
    induction n with
    | zero =>
      intro j y hj hy
      simp only [backwardShift_zero, Nat.cast_zero, add_zero] at hy ⊢
      exact continuousAt_higherCF_of_gt_one j m hy hj
    | succ n ih =>
      intro j y hj hy
      have hy1 : 1 < (y + 1) + (n : ℝ) := by
        rw [Nat.cast_succ] at hy; linarith
      cases j with
      | zero =>
        have h0 : (fun x ↦ backwardShift (fun r w ↦ higherCF r m w) (n + 1) 0
            (x + ((n + 1 : ℕ) : ℝ))) = fun _ ↦ (1 : ℝ) :=
          funext fun x ↦ hzero_shift (n + 1) _
        rw [h0]
        exact continuousAt_const
      | succ j =>
        have hpos : (fun x ↦ backwardShift (fun r w ↦ higherCF r m w) (n + 1) (j + 1)
            (x + ((n + 1 : ℕ) : ℝ))) =
            fun x ↦ backwardShift (fun r w ↦ higherCF r m w) n (j + 1) (x + ((n + 1 : ℕ) : ℝ)) -
              backwardShift (fun r w ↦ higherCF r m w) n j (x + ((n + 1 : ℕ) : ℝ)) := by
          ext x
          exact backwardShift_succ_of_pos _ n (Nat.succ_pos j) _
        rw [hpos]
        have h1 : ContinuousAt (fun x ↦ backwardShift (fun r w ↦ higherCF r m w) n (j + 1)
            (x + ((n + 1 : ℕ) : ℝ))) y := by
          have hc := ih (j + 1) (y + 1) hj hy1
          have hcomp : ContinuousAt (fun x : ℝ ↦ x + 1) y :=
            continuousAt_id.add continuousAt_const
          have hcomp2 : ContinuousAt (fun x : ℝ ↦
              backwardShift (fun r w ↦ higherCF r m w) n (j + 1) ((x + 1) + (n : ℝ))) y :=
            ContinuousAt.comp
              (g := fun w ↦ backwardShift (fun r w ↦ higherCF r m w) n (j + 1) (w + (n : ℝ)))
              (f := fun x : ℝ ↦ x + 1) hc hcomp
          refine hcomp2.congr (Eventually.of_forall fun x ↦ ?_)
          dsimp only; congr 1; push_cast; ring
        have h2 : ContinuousAt (fun x ↦ backwardShift (fun r w ↦ higherCF r m w) n j
            (x + ((n + 1 : ℕ) : ℝ))) y := by
          have hc := ih j (y + 1) (by omega) hy1
          have hcomp : ContinuousAt (fun x : ℝ ↦ x + 1) y :=
            continuousAt_id.add continuousAt_const
          have hcomp2 : ContinuousAt (fun x : ℝ ↦
              backwardShift (fun r w ↦ higherCF r m w) n j ((x + 1) + (n : ℝ))) y :=
            ContinuousAt.comp
              (g := fun w ↦ backwardShift (fun r w ↦ higherCF r m w) n j (w + (n : ℝ)))
              (f := fun x : ℝ ↦ x + 1) hc hcomp
          refine hcomp2.congr (Eventually.of_forall fun x ↦ ?_)
          dsimp only; congr 1; push_cast; ring
        exact h1.sub h2
  have heq : higherCF i m =
      fun x ↦ backwardShift (fun r y ↦ higherCF r m y) N i (x + (N : ℝ)) :=
    funext fun x ↦ higherCF_eq_backwardShift m N i x hi
  rw [heq]
  exact hshift N i z hi hN

/-- **Section 3, Lemma 6**: for all `i ≤ m` and `a : ℤ`, `r_{i,m}` is
continuous at `a`. -/
theorem continuousAt_higherCF_int (i m : ℕ) (a : ℤ) (hi : i ≤ m) :
    ContinuousAt (higherCF i m) (a : ℝ) :=
  continuousAt_higherCF i m (a : ℝ) hi

/-- **Section 3, Lemma 6**: for all `i ≤ m` and `a : ℕ`, `r_{i,m}` is
continuous at `a`. -/
theorem continuousAt_higherCF_nat (i m a : ℕ) (hi : i ≤ m) :
    ContinuousAt (higherCF i m) (a : ℝ) :=
  continuousAt_higherCF i m (a : ℝ) hi

/-- **Section 3, Theorem 2**: for all `i ≤ m`, `r_{i,m}` is continuous on
`[1, ∞)`. -/
theorem continuousOn_higherCF_Ici_one (i m : ℕ) (hi : i ≤ m) :
    ContinuousOn (higherCF i m) (Set.Ici 1) :=
  fun z _ ↦ (continuousAt_higherCF i m z hi).continuousWithinAt

/-- **Section 4, Corollary 4**: for all `i ≤ m`, `r_{i,m}` is continuous on all of
`ℝ`. -/
theorem continuous_higherCF (i m : ℕ) (hi : i ≤ m) :
    Continuous (higherCF i m) :=
  continuous_iff_continuousAt.mpr fun z ↦ continuousAt_higherCF i m z hi

end Continuity

end Papers.arxiv_2401_12859
