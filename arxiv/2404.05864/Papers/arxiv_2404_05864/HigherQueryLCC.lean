module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Venkatesan Guruswami,
   "Near-Tight Bounds for 3-Query Locally Correctable Binary Linear Codes via Rainbow Cycles",
   arXiv:2404.05864, https://arxiv.org/abs/2404.05864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05864.RainbowLDC

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Higher-Query Rainbow LDC Bounds and Odd-Query Binary Linear LCCs

Complete formalization of the even-query rainbow LDC threshold upper bound and the odd-query binary
linear LCC dimension upper bound from *Near-Tight Bounds for 3-Query Locally Correctable Binary
Linear Codes via Rainbow Cycles* (`3-lcc.tex`, lines 134–144 and
445–484):

1. **Degenerate `n < r` threshold and `n = 1` boundary erratum counterexample**:
   `TauCeti.rainbowLDCThreshold_eq_one_of_lt`, `TauCeti.not_rainbowLDCThreshold_le_log_sq_one`, and
   `TauCeti.exists_counterexample_even_rainbow_ubs_one`.
2. **Even-query rainbow LDC upper bound via Kerenidis–de Wolf direct-sum graphs and rainbow even
   covers**:
   `TauCeti.exists_rainbowLDCThreshold_even_le` (`2 ≤ n`),
   `TauCeti.exists_rainbowLDCThreshold_even_le_max` (`1 ≤ n`), and concrete `r = 4` non-vacuity
   witnesses `TauCeti.two_le_rainbowLDCThreshold_four_quarter_four` and
   `TauCeti.exists_rainbowLDCThreshold_four_four_le`.
3. **Odd-query binary linear LCC dimension upper bound**:
   `TauCeti.LinearCode.exists_odd_lcc_finrank_le` proving
   `finrank (ZMod 2) C ≤ C₀ * δ⁻¹ ^ 2 * |ι| ^ (1 - 2 / (r - 1)) * (log |ι|) ^ 3` for all odd
   `r ≥ 5` and `0 < δ` with zero extra block-length or density hypotheses.
4. **Domain-authentic `[Nontrivial]` `[16, 5]` `(5, 1 / 16)`-LCC witness**:
   the binary first-order Reed–Muller evaluation code `TauCeti.LinearCode.affineRM4Code` on
   `Fin 4 → ZMod 2` with column generator matrix `TauCeti.LinearCode.affineRM4Matrix`, dimension
   `5`, `(5, 1 / 16)`-local correctability, and joint-hypothesis instantiation
   `TauCeti.LinearCode.exists_affineRM4Code_finrank_le`.

## Main declarations

* `TauCeti.rainbowLDCThreshold_eq_one_of_lt`, `TauCeti.not_rainbowLDCThreshold_le_log_sq_one`,
  `TauCeti.exists_counterexample_even_rainbow_ubs_one`.
* `TauCeti.exists_rainbowLDCThreshold_even_le`, `TauCeti.exists_rainbowLDCThreshold_even_le_max`,
  `TauCeti.two_le_rainbowLDCThreshold_four_quarter_four`,
  `TauCeti.exists_rainbowLDCThreshold_four_four_le`.
* `TauCeti.LinearCode.exists_odd_lcc_finrank_le`.
* `TauCeti.LinearCode.affineRM4Matrix`, `TauCeti.LinearCode.affineRM4Matrix_def`,
  `TauCeti.LinearCode.affineRM4Matrix_apply_zero`, `TauCeti.LinearCode.affineRM4Matrix_apply_one`,
  `TauCeti.LinearCode.affineRM4Matrix_apply_two`, `TauCeti.LinearCode.affineRM4Matrix_apply_three`,
  `TauCeti.LinearCode.affineRM4Matrix_apply_four`, `TauCeti.LinearCode.affineRM4Code`,
  `TauCeti.LinearCode.affineRM4Code_def`, `TauCeti.LinearCode.isColumnGeneratorMatrix_affineRM4`,
  `TauCeti.LinearCode.finrank_affineRM4Code`, `TauCeti.LinearCode.instNontrivialAffineRM4Code`,
  `TauCeti.LinearCode.isLocallyCorrectableMatrix_affineRM4Matrix`,
  `TauCeti.LinearCode.isLocallyCorrectable_affineRM4Code`,
  `TauCeti.LinearCode.exists_affineRM4Code_finrank_le`.

## Source correspondence

Anchored to `3-lcc.tex`:
* `\label{prop:even-rainbow-ubs}` (lines 447–483): `TauCeti.rainbowLDCThreshold_eq_one_of_lt`,
  `TauCeti.not_rainbowLDCThreshold_le_log_sq_one`,
  `TauCeti.exists_counterexample_even_rainbow_ubs_one`,
  `TauCeti.exists_rainbowLDCThreshold_even_le`, and
  `TauCeti.exists_rainbowLDCThreshold_even_le_max`.
* `\label{thm:odd-lcc-lbs}` (lines 138–141 and 452):
  `TauCeti.LinearCode.exists_odd_lcc_finrank_le`.

## Formalization Notes

* **Boundary `n = 1` in `\label{prop:even-rainbow-ubs}` (lines 447–450)**:
  At block length $n = 1$ with even $r \ge 4$ and $\delta \in (0, 1)$, no $r$-uniform hyperedge
  exists on $[1]$, so the threshold $k_{\mathrm{rainbow}}^{(r)}(\delta, 1)$ equals $1$ vacuously
  (`TauCeti.rainbowLDCThreshold_eq_one_of_lt`), whereas $\log 1 = 0$ forces
  $C \delta^{-1} 1^{1 - 2/r} (\log 1)^2 = 0 < 1$ for every $C \in \mathbb{R}$
  (`TauCeti.not_rainbowLDCThreshold_le_log_sq_one`,
  `TauCeti.exists_counterexample_even_rainbow_ubs_one`). Accordingly, the sharp $(\log n)^2$ form
  holds for all $n \ge 2$ (`TauCeti.exists_rainbowLDCThreshold_even_le`), and replacing $\log n$ by
  $\max(1, \log n)$ extends the bound to all $n \ge 1$
  (`TauCeti.exists_rainbowLDCThreshold_even_le_max`). In `\label{thm:odd-lcc-lbs}`, any nonempty
  binary linear $(r, \delta)$-LCC with $r \ge 5$ and $\delta > 0$ automatically satisfies
  $n \ge r \ge 5$ and $r \delta \le 1$, so no extra hypothesis is needed.
-/

@[expose] public section

open Finset Function Matrix
open scoped BigOperators symmDiff

/-! ### 1. Degenerate `n < r` Threshold and `n = 1` Boundary Counterexample -/

namespace TauCeti

/-- When `1 ≤ n < r` and `0 < δ`, no `r`-uniform hypergraph on `Fin n` can contain at least
`δ * n` hyperedges, so `rainbowLDCThreshold r δ n = 1` holds vacuously. -/
theorem rainbowLDCThreshold_eq_one_of_lt {r n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hn : 1 ≤ n)
    (hnr : n < r) : rainbowLDCThreshold r δ n = 1 := by
  refine le_antisymm ((isRainbowLDCBound_iff_rainbowLDCThreshold_le hδ hn).mp ?_)
    (one_le_rainbowLDCThreshold hδ hn)
  rw [isRainbowLDCBound_iff]
  intro H _ hcard
  have hpos_real : (0 : ℝ) < ((H 0).edges.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hδ (Nat.cast_pos.mpr hn)) (hcard 0)
  obtain ⟨E, hE⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos_real)
  have hle : r ≤ n := by
    calc r = E.card := ((H 0).edge_card E hE).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ E
      _ = n := by simp
  exact absurd hle hnr.not_ge

/-- At block length `n = 1` with `2 ≤ r` and `0 < δ`, the unguarded `log^2 1` upper bound fails for
every constant `C : ℝ` because `rainbowLDCThreshold r δ 1 = 1` while `Real.log 1 = 0`. -/
theorem not_rainbowLDCThreshold_le_log_sq_one {r : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (C : ℝ) :
    ¬ ((rainbowLDCThreshold r δ 1 : ℝ) ≤
      C * δ⁻¹ * (1 : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (1 : ℝ)) ^ 2) := by
  rw [rainbowLDCThreshold_eq_one_of_lt hδ le_rfl (by omega), Real.log_one]
  norm_num

/-- **Boundary `n = 1` counterexample**: there exist even `r ≥ 4`, `n ≥ 1`, and `δ ∈ (0, 1)` such
that for every constant `C : ℝ`, `rainbowLDCThreshold r δ n` exceeds
`C * δ⁻¹ * n ^ (1 - 2 / r) * (log n) ^ 2`. -/
theorem exists_counterexample_even_rainbow_ubs_one :
    ∃ (r n : ℕ) (δ : ℝ),
      Even r ∧ 4 ≤ r ∧ 1 ≤ n ∧ 0 < δ ∧ δ < 1 ∧
      ∀ C : ℝ,
        ¬ ((rainbowLDCThreshold r δ n : ℝ) ≤
          C * δ⁻¹ * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2) := by
  refine ⟨4, 1, 1 / 2, ⟨2, rfl⟩, by decide, le_rfl, by norm_num, by norm_num, fun C ↦ ?_⟩
  simpa using not_rainbowLDCThreshold_le_log_sq_one (by decide : 2 ≤ 4)
    (by norm_num : (0 : ℝ) < 1 / 2) C

end TauCeti

/-! ### 2. Binomial, Falling-Factorial, and Direct-Sum Graph Helpers -/

private lemma finset_eq_empty_of_sum_single_hq {V : Type*} [DecidableEq V] {A : Finset V}
    (h : (∑ x ∈ A, (Pi.single x 1 : V → ZMod 2)) = 0) : A = ∅ := by
  ext y
  have hy := congrFun h y
  simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Pi.zero_apply,
    Finset.notMem_empty, iff_false] at hy ⊢
  intro hyA
  simp [hyA] at hy

private lemma choose_le_two_pow_hq : ∀ n k : ℕ, n.choose k ≤ 2 ^ n
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, 0 => by rw [Nat.choose_zero_right]; exact Nat.one_le_two_pow
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ, Nat.pow_succ]
    linarith [choose_le_two_pow_hq n k, choose_le_two_pow_hq n (k + 1)]

private lemma le_choose_of_lt_hq : ∀ n ℓ : ℕ, 1 ≤ ℓ → ℓ < n → n ≤ n.choose ℓ
  | 0, _, _, hlt => by omega
  | n + 1, 0, h1, _ => by omega
  | n + 1, m + 1, _, hlt => by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hmn : m + 1 = n
      · subst hmn
        have hsym : (m + 1 + 1).choose (m + 1) = (m + 1 + 1).choose ((m + 1 + 1) - (m + 1)) :=
          (Nat.choose_symm (Nat.le_succ (m + 1))).symm
        rw [hsym, Nat.add_sub_cancel_left, Nat.choose_one_right]
      · rw [Nat.choose_succ_succ]
        have h1 : n ≤ n.choose m := le_choose_of_lt_hq n m (by omega) (by omega)
        have h2 : n ≤ n.choose m.succ := le_choose_of_lt_hq n (m + 1) (by omega) (by omega)
        omega

private lemma mul_choose_pred_eq_hq {v u : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    v * (v - 1).choose (u - 1) = u * v.choose u := by
  obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' hu
  obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le' (hu.trans huv)
  simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq v' u'

private lemma sub_mul_choose_eq_hq {w m : ℕ} (hm : m < w) :
    (w - m) * w.choose m = w * (w - 1).choose m := by
  have h1 : w.choose m = w.choose (w - m) := (Nat.choose_symm (by omega)).symm
  have h2 : (w - 1).choose m = (w - 1).choose (w - m - 1) := by
    rw [← Nat.choose_symm (by omega : m ≤ w - 1)]
    congr 1; omega
  rw [h1, h2]
  exact (mul_choose_pred_eq_hq (by omega) (by omega)).symm

private lemma pow_mul_choose_sub_le_hq :
    ∀ t v u : ℕ, t ≤ u → u ≤ v → v ^ t * (v - t).choose (u - t) ≤ u ^ t * v.choose u
  | 0, v, u, _, _ => by simp
  | t + 1, v, u, htu, huv => by
    have hu1 : 1 ≤ u := by omega
    have hv1 : 1 ≤ v := hu1.trans huv
    have hstep1 : v * (v - 1).choose (u - 1) = u * v.choose u := mul_choose_pred_eq_hq hu1 huv
    by_cases ht0 : t = 0
    · subst ht0
      simpa using hstep1.le
    · have hv_sub_pos : 0 < (v - 1) ^ t := Nat.pow_pos (by omega)
      have hih := pow_mul_choose_sub_le_hq t (v - 1) (u - 1) (by omega) (by omega)
      have hsub_eq_v : v - 1 - t = v - (t + 1) := by omega
      have hsub_eq_u : u - 1 - t = u - (t + 1) := by omega
      rw [hsub_eq_v, hsub_eq_u] at hih
      have hvu : v * (u - 1) ≤ u * (v - 1) := by
        zify [hu1, hv1]
        nlinarith
      have hvu_pow : v ^ t * (u - 1) ^ t ≤ u ^ t * (v - 1) ^ t := by
        calc v ^ t * (u - 1) ^ t = (v * (u - 1)) ^ t := (Nat.mul_pow v (u - 1) t).symm
          _ ≤ (u * (v - 1)) ^ t := Nat.pow_le_pow_left hvu t
          _ = u ^ t * (v - 1) ^ t := Nat.mul_pow u (v - 1) t
      refine Nat.le_of_mul_le_mul_right ?_ hv_sub_pos
      calc v ^ (t + 1) * (v - (t + 1)).choose (u - (t + 1)) * (v - 1) ^ t
          = v * v ^ t * ((v - 1) ^ t * (v - (t + 1)).choose (u - (t + 1))) := by ring
        _ ≤ v * v ^ t * ((u - 1) ^ t * (v - 1).choose (u - 1)) :=
            Nat.mul_le_mul_left (v * v ^ t) hih
        _ = (v ^ t * (u - 1) ^ t) * (v * (v - 1).choose (u - 1)) := by ring
        _ ≤ (u ^ t * (v - 1) ^ t) * (u * v.choose u) :=
            Nat.mul_le_mul hvu_pow hstep1.le
        _ = u ^ (t + 1) * v.choose u * (v - 1) ^ t := by ring

private lemma pow_mul_choose_le_sub_both_hq :
    ∀ t n ℓ m : ℕ, m + t ≤ ℓ → ℓ ≤ n → m ^ t * n.choose ℓ ≤ n ^ t * (n - t).choose (ℓ - t)
  | 0, n, ℓ, m, _, _ => by simp
  | t + 1, n, ℓ, m, hmℓ, hℓn => by
    have hℓ1 : 1 ≤ ℓ := by omega
    have hstep1 : ℓ * n.choose ℓ = n * (n - 1).choose (ℓ - 1) :=
      (mul_choose_pred_eq_hq hℓ1 hℓn).symm
    have hih := pow_mul_choose_le_sub_both_hq t (n - 1) (ℓ - 1) m (by omega) (by omega)
    have hsub_n : n - 1 - t = n - (t + 1) := by omega
    have hsub_ℓ : ℓ - 1 - t = ℓ - (t + 1) := by omega
    rw [hsub_n, hsub_ℓ] at hih
    have hpow_le : (n - 1) ^ t ≤ n ^ t := Nat.pow_le_pow_left (Nat.sub_le n 1) t
    calc m ^ (t + 1) * n.choose ℓ
        = m ^ t * (m * n.choose ℓ) := by ring
      _ ≤ m ^ t * (ℓ * n.choose ℓ) :=
          Nat.mul_le_mul_left (m ^ t) (Nat.mul_le_mul_right _ (by omega))
      _ = n * (m ^ t * (n - 1).choose (ℓ - 1)) := by rw [hstep1]; ring
      _ ≤ n * ((n - 1) ^ t * (n - (t + 1)).choose (ℓ - (t + 1))) := Nat.mul_le_mul_left n hih
      _ ≤ n * (n ^ t * (n - (t + 1)).choose (ℓ - (t + 1))) :=
          Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ hpow_le)
      _ = n ^ (t + 1) * (n - (t + 1)).choose (ℓ - (t + 1)) := by ring

private lemma pow_mul_choose_le_sub_top_hq :
    ∀ t w m d : ℕ, d + m + t ≤ w → d ^ t * w.choose m ≤ w ^ t * (w - t).choose m
  | 0, w, m, d, _ => by simp
  | t + 1, w, m, d, hd => by
    have hstep1 : (w - m) * w.choose m = w * (w - 1).choose m := sub_mul_choose_eq_hq (by omega)
    have hih := pow_mul_choose_le_sub_top_hq t (w - 1) m d (by omega)
    have hsub_w : w - 1 - t = w - (t + 1) := by omega
    rw [hsub_w] at hih
    have hpow_le : (w - 1) ^ t ≤ w ^ t := Nat.pow_le_pow_left (Nat.sub_le w 1) t
    calc d ^ (t + 1) * w.choose m
        = d ^ t * (d * w.choose m) := by ring
      _ ≤ d ^ t * ((w - m) * w.choose m) :=
          Nat.mul_le_mul_left (d ^ t) (Nat.mul_le_mul_right _ (by omega))
      _ = w * (d ^ t * (w - 1).choose m) := by rw [hstep1]; ring
      _ ≤ w * ((w - 1) ^ t * (w - (t + 1)).choose m) := Nat.mul_le_mul_left w hih
      _ ≤ w * (w ^ t * (w - (t + 1)).choose m) :=
          Nat.mul_le_mul_left w (Nat.mul_le_mul_right _ hpow_le)
      _ = w ^ (t + 1) * (w - (t + 1)).choose m := by ring

private lemma card_inter_eq_of_symmDiff_eq_hq {α : Type*} [DecidableEq α]
    {A B E : Finset α} {ℓ s : ℕ}
    (hA : A.card = ℓ) (hB : B.card = ℓ) (hsd : symmDiff A B = E) (hE : E.card = 2 * s) :
    B = symmDiff A E ∧ (A ∩ E).card = s ∧ (A \ E).card = ℓ - s := by
  have hBE : B = symmDiff A E := by
    rw [← hsd, symmDiff_symmDiff_cancel_left]
  have h1 : (A ∩ E).card + (A \ E).card = ℓ := (Finset.card_inter_add_card_sdiff A E).trans hA
  have h2 : (A \ E).card + (E \ A).card = ℓ := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_sdiff, ← Finset.symmDiff_def, ← hBE, hB]
  have h3 : (E ∩ A).card + (E \ A).card = 2 * s :=
    (Finset.card_inter_add_card_sdiff E A).trans hE
  have h4 : (A ∩ E).card = (E ∩ A).card := by rw [Finset.inter_comm]
  exact ⟨hBE, by omega, by omega⟩

private abbrev SliceVerts (n ℓ : ℕ) : Type :=
  {A : Finset (Fin n) // A ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ}

private lemma card_pairsFor_ge_hq {n ℓ s : ℕ} (hsℓ : s ≤ ℓ)
    {E : Finset (Fin n)} (hE : E.card = 2 * s) :
    (2 * s).choose s * (n - 2 * s).choose (ℓ - s) ≤
      (Finset.univ.filter fun p : SliceVerts n ℓ × SliceVerts n ℓ ↦
        symmDiff p.1.1 p.2.1 = E).card := by
  let dom : Finset (Finset (Fin n) × Finset (Fin n)) :=
    E.powersetCard s ×ˢ (Finset.univ \ E).powersetCard (ℓ - s)
  have hdom_card : dom.card = (2 * s).choose s * (n - 2 * s).choose (ℓ - s) := by
    have hcomp : (Finset.univ \ E).card = n - 2 * s := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hE]
    simp [dom, Finset.card_powersetCard, hE, hcomp]
  rw [← hdom_card]
  rcases dom.eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
  · rw [h0, Finset.card_empty]; exact Nat.zero_le _
  have hleft_mem : ∀ q ∈ dom,
      q.1 ∪ q.2 ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ := fun q hq ↦ by
    obtain ⟨hX, hZ⟩ := Finset.mem_product.mp hq
    obtain ⟨hXE, hXc⟩ := Finset.mem_powersetCard.mp hX
    obtain ⟨hZU, hZc⟩ := Finset.mem_powersetCard.mp hZ
    have hdisj : Disjoint q.1 q.2 :=
      Disjoint.mono hXE hZU disjoint_sdiff_self_right
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, hXc, hZc, Nat.add_sub_of_le hsℓ]
  have hright_mem : ∀ q ∈ dom,
      (E \ q.1) ∪ q.2 ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ := fun q hq ↦ by
    obtain ⟨hX, hZ⟩ := Finset.mem_product.mp hq
    obtain ⟨hXE, hXc⟩ := Finset.mem_powersetCard.mp hX
    obtain ⟨hZU, hZc⟩ := Finset.mem_powersetCard.mp hZ
    have hdisj : Disjoint (E \ q.1) q.2 :=
      Disjoint.mono sdiff_subset hZU disjoint_sdiff_self_right
    have hEXc : (E \ q.1).card = s := by
      have hadd := Finset.card_sdiff_add_card_eq_card hXE
      omega
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, hEXc, hZc, Nat.add_sub_of_le hsℓ]
  let mkPair : (q : Finset (Fin n) × Finset (Fin n)) →
      (hq : q ∈ dom) → SliceVerts n ℓ × SliceVerts n ℓ :=
    fun q hq ↦ (⟨q.1 ∪ q.2, hleft_mem q hq⟩, ⟨(E \ q.1) ∪ q.2, hright_mem q hq⟩)
  refine Finset.card_le_card_of_injOn
    (fun q ↦ if hq : q ∈ dom then mkPair q hq else mkPair q₀ hq₀) ?_ ?_
  · intro q hq
    have hq_coe : q ∈ dom := hq
    simp only [hq_coe, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mkPair]
    obtain ⟨hX, hZ⟩ := Finset.mem_product.mp hq_coe
    have hXE : q.1 ⊆ E := (Finset.mem_powersetCard.mp hX).1
    have hZE : ∀ x ∈ q.2, x ∉ E := fun x hx ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hZ).1 hx)).2
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxE : x ∈ E
    · have hxZ : x ∉ q.2 := fun h ↦ hZE x h hxE
      by_cases hxX : x ∈ q.1 <;> simp [hxE, hxZ, hxX]
    · have hxX : x ∉ q.1 := fun h ↦ hxE (hXE h)
      simp [hxE, hxX]
  · intro q₁ hq₁ q₂ hq₂ heq
    have hq₁_coe : q₁ ∈ dom := hq₁
    have hq₂_coe : q₂ ∈ dom := hq₂
    simp only [hq₁_coe, hq₂_coe, ↓reduceDIte, mkPair, Prod.mk.injEq, Subtype.mk.injEq] at heq
    have hXE₁ : q₁.1 ⊆ E := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hq₁_coe).1).1
    have hZE₁ : ∀ x ∈ q₁.2, x ∉ E := fun x hx ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hq₁_coe).2).1 hx)).2
    have hXE₂ : q₂.1 ⊆ E := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hq₂_coe).1).1
    have hZE₂ : ∀ x ∈ q₂.2, x ∉ E := fun x hx ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hq₂_coe).2).1 hx)).2
    have hrecX : ∀ (X Z : Finset (Fin n)), X ⊆ E → (∀ x ∈ Z, x ∉ E) → (X ∪ Z) ∩ E = X := by
      intro X Z hXE hZE; ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hXZ, hxE⟩ ↦ hXZ.resolve_right (fun hxZ ↦ hZE x hxZ hxE),
        fun hxX ↦ ⟨Or.inl hxX, hXE hxX⟩⟩
    have hrecZ : ∀ (X Z : Finset (Fin n)), X ⊆ E → (∀ x ∈ Z, x ∉ E) → (X ∪ Z) \ E = Z := by
      intro X Z hXE hZE; ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hXZ, hxE⟩ ↦ hXZ.resolve_left (fun hxX ↦ hxE (hXE hxX)),
        fun hxZ ↦ ⟨Or.inr hxZ, hZE x hxZ⟩⟩
    refine Prod.ext ?_ ?_
    · rw [← hrecX q₁.1 q₁.2 hXE₁ hZE₁, ← hrecX q₂.1 q₂.2 hXE₂ hZE₂, heq.1]
    · rw [← hrecZ q₁.1 q₁.2 hXE₁ hZE₁, ← hrecZ q₂.1 q₂.2 hXE₂ hZE₂, heq.1]

private lemma card_leftBad_le_hq {r s n ℓ : ℕ} (hrs : r = 2 * s) (hr1 : 1 ≤ r) (hrℓ : r ≤ ℓ)
    {H : TauCeti.UniformHypergraph r (Fin n)} (hmatch : H.IsEdgeMatching)
    {E : Finset (Fin n)} (hE : E ∈ H.edges) :
    ((Finset.univ.filter fun p : SliceVerts n ℓ × SliceVerts n ℓ ↦ symmDiff p.1.1 p.2.1 = E).filter
      fun p ↦ ∃ b' : SliceVerts n ℓ,
        symmDiff p.1.1 b'.1 ∈ H.edges ∧ b' ≠ p.2).card ≤
      n * (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r) := by
  let otherEdges : Finset (Finset (Fin n)) := H.edges.erase E
  let fiber : Finset (Fin n) → Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
    fun E' ↦ E.powersetCard s ×ˢ
      (E'.powersetCard s ×ˢ (Finset.univ \ (E ∪ E')).powersetCard (ℓ - r))
  let mkSingleton : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) →
      Finset (SliceVerts n ℓ × SliceVerts n ℓ) :=
    fun X Y W ↦ Finset.univ.filter fun p ↦
      p.1.1 = X ∪ Y ∪ W ∧ p.2.1 = symmDiff (X ∪ Y ∪ W) E
  have hmk_le_one : ∀ X Y W, (mkSingleton X Y W).card ≤ 1 := fun X Y W ↦ by
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    obtain ⟨h11, h12⟩ := (Finset.mem_filter.mp hp₁).2
    obtain ⟨h21, h22⟩ := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (Subtype.ext (h11.trans h21.symm)) (Subtype.ext (h12.trans h22.symm))
  have hsub : ((Finset.univ.filter fun p : SliceVerts n ℓ × SliceVerts n ℓ ↦
        symmDiff p.1.1 p.2.1 = E).filter
      fun p ↦ ∃ b' : SliceVerts n ℓ, symmDiff p.1.1 b'.1 ∈ H.edges ∧ b' ≠ p.2) ⊆
      (otherEdges.sigma fiber).biUnion (fun q ↦ mkSingleton q.2.1 q.2.2.1 q.2.2.2) := by
    intro p hp
    obtain ⟨hpE, b', hb'_mem, hb'_ne⟩ := Finset.mem_filter.mp hp
    have hsdE : symmDiff p.1.1 p.2.1 = E := (Finset.mem_filter.mp hpE).2
    have hA_card : p.1.1.card = ℓ := (Finset.mem_powersetCard.mp p.1.2).2
    have hB_card : p.2.1.card = ℓ := (Finset.mem_powersetCard.mp p.2.2).2
    have hB'_card : b'.1.card = ℓ := (Finset.mem_powersetCard.mp b'.2).2
    have hEc : E.card = 2 * s := (H.edge_card E hE).trans hrs
    obtain ⟨hBE, hAE_card, _⟩ := card_inter_eq_of_symmDiff_eq_hq hA_card hB_card hsdE hEc
    let E' : Finset (Fin n) := symmDiff p.1.1 b'.1
    have hE'c : E'.card = 2 * s := (H.edge_card E' hb'_mem).trans hrs
    obtain ⟨hB'E', hAE'_card, _⟩ := card_inter_eq_of_symmDiff_eq_hq hA_card hB'_card rfl hE'c
    have hE'_ne : E' ≠ E := fun heq ↦ by
      have hsd_eq : symmDiff p.1.1 b'.1 = E := heq
      exact hb'_ne (Subtype.ext (hB'E'.trans (by rw [hsd_eq, ← hBE])))
    have hdisj : Disjoint E E' :=
      TauCeti.UniformHypergraph.isEdgeMatching_iff.mp hmatch hE hb'_mem hE'_ne.symm
    have hdisj_inter : Disjoint (p.1.1 ∩ E) (p.1.1 ∩ E') :=
      Disjoint.mono inter_subset_right inter_subset_right hdisj
    have hA_inter_union : p.1.1 ∩ (E ∪ E') = (p.1.1 ∩ E) ∪ (p.1.1 ∩ E') :=
      Finset.inter_union_distrib_left p.1.1 E E'
    have hW_card : (p.1.1 \ (E ∪ E')).card = ℓ - r := by
      have hadd := Finset.card_inter_add_card_sdiff p.1.1 (E ∪ E')
      rw [hA_card, hA_inter_union, Finset.card_union_of_disjoint hdisj_inter,
        hAE_card, hAE'_card] at hadd
      omega
    have hA_decomp : p.1.1 = (p.1.1 ∩ E) ∪ (p.1.1 ∩ E') ∪ (p.1.1 \ (E ∪ E')) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hxA : x ∈ p.1.1 <;> by_cases hxE : x ∈ E <;> by_cases hxE' : x ∈ E' <;>
        simp [hxA, hxE, hxE']
    refine Finset.mem_biUnion.mpr
      ⟨⟨E', (p.1.1 ∩ E, p.1.1 ∩ E', p.1.1 \ (E ∪ E'))⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hE'_ne, hb'_mem⟩, ?_⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨inter_subset_right, hAE_card⟩,
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨inter_subset_right, hAE'_card⟩,
          Finset.mem_powersetCard.mpr ⟨?_, hW_card⟩⟩⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hA_decomp, hA_decomp ▸ hBE⟩
  have hfiber_card : ∀ E' ∈ otherEdges,
      (fiber E').card = (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r) := fun E' hE' ↦ by
    have hE'_in : E' ∈ H.edges := (Finset.mem_erase.mp hE').2
    have hE'_ne : E' ≠ E := (Finset.mem_erase.mp hE').1
    have hdisj : Disjoint E E' :=
      TauCeti.UniformHypergraph.isEdgeMatching_iff.mp hmatch hE hE'_in hE'_ne.symm
    have hunion_card : (E ∪ E').card = 2 * r := by
      rw [Finset.card_union_of_disjoint hdisj, H.edge_card E hE, H.edge_card E' hE'_in]
      omega
    have hcomp_card : (Finset.univ \ (E ∪ E')).card = n - 2 * r := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hunion_card]
    simp only [fiber, Finset.card_product, Finset.card_powersetCard,
      H.edge_card E hE, H.edge_card E' hE'_in, hcomp_card]
    ring
  have hother_le_n : otherEdges.card ≤ n := by
    have hmul := TauCeti.LinearCode.card_edges_mul_le_card_of_isEdgeMatching hmatch
    rw [Fintype.card_fin] at hmul
    have herase : otherEdges.card ≤ H.edges.card := Finset.card_erase_le
    calc otherEdges.card ≤ H.edges.card := herase
      _ = 1 * H.edges.card := (one_mul _).symm
      _ ≤ r * H.edges.card := Nat.mul_le_mul_right _ hr1
      _ ≤ n := hmul
  calc _ ≤ ((otherEdges.sigma fiber).biUnion
            (fun q ↦ mkSingleton q.2.1 q.2.2.1 q.2.2.2)).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ otherEdges.sigma fiber, (mkSingleton q.2.1 q.2.2.1 q.2.2.2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ otherEdges.sigma fiber, 1 :=
        Finset.sum_le_sum fun q _ ↦ hmk_le_one q.2.1 q.2.2.1 q.2.2.2
    _ = (otherEdges.sigma fiber).card := by simp
    _ = ∑ E' ∈ otherEdges, (fiber E').card := Finset.card_sigma _ _
    _ = ∑ _E' ∈ otherEdges, (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r) :=
        Finset.sum_congr rfl hfiber_card
    _ = otherEdges.card * ((r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r)) := by simp
    _ ≤ n * (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_right _ hother_le_n

private lemma goodPairs_matching_and_card_hq {r s n ℓ : ℕ}
    (hrs : r = 2 * s) (hr1 : 1 ≤ r) (hrℓ : r ≤ ℓ)
    {H : TauCeti.UniformHypergraph r (Fin n)} (hmatch : H.IsEdgeMatching) :
    let colorPairs : Finset (SliceVerts n ℓ × SliceVerts n ℓ) :=
      Finset.univ.filter fun p ↦ symmDiff p.1.1 p.2.1 ∈ H.edges
    let goodPairs : Finset (SliceVerts n ℓ × SliceVerts n ℓ) :=
      colorPairs.filter fun p ↦
        (∀ b', (p.1, b') ∈ colorPairs → b' = p.2) ∧
        (∀ a', (a', p.2) ∈ colorPairs → a' = p.1)
    let M_edges : Finset (Finset (SliceVerts n ℓ)) :=
      goodPairs.image fun p ↦ ({p.1, p.2} : Finset (SliceVerts n ℓ))
    (∀ e ∈ M_edges, e.card = 2) ∧
    (M_edges : Set (Finset (SliceVerts n ℓ))).PairwiseDisjoint id ∧
    H.edges.card *
        (r.choose s * (n - r).choose (ℓ - s) -
          2 * (n * (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r))) ≤
      2 * M_edges.card := by
  intro colorPairs goodPairs M_edges
  have hp_ne : ∀ p ∈ colorPairs, p.1 ≠ p.2 := fun p hp heq ↦ by
    have hmem : symmDiff p.1.1 p.2.1 ∈ H.edges := (Finset.mem_filter.mp hp).2
    have hcard := H.edge_card _ hmem
    rw [congrArg Subtype.val heq, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty] at hcard
    omega
  have hcol_symm : ∀ a b : SliceVerts n ℓ, (a, b) ∈ colorPairs ↔ (b, a) ∈ colorPairs := by
    intro a b; simp [colorPairs, symmDiff_comm]
  have hgood_symm : ∀ a b : SliceVerts n ℓ, (a, b) ∈ goodPairs ↔ (b, a) ∈ goodPairs := by
    intro a b
    simp only [goodPairs, Finset.mem_filter, hcol_symm a b]
    exact ⟨fun ⟨hc, h1, h2⟩ ↦ ⟨hc, fun b' hb' ↦ h2 b' ((hcol_symm b b').mp hb'),
      fun a' ha' ↦ h1 a' ((hcol_symm a' a).mp ha')⟩,
      fun ⟨hc, h1, h2⟩ ↦ ⟨hc, fun b' hb' ↦ h2 b' ((hcol_symm a b').mp hb'),
        fun a' ha' ↦ h1 a' ((hcol_symm a' b).mp ha')⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact Finset.card_pair (hp_ne p (Finset.mem_filter.mp hp).1)
  · intro e₁ he₁ e₂ he₂ hne
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp (he₁ : e₁ ∈ M_edges)
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp (he₂ : e₂ ∈ M_edges)
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have hex1 : ∃ y₁, (x, y₁) ∈ goodPairs ∧ ({p₁.1, p₁.2} : Finset _) = {x, y₁} := by
      rcases Finset.mem_insert.mp hx₁ with rfl | hsingle
      · exact ⟨p₁.2, hp₁, rfl⟩
      · rw [Finset.mem_singleton.mp hsingle]
        exact ⟨p₁.1, (hgood_symm p₁.1 p₁.2).mp hp₁, Finset.pair_comm _ _⟩
    have hex2 : ∃ y₂, (x, y₂) ∈ goodPairs ∧ ({p₂.1, p₂.2} : Finset _) = {x, y₂} := by
      rcases Finset.mem_insert.mp hx₂ with rfl | hsingle
      · exact ⟨p₂.2, hp₂, rfl⟩
      · rw [Finset.mem_singleton.mp hsingle]
        exact ⟨p₂.1, (hgood_symm p₂.1 p₂.2).mp hp₂, Finset.pair_comm _ _⟩
    obtain ⟨y₁, hy₁, heq₁⟩ := hex1
    obtain ⟨y₂, hy₂, heq₂⟩ := hex2
    have hy_eq : y₁ = y₂ := ((Finset.mem_filter.mp hy₁).2.1 y₂ (Finset.mem_filter.mp hy₂).1).symm
    rw [heq₁, heq₂, hy_eq]
  · let pairsFor : Finset (Fin n) → Finset (SliceVerts n ℓ × SliceVerts n ℓ) :=
      fun E ↦ Finset.univ.filter fun p ↦ symmDiff p.1.1 p.2.1 = E
    let B : ℕ := n * (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r)
    have hgood_per_edge : ∀ E ∈ H.edges,
        r.choose s * (n - r).choose (ℓ - s) - 2 * B ≤ (goodPairs ∩ pairsFor E).card := by
      intro E hE
      have hEc : E.card = 2 * s := (H.edge_card E hE).trans hrs
      have hpairs_ge : r.choose s * (n - r).choose (ℓ - s) ≤ (pairsFor E).card := by
        rw [hrs]; exact card_pairsFor_ge_hq (by omega) hEc
      let leftBad := (pairsFor E).filter fun p ↦
        ∃ b' : SliceVerts n ℓ, symmDiff p.1.1 b'.1 ∈ H.edges ∧ b' ≠ p.2
      let rightBad := (pairsFor E).filter fun p ↦
        ∃ a' : SliceVerts n ℓ, symmDiff a'.1 p.2.1 ∈ H.edges ∧ a' ≠ p.1
      have hleft_le : leftBad.card ≤ B := card_leftBad_le_hq hrs hr1 hrℓ hmatch hE
      have hright_le : rightBad.card ≤ B := by
        have hswap : rightBad.card ≤ leftBad.card := by
          refine Finset.card_le_card_of_injOn Prod.swap (fun p hp ↦ ?_)
            (fun _ _ _ _ h ↦ Prod.swap_injective h)
          obtain ⟨hpE, a', ha'_mem, ha'_ne⟩ := Finset.mem_filter.mp hp
          have hsd : symmDiff p.1.1 p.2.1 = E := (Finset.mem_filter.mp hpE).2
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, a', ?_, ha'_ne⟩)
          · simpa [symmDiff_comm] using hsd
          · simpa [symmDiff_comm] using ha'_mem
        exact hswap.trans hleft_le
      have hcov : pairsFor E ⊆ (goodPairs ∩ pairsFor E) ∪ leftBad ∪ rightBad := by
        intro p hpE
        by_cases hL : p ∈ leftBad
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hL)
        · by_cases hR : p ∈ rightBad
          · exact Finset.mem_union_right _ hR
          · refine Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, hpE⟩))
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p,
                (Finset.mem_filter.mp hpE).2 ▸ hE⟩
            · intro b' hb'
              by_contra hne
              exact hL (Finset.mem_filter.mpr ⟨hpE, b', (Finset.mem_filter.mp hb').2, hne⟩)
            · intro a' ha'
              by_contra hne
              exact hR (Finset.mem_filter.mpr ⟨hpE, a', (Finset.mem_filter.mp ha').2, hne⟩)
      have hunion_card : (pairsFor E).card ≤
          (goodPairs ∩ pairsFor E).card + leftBad.card + rightBad.card :=
        (Finset.card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      omega
    have hdisj_fibers :
        (H.edges : Set (Finset (Fin n))).PairwiseDisjoint fun E ↦ goodPairs ∩ pairsFor E := by
      intro E₁ _ E₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hp₁).2).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hp₂).2).2
      exact h1.symm.trans h2
    have hbiUnion_sub : H.edges.biUnion (fun E ↦ goodPairs ∩ pairsFor E) ⊆ goodPairs :=
      Finset.biUnion_subset.mpr fun _ _ ↦ inter_subset_left
    have hgood_le_two_M : goodPairs.card ≤ 2 * M_edges.card := by
      let fib : Finset (SliceVerts n ℓ) → Finset (SliceVerts n ℓ × SliceVerts n ℓ) :=
        fun e ↦ goodPairs.filter fun p ↦ ({p.1, p.2} : Finset _) = e
      have hfib_sub : goodPairs ⊆ M_edges.biUnion fib := by
        intro p hp
        exact Finset.mem_biUnion.mpr ⟨{p.1, p.2}, Finset.mem_image_of_mem _ hp,
          Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have hfib_le : ∀ e ∈ M_edges, (fib e).card ≤ 2 := fun e he ↦ by
        obtain ⟨p₀, _, rfl⟩ := Finset.mem_image.mp he
        have hsub2 : fib {p₀.1, p₀.2} ⊆ {(p₀.1, p₀.2), (p₀.2, p₀.1)} := by
          intro p hp
          obtain ⟨hp_good, hpeq⟩ := Finset.mem_filter.mp hp
          have hp_neq : p.1 ≠ p.2 := hp_ne p (Finset.mem_filter.mp hp_good).1
          have h1 : p.1 ∈ ({p₀.1, p₀.2} : Finset _) := hpeq ▸ Finset.mem_insert_self p.1 _
          have h2 : p.2 ∈ ({p₀.1, p₀.2} : Finset _) :=
            hpeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hp_neq
          · exact Or.inl (Prod.ext h1 h2)
          · exact Or.inr (Prod.ext h1 h2)
          · exact absurd (h1.trans h2.symm) hp_neq
        exact (Finset.card_le_card hsub2).trans
          ((Finset.card_insert_le _ _).trans (by simp))
      calc goodPairs.card ≤ (M_edges.biUnion fib).card := Finset.card_le_card hfib_sub
        _ ≤ ∑ e ∈ M_edges, (fib e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ M_edges, 2 := Finset.sum_le_sum hfib_le
        _ = 2 * M_edges.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc H.edges.card * (r.choose s * (n - r).choose (ℓ - s) - 2 * B)
        = ∑ _E ∈ H.edges, (r.choose s * (n - r).choose (ℓ - s) - 2 * B) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ E ∈ H.edges, (goodPairs ∩ pairsFor E).card := Finset.sum_le_sum hgood_per_edge
      _ = (H.edges.biUnion fun E ↦ goodPairs ∩ pairsFor E).card :=
            (Finset.card_biUnion hdisj_fibers).symm
      _ ≤ goodPairs.card := Finset.card_le_card hbiUnion_sub
      _ ≤ 2 * M_edges.card := hgood_le_two_M

private lemma hasRainbowEvenCover_of_slice_cover_hq {r n ℓ k : ℕ} (hr1 : 1 ≤ r)
    (H : Fin k → TauCeti.UniformHypergraph r (Fin n))
    (S : Finset (Fin k)) (hS_ne : S.Nonempty)
    (e : Fin k → Finset (SliceVerts n ℓ))
    (he_mem : ∀ i ∈ S, ∃ p : SliceVerts n ℓ × SliceVerts n ℓ,
      symmDiff p.1.1 p.2.1 ∈ (H i).edges ∧ ({p.1, p.2} : Finset (SliceVerts n ℓ)) = e i)
    (hfold : S.fold symmDiff ∅ e = ∅) :
    TauCeti.HasRainbowEvenCover H := by
  let E : Fin k → Finset (Fin n) := fun i ↦
    if hi : i ∈ S then symmDiff (he_mem i hi).choose.1.1 (he_mem i hi).choose.2.1 else ∅
  have hE_mem : ∀ i ∈ S, E i ∈ (H i).edges := fun i hi ↦ by
    simp only [E, hi, ↓reduceDIte]
    exact (he_mem i hi).choose_spec.1
  let ind : Finset (Fin n) → (Fin n → ZMod 2) := fun X ↦ ∑ x ∈ X, Pi.single x 1
  have hind_pair : ∀ i ∈ S, (∑ A ∈ e i, ind A.1) = ind (E i) := fun i hi ↦ by
    let p := (he_mem i hi).choose
    have hp_edge : symmDiff p.1.1 p.2.1 ∈ (H i).edges := (he_mem i hi).choose_spec.1
    have hp_pair : ({p.1, p.2} : Finset (SliceVerts n ℓ)) = e i := (he_mem i hi).choose_spec.2
    have hp_ne : p.1 ≠ p.2 := fun heq ↦ by
      have hc := (H i).edge_card _ hp_edge
      rw [congrArg Subtype.val heq, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty] at hc
      omega
    have hE_eq : E i = symmDiff p.1.1 p.2.1 := dite_eq_left_of_eq_true (eq_true hi)
    rw [← hp_pair, Finset.sum_pair hp_ne, hE_eq]
    exact (Finset.sum_symmDiff_zmod2 p.1.1 p.2.1 (fun x ↦ Pi.single x (1 : ZMod 2))).symm
  refine TauCeti.hasRainbowEvenCover_iff.mpr ⟨S, E, hS_ne, hE_mem,
    finset_eq_empty_of_sum_single_hq ?_⟩
  rw [Finset.sum_fold_symmDiff_zmod2]
  change (∑ i ∈ S, ind (E i)) = 0
  rw [← Finset.sum_congr rfl hind_pair,
    ← Finset.sum_fold_symmDiff_zmod2 S e (fun A : SliceVerts n ℓ ↦ ind A.1), hfold,
    Finset.sum_empty]

private lemma large_n_slice_params_hq {r n : ℕ}
    (hr4 : 4 ≤ r) (hN₀ : (4 * 8 ^ r * r) ^ 2 ≤ n) :
    let α : ℝ := (8 : ℝ)⁻¹ ^ r
    let lam : ℝ := α * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))
    let ℓ : ℕ := ⌊lam⌋₊
    let N : ℕ := n.choose ℓ
    4 * (r : ℝ) ≤ lam ∧ 4 * r ≤ ℓ ∧ 4096 * ℓ ≤ n ∧ 3 ≤ N ∧
    Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ≤
      (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
  intro α lam ℓ N
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hn_ge_4 : 4 ≤ n := by
    have h8 : 1 ≤ 8 ^ r := Nat.one_le_pow r 8 (by decide)
    have hbase4 : 4 ≤ 4 * 8 ^ r * r := by nlinarith
    exact (hbase4.trans (Nat.le_self_pow (by decide) _)).trans hN₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hexp_ge_half : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) / (r : ℝ) := by
    have h2r : (2 : ℝ) / (r : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hr_pos (by norm_num)]
      have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
      linarith
    linarith
  have hexp_le_one : 1 - (2 : ℝ) / (r : ℝ) ≤ 1 := by
    have : 0 ≤ (2 : ℝ) / (r : ℝ) := by positivity
    linarith
  have hbase_sqrt : 4 * (8 : ℝ) ^ r * (r : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    let u : ℝ := 4 * (8 : ℝ) ^ r * (r : ℝ)
    have hu_nonneg : 0 ≤ u := by positivity
    have hsq : u ^ (2 : ℕ) ≤ (n : ℝ) := by dsimp only [u]; exact_mod_cast hN₀
    calc u = (u ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_nonneg]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hsq (by norm_num)
  have hlam_ge : 4 * (r : ℝ) ≤ lam := by
    have hrpow_mono : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hexp_ge_half
    have hα8 : α * (8 : ℝ) ^ r = 1 := by
      dsimp only [α]; rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    calc 4 * (r : ℝ) = α * (4 * (8 : ℝ) ^ r * (r : ℝ)) := by linear_combination -4 * (r : ℝ) * hα8
      _ ≤ α * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hbase_sqrt (by positivity)
      _ ≤ α * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_mono (by positivity)
  have h4r_le_ℓ : 4 * r ≤ ℓ := Nat.le_floor (by exact_mod_cast hlam_ge)
  have hℓ_le_lam : (ℓ : ℝ) ≤ lam := Nat.floor_le (by positivity)
  have hα_le_4096 : α ≤ 1 / 4096 := by
    calc α = (8 : ℝ)⁻¹ ^ r := rfl
      _ ≤ (8 : ℝ)⁻¹ ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr4
      _ = 1 / 4096 := by norm_num
  have hlam_le_n : lam ≤ (1 / 4096 : ℝ) * (n : ℝ) := by
    have hrpow_le_n : (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hexp_le_one
    exact mul_le_mul hα_le_4096 hrpow_le_n (by positivity) (by norm_num)
  have h4096_ℓ : 4096 * ℓ ≤ n := by
    have hreal : (4096 * (ℓ : ℝ)) ≤ (n : ℝ) := by linarith
    exact_mod_cast hreal
  have hN3 : 3 ≤ N :=
    (show 3 ≤ n by omega).trans (le_choose_of_lt_hq n ℓ (by omega) (by omega))
  have hlogN_bound :
      Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ≤
        (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1_lt_log3 : (1 : ℝ) < Real.log (3 : ℝ) := by
      simpa [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hlogN_gt_one : (1 : ℝ) < Real.log (N : ℝ) :=
      h1_lt_log3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
    have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlogN_gt_one
    have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt_one
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hN_le_pow : (N : ℝ) ≤ (n : ℝ) ^ ℓ := by
      exact_mod_cast (Nat.choose_eq_descFactorial_div_factorial n ℓ ▸
        (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n ℓ))
    have hlogN_le_ℓ : Real.log (N : ℝ) ≤ (ℓ : ℝ) * Real.log (n : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log hN_pos hN_le_pow
    have hlogN_le_lam : Real.log (N : ℝ) ≤ lam * Real.log (n : ℝ) :=
      hlogN_le_ℓ.trans (mul_le_mul_of_nonneg_right hℓ_le_lam hlogn_nonneg)
    have hlogn_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have hexp := Real.add_one_le_exp (Real.log (n : ℝ))
      rw [Real.exp_log hn_pos] at hexp
      linarith
    have hlogN_le_sq : Real.log (N : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have hℓ_le_n : (ℓ : ℝ) ≤ (n : ℝ) := hℓ_le_lam.trans (by linarith)
      calc Real.log (N : ℝ) ≤ (ℓ : ℝ) * Real.log (n : ℝ) := hlogN_le_ℓ
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul hℓ_le_n hlogn_le_n hlogn_nonneg hn_pos.le
        _ = (n : ℝ) ^ (2 : ℕ) := (sq (n : ℝ)).symm
    have hloglogN_le : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log hlogN_pos hlogN_le_sq
    calc Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))
        ≤ (lam * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul hlogN_le_lam hloglogN_le hloglogN_pos.le (by positivity)
      _ = (2 * α) * ((n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2) := by
          dsimp only [lam]; ring
      _ ≤ 1 * ((n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2 := one_mul _
  exact ⟨hlam_ge, h4r_le_ℓ, h4096_ℓ, hN3, hlogN_bound⟩

private lemma large_n_four_mul_bad_le_good_hq {r s n : ℕ}
    (hrs : r = 2 * s) (hr4 : 4 ≤ r)
    (h4r_le_ℓ : 4 * r ≤ ⌊(8 : ℝ)⁻¹ ^ r * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))⌋₊)
    (h4096_ℓ : 4096 * ⌊(8 : ℝ)⁻¹ ^ r * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))⌋₊ ≤ n) :
    let α : ℝ := (8 : ℝ)⁻¹ ^ r
    let ℓ : ℕ := ⌊α * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))⌋₊
    let B : ℕ := n * (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r)
    let Q : ℕ := r.choose s * (n - r).choose (ℓ - s)
    4 * (B : ℝ) ≤ (Q : ℝ) := by
  intro α ℓ B Q
  let lam : ℝ := α * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))
  have h4r_ℓ' : 4 * r ≤ ℓ := h4r_le_ℓ
  have h4096_ℓ' : 4096 * ℓ ≤ n := h4096_ℓ
  have hs2 : 2 ≤ s := by omega
  have h2r_le_n : 2 * r ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    positivity
  have hℓ_le_lam : (ℓ : ℝ) ≤ lam := Nat.floor_le (by positivity)
  have hα_le_one : α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hrpow_s : ((n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))) ^ s = (n : ℝ) ^ (s - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    have hexp_eq : (1 - (2 : ℝ) / (r : ℝ)) * (s : ℝ) = ((s - 1 : ℕ) : ℝ) := by
      have hrs_real : (r : ℝ) = 2 * (s : ℝ) := by exact_mod_cast hrs
      have hs_sub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      have hs_ne : (s : ℝ) ≠ 0 := by positivity
      rw [hrs_real, hs_sub]; field_simp
    rw [hexp_eq, Real.rpow_natCast]
  have hchoose_top : (n - 2 * r).choose (ℓ - r) ≤ (n - r - s).choose (ℓ - 2 * s) := by
    rw [show ℓ - r = ℓ - 2 * s by omega]
    exact Nat.choose_le_choose (ℓ - 2 * s) (by omega)
  have hlemA : (n - r) ^ s * (n - 2 * r).choose (ℓ - r) ≤ ℓ ^ s * (n - r).choose (ℓ - s) := by
    calc (n - r) ^ s * (n - 2 * r).choose (ℓ - r)
        ≤ (n - r) ^ s * (n - r - s).choose (ℓ - 2 * s) := Nat.mul_le_mul_left _ hchoose_top
      _ = (n - r) ^ s * (n - r - s).choose (ℓ - s - s) := by
          rw [show ℓ - 2 * s = ℓ - s - s by omega]
      _ ≤ (ℓ - s) ^ s * (n - r).choose (ℓ - s) :=
          pow_mul_choose_sub_le_hq s (n - r) (ℓ - s) (by omega) (by omega)
      _ ≤ ℓ ^ s * (n - r).choose (ℓ - s) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le ℓ s) s)
  have hlemA_real : ((n - r : ℕ) : ℝ) ^ s * ((n - 2 * r).choose (ℓ - r) : ℝ) ≤
      (ℓ : ℝ) ^ s * ((n - r).choose (ℓ - s) : ℝ) := by exact_mod_cast hlemA
  have hcoef_nat : 4 * 2 ^ s * r.choose s ≤ 8 ^ r := by
    have h4_2s : 4 ≤ 2 ^ s :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs2
    calc 4 * 2 ^ s * r.choose s
        ≤ 2 ^ s * 2 ^ s * 2 ^ r :=
          Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ s) h4_2s) (choose_le_two_pow_hq r s)
      _ = 2 ^ (s + s + r) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = (2 ^ 2) ^ r := by rw [show s + s + r = 2 * r by omega, Nat.pow_mul]
      _ ≤ 8 ^ r := Nat.pow_le_pow_left (by decide) r
  have hcoef_real : 4 * (2 : ℝ) ^ s * (r.choose s : ℝ) ≤ (8 : ℝ) ^ r := by exact_mod_cast hcoef_nat
  have hαs_le : α ^ s ≤ α := pow_le_of_le_one (by positivity) hα_le_one (by omega)
  have h8α : (8 : ℝ) ^ r * α = 1 := by
    dsimp only [α]; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hnr_half : (n : ℝ) / 2 ≤ ((n - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : r ≤ n)]
    have hr2 : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2r_le_n
    linarith
  have hcoef_bound : 4 * (r.choose s : ℝ) * α ≤ (2 : ℝ)⁻¹ ^ s * ((8 : ℝ) ^ r * α) := by
    have hinv2 : (2 : ℝ) ^ s * (2 : ℝ)⁻¹ ^ s = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    calc 4 * (r.choose s : ℝ) * α
        = (2 : ℝ)⁻¹ ^ s * ((4 * (2 : ℝ) ^ s * (r.choose s : ℝ)) * α) := by
          linear_combination -4 * (r.choose s : ℝ) * α * hinv2
      _ ≤ (2 : ℝ)⁻¹ ^ s * ((8 : ℝ) ^ r * α) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoef_real (by positivity)) (by positivity)
  have hkey_pow : 4 * (n : ℝ) * (r.choose s : ℝ) * (ℓ : ℝ) ^ s ≤ ((n - r : ℕ) : ℝ) ^ s := by
    have hn_mul_s : (n : ℝ) * (n : ℝ) ^ (s - 1) = (n : ℝ) ^ s := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s)]
    calc 4 * (n : ℝ) * (r.choose s : ℝ) * (ℓ : ℝ) ^ s
        ≤ 4 * (n : ℝ) * (r.choose s : ℝ) * lam ^ s := by gcongr
      _ = (4 * (r.choose s : ℝ) * α ^ s) *
            ((n : ℝ) * ((n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))) ^ s) := by
            dsimp only [lam]; rw [mul_pow]; ring
      _ = (4 * (r.choose s : ℝ) * α ^ s) * (n : ℝ) ^ s := by rw [hrpow_s, hn_mul_s]
      _ ≤ (4 * (r.choose s : ℝ) * α) * (n : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hαs_le (by positivity)) (by positivity)
      _ ≤ ((2 : ℝ)⁻¹ ^ s * ((8 : ℝ) ^ r * α)) * (n : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hcoef_bound (by positivity)
      _ = ((n : ℝ) / 2) ^ s := by rw [h8α, mul_one, div_eq_mul_inv, mul_pow]; ring
      _ ≤ ((n - r : ℕ) : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hnr_half s
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) ^ s := by
    have : 0 < n - r := by omega
    positivity
  have hcancel : 4 * (n : ℝ) * (r.choose s : ℝ) * ((n - 2 * r).choose (ℓ - r) : ℝ) ≤
      ((n - r).choose (ℓ - s) : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hnr_pos
    calc 4 * (n : ℝ) * (r.choose s : ℝ) * ((n - 2 * r).choose (ℓ - r) : ℝ) *
            ((n - r : ℕ) : ℝ) ^ s
        = 4 * (n : ℝ) * (r.choose s : ℝ) *
            (((n - r : ℕ) : ℝ) ^ s * ((n - 2 * r).choose (ℓ - r) : ℝ)) := by ring
      _ ≤ 4 * (n : ℝ) * (r.choose s : ℝ) *
            ((ℓ : ℝ) ^ s * ((n - r).choose (ℓ - s) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlemA_real (by positivity)
      _ = (4 * (n : ℝ) * (r.choose s : ℝ) * (ℓ : ℝ) ^ s) * ((n - r).choose (ℓ - s) : ℝ) := by ring
      _ ≤ ((n - r : ℕ) : ℝ) ^ s * ((n - r).choose (ℓ - s) : ℝ) :=
          mul_le_mul_of_nonneg_right hkey_pow (by positivity)
      _ = ((n - r).choose (ℓ - s) : ℝ) * ((n - r : ℕ) : ℝ) ^ s := mul_comm _ _
  calc 4 * (B : ℝ)
      = (r.choose s : ℝ) * (4 * (n : ℝ) * (r.choose s : ℝ) *
          ((n - 2 * r).choose (ℓ - r) : ℝ)) := by dsimp only [B]; push_cast; ring
    _ ≤ (r.choose s : ℝ) * ((n - r).choose (ℓ - s) : ℝ) :=
        mul_le_mul_of_nonneg_left hcancel (by positivity)
    _ = (Q : ℝ) := by dsimp only [Q]; push_cast; ring

private lemma large_n_choose_gap_hq {r s n : ℕ}
    (hrs : r = 2 * s) (hr4 : 4 ≤ r)
    (hlam_ge : 4 * (r : ℝ) ≤ (8 : ℝ)⁻¹ ^ r * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)))
    (h4r_le_ℓ : 4 * r ≤ ⌊(8 : ℝ)⁻¹ ^ r * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))⌋₊)
    (h4096_ℓ : 4096 * ⌊(8 : ℝ)⁻¹ ^ r * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))⌋₊ ≤ n) :
    let α : ℝ := (8 : ℝ)⁻¹ ^ r
    let β : ℝ := (α / 4) ^ s
    let ℓ : ℕ := ⌊α * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))⌋₊
    let N : ℕ := n.choose ℓ
    let B : ℕ := n * (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r)
    let Q : ℕ := r.choose s * (n - r).choose (ℓ - s)
    (β / 2) * (N : ℝ) ≤ (n : ℝ) * (((Q - 2 * B : ℕ) : ℝ)) := by
  intro α β ℓ N B Q
  let lam : ℝ := α * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))
  have hlam_ge' : 4 * (r : ℝ) ≤ lam := hlam_ge
  have h4r_ℓ' : 4 * r ≤ ℓ := h4r_le_ℓ
  have h4096_ℓ' : 4096 * ℓ ≤ n := h4096_ℓ
  have hs2 : 2 ≤ s := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    positivity
  have hrpow_s : ((n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))) ^ s = (n : ℝ) ^ (s - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    have hexp_eq : (1 - (2 : ℝ) / (r : ℝ)) * (s : ℝ) = ((s - 1 : ℕ) : ℝ) := by
      have hrs_real : (r : ℝ) = 2 * (s : ℝ) := by exact_mod_cast hrs
      have hs_sub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      have hs_ne : (s : ℝ) ≠ 0 := by positivity
      rw [hrs_real, hs_sub]; field_simp
    rw [hexp_eq, Real.rpow_natCast]
  have h4B_le_Q : 4 * (B : ℝ) ≤ (Q : ℝ) :=
    large_n_four_mul_bad_le_good_hq hrs hr4 h4r_le_ℓ h4096_ℓ
  have hQ_sub : (1 / 2 : ℝ) * ((n - r).choose (ℓ - s) : ℝ) ≤ ((Q - 2 * B : ℕ) : ℝ) := by
    have h2B_le_Q : 2 * B ≤ Q := by
      have : (2 : ℝ) * (B : ℝ) ≤ (Q : ℝ) := by linarith
      exact_mod_cast this
    have hrcs_ge_one : (1 : ℝ) ≤ (r.choose s : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : s ≤ r)
    rw [Nat.cast_sub h2B_le_Q]; push_cast
    have hhalf_Q : (1 / 2 : ℝ) * ((n - r).choose (ℓ - s) : ℝ) ≤ (1 / 2 : ℝ) * (Q : ℝ) := by
      dsimp only [Q]; push_cast
      have hnn : (0 : ℝ) ≤ ((n - r).choose (ℓ - s) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  have hβN : β * (N : ℝ) ≤ (n : ℝ) * ((n - r).choose (ℓ - s) : ℝ) := by
    have hb1 := pow_mul_choose_le_sub_both_hq s n ℓ (ℓ - s) (by omega) (by omega)
    have hb2 := pow_mul_choose_le_sub_top_hq s (n - s) (ℓ - s) (n - ℓ - s) (by omega)
    rw [show n - s - s = n - r by omega] at hb2
    have hb2' : (n - ℓ - s) ^ s * (n - s).choose (ℓ - s) ≤ n ^ s * (n - r).choose (ℓ - s) :=
      hb2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le n s) s))
    have hcomb_real : (((ℓ - s : ℕ) : ℝ) * ((n - ℓ - s : ℕ) : ℝ)) ^ s * (N : ℝ) ≤
        (n : ℝ) ^ r * ((n - r).choose (ℓ - s) : ℝ) := by
      have hcomb_nat : ((ℓ - s) * (n - ℓ - s)) ^ s * N ≤ n ^ r * (n - r).choose (ℓ - s) := by
        calc ((ℓ - s) * (n - ℓ - s)) ^ s * N
            = (n - ℓ - s) ^ s * ((ℓ - s) ^ s * N) := by rw [Nat.mul_pow]; ring
          _ ≤ (n - ℓ - s) ^ s * (n ^ s * (n - s).choose (ℓ - s)) := Nat.mul_le_mul_left _ hb1
          _ = n ^ s * ((n - ℓ - s) ^ s * (n - s).choose (ℓ - s)) := by ring
          _ ≤ n ^ s * (n ^ s * (n - r).choose (ℓ - s)) := Nat.mul_le_mul_left _ hb2'
          _ = n ^ r * (n - r).choose (ℓ - s) := by
              rw [← mul_assoc, ← Nat.pow_add, show s + s = r by omega]
      exact_mod_cast hcomb_nat
    have hℓ_sub_ge : lam / 2 ≤ ((ℓ - s : ℕ) : ℝ) := by
      have hfl : lam - 1 < (ℓ : ℝ) := Nat.sub_one_lt_floor lam
      have hr4_real : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
      have hs_le_r : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show s ≤ r by omega)
      rw [Nat.cast_sub (by omega : s ≤ ℓ)]; linarith
    have hn_sub_ge : (n : ℝ) / 2 ≤ ((n - ℓ - s : ℕ) : ℝ) := by
      rw [show n - ℓ - s = n - (ℓ + s) by omega, Nat.cast_sub (by omega : ℓ + s ≤ n), Nat.cast_add]
      have hreal : (2 : ℝ) * ((ℓ : ℝ) + (s : ℝ)) ≤ (n : ℝ) := by
        exact_mod_cast (show 2 * (ℓ + s) ≤ n by omega)
      linarith
    have hprod_ge : (lam * (n : ℝ) / 4) ^ s ≤
        (((ℓ - s : ℕ) : ℝ) * ((n - ℓ - s : ℕ) : ℝ)) ^ s := by
      refine pow_le_pow_left₀ (by positivity) ?_ s
      have hmul := mul_le_mul hℓ_sub_ge hn_sub_ge (by positivity) (by positivity)
      linarith
    have hlam_pow : (lam * (n : ℝ) / 4) ^ s = β * (n : ℝ) ^ (r - 1) := by
      calc (lam * (n : ℝ) / 4) ^ s
          = (α / 4) ^ s * (((n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))) ^ s * (n : ℝ) ^ s) := by
              dsimp only [lam]
              rw [show α * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (n : ℝ) / 4 =
                (α / 4) * ((n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (n : ℝ)) by ring, mul_pow, mul_pow]
        _ = β * ((n : ℝ) ^ (s - 1) * (n : ℝ) ^ s) := by rw [hrpow_s]
        _ = β * (n : ℝ) ^ (r - 1) := by rw [← pow_add, show s - 1 + s = r - 1 by omega]
    have hnr1_pos : (0 : ℝ) < (n : ℝ) ^ (r - 1) := by positivity
    have hn_pow_split : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
    refine le_of_mul_le_mul_right ?_ hnr1_pos
    calc β * (N : ℝ) * (n : ℝ) ^ (r - 1)
        = (lam * (n : ℝ) / 4) ^ s * (N : ℝ) := by rw [hlam_pow]; ring
      _ ≤ (((ℓ - s : ℕ) : ℝ) * ((n - ℓ - s : ℕ) : ℝ)) ^ s * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_ge (by positivity)
      _ ≤ (n : ℝ) ^ r * ((n - r).choose (ℓ - s) : ℝ) := hcomb_real
      _ = (n : ℝ) * ((n - r).choose (ℓ - s) : ℝ) * (n : ℝ) ^ (r - 1) := by rw [hn_pow_split]; ring
  calc (β / 2) * (N : ℝ)
      = (1 / 2 : ℝ) * (β * (N : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * ((n : ℝ) * ((n - r).choose (ℓ - s) : ℝ)) :=
        mul_le_mul_of_nonneg_left hβN (by norm_num)
    _ = (n : ℝ) * ((1 / 2 : ℝ) * ((n - r).choose (ℓ - s) : ℝ)) := by ring
    _ ≤ (n : ℝ) * ((Q - 2 * B : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hQ_sub hn_pos.le

/-! ### 3. Even-Query Rainbow LDC Upper Bound and `r = 4` Non-Vacuity Witnesses -/

namespace TauCeti

/-- **Even-query rainbow LDC threshold upper bound**: for every even query locality `r ≥ 4`, there
exists a constant `C > 0` such that for all `n ≥ 2` and `0 < δ < 1`,
`rainbowLDCThreshold r δ n ≤ C * δ⁻¹ * n ^ (1 - 2 / r) * (log n) ^ 2`. -/
theorem exists_rainbowLDCThreshold_even_le {r : ℕ} (heven : Even r) (hr : 4 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 →
          (rainbowLDCThreshold r δ n : ℝ) ≤
            C * δ⁻¹ * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨s, hrs⟩ := even_iff_two_dvd.mp heven
  obtain ⟨c₀, hc₀, habszz⟩ := SimpleGraph.exists_abszz_rainbow_even_cover
  let N₀ : ℕ := (4 * 8 ^ r * r) ^ 2
  have hN₀_pos : 0 < N₀ := by
    have h8 : 1 ≤ 8 ^ r := Nat.one_le_pow r 8 (by decide)
    dsimp only [N₀]; positivity
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let α : ℝ := (8 : ℝ)⁻¹ ^ r
  let β : ℝ := (α / 4) ^ s
  have hβ_pos : 0 < β := by positivity
  let C_small : ℝ := (N₀ : ℝ) / (Real.log (2 : ℝ)) ^ 2
  let C_large : ℝ := 4 * c₀ / β + 1 / (Real.log (2 : ℝ)) ^ 2
  let C : ℝ := C_small + C_large
  refine ⟨C, by positivity, fun {n} hn2 {δ} hδ0 hδ1 ↦ ?_⟩
  have hn1_nat : 1 ≤ n := by omega
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1_nat
  have hδinv_ge_one : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1.le
  have hexp_nonneg : 0 ≤ 1 - (2 : ℝ) / (r : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hle : (2 : ℝ) / (r : ℝ) ≤ 1 :=
      (div_le_one hr_pos).mpr (by exact_mod_cast (by omega : 2 ≤ r))
    linarith
  have hrpow_ge_one : 1 ≤ (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) :=
    Real.one_le_rpow hn1_real hexp_nonneg
  have hlogn_ge_log2 : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlog_sq_ge : (Real.log (2 : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog2_pos.le hlogn_ge_log2 2
  let W : ℝ := δ⁻¹ * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2
  have hW_ge_log2 : (Real.log (2 : ℝ)) ^ 2 ≤ W := by
    calc (Real.log (2 : ℝ)) ^ 2 = 1 * 1 * (Real.log (2 : ℝ)) ^ 2 := by ring
      _ ≤ δ⁻¹ * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul (mul_le_mul hδinv_ge_one hrpow_ge_one zero_le_one (by positivity))
            hlog_sq_ge (by positivity) (by positivity)
  have hone_le_W : 1 ≤ (1 / (Real.log (2 : ℝ)) ^ 2) * W := by
    rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
    exact hW_ge_log2
  by_cases hn_large : N₀ ≤ n
  · classical
    let lam : ℝ := α * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ))
    let ℓ : ℕ := ⌊lam⌋₊
    let N : ℕ := n.choose ℓ
    obtain ⟨hlam_ge, h4r_ℓ, h4096_ℓ, hN3, hlogN_bound⟩ := large_n_slice_params_hq hr hn_large
    have hβ_half := large_n_choose_gap_hq hrs hr hlam_ge h4r_ℓ h4096_ℓ
    have hrℓ : r ≤ ℓ := (show r ≤ 4 * r by omega).trans h4r_ℓ
    let X : ℝ := (4 * c₀ / β) * W
    let k : ℕ := ⌈X⌉₊
    have hbound : IsRainbowLDCBound r δ n k := by
      rw [isRainbowLDCBound_iff]
      intro H hmatch hcard
      let colorPairs : Fin k → Finset (SliceVerts n ℓ × SliceVerts n ℓ) := fun i ↦
        Finset.univ.filter fun p ↦ symmDiff p.1.1 p.2.1 ∈ (H i).edges
      let goodPairs : Fin k → Finset (SliceVerts n ℓ × SliceVerts n ℓ) := fun i ↦
        (colorPairs i).filter fun p ↦
          (∀ b', (p.1, b') ∈ colorPairs i → b' = p.2) ∧
          (∀ a', (a', p.2) ∈ colorPairs i → a' = p.1)
      let M_edges : Fin k → Finset (Finset (SliceVerts n ℓ)) := fun i ↦
        (goodPairs i).image fun p ↦ ({p.1, p.2} : Finset (SliceVerts n ℓ))
      have hprop := fun i ↦
        goodPairs_matching_and_card_hq (ℓ := ℓ) hrs (by omega) hrℓ (hmatch i)
      have hV_card : Fintype.card (SliceVerts n ℓ) = N := by
        simp [SliceVerts, N]
      have hM_ge : ∀ i : Fin k, (δ * β / 4) * (N : ℝ) ≤ ((M_edges i).card : ℝ) := fun i ↦ by
        have hnat := (hprop i).2.2
        have hreal : (((H i).edges.card : ℝ) *
            (((r.choose s * (n - r).choose (ℓ - s) -
              2 * (n * (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r)) : ℕ) : ℝ))) ≤
            2 * ((M_edges i).card : ℝ) := by exact_mod_cast hnat
        have h1 : (δ * (β / 2)) * (N : ℝ) ≤ 2 * ((M_edges i).card : ℝ) := by
          calc (δ * (β / 2)) * (N : ℝ)
              = δ * ((β / 2) * (N : ℝ)) := by ring
            _ ≤ δ * ((n : ℝ) * (((r.choose s * (n - r).choose (ℓ - s) -
                  2 * (n * (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r)) : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hβ_half hδ0.le
            _ = (δ * (n : ℝ)) * (((r.choose s * (n - r).choose (ℓ - s) -
                  2 * (n * (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r)) : ℕ) : ℝ)) := by ring
            _ ≤ ((H i).edges.card : ℝ) * (((r.choose s * (n - r).choose (ℓ - s) -
                  2 * (n * (r.choose s) ^ 2 * (n - 2 * r).choose (ℓ - r)) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right (hcard i) (Nat.cast_nonneg _)
            _ ≤ 2 * ((M_edges i).card : ℝ) := hreal
        linarith
      have hsum_edges :
          c₀ * (Fintype.card (SliceVerts n ℓ) : ℝ) *
            Real.log (Fintype.card (SliceVerts n ℓ) : ℝ) *
            Real.log (Real.log (Fintype.card (SliceVerts n ℓ) : ℝ)) ≤
            ∑ i : Fin k, ((M_edges i).card : ℝ) := by
        rw [hV_card]
        have hcancel_δβ : (4 * c₀ / β) * δ⁻¹ * (δ * β / 4) = c₀ := by
          have hδ_ne : δ ≠ 0 := hδ0.ne'
          have hβ_ne : β ≠ 0 := hβ_pos.ne'
          field_simp
        calc c₀ * (N : ℝ) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))
            = c₀ * (N : ℝ) * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by ring
          _ ≤ c₀ * (N : ℝ) *
                ((n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hlogN_bound (by positivity)
          _ = X * ((δ * β / 4) * (N : ℝ)) := by
              dsimp only [X, W]
              linear_combination
                -(N : ℝ) * ((n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2) *
                  hcancel_δβ
          _ ≤ (k : ℝ) * ((δ * β / 4) * (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.le_ceil X) (by positivity)
          _ = ∑ _i : Fin k, (δ * β / 4) * (N : ℝ) := by simp [nsmul_eq_mul]
          _ ≤ ∑ i : Fin k, ((M_edges i).card : ℝ) := Finset.sum_le_sum fun i _ ↦ hM_ge i
      obtain ⟨S, e, hS2, he_mem, hfold⟩ := habszz (hV_card ▸ hN3) M_edges
        (fun i e he ↦ (hprop i).1 e he) (fun i ↦ (hprop i).2.1) hsum_edges
      refine hasRainbowEvenCover_of_slice_cover_hq (by omega) H S
        (Finset.card_pos.mp (by omega)) e (fun i hi ↦ ?_) hfold
      obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (he_mem i hi)
      exact ⟨p, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, hpe⟩
    have hth_le_k : (rainbowLDCThreshold r δ n : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (isRainbowLDCBound_iff_rainbowLDCThreshold_le hδ0 hn1_nat).mp hbound
    have hk_le : (k : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hCl_le_C : C_large ≤ C := by
      dsimp only [C]; linarith [show 0 ≤ C_small by positivity]
    calc (rainbowLDCThreshold r δ n : ℝ)
        ≤ X + 1 := hth_le_k.trans hk_le
      _ ≤ (4 * c₀ / β) * W + (1 / (Real.log (2 : ℝ)) ^ 2) * W := by dsimp only [X]; linarith
      _ = C_large * W := by dsimp only [C_large]; ring
      _ ≤ C * W := mul_le_mul_of_nonneg_right hCl_le_C (by positivity)
      _ = C * δ⁻¹ * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
          dsimp only [W]; ring
  · have hth_le_N₀ : rainbowLDCThreshold r δ n ≤ N₀ :=
      (rainbowLDCThreshold_le_succ hδ0 hn1_nat).trans (by omega)
    have hN₀_le_small : (N₀ : ℝ) ≤ C_small * W := by
      calc (N₀ : ℝ) = C_small * (Real.log (2 : ℝ)) ^ 2 := by
              dsimp only [C_small]
              exact (div_mul_cancel₀ (N₀ : ℝ) (pow_ne_zero 2 hlog2_pos.ne')).symm
        _ ≤ C_small * W := mul_le_mul_of_nonneg_left hW_ge_log2 (by positivity)
    have hCs_le_C : C_small ≤ C := by
      dsimp only [C]; linarith [show 0 ≤ C_large by positivity]
    calc (rainbowLDCThreshold r δ n : ℝ)
        ≤ (N₀ : ℝ) := by exact_mod_cast hth_le_N₀
      _ ≤ C_small * W := hN₀_le_small
      _ ≤ C * W := mul_le_mul_of_nonneg_right hCs_le_C (by positivity)
      _ = C * δ⁻¹ * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
          dsimp only [W]; ring

/-- **Boundary-repaired even-query rainbow LDC upper bound on all `n ≥ 1`**: replacing `log n` by
`max 1 (log n)` extends the even-query rainbow LDC upper bound to every positive block length
`n ≥ 1`. -/
theorem exists_rainbowLDCThreshold_even_le_max {r : ℕ} (heven : Even r) (hr : 4 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 →
          (rainbowLDCThreshold r δ n : ℝ) ≤
            C * δ⁻¹ * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (max 1 (Real.log (n : ℝ))) ^ 2 := by
  obtain ⟨C₁, hC₁, hle⟩ := exists_rainbowLDCThreshold_even_le heven hr
  refine ⟨C₁ + 1, by positivity, fun {n} hn1 {δ} hδ0 hδ1 ↦ ?_⟩
  by_cases hn2 : 2 ≤ n
  · have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ (max 1 (Real.log (n : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlog_nonneg (le_max_right 1 _) 2
    calc (rainbowLDCThreshold r δ n : ℝ)
        ≤ C₁ * δ⁻¹ * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) * (Real.log (n : ℝ)) ^ 2 :=
          hle hn2 hδ0 hδ1
      _ ≤ (C₁ + 1) * δ⁻¹ * (n : ℝ) ^ (1 - (2 : ℝ) / (r : ℝ)) *
            (max 1 (Real.log (n : ℝ))) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
            hsq_le (by positivity) (by positivity)
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    rw [rainbowLDCThreshold_eq_one_of_lt hδ0 le_rfl (by omega), Nat.cast_one, Real.one_rpow,
      Real.log_one, max_eq_left zero_le_one, one_pow, mul_one, mul_one]
    have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1.le
    nlinarith

/-- **Concrete `r = 4` non-vacuity lower bound**: at block length `4` and density `1 / 4`, the
single `4`-edge `{0, 1, 2, 3}` admits no rainbow even cover, so
`2 ≤ rainbowLDCThreshold 4 (1 / 4) 4`. -/
theorem two_le_rainbowLDCThreshold_four_quarter_four :
    2 ≤ rainbowLDCThreshold 4 (1 / 4) 4 := by
  by_contra hlt
  have hle1 : rainbowLDCThreshold 4 (1 / 4) 4 ≤ 1 := by omega
  have hbound : IsRainbowLDCBound 4 (1 / 4) 4 1 :=
    (isRainbowLDCBound_iff_rainbowLDCThreshold_le (by norm_num) (by decide)).mpr hle1
  let H₀ : UniformHypergraph 4 (Fin 4) :=
    { edges := {Finset.univ}
      edge_card := fun E hE ↦ by rw [Finset.mem_singleton.mp hE]; decide }
  have hmatch : H₀.IsEdgeMatching := by
    rw [UniformHypergraph.isEdgeMatching_iff]
    intro e₁ he₁ e₂ he₂ hne
    exact absurd ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm) hne
  obtain ⟨S, E, ⟨i₀, hi₀⟩, hmem, hfold⟩ :=
    hasRainbowEvenCover_iff.mp (hbound (fun _ ↦ H₀) (fun _ ↦ hmatch)
      (fun _ ↦ by simp [H₀]))
  have hS_eq : S = {0} := by
    ext j; fin_cases j; fin_cases i₀; simpa using hi₀
  have hE0 : E 0 = Finset.univ :=
    Finset.mem_singleton.mp (hmem 0 (hS_eq ▸ Finset.mem_singleton_self 0))
  have hfold_eq : S.fold symmDiff ∅ E = Finset.univ := by
    rw [hS_eq, Finset.fold_singleton, hE0]
    exact symmDiff_bot _
  rw [hfold_eq] at hfold
  revert hfold; decide

/-- **Concrete `r = 4` non-vacuity instantiation of `exists_rainbowLDCThreshold_even_le`**: at
`r = 4`, `n = 4`, and `δ = 1 / 4`, the even-query rainbow LDC threshold upper bound applies with
active threshold `rainbowLDCThreshold 4 (1 / 4) 4 ≥ 2`. -/
theorem exists_rainbowLDCThreshold_four_four_le :
    ∃ C : ℝ, 0 < C ∧
      (rainbowLDCThreshold 4 (1 / 4) 4 : ℝ) ≤
        C * (1 / 4 : ℝ)⁻¹ * (4 : ℝ) ^ (1 - (2 : ℝ) / (4 : ℝ)) * (Real.log (4 : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hle⟩ := exists_rainbowLDCThreshold_even_le ⟨2, rfl⟩ le_rfl
  exact ⟨C, hC, hle (by decide : 2 ≤ 4)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)⟩

/-! ### 4. Odd-Query Binary Linear LCC Dimension Upper Bound -/

namespace LinearCode

/-- **Odd-query binary linear LCC dimension upper bound**: for every odd query locality `r ≥ 5`,
there exists a constant `C₀ > 0` such that every binary linear `(r, δ)`-locally correctable code
`C` on a nonempty finite coordinate type `ι` with `0 < δ` satisfies
`finrank (ZMod 2) C ≤ C₀ * δ⁻¹ ^ 2 * |ι| ^ (1 - 2 / (r - 1)) * (log |ι|) ^ 3`. -/
theorem exists_odd_lcc_finrank_le {r : ℕ} (hodd : Odd r) (hr : 5 ≤ r) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {δ : ℝ}, 0 < δ →
        ∀ (C : LinearCode (ZMod 2) ι), C.IsLocallyCorrectable r δ →
          (Module.finrank (ZMod 2) C : ℝ) ≤
            C₀ * δ⁻¹ ^ 2 *
              (Fintype.card ι : ℝ) ^ (1 - (2 : ℝ) / ((r : ℝ) - 1)) *
              (Real.log (Fintype.card ι : ℝ)) ^ 3 := by
  obtain ⟨m, hm⟩ := hodd
  have heven : Even (r - 1) := ⟨m, by omega⟩
  have hr4 : 4 ≤ r - 1 := by omega
  have hr3 : 3 ≤ r := by omega
  obtain ⟨C₁, hC₁, hlcc⟩ := exists_lcc_finrank_le_rainbowLDCThreshold
  obtain ⟨C₂, hC₂, hrb⟩ := exists_rainbowLDCThreshold_even_le heven hr4
  refine ⟨2 * C₁ * C₂, by positivity, fun {ι} _ _ {δ} hδ C hC ↦ ?_⟩
  have hn_ge_r : r ≤ Fintype.card ι := hC.le_card hδ
  have hn2 : 2 ≤ Fintype.card ι := by omega
  have hrδ : (r : ℝ) * δ ≤ 1 := hC.mul_le_one
  have h5δ : 5 * δ ≤ 1 := by
    have hr5 : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hδ2_lt_one : δ / 2 < 1 := by linarith
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card ι : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card ι by omega))
  have hstep1 := hlcc hr3 hδ C hC
  have hstep2 := hrb hn2 (half_pos hδ) hδ2_lt_one
  have hr_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  rw [hr_sub] at hstep2
  have hhalf_inv : (δ / 2)⁻¹ = 2 * δ⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
  rw [hhalf_inv] at hstep2
  calc (Module.finrank (ZMod 2) C : ℝ)
      ≤ C₁ * δ⁻¹ * Real.log (Fintype.card ι : ℝ) *
          (rainbowLDCThreshold (r - 1) (δ / 2) (Fintype.card ι) : ℝ) := hstep1
    _ ≤ C₁ * δ⁻¹ * Real.log (Fintype.card ι : ℝ) *
          (C₂ * (2 * δ⁻¹) *
            (Fintype.card ι : ℝ) ^ (1 - (2 : ℝ) / ((r : ℝ) - 1)) *
            (Real.log (Fintype.card ι : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (2 * C₁ * C₂) * δ⁻¹ ^ 2 *
          (Fintype.card ι : ℝ) ^ (1 - (2 : ℝ) / ((r : ℝ) - 1)) *
          (Real.log (Fintype.card ι : ℝ)) ^ 3 := by ring

/-! ### 5. Domain-Authentic `[Nontrivial]` `[16, 5]` `(5, 1 / 16)`-LCC Witness (`affineRM4Code`) -/

/-- Explicit `16 × 5` column generator matrix of the binary first-order Reed–Muller code on
`Fin 4 → ZMod 2`, whose row at `x` is `(1, x 0, x 1, x 2, x 3)`. -/
def affineRM4Matrix : Matrix (Fin 4 → ZMod 2) (Fin 5) (ZMod 2) :=
  Matrix.of fun x j ↦
    match j with
    | 0 => 1
    | 1 => x 0
    | 2 => x 1
    | 3 => x 2
    | 4 => x 3

/-- Definitional expansion of `TauCeti.LinearCode.affineRM4Matrix`. -/
theorem affineRM4Matrix_def :
    affineRM4Matrix = Matrix.of fun (x : Fin 4 → ZMod 2) (j : Fin 5) ↦
      match j with
      | 0 => 1
      | 1 => x 0
      | 2 => x 1
      | 3 => x 2
      | 4 => x 3 := rfl

/-- Column `0` of `affineRM4Matrix` is the all-ones vector. -/
@[simp, grind =]
theorem affineRM4Matrix_apply_zero (x : Fin 4 → ZMod 2) : affineRM4Matrix x 0 = 1 := rfl

/-- Column `1` of `affineRM4Matrix` evaluates coordinate `0` of `x`. -/
@[simp, grind =]
theorem affineRM4Matrix_apply_one (x : Fin 4 → ZMod 2) : affineRM4Matrix x 1 = x 0 := rfl

/-- Column `2` of `affineRM4Matrix` evaluates coordinate `1` of `x`. -/
@[simp, grind =]
theorem affineRM4Matrix_apply_two (x : Fin 4 → ZMod 2) : affineRM4Matrix x 2 = x 1 := rfl

/-- Column `3` of `affineRM4Matrix` evaluates coordinate `2` of `x`. -/
@[simp, grind =]
theorem affineRM4Matrix_apply_three (x : Fin 4 → ZMod 2) : affineRM4Matrix x 3 = x 2 := rfl

/-- Column `4` of `affineRM4Matrix` evaluates coordinate `3` of `x`. -/
@[simp, grind =]
theorem affineRM4Matrix_apply_four (x : Fin 4 → ZMod 2) : affineRM4Matrix x 4 = x 3 := rfl

/-- The `[16, 5]` binary first-order Reed–Muller (affine linear evaluation) code on
`Fin 4 → ZMod 2`, generated by the columns of `affineRM4Matrix`. -/
def affineRM4Code : LinearCode (ZMod 2) (Fin 4 → ZMod 2) :=
  affineRM4Matrix.transpose.generatedBy

/-- Definitional expansion of `TauCeti.LinearCode.affineRM4Code`. -/
theorem affineRM4Code_def : affineRM4Code = affineRM4Matrix.transpose.generatedBy := rfl

/-- `affineRM4Matrix` is a column generator matrix of `affineRM4Code`. -/
theorem isColumnGeneratorMatrix_affineRM4 :
    affineRM4Code.IsColumnGeneratorMatrix affineRM4Matrix := by
  refine ⟨Matrix.isGeneratorMatrix_generatedBy _, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
  have evalAt (x : Fin 4 → ZMod 2) :
      c 0 + c 1 * x 0 + c 2 * x 1 + c 3 * x 2 + c 4 * x 3 = 0 := by
    have hx := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_five] at hx
    simpa [add_assoc] using hx
  have hc0 : c 0 = 0 := by simpa using evalAt 0
  have hc1 : c 1 = 0 := by simpa [hc0] using evalAt ![1, 0, 0, 0]
  have hc2 : c 2 = 0 := by simpa [hc0] using evalAt ![0, 1, 0, 0]
  have hc3 : c 3 = 0 := by simpa [hc0] using evalAt ![0, 0, 1, 0]
  have hc4 : c 4 = 0 := by simpa [hc0] using evalAt ![0, 0, 0, 1]
  intro j; fin_cases j <;> assumption

/-- The `[16, 5]` affine evaluation code `affineRM4Code` has exact `ZMod 2`-dimension `5`. -/
@[simp]
theorem finrank_affineRM4Code : Module.finrank (ZMod 2) affineRM4Code = 5 := by
  rw [isColumnGeneratorMatrix_affineRM4.finrank_eq_card, Fintype.card_fin]

/-- `affineRM4Code` is a nontrivial `ZMod 2`-submodule of `(Fin 4 → ZMod 2) → ZMod 2`. -/
instance instNontrivialAffineRM4Code : Nontrivial affineRM4Code := by
  refine ⟨⟨0, affineRM4Code.zero_mem⟩, ⟨affineRM4Matrix.transpose.row 0, ?_⟩, fun heq ↦ ?_⟩
  · rw [affineRM4Code_def]; exact affineRM4Matrix.transpose.row_mem_generatedBy 0
  · have h0 := congrFun (congrArg Subtype.val heq) 0
    simp [Matrix.row_apply, Matrix.transpose_apply] at h0

/-- `affineRM4Matrix` is `(5, 1 / 16)`-locally correctable via the `5` distinct nonzero offsets
`![1, 0, 0, 0]`, `![0, 1, 0, 0]`, `![0, 0, 1, 0]`, `![0, 0, 0, 1]`, and `![1, 1, 1, 1]` in
`Fin 4 → ZMod 2`. -/
theorem isLocallyCorrectableMatrix_affineRM4Matrix :
    affineRM4Matrix.IsLocallyCorrectableMatrix 5 (1 / 16) := by
  classical
  let d : Fin 5 → (Fin 4 → ZMod 2) :=
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]]
  have hd_inj : Function.Injective d := by decide
  let embOf : (Fin 4 → ZMod 2) → Fin 5 ↪ (Fin 4 → ZMod 2) := fun u ↦
    ⟨fun t ↦ u + d t, fun a b h ↦ hd_inj (add_left_cancel h)⟩
  let edgeOf : (Fin 4 → ZMod 2) → Finset (Fin 4 → ZMod 2) := fun u ↦ Finset.univ.map (embOf u)
  let H : (Fin 4 → ZMod 2) → UniformHypergraph 5 (Fin 4 → ZMod 2) := fun u ↦
    { edges := {edgeOf u}
      edge_card := fun E hE ↦ by rw [Finset.mem_singleton.mp hE]; simp [edgeOf] }
  refine Matrix.isLocallyCorrectableMatrix_iff.mpr ⟨H, fun u ↦ ?_, fun u ↦ ?_, fun u E hE ↦ ?_⟩
  · rw [UniformHypergraph.isEdgeMatching_iff]
    intro e₁ he₁ e₂ he₂ hne
    exact absurd ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm) hne
  · simp only [H, Finset.card_singleton, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [Finset.mem_singleton.mp hE]
    ext j
    rw [Finset.sum_apply j (edgeOf u) (fun a ↦ affineRM4Matrix a), Finset.sum_map]
    simp only [embOf, Fin.sum_univ_five]
    have cancel5 (w : ZMod 2) : (w + w + w + w + w) + ((1 : ZMod 2) + 1) = w := by
      fin_cases w <;> rfl
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · change (1 : ZMod 2) = 1 + 1 + 1 + 1 + 1; decide
    · change u 0 = (u 0 + 1) + (u 0 + 0) + (u 0 + 0) + (u 0 + 0) + (u 0 + 1)
      exact (cancel5 (u 0)).symm.trans (by abel)
    · change u 1 = (u 1 + 0) + (u 1 + 1) + (u 1 + 0) + (u 1 + 0) + (u 1 + 1)
      exact (cancel5 (u 1)).symm.trans (by abel)
    · change u 2 = (u 2 + 0) + (u 2 + 0) + (u 2 + 1) + (u 2 + 0) + (u 2 + 1)
      exact (cancel5 (u 2)).symm.trans (by abel)
    · change u 3 = (u 3 + 0) + (u 3 + 0) + (u 3 + 0) + (u 3 + 1) + (u 3 + 1)
      exact (cancel5 (u 3)).symm.trans (by abel)

/-- The `[16, 5]` binary first-order Reed–Muller code `affineRM4Code` is `(5, 1 / 16)`-locally
correctable. -/
theorem isLocallyCorrectable_affineRM4Code : affineRM4Code.IsLocallyCorrectable 5 (1 / 16) :=
  ⟨5, affineRM4Matrix, isColumnGeneratorMatrix_affineRM4,
    isLocallyCorrectableMatrix_affineRM4Matrix⟩

/-- **Joint-hypothesis non-vacuity witness for `exists_odd_lcc_finrank_le`**: the nontrivial
`[16, 5]` binary first-order Reed–Muller `(5, 1 / 16)`-LCC `affineRM4Code` satisfies all hypotheses
of the odd-query binary linear LCC dimension upper bound at `r = 5`. -/
theorem exists_affineRM4Code_finrank_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (Module.finrank (ZMod 2) affineRM4Code : ℝ) ≤
        C₀ * (16 : ℝ) ^ 2 *
          (16 : ℝ) ^ (1 - (2 : ℝ) / ((5 : ℝ) - 1)) *
          (Real.log (16 : ℝ)) ^ 3 := by
  obtain ⟨C₀, hC₀, hdim⟩ := exists_odd_lcc_finrank_le (by decide : Odd 5) le_rfl
  refine ⟨C₀, hC₀, ?_⟩
  have hinst := hdim (by norm_num : (0 : ℝ) < 1 / 16) affineRM4Code
    isLocallyCorrectable_affineRM4Code
  have hcard : (Fintype.card (Fin 4 → ZMod 2) : ℝ) = 16 := by
    simp [Fintype.card_pi, ZMod.card]
  rw [hcard] at hinst
  refine hinst.trans_eq ?_
  norm_num

end LinearCode
end TauCeti
