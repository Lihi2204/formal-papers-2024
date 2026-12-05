module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v2), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19503.MexQSeries
public import Papers.arxiv_2412_19503.TableauCharge

/-!
# Level-Restricted Kostka Polynomials and Spinon Character Identities

Formalization of the level-restricted Kostka polynomials and spinon character identities of
Appendix B (`\label{secB}`, `\eqref{eq:2025jun20_1}`, `\eqref{eq:2025jun20_2}`, lines 1725–1758)
of Taichiro Takagi, *A polynomial bosonic form of statistical configuration sums and the odd/even
minimal excludant in integer partitions* (`arXiv:2412.19503v2`, `takagi2024_2_revised_eps.tex`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_19503.pathMax`, `Papers.arxiv_2412_19503.BitSeqZeroMax`,
  `Papers.arxiv_2412_19503.bitSeqZeroEquivSigmaMax`, `Papers.arxiv_2412_19503.levelKostka`,
  `Papers.arxiv_2412_19503.sum_levelKostka_eq_kostkaFoulkes`,
  `Papers.arxiv_2412_19503.bbsSigma_not_mapsTo_bitSeqZeroMax`: path-maximum slices
  $\mathcal{H}^{(0, l)}(L, s)$, level-restricted Kostka polynomials, decomposition of
  $K_{(2^s 1^{L - 2s}), (1^L)}$, and counterexample showing $\sigma$ does not preserve pathmax.
- `Papers.arxiv_2412_19503.altBitSeq`, `Papers.arxiv_2412_19503.shiftedAltBitSeqOdd`,
  `Papers.arxiv_2412_19503.unique_bitSeqZeroMax_even_one`,
  `Papers.arxiv_2412_19503.unique_bitSeqZeroMax_odd_one`,
  `Papers.arxiv_2412_19503.twoColKostkaOnes`: singleton evaluations of
  $K^{(1)}_{(2^n), (1^{2n})}(X) = X^{n^2}$ and $K^{(1)}_{(2^n 1), (1^{2n + 1})}(X) = X^{n^2 + n}$.
- `Papers.arxiv_2412_19503.hasSum_spinon_countMexOdd_pos`,
  `Papers.arxiv_2412_19503.hasSum_spinon_countMexOdd`,
  `Papers.arxiv_2412_19503.hasSum_spinon_countMexEven`,
  `Papers.arxiv_2412_19503.spinon_odd_zero_counterexample`: formal power series spinon
  identities and the $n = 0, r = 0$ boundary discrepancy witness.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v2`,
  Appendix B `\label{secB}`, lines 1725–1758):
  - Level-restricted Kostka polynomials (`lines 1726–1741`): `pathMax`, `BitSeqZeroMax`,
    `bitSeqZeroEquivSigmaMax`, `levelKostka`, `sum_levelKostka_eq_kostkaFoulkes`,
    `bbsSigma_not_mapsTo_bitSeqZeroMax`.
  - Spinon character identities (`\eqref{eq:2025jun20_1}`, `\eqref{eq:2025jun20_2}`, lines
    1742–1758): `unique_bitSeqZeroMax_even_one`, `unique_bitSeqZeroMax_odd_one`,
    `twoColKostkaOnes`, `hasSum_spinon_countMexOdd_pos`, `hasSum_spinon_countMexOdd`,
    `hasSum_spinon_countMexEven`, `bitSeqZeroMax_zero_counterexample`,
    `spinon_odd_zero_counterexample`.

## Formalization Notes

- Appendix B (`\label{secB}`, lines 1731–1733, `\eqref{eq:2025jun20_1}`, and line 1751): at
  $L = s = 0$ ($n = 0$ in `\eqref{eq:2025jun20_1}`), $\mathcal{H}^{(0)}(0, 0)$ consists of the
  unique empty word $\emptyset$ with $S_0(\emptyset) = 0$ and empty index range $1 \le i \le 0$, so
  $\mathcal{H}^{(0, 1)}(0, 0) = \emptyset$ and $K^{(1)}_{\emptyset, \emptyset}(q) = 0$ whereas
  $K^{(0)}_{\emptyset, \emptyset}(q) = 1 = q^{0^2}$. Consequently, at $r = 0$, the literal $n = 0$
  summand of `\eqref{eq:2025jun20_1}` vanishes and the RHS has constant term $0 \ne 1 =
  p^{(0)}_{2, 1}(0)$ (`bitSeqZeroMax_zero_counterexample`, `spinon_odd_zero_counterexample`). The
  identity holds verbatim for all $r \ge 1$ (`hasSum_spinon_countMexOdd_pos`) and for all $r \ge 0$
  upon using level $0$ at $n = 0$ (`hasSum_spinon_countMexOdd`).
-/

public section

namespace Papers.arxiv_2412_19503

open PowerSeries QAnalogue TauCeti
open scoped Finset Polynomial PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Level-Restricted Kostka Polynomials and Spinon Identities -/

section LevelRestrictedKostkaAndSpinons

/-- Maximum height $\max_{0 \le i \le L} S_i(\eta)$ of the path encoding $S(\eta)$ in $\mathbb{N}$
(agreeing with $\max_{1 \le i \le L} S_i(\eta)$ on $\mathcal{H}^{(0)}(L, s)$ whenever $L \ge 1$;
Appendix B, line 1733). -/
def pathMax {L : ℕ} (η : Fin L → Bool) : ℕ :=
  Int.toNat (((Finset.range (L + 1)).image (pathEnc η)).max' (by simp))
theorem pathMax_def {L : ℕ} (η : Fin L → Bool) :
    pathMax η = Int.toNat (((Finset.range (L + 1)).image (pathEnc η)).max' (by simp)) := by rfl
@[simp, grind =] theorem pathMax_zero (η : Fin 0 → Bool) : pathMax η = 0 := by simp [pathMax_def]

theorem coe_pathMax_eq_max {L : ℕ} (η : Fin L → Bool) :
    (pathMax η : ℤ) = ((Finset.range (L + 1)).image (pathEnc η)).max' (by simp) := by
  have hge : 0 ≤ ((Finset.range (L + 1)).image (pathEnc η)).max' (by simp) :=
    Finset.le_max' _ 0 (Finset.mem_image.mpr ⟨0, by simp, pathEnc_zero η⟩)
  rw [pathMax_def, Int.toNat_of_nonneg hge]

theorem pathEnc_le_pathMax {L : ℕ} (η : Fin L → Bool) (i : ℕ) : pathEnc η i ≤ (pathMax η : ℤ) := by
  rcases le_or_gt i L with hi | hgt
  · rw [coe_pathMax_eq_max]
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
  · rw [pathEnc_eq_of_le η hgt.le, coe_pathMax_eq_max]
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨L, Finset.mem_range.mpr (by omega), rfl⟩)

theorem exists_pathEnc_eq_pathMax {L : ℕ} (η : Fin L → Bool) :
    ∃ i ≤ L, pathEnc η i = (pathMax η : ℤ) := by
  obtain ⟨i, hi, hp⟩ := Finset.mem_image.mp
    (coe_pathMax_eq_max η ▸ Finset.max'_mem ((Finset.range (L + 1)).image (pathEnc η)) (by simp))
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), hp⟩

theorem pathMax_le_iff {L : ℕ} {η : Fin L → Bool} {l : ℕ} :
    pathMax η ≤ l ↔ ∀ i ≤ L, pathEnc η i ≤ (l : ℤ) :=
  ⟨fun h i _ ↦ (pathEnc_le_pathMax η i).trans (by omega), fun h ↦ by
    obtain ⟨i, hi, heq⟩ := exists_pathEnc_eq_pathMax η; have := h i hi; omega⟩

/-- For $L \ge 1$ and $\eta \in \mathcal{H}^{(0)}(L, s)$, $\eta_0 = \mathrm{false}$ (`S_1 = 1`), so
`pathMax η` coincides with $\max_{1 \le i \le L} S_i(\eta)$ and lies in $[1, L - s]$ (lines
1731–1733). -/
theorem pathMax_eq_max_Icc_and_bounds {L s : ℕ} (hL : 1 ≤ L) (η : BitSeqEps L s 0) :
    ((Finset.Icc 1 L).image (pathEnc η.1.1)).max'
        ((Finset.nonempty_Icc.mpr hL).image (pathEnc η.1.1)) = (pathMax η.1.1 : ℤ) ∧
      1 ≤ pathMax η.1.1 ∧ pathMax η.1.1 ≤ L - s := by
  have hs1 := epsilonOne_eq_zero_iff.mp η.2 1 hL
  rw [pathEnc_succ η.1.1 (by omega), pathEnc_zero, zero_add] at hs1
  have hbit0 : η.1.1 ⟨0, by omega⟩ = false := by cases hb : η.1.1 ⟨0, by omega⟩ <;> simp_all
  have hp1 : pathEnc η.1.1 1 = 1 := by rw [pathEnc_succ η.1.1 (by omega), pathEnc_zero, hbit0]; rfl
  have hge1 : 1 ≤ pathMax η.1.1 := by have := pathEnc_le_pathMax η.1.1 1; omega
  have hle_sub : pathMax η.1.1 ≤ L - s := by
    rw [pathMax_le_iff]; intro i _
    have hLs : s ≤ L := η.1.2 ▸ bitWeight_le η.1.1
    have hsum_one : (∑ j : Fin L, if η.1.1 j then (1 : ℤ) else 0) = s := by
      have hw := congrArg (Nat.cast (R := ℤ)) ((bitWeight_eq_sum η.1.1).symm.trans η.1.2)
      simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using hw
    have hsum_both : (∑ j : Fin L, if η.1.1 j then (0 : ℤ) else 1) +
        (∑ j : Fin L, if η.1.1 j then (1 : ℤ) else 0) = L := by
      rw [← Finset.sum_add_distrib]
      have h1 : (∑ j : Fin L, ((if η.1.1 j then (0 : ℤ) else 1) +
          if η.1.1 j then 1 else 0)) = ∑ _ : Fin L, (1 : ℤ) :=
        Finset.sum_congr rfl fun j _ ↦ by cases η.1.1 j <;> rfl
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hle1 : pathEnc η.1.1 i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < i),
        if η.1.1 j then (0 : ℤ) else 1 := by
      rw [pathEnc_def]; exact Finset.sum_le_sum fun j _ ↦ by cases η.1.1 j <;> decide
    have hle2 : (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < i),
          if η.1.1 j then (0 : ℤ) else 1) ≤
        ∑ j : Fin L, if η.1.1 j then (0 : ℤ) else 1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ by
        cases η.1.1 j <;> decide
    omega
  refine ⟨le_antisymm ?_ ?_, hge1, hle_sub⟩
  · refine Finset.max'_le _ _ (pathMax η.1.1 : ℤ) fun v hv ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact pathEnc_le_pathMax η.1.1 i
  · obtain ⟨i, hi, heq⟩ := exists_pathEnc_eq_pathMax η.1.1
    rcases eq_or_ne i 0 with rfl | hne
    · rw [pathEnc_zero] at heq; omega
    · rw [← heq]
      exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, hi⟩, rfl⟩)

/-- Path-maximum slice $\mathcal{H}^{(0, l)}(L, s) = \{\eta \in \mathcal{H}^{(0)}(L, s) \mid
\mathrm{pathMax}(\eta) = l\}$ (Appendix B, line 1732). -/
abbrev BitSeqZeroMax (L s l : ℕ) : Type := {η : BitSeqEps L s 0 // pathMax η.1.1 = l}

/-- Disjoint decomposition $\mathcal{H}^{(0)}(L, s) = \coprod_{l = 1}^{L - s}
\mathcal{H}^{(0, l)}(L, s)$ for $L \ge 1$ (Appendix B, line 1731). -/
def bitSeqZeroEquivSigmaMax {L s : ℕ} (hL : 1 ≤ L) :
    BitSeqEps L s 0 ≃ Σ l : Finset.Icc 1 (L - s), BitSeqZeroMax L s l.1 where
  toFun η :=
    have hb := pathMax_eq_max_Icc_and_bounds hL η
    ⟨⟨pathMax η.1.1, Finset.mem_Icc.mpr ⟨hb.2.1, hb.2.2⟩⟩, ⟨η, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by obtain ⟨⟨l, hl⟩, ⟨η, h⟩⟩ := p; dsimp only at h; subst h; rfl

/-- Boundary discrepancy at $L = s = 0$: $\mathcal{H}^{(0)}(0, 0)$ has $1$ element (with
`pathMax = 0`), whereas the index set $1 \le l \le 0 - 0$ is empty and
$\mathcal{H}^{(0, 1)}(0, 0) = \emptyset$. -/
theorem bitSeqZeroMax_zero_counterexample :
    Fintype.card (BitSeqEps 0 0 0) = 1 ∧
      Finset.Icc 1 (0 - 0) = ∅ ∧
      Fintype.card (BitSeqZeroMax 0 0 1) = 0 ∧
      Fintype.card (BitSeqZeroMax 0 0 0) = 1 := by
  let η₀ : BitSeqEps 0 0 0 :=
    ⟨⟨fun _ ↦ false, bitWeight_zero _⟩, epsilonOne_const_false 0⟩
  have hu : ∀ η : BitSeqEps 0 0 0, η = η₀ := fun η ↦
    Subtype.ext <| Subtype.ext <| Subsingleton.elim _ _
  refine ⟨Fintype.card_eq_one_iff.mpr ⟨η₀, hu⟩, by decide,
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, h⟩ ↦ by simp [pathMax_zero] at h⟩,
    Fintype.card_eq_one_iff.mpr ⟨⟨η₀, pathMax_zero _⟩, fun ⟨η, _⟩ ↦ Subtype.ext (hu η)⟩⟩

/-- **Level-restricted Kostka polynomial** $K^{(l)}_{(2^s 1^{L - 2s}), (1^L)}(X) =
\sum_{\eta \in \mathcal{H}^{(0, l)}(L, s)} X^{c(T(\eta))}$ (Appendix B, line 1738). -/
noncomputable def levelKostka (L s l : ℕ) (hs : 2 * s ≤ L) : ℤ[X] :=
  ∑ η : BitSeqZeroMax L s l, Polynomial.X ^ sytCharge (bitSeqZeroEquivSYT hs η.1)
theorem levelKostka_def (L s l : ℕ) (hs : 2 * s ≤ L) :
    levelKostka L s l hs =
      ∑ η : BitSeqZeroMax L s l, Polynomial.X ^ sytCharge (bitSeqZeroEquivSYT hs η.1) := by rfl

/-- Energy representation $K^{(l)}_{(2^s 1^{L - 2s}), (1^L)}(X) =
\sum_{\eta \in \mathcal{H}^{(0, l)}(L, s)} X^{E(\sigma(\eta))}$ (Appendix B, line 1739). -/
theorem levelKostka_eq_sum_bitEnergy_bbsSigma (L s l : ℕ) (hs : 2 * s ≤ L) :
    levelKostka L s l hs =
      ∑ η : BitSeqZeroMax L s l, Polynomial.X ^ bitEnergy (bbsSigma η.1).1.1 := by
  rw [levelKostka_def]
  exact Finset.sum_congr rfl fun η _ ↦ by rw [sytCharge_bitSeqZeroEquivSYT_eq_bitEnergy_bbsSigma]

/-- Summing $K^{(l)}_{(2^s 1^{L - 2s}), (1^L)}(X)$ over $1 \le l \le L - s$ for $L \ge 1$ recovers
$K_{(2^s 1^{L - 2s}), (1^L)}(X)$ (Appendix B, lines 1731 and 1738). -/
theorem sum_levelKostka_eq_kostkaFoulkes {L s : ℕ} (hL : 1 ≤ L) (hs : 2 * s ≤ L) :
    ∑ l ∈ Finset.Icc 1 (L - s), levelKostka L s l hs =
      TauCeti.kostkaFoulkes (twoColPartition L s hs) (TauCeti.Nat.Partition.ones L) := by
  rw [(kostkaFoulkes_twoColPartition_charge_energy_chain hs).1]; symm
  refine (Fintype.sum_equiv (bitSeqZeroEquivSigmaMax hL) _
    (fun p ↦ (Polynomial.X : ℤ[X]) ^ sytCharge (bitSeqZeroEquivSYT hs p.2.1))
    (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.Icc 1 (L - s))]; rfl

/-- Concrete verification that $\sigma$ does NOT preserve $\mathcal{H}^{(0, l)}(L, s)$ (Appendix B,
line 1741): $\eta = 0100110 \in \mathcal{H}^{(0, 2)}(7, 3)$ satisfies $\sigma(\eta) = 0001101 \in
\mathcal{H}^{(0, 3)}(7, 3)$. -/
theorem bbsSigma_not_mapsTo_bitSeqZeroMax :
    ∃ η : BitSeqZeroMax 7 3 2, pathMax (bbsSigma η.1).1.1 ≠ 2 := by
  let raw : Fin 7 → Bool := ![false, true, false, false, true, true, false]
  let sig : Fin 7 → Bool := ![false, false, false, true, true, false, true]
  have hpe (η : Fin 7 → Bool) (i : ℕ) : pathEnc η i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ j.1 < i), if η j then (-1 : ℤ) else 1 :=
    pathEnc_def η i
  have hw : bitWeight raw = 3 := by simp only [bitWeight_def]; decide
  have heps : epsilonOne raw = 0 := by
    rw [epsilonOne_eq_zero_iff]; intro i hi
    have hsum : ∀ j ≤ 7, (0 : ℤ) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin 7 ↦ k.1 < j), if raw k then (-1 : ℤ) else 1 := by
      decide
    rw [hpe]; exact hsum i hi
  have hm : pathMax raw = 2 := by
    refine le_antisymm (pathMax_le_iff.mpr fun i hi ↦ ?_) ?_
    · have hsum : ∀ j ≤ 7,
          (∑ k ∈ Finset.univ.filter (fun k : Fin 7 ↦ k.1 < j), if raw k then (-1 : ℤ) else 1) ≤
          (2 : ℤ) := by decide
      rw [hpe]; exact hsum i hi
    · have h2 : pathEnc raw 4 = 2 := by rw [hpe]; decide
      have := pathEnc_le_pathMax raw 4; omega
  have hraw : bbsSigmaRaw raw = sig := by
    apply List.ofFn_injective; rw [ofFn_bbsSigmaRaw]
    have hrev : (List.ofFn raw).reverse = [false, true, true, false, false, true, false] := by
      decide
    rw [hrev]
    simp only [bbsStepList_cons_zero_false, bbsStepList_cons_true, bbsStepList_cons_succ_false,
      bbsStepList_nil]
    decide
  refine ⟨⟨⟨⟨raw, hw⟩, heps⟩, hm⟩, ?_⟩
  rw [coe_bbsSigma]; change pathMax (bbsSigmaRaw raw) ≠ 2; rw [hraw]
  have h3 : pathEnc sig 3 = 3 := by rw [hpe]; decide
  have := pathEnc_le_pathMax sig 3; omega

/-- Alternating bit sequence $0101\dots \in \{0, 1\}^L$ (`false` at even 0-indexed positions, `true`
at odd positions; Appendix B, lines 1751–1752). -/
def altBitSeq (L : ℕ) : Fin L → Bool := fun i ↦ decide (i.1 % 2 = 1)
@[simp, grind =] theorem altBitSeq_apply (L : ℕ) (i : Fin L) :
    altBitSeq L i = decide (i.1 % 2 = 1) := by rfl

private lemma pathEnc_altBitSeq (L : ℕ) :
    ∀ {i : ℕ}, i ≤ L → pathEnc (altBitSeq L) i = if i % 2 = 0 then 0 else 1
  | 0, _ => by simp
  | i + 1, hi => by
    rw [pathEnc_succ _ hi, pathEnc_altBitSeq L (by omega)]; dsimp only [altBitSeq]
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · have h1' : (i + 1) % 2 = 1 := by omega
      simp [h0, h1']
    · have h0' : (i + 1) % 2 = 0 := by omega
      simp [h1, h0']

private lemma eq_altBitSeq_of_pathMax_le_one {L s : ℕ} {η : BitSeqEps L s 0}
    (hm : pathMax η.1.1 ≤ 1) : η.1.1 = altBitSeq L := by
  have hstep : ∀ i ≤ L, pathEnc η.1.1 i = (if i % 2 = 0 then 0 else 1) ∧
      ∀ hi : i < L, η.1.1 ⟨i, hi⟩ = decide (i % 2 = 1) := by
    intro i hi; induction i with
    | zero =>
      refine ⟨by simp, fun h0 ↦ ?_⟩
      have hs1 := epsilonOne_eq_zero_iff.mp η.2 1 h0
      rw [pathEnc_succ η.1.1 h0, pathEnc_zero, zero_add] at hs1
      cases hb : η.1.1 ⟨0, h0⟩ <;> simp_all
    | succ k ih =>
      obtain ⟨ihp, ihb⟩ := ih (by omega); have hk := ihb (by omega)
      have hp_succ : pathEnc η.1.1 (k + 1) = if (k + 1) % 2 = 0 then 0 else 1 := by
        rw [pathEnc_succ η.1.1 (by omega), ihp, hk]
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · have h1' : (k + 1) % 2 = 1 := by omega
          simp [h0, h1']
        · have h0' : (k + 1) % 2 = 0 := by omega
          simp [h1, h0']
      refine ⟨hp_succ, fun hlt ↦ ?_⟩
      have hlo := epsilonOne_eq_zero_iff.mp η.2 (k + 2) hlt
      have hhi := pathMax_le_iff.mp hm (k + 2) hlt
      rw [pathEnc_succ η.1.1 hlt, hp_succ] at hlo hhi
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with h0 | h1 <;>
        cases hb : η.1.1 ⟨k + 1, hlt⟩ <;> simp_all
  funext j; exact (hstep j.1 j.2.le).2 j.2

/-- Weight, depth, and path maximum of `altBitSeq L`. -/
theorem altBitSeq_mem_props (L : ℕ) :
    bitWeight (altBitSeq L) = L / 2 ∧ epsilonOne (altBitSeq L) = 0 ∧
      pathMax (altBitSeq L) = if L = 0 then 0 else 1 := by
  have heps : epsilonOne (altBitSeq L) = 0 := epsilonOne_eq_zero_iff.mpr fun i hi ↦ by
    rw [pathEnc_altBitSeq L hi]; split_ifs <;> decide
  have hw : bitWeight (altBitSeq L) = L / 2 := by
    have hp := pathEnc_self (altBitSeq L); rw [pathEnc_altBitSeq L le_rfl] at hp
    rcases Nat.mod_two_eq_zero_or_one L with h0 | h1
    · simp only [h0, ↓reduceIte] at hp; omega
    · have hnz : L % 2 ≠ 0 := by omega
      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hnz)] at hp; omega
  refine ⟨hw, heps, ?_⟩
  rcases eq_or_ne L 0 with rfl | hne; · simp
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  refine le_antisymm (pathMax_le_iff.mpr fun i hi ↦ ?_) ?_
  · rw [pathEnc_altBitSeq L hi]; split_ifs <;> decide
  · have hp1 := pathEnc_le_pathMax (altBitSeq L) 1
    rw [pathEnc_altBitSeq L (by omega)] at hp1; simpa using hp1

/-- Shifted alternating sequence $00101\dots 01 \in \{0, 1\}^{2n + 1}$, equal to
$\sigma(010\dots 010)$ (Appendix B, line 1756). -/
def shiftedAltBitSeqOdd (n : ℕ) : Fin (2 * n + 1) → Bool :=
  fun i ↦ decide (1 ≤ i.1 ∧ i.1 % 2 = 0)
@[simp, grind =] theorem shiftedAltBitSeqOdd_apply (n : ℕ) (i : Fin (2 * n + 1)) :
    shiftedAltBitSeqOdd n i = decide (1 ≤ i.1 ∧ i.1 % 2 = 0) := by rfl

private lemma ofFn_altBitSeq_succ (m : ℕ) :
    List.ofFn (altBitSeq (m + 1)) = List.ofFn (altBitSeq m) ++ [decide (m % 2 = 1)] := by
  rw [List.ofFn_succ', List.concat_eq_append]; rfl

private lemma ofFn_altBitSeq_even : ∀ n : ℕ,
    List.ofFn (altBitSeq (2 * n)) = (List.replicate n [false, true]).flatten
  | 0 => rfl
  | n + 1 => by
    have hodd : (2 * n + 1) % 2 = 1 := by omega
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, ofFn_altBitSeq_succ, ofFn_altBitSeq_succ,
      ofFn_altBitSeq_even n, List.replicate_add, List.flatten_append]
    simp [hodd]

private lemma bbsStepList_rep_true_false : ∀ n : ℕ,
    bbsStepList 0 (List.replicate n [true, false]).flatten =
      ((List.replicate n [false, true]).flatten, 0)
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons]
    simp only [List.cons_append, List.nil_append, bbsStepList_cons_true,
      bbsStepList_cons_succ_false]
    rw [bbsStepList_rep_true_false n, List.replicate_succ, List.flatten_cons]
    simp

private lemma reverse_rep_false_true : ∀ n : ℕ,
    (List.replicate n [false, true]).flatten.reverse = (List.replicate n [true, false]).flatten
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.reverse_append, reverse_rep_false_true n,
      List.replicate_add, List.flatten_append]; rfl

private lemma bbsSigmaRaw_altBitSeq_even (n : ℕ) :
    bbsSigmaRaw (altBitSeq (2 * n)) = altBitSeq (2 * n) :=
  List.ofFn_injective <| by
    rw [ofFn_bbsSigmaRaw, ofFn_altBitSeq_even, reverse_rep_false_true,
      bbsStepList_rep_true_false]

private lemma ofFn_shiftedAltBitSeqOdd : ∀ n : ℕ,
    List.ofFn (shiftedAltBitSeqOdd n) = false :: (List.replicate n [false, true]).flatten
  | 0 => rfl
  | n + 1 => by
    have hrw : false :: (List.replicate (n + 1) [false, true]).flatten =
        List.ofFn (shiftedAltBitSeqOdd n) ++ [false, true] := by
      rw [ofFn_shiftedAltBitSeqOdd n, List.replicate_add, List.flatten_append,
        List.replicate_one, List.flatten_singleton, List.cons_append]
    rw [hrw]
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
    · rw [List.length_ofFn, List.length_append, List.length_ofFn]; simp; omega
    · rw [List.getElem_ofFn]
      have hlen : (List.ofFn (shiftedAltBitSeqOdd n)).length = 2 * n + 1 := List.length_ofFn
      rcases lt_or_ge i (2 * n + 1) with hilt | hige
      · rw [List.getElem_append_left (by omega), List.getElem_ofFn]
        simp only [shiftedAltBitSeqOdd_apply]
      · rw [List.getElem_append_right (by omega)]
        rw [List.length_ofFn] at hi1
        rw [List.length_append, hlen, List.length_cons, List.length_cons,
          List.length_nil] at hi2
        have hi_eq : i = 2 * n + 1 ∨ i = 2 * n + 2 := by omega
        rcases hi_eq with rfl | rfl
        · simp [show (2 * n + 1) % 2 = 1 by omega]
        · simp [show 1 ≤ 2 * n + 2 by omega, show (2 * n + 2) % 2 = 0 by omega]

private lemma bbsSigmaRaw_altBitSeq_odd (n : ℕ) :
    bbsSigmaRaw (altBitSeq (2 * n + 1)) = shiftedAltBitSeqOdd n :=
  List.ofFn_injective <| by
    rw [ofFn_bbsSigmaRaw, ofFn_altBitSeq_succ, ofFn_altBitSeq_even, ofFn_shiftedAltBitSeqOdd,
      List.reverse_append, reverse_rep_false_true]
    simp [show (2 * n) % 2 = 0 by omega, bbsStepList_rep_true_false]

private lemma bitEnergy_congr {L₁ L₂ : ℕ} (h : L₁ = L₂) {η₁ : Fin L₁ → Bool} {η₂ : Fin L₂ → Bool}
    (heq : ∀ i : Fin L₁, η₁ i = η₂ ⟨i.1, h ▸ i.2⟩) : bitEnergy η₁ = bitEnergy η₂ := by
  subst h; congr 1; exact funext heq

private lemma snoc_apply_eq {n : ℕ} (η : Fin n → Bool) (b : Bool) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ Bool) η b i = if h : i.1 < n then η ⟨i.1, h⟩ else b := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp
  · simp [Fin.snoc_castSucc, k.2]

private lemma bitEnergy_altBitSeq_even : ∀ n : ℕ, bitEnergy (altBitSeq (2 * n)) = n ^ 2
  | 0 => by simp
  | 1 => by simp only [bitEnergy_def, localH_def]; decide
  | m + 2 => by
    have hc : bitEnergy (altBitSeq (2 * (m + 2))) =
        bitEnergy (Fin.snoc (Fin.snoc (altBitSeq (2 * (m + 1))) false) true) :=
      bitEnergy_congr (show 2 * (m + 2) = (2 * (m + 1) + 1) + 1 by omega) fun j ↦ by
        rw [snoc_apply_eq]; split_ifs with h1
        · rw [snoc_apply_eq]; split_ifs with h2
          · simp
          · dsimp only at h1 h2
            simp [show j.1 = 2 * (m + 1) by omega, show (2 * (m + 1)) % 2 = 0 by omega]
        · dsimp only at h1
          simp [show j.1 = 2 * (m + 1) + 1 by omega, show (2 * (m + 1) + 1) % 2 = 1 by omega]
    rw [hc, bitEnergy_snoc, Fin.snoc_last, bitEnergy_snoc_false,
      bitEnergy_altBitSeq_even (m + 1), localH_false_true, mul_one]
    simp only [sq]; nlinarith

private lemma bitEnergy_shiftedAltBitSeqOdd : ∀ n : ℕ,
    bitEnergy (shiftedAltBitSeqOdd n) = n ^ 2 + n
  | 0 => by simp
  | n + 1 => by
    have hc : bitEnergy (shiftedAltBitSeqOdd (n + 1)) =
        bitEnergy (Fin.snoc (Fin.snoc (shiftedAltBitSeqOdd n) false) true) :=
      bitEnergy_congr (show 2 * (n + 1) + 1 = ((2 * n + 1) + 1) + 1 by omega) fun j ↦ by
        rw [snoc_apply_eq]; split_ifs with h1
        · rw [snoc_apply_eq]; split_ifs with h2
          · simp
          · dsimp only at h1 h2
            simp [show j.1 = 2 * n + 1 by omega, show (2 * n + 1) % 2 = 1 by omega]
        · dsimp only at h1
          simp [show j.1 = 2 * n + 2 by omega, show 1 ≤ 2 * n + 2 by omega,
            show (2 * n + 2) % 2 = 0 by omega]
    rw [hc, bitEnergy_snoc, Fin.snoc_last, bitEnergy_snoc_false,
      bitEnergy_shiftedAltBitSeqOdd n, localH_false_true, mul_one]
    simp only [sq]; nlinarith

/-- Singleton evaluation of $\mathcal{H}^{(0, 1)}(2n, n)$ and $K^{(1)}_{(2^n), (1^{2n})}(X) =
X^{n^2}$ for $n \ge 1$ (Appendix B, lines 1751–1755). -/
theorem unique_bitSeqZeroMax_even_one {n : ℕ} (hn : 1 ≤ n) :
    let η₀ : BitSeqZeroMax (2 * n) n 1 :=
      ⟨⟨⟨altBitSeq (2 * n), by rw [(altBitSeq_mem_props (2 * n)).1]; omega⟩,
        (altBitSeq_mem_props (2 * n)).2.1⟩,
        by rw [(altBitSeq_mem_props (2 * n)).2.2,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]⟩
    (∀ η : BitSeqZeroMax (2 * n) n 1, η = η₀) ∧
      Fintype.card (BitSeqZeroMax (2 * n) n 1) = 1 ∧
      bbsSigma η₀.1 = η₀.1 ∧
      bitEnergy (altBitSeq (2 * n)) = n ^ 2 ∧
      levelKostka (2 * n) n 1 (by omega) = Polynomial.X ^ (n ^ 2) := by
  intro η₀
  have huniq : ∀ η : BitSeqZeroMax (2 * n) n 1, η = η₀ := fun η ↦
    Subtype.ext <| Subtype.ext <| Subtype.ext <| eq_altBitSeq_of_pathMax_le_one η.2.le
  have hfix : bbsSigma η₀.1 = η₀.1 :=
    Subtype.ext <| Subtype.ext <| (coe_bbsSigma η₀.1).trans (bbsSigmaRaw_altBitSeq_even n)
  have hen := bitEnergy_altBitSeq_even n
  refine ⟨huniq, Fintype.card_eq_one_iff.mpr ⟨η₀, huniq⟩, hfix, hen, ?_⟩
  rw [levelKostka_eq_sum_bitEnergy_bbsSigma, Finset.sum_eq_single η₀
    (fun b _ hb ↦ absurd (huniq b) hb) (fun h ↦ absurd (Finset.mem_univ _) h), hfix, hen]

/-- Singleton evaluation of $\mathcal{H}^{(0, 1)}(2n + 1, n)$ and
$K^{(1)}_{(2^n 1), (1^{2n + 1})}(X) = X^{n^2 + n}$ for all $n \in \mathbb{N}$ (Appendix B,
lines 1752–1757). -/
theorem unique_bitSeqZeroMax_odd_one (n : ℕ) :
    let η₀ : BitSeqZeroMax (2 * n + 1) n 1 :=
      ⟨⟨⟨altBitSeq (2 * n + 1), by rw [(altBitSeq_mem_props (2 * n + 1)).1]; omega⟩,
        (altBitSeq_mem_props (2 * n + 1)).2.1⟩,
        by rw [(altBitSeq_mem_props (2 * n + 1)).2.2,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]⟩
    (∀ η : BitSeqZeroMax (2 * n + 1) n 1, η = η₀) ∧
      Fintype.card (BitSeqZeroMax (2 * n + 1) n 1) = 1 ∧
      (bbsSigma η₀.1).1.1 = shiftedAltBitSeqOdd n ∧
      bitEnergy (shiftedAltBitSeqOdd n) = n ^ 2 + n ∧
      levelKostka (2 * n + 1) n 1 (by omega) = Polynomial.X ^ (n ^ 2 + n) := by
  intro η₀
  have huniq : ∀ η : BitSeqZeroMax (2 * n + 1) n 1, η = η₀ := fun η ↦
    Subtype.ext <| Subtype.ext <| Subtype.ext <| eq_altBitSeq_of_pathMax_le_one η.2.le
  have hsig : (bbsSigma η₀.1).1.1 = shiftedAltBitSeqOdd n :=
    (coe_bbsSigma η₀.1).trans (bbsSigmaRaw_altBitSeq_odd n)
  have hen := bitEnergy_shiftedAltBitSeqOdd n
  refine ⟨huniq, Fintype.card_eq_one_iff.mpr ⟨η₀, huniq⟩, hsig, hen, ?_⟩
  rw [levelKostka_eq_sum_bitEnergy_bbsSigma, Finset.sum_eq_single η₀
    (fun b _ hb ↦ absurd (huniq b) hb) (fun h ↦ absurd (Finset.mem_univ _) h), hsig, hen]

/-- Two-column Kostka–Foulkes factor $K_{(2^{n - r} 1^{2r + a}), (1^{2n + a})}(X)$ for $r \le n$
(vanishing for $n < r$; Appendix B, `\eqref{eq:2025jun20_1}`–`\eqref{eq:2025jun20_2}`). -/
noncomputable def twoColKostkaOnes (n a r : ℕ) : ℤ[X] :=
  if hr : r ≤ n then
    TauCeti.kostkaFoulkes (twoColPartition (2 * n + a) (n - r) (by omega))
      (TauCeti.Nat.Partition.ones (2 * n + a))
  else 0

theorem twoColKostkaOnes_eq_bosonicZ (n a r : ℕ) :
    twoColKostkaOnes n a r = bosonicZ Polynomial.X n a r := by
  dsimp only [twoColKostkaOnes]; split_ifs with hr
  · rw [kostkaFoulkes_twoColPartition_ones, bosonicZ_def,
      show ((n : ℤ) - r) = ((n - r : ℕ) : ℤ) by omega, intQBinom_natCast]
  · exact (bosonicZ_eq_zero_of_lt Polynomial.X (Nat.lt_of_not_ge hr)).symm

private lemma aeval_X_eq_algebraMap {R : Type*} [CommRing R] (p : ℤ[X]) :
    Polynomial.aeval (X : R⟦X⟧) p = algebraMap R[X] R⟦X⟧ (p.map (Int.castRingHom R)) := by
  change (Polynomial.aeval (X : R⟦X⟧)).toRingHom p =
    ((algebraMap R[X] R⟦X⟧).comp (Polynomial.mapRingHom (Int.castRingHom R))) p
  exact RingHom.congr_fun (Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    (by simp [algebraMap_apply'])) p

/-- Image of `twoColKostkaOnes n a r` under `Polynomial.aeval (X : R⟦X⟧)`. -/
theorem aeval_twoColKostkaOnes {R : Type*} [CommRing R] (n a r : ℕ) :
    Polynomial.aeval (X : R⟦X⟧) (twoColKostkaOnes n a r) =
      algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n a r) := by
  rw [twoColKostkaOnes_eq_bosonicZ, aeval_X_eq_algebraMap, ← Polynomial.coe_mapRingHom,
    map_bosonicZ, Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- Evaluation of `twoColKostkaOnes n a r` at `q : R` equals `bosonicZ q n a r`. -/
theorem eval₂_twoColKostkaOnes {R : Type*} [CommRing R] (q : R) (n a r : ℕ) :
    Polynomial.eval₂ (Int.castRingHom R) q (twoColKostkaOnes n a r) = bosonicZ q n a r := by
  rw [twoColKostkaOnes_eq_bosonicZ]
  simpa using map_bosonicZ (Polynomial.eval₂RingHom (Int.castRingHom R) q) Polynomial.X n a r

/-- Evaluation $K^{(1)}_{\emptyset, \emptyset}(X) = 0$ at $L = s = 0$. -/
theorem levelKostka_zero_zero_one : levelKostka 0 0 1 (by decide) = 0 := by
  have _ : IsEmpty (BitSeqZeroMax 0 0 1) :=
    Fintype.card_eq_zero_iff.mp bitSeqZeroMax_zero_counterexample.2.2.1
  simp [levelKostka_def]

/-- Evaluation $K^{(0)}_{\emptyset, \emptyset}(X) = 1$ at $L = s = 0$. -/
theorem levelKostka_zero_zero_zero : levelKostka 0 0 0 (by decide) = 1 := by
  let η₀ : BitSeqZeroMax 0 0 0 :=
    ⟨⟨⟨fun _ ↦ false, bitWeight_zero _⟩, epsilonOne_const_false 0⟩, pathMax_zero _⟩
  have hcard := bitSeqZeroMax_zero_counterexample.2.2.2
  rw [levelKostka_eq_sum_bitEnergy_bbsSigma, Finset.sum_eq_single η₀ (fun b _ hb ↦
    absurd (Fintype.card_le_one_iff.mp hcard.le b η₀) hb) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Genuine-carrier counterexample to the literal $n = 0$ term of `\eqref{eq:2025jun20_1}` at
$r = 0$: $K^{(1)}_{\emptyset, \emptyset}(X) = 0$ while $p^{(0)}_{2, 1}(0) = 1$, so the literal RHS
has constant coefficient $0 \ne 1$ (whereas $K^{(0)}_{\emptyset, \emptyset}(X) = 1$). -/
theorem spinon_odd_zero_counterexample :
    levelKostka 0 0 1 (by decide) = 0 ∧
      levelKostka 0 0 0 (by decide) = 1 ∧
      countMexOdd 0 0 = 1 ∧
      ∀ (R : Type*) [CommRing R] [Nontrivial R] [TopologicalSpace R] [T2Space R],
        HasSum
          (fun n : ℕ ↦ Polynomial.aeval (X : R⟦X⟧)
              (twoColKostkaOnes n 0 0 * levelKostka (2 * n) n 1 (by omega)) *
            invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1)
          ((PowerSeries.mk fun n ↦ (countMexOdd 0 n : R)) - 1) ∧
        (∑' n : ℕ, Polynomial.aeval (X : R⟦X⟧)
            (twoColKostkaOnes n 0 0 * levelKostka (2 * n) n 1 (by omega)) *
          invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1) ≠
          PowerSeries.mk fun n ↦ (countMexOdd 0 n : R) := by
  refine ⟨levelKostka_zero_zero_one, levelKostka_zero_zero_zero, by simp, fun R _ _ _ _ ↦ ?_⟩
  let fFull : ℕ → R⟦X⟧ := fun n ↦ (X : R⟦X⟧) ^ (n ^ 2) *
    algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n 0 0) *
    invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1
  let fLit : ℕ → R⟦X⟧ := fun n ↦ Polynomial.aeval (X : R⟦X⟧)
      (twoColKostkaOnes n 0 0 * levelKostka (2 * n) n 1 (by omega)) *
    invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1
  have h0_full : fFull 0 = 1 := by
    have hinv1 : invOfUnit (1 : R⟦X⟧) 1 = 1 := by simpa using invOfUnit_mul (1 : R⟦X⟧) 1 (map_one _)
    simp [fFull, bosonicZ_def, hinv1]
  have h0_lit : fLit 0 = 0 := by simp [fLit, levelKostka_zero_zero_one]
  have hpos : ∀ n : ℕ, 1 ≤ n → fLit n = fFull n := fun n hn ↦ by
    dsimp only [fLit, fFull]
    rw [(unique_bitSeqZeroMax_even_one hn).2.2.2.2, map_mul, map_pow, Polynomial.aeval_X,
      aeval_twoColKostkaOnes, mul_comm _ ((X : R⟦X⟧) ^ (n ^ 2))]
  have hsupp_full : ∀ d m, d + 2 ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ fFull m := fun d m hm ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by simp only [sq]; nlinarith)) _) _
  have hs : HasSum fLit ((PowerSeries.mk fun n ↦ (countMexOdd 0 n : R)) - 1) := by
    refine hasSum_of_X_pow_dvd_sum_sub (fun d ↦ d + 2)
      (fun d m hm ↦ by rw [hpos m (by omega)]; exact hsupp_full d m hm) fun d ↦ ?_
    refine coeff_eq_of_X_pow_dvd_sub ?_
    have hsum_eq : (∑ m ∈ Finset.range (d + 2), fLit m) -
        ((PowerSeries.mk fun n ↦ (countMexOdd 0 n : R)) - 1) =
        (∑ m ∈ Finset.range (d + 2), fFull m) -
          (PowerSeries.mk fun n ↦ (countMexOdd 0 n : R)) := by
      rw [Finset.sum_range_succ' fLit, Finset.sum_range_succ' fFull, h0_lit, h0_full, add_zero]
      have htail : (∑ k ∈ Finset.range (d + 1), fLit (k + 1)) =
          ∑ k ∈ Finset.range (d + 1), fFull (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ hpos (k + 1) (by omega)
      rw [htail]; ring
    rw [hsum_eq]; exact X_pow_dvd_sum_sub_of_hasSum (hasSum_countMexOdd (R := R) 0) (hsupp_full d)
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq]; intro heq
  have hcc := congrArg (constantCoeff (R := R)) heq
  simp only [map_sub, map_one, constantCoeff_mk, show countMexOdd 0 0 = 1 by simp,
    Nat.cast_one, sub_self] at hcc
  exact zero_ne_one hcc

/-- **Spinon character identity for $p^{(r)}_{2, 1}(n)$ with $r \ge 1$** (verbatim
`\eqref{eq:2025jun20_1}` of Appendix B, lines 1745–1746). -/
theorem hasSum_spinon_countMexOdd_pos {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {r : ℕ} (hr : 1 ≤ r) :
    HasSum
      (fun n : ℕ ↦ Polynomial.aeval (X : R⟦X⟧)
          (twoColKostkaOnes n 0 r * levelKostka (2 * n) n 1 (by omega)) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1)
      (PowerSeries.mk fun n ↦ (countMexOdd r n : R)) := by
  refine (hasSum_countMexOdd (R := R) r).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hne
  · rw [twoColKostkaOnes_eq_bosonicZ, bosonicZ_eq_zero_of_lt _ hr, bosonicZ_eq_zero_of_lt _ hr]
    simp
  · rw [(unique_bitSeqZeroMax_even_one (by omega : 1 ≤ n)).2.2.2.2, map_mul, map_pow,
      Polynomial.aeval_X, aeval_twoColKostkaOnes, mul_comm _ ((X : R⟦X⟧) ^ (n ^ 2))]

/-- **Repaired spinon character identity for $p^{(r)}_{2, 1}(n)$ for all $r \in \mathbb{N}$**
(Appendix B, `\eqref{eq:2025jun20_1}` with level $0$ at $n = 0$ and level $1$ for $n \ge 1$). -/
theorem hasSum_spinon_countMexOdd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (r : ℕ) :
    HasSum
      (fun n : ℕ ↦ Polynomial.aeval (X : R⟦X⟧)
          (twoColKostkaOnes n 0 r *
            levelKostka (2 * n) n (if n = 0 then 0 else 1) (by omega)) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1)
      (PowerSeries.mk fun n ↦ (countMexOdd r n : R)) := by
  refine (hasSum_countMexOdd (R := R) r).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hne
  · have hlk0 : levelKostka (2 * 0) 0 (if (0 : ℕ) = 0 then 0 else 1) (by omega) = 1 :=
      levelKostka_zero_zero_zero
    rw [hlk0, mul_one, aeval_twoColKostkaOnes, zero_pow (by decide), pow_zero, one_mul]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    rw [(unique_bitSeqZeroMax_even_one (by omega : 1 ≤ n)).2.2.2.2, map_mul, map_pow,
      Polynomial.aeval_X, aeval_twoColKostkaOnes, mul_comm _ ((X : R⟦X⟧) ^ (n ^ 2))]

/-- **Spinon character identity for $p^{(r)}_{2, 2}(n)$ for all $r \in \mathbb{N}$** (verbatim
`\eqref{eq:2025jun20_2}` of Appendix B, lines 1747–1748). -/
theorem hasSum_spinon_countMexEven {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (r : ℕ) :
    HasSum
      (fun n : ℕ ↦ Polynomial.aeval (X : R⟦X⟧)
          (twoColKostkaOnes n 1 r * levelKostka (2 * n + 1) n 1 (by omega)) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1)
      (PowerSeries.mk fun n ↦ (countMexEven r n : R)) := by
  refine (hasSum_countMexEven (R := R) r).congr_fun fun n ↦ ?_
  rw [(unique_bitSeqZeroMax_odd_one n).2.2.2.2, map_mul, map_pow, Polynomial.aeval_X,
    aeval_twoColKostkaOnes, mul_comm _ ((X : R⟦X⟧) ^ (n ^ 2 + n))]

end LevelRestrictedKostkaAndSpinons

end Papers.arxiv_2412_19503
