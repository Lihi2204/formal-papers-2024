module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Barcucci, Antonio Bernini, Stefano
   Bilotta, Renzo Pinzani, "Dyck Paths Enumerated by the Q-bonacci Numbers", arXiv:2406.16394,
   https://arxiv.org/abs/2406.16394v1, DOI: https://doi.org/10.4204/EPTCS.403.13. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16394.Preliminaries
public import Papers.arxiv_2406_16394.OneOverS
public import Papers.arxiv_2406_16394.GeneralCase

/-!
# Section 3.2: General Case $q = r/s$ — Enumeration of $\mathcal{D}_n^{r/s}$ and Consistency

Formalization of the recursive set generation, $\mathbb{Q}$-bonacci recurrence $w_n$, and
enumeration theorem of Section 3.2 (*The general case $q = r/s$*, lines 200–238) of Barcucci,
Bernini, Bilotta, and Pinzani, *Dyck Paths Enumerated by the $\mathbb{Q}$-bonacci Numbers*
(`arXiv:2406.16394v1`), together with specialization consistency back to Section 3.1 ($q = 1/s$)
and Section 2 ($q \in \mathbb{N}^+$):

* **Four-regime decomposition of $\mathcal{D}_n^{r/s}$** (lines 202–219): `rOverSDyckFinset` on
  `DyckWord.boundedDyckFinset 2 n`, with `rOverSDyckFinset_zero`, `rOverSDyckFinset_one`,
  `rOverSDyckFinset_of_two_le_le` ($2 \le n \le r + s$), and `rOverSDyckFinset_of_gt`
  ($n > r + s$).
* **Enumerating recurrence $w_n$ and main enumeration theorem** (lines 220–237): `rOverSSeq` and
  `card_rOverSDyckFinset` proving $|\mathcal{D}_n^{r/s}| = w_n$ for all `1 ≤ r`, `1 ≤ s`, and
  `n : ℕ`.
* **Cross-section consistency**:
  - At $r = 1$ (`1 ≤ s`): `isROverSDyck_one_left_iff`, `rOverSDyckFinset_one_left`, and
    `rOverSSeq_one_left` match `IsOneOverSDyck`, `oneOverSDyckFinset`, and `oneOverSSeq`.
  - At $s = 1$ (`1 ≤ q`): `isROverSDyck_one_right_iff`, `rOverSDyckFinset_one_right`, and
    `rOverSSeq_one_right` match `IsQBoundedDyck`, `qBoundedDyckFinset`, and
    `Nat.kBonacci (q + 1) (n + q)`.
* **Non-vacuity witnesses**: `exampleAllowedFourFifths_mem_rOverSDyckFinset` and the parametric
  witness `exists_rOverSDyckFinset_two_blocks`.

## Main declarations

* `Papers.arxiv_2406_16394.rOverSDyckFinset`,
  `Papers.arxiv_2406_16394.rOverSDyckFinset_of_two_le_le`,
  `Papers.arxiv_2406_16394.rOverSDyckFinset_of_gt`
* `Papers.arxiv_2406_16394.rOverSSeq`, `Papers.arxiv_2406_16394.card_rOverSDyckFinset`
* `Papers.arxiv_2406_16394.isROverSDyck_one_left_iff`,
  `Papers.arxiv_2406_16394.rOverSDyckFinset_one_left`,
  `Papers.arxiv_2406_16394.rOverSSeq_one_left`
* `Papers.arxiv_2406_16394.isROverSDyck_one_right_iff`,
  `Papers.arxiv_2406_16394.rOverSDyckFinset_one_right`,
  `Papers.arxiv_2406_16394.rOverSSeq_one_right`

## Source correspondence

- `BAR_BER_BIL_PIN_revised_GASCom_2024_EPTCS_.tex` (Section 3.2,
  lines 200–238):
  - Four-regime generation of $\mathcal{D}_n^{r/s}$ (lines 202–219): `rOverSDyckFinset_zero`,
    `rOverSDyckFinset_one`, `rOverSDyckFinset_of_two_le_le`, `rOverSDyckFinset_of_gt`.
  - Enumerating sequence $w_n$ and main formula (lines 220–237): `rOverSSeq`,
    `card_rOverSDyckFinset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16394

open PaperLib.DyckWord hiding HeightBounded IsValley IsPeakAtHeight IsValleyAtHeight ConsecPeaksAt
  ConsecValleysAt heightBounded_def heightBounded_add_iff isValley_def isPeakAtHeight_def
  isValleyAtHeight_def consecPeaksAt_def consecValleysAt_def
open DyckWord DyckStep

/-! ### Finite set $\mathcal{D}_n^{r/s}$ and four-regime decomposition -/

/-- The finite set $\mathcal{D}_n^{r/s}$ of Dyck paths of semilength `n` and height at most `2`
satisfying `IsROverSDyck r s`. -/
def rOverSDyckFinset (r s n : ℕ) : Finset DyckWord :=
  (boundedDyckFinset 2 n).filter (IsROverSDyck r s)

/-- Definitional expansion of `rOverSDyckFinset`. -/
theorem rOverSDyckFinset_def (r s n : ℕ) :
    rOverSDyckFinset r s n = (boundedDyckFinset 2 n).filter (IsROverSDyck r s) := by
  rw [rOverSDyckFinset]

@[simp]
theorem mem_rOverSDyckFinset {r s n : ℕ} {p : DyckWord} :
    p ∈ rOverSDyckFinset r s n ↔ p.semilength = n ∧ IsROverSDyck r s p := by
  rw [rOverSDyckFinset_def, Finset.mem_filter, mem_boundedDyckFinset]
  refine ⟨fun ⟨⟨hs, _⟩, hr⟩ ↦ ⟨hs, hr⟩, fun ⟨hs, hr⟩ ↦ ⟨⟨hs, ?_⟩, hr⟩⟩
  exact ((isROverSDyck_def r s p).mp hr).1

@[simp]
theorem rOverSDyckFinset_zero (r s : ℕ) : rOverSDyckFinset r s 0 = {0} := by
  ext p
  simp only [mem_rOverSDyckFinset, semilength_eq_zero_iff, Finset.mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ isROverSDyck_zero r s⟩⟩

@[simp]
theorem rOverSDyckFinset_one (r s : ℕ) : rOverSDyckFinset r s 1 = {elev 0} := by
  ext p
  simp only [mem_rOverSDyckFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨hsemi, hdyck⟩
    have hp0 : p ≠ 0 := mt semilength_eq_zero_iff.mpr (by omega)
    have h2 : p.HeightBounded 2 := ((isROverSDyck_def r s p).mp hdyck).1
    obtain ⟨hp_eq, _⟩ := eq_elev_add_of_heightBounded_two hp0 h2
    have hsemi_eq := congrArg semilength hp_eq
    rw [hsemi, semilength_add, semilength_elev] at hsemi_eq
    have hin0 : p.insidePart.semilength = 0 := by omega
    have hout0 : p.outsidePart = 0 := semilength_eq_zero_iff.mp (by omega)
    rw [hin0, hout0, add_zero] at hp_eq
    exact hp_eq
  · rintro rfl
    refine ⟨semilength_elev 0, ?_⟩
    rw [elev_zero, ← zigZag_one]
    exact isROverSDyck_zigZag r s 1

/-- **Recursive structural decomposition of $\mathcal{D}_n^{r/s}$ for `2 ≤ n ≤ r + s`** (lines
209–213):
$$\mathcal{D}_n^{r/s} = UD \cdot \mathcal{D}_{n-1}^{r/s} \;\cup\;
  \bigl\{U \cdot p_{n-1}((UD)^r(DU)^{s-1}) \cdot D\bigr\} \;\cup\;
  \bigcup_{\substack{1 \le p \le r - 1 \\ n - p - \lceil p s / r \rceil \ge 1}}
    U(UD)^p(DU)^{\lceil p s / r \rceil - 1}D \cdot
      \mathcal{D}_{n - p - \lceil p s / r \rceil}^{r/s}.$$ -/
theorem rOverSDyckFinset_of_two_le_le {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn2 : 2 ≤ n)
    (hn : n ≤ r + s) :
    rOverSDyckFinset r s n =
      (rOverSDyckFinset r s (n - 1)).image (fun q ↦ elev 0 + q) ∪
        {rOverSPrefixFactor r n} ∪
        ((Finset.Icc 1 (r - 1)).filter (fun p ↦ p + ceilRatio p s r + 1 ≤ n)).biUnion
          (fun p ↦
            (rOverSDyckFinset r s (n - p - ceilRatio p s r)).image
              (fun q ↦ rOverSBlockFactor r s p + q)) := by
  ext x
  simp only [mem_rOverSDyckFinset, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hx_semi, hx_dyck⟩
    have hx0 : x ≠ 0 := mt semilength_eq_zero_iff.mpr (by omega)
    have hx2 : x.HeightBounded 2 := ((isROverSDyck_def r s x).mp hx_dyck).1
    obtain ⟨hx_eq, _⟩ := eq_elev_add_of_heightBounded_two hx0 hx2
    set k := x.insidePart.semilength
    set q := x.outsidePart
    have hsemi_kq : k + 1 + q.semilength = n := by
      calc k + 1 + q.semilength = (elev k + q).semilength := by
            rw [semilength_add, semilength_elev]
        _ = x.semilength := by rw [← hx_eq]
        _ = n := hx_semi
    rcases eq_or_ne k 0 with hk0 | hk_pos
    · refine Or.inl (Or.inl ⟨q, ⟨by omega, ?_⟩, ?_⟩)
      · have hdyck' := hx_dyck
        rw [hx_eq, hk0, isROverSDyck_elev_zero_add_iff] at hdyck'
        exact hdyck'
      · rw [← hk0, ← hx_eq]
    · have hk1 : 1 ≤ k := by omega
      have hdyck' := hx_dyck
      rw [hx_eq, isROverSDyck_elev_add_iff hr hs hk1] at hdyck'
      rcases hdyck' with ⟨hkr, hq0 | ⟨hkr_eq, hq_le, hq_ud⟩ | ⟨t, ht_ne, ht_dyck, hq_eq⟩⟩
      · refine Or.inl (Or.inr ?_)
        rw [hx_eq, hq0, add_zero, rOverSPrefixFactor_def]
        rw [hq0, semilength_zero] at hsemi_kq
        have hle : n ≤ r + 1 := by omega
        have hk_eq : k = n - 1 := by omega
        simp [hle, hk_eq]
      · refine Or.inl (Or.inr ?_)
        rw [hx_eq, hkr_eq, hq_ud, rOverSPrefixFactor_def]
        split_ifs with hle
        · have hq0 : q.semilength = 0 := by omega
          have hr_eq : r = n - 1 := by omega
          rw [hq0, zigZag_zero, add_zero, hr_eq]
        · have hq_eq : q.semilength = n - 1 - r := by omega
          rw [hq_eq]
      · have hsemi_t : k + ceilRatio k s r + t.semilength = n := by
          calc k + ceilRatio k s r + t.semilength
              = (rOverSBlockFactor r s k + t).semilength := by
                  rw [semilength_add, semilength_rOverSBlockFactor hr hs hk1]
            _ = n := by rw [rOverSBlockFactor_def, add_assoc, ← hq_eq, ← hx_eq, hx_semi]
        have ht_pos : 1 ≤ t.semilength := by
          have hne := semilength_eq_zero_iff.not.mpr ht_ne
          omega
        refine Or.inr ⟨k, ⟨⟨hk1, ?_⟩, by omega⟩, t, ⟨by omega, ht_dyck⟩, ?_⟩
        · by_contra hnot
          have hkr_eq : k = r := by omega
          rw [hkr_eq, ceilRatio_self hr] at hsemi_t
          omega
        · rw [rOverSBlockFactor_def, add_assoc, ← hq_eq, ← hx_eq]
  · rintro ((⟨q, ⟨hq_semi, hq_dyck⟩, rfl⟩ | rfl) |
      ⟨p, ⟨⟨hp1, hpr⟩, hbound⟩, t, ⟨ht_semi, ht_dyck⟩, rfl⟩)
    · refine ⟨?_, isROverSDyck_elev_zero_add_iff.mpr hq_dyck⟩
      rw [semilength_add, semilength_elev, hq_semi]
      omega
    · exact ⟨semilength_rOverSPrefixFactor (by omega),
        isROverSDyck_rOverSPrefixFactor hr hs hn2 hn⟩
    · have ht_ne : t ≠ 0 := mt semilength_eq_zero_iff.mpr (by omega)
      refine ⟨?_, (isROverSDyck_rOverSBlockFactor_add_iff hr hs hp1 (by omega) ht_ne).mpr ht_dyck⟩
      rw [semilength_add, semilength_rOverSBlockFactor hr hs hp1, ht_semi]
      omega

/-- **Recursive structural decomposition of $\mathcal{D}_n^{r/s}$ for `n > r + s`** (lines
215–217):
$$\mathcal{D}_n^{r/s} = UD \cdot \mathcal{D}_{n-1}^{r/s} \;\cup\;
  \bigcup_{p=1}^{r}
    U(UD)^p(DU)^{\lceil p s / r \rceil - 1}D \cdot
      \mathcal{D}_{n - p - \lceil p s / r \rceil}^{r/s}.$$ -/
theorem rOverSDyckFinset_of_gt {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s < n) :
    rOverSDyckFinset r s n =
      (rOverSDyckFinset r s (n - 1)).image (fun q ↦ elev 0 + q) ∪
        (Finset.Icc 1 r).biUnion
          (fun p ↦
            (rOverSDyckFinset r s (n - p - ceilRatio p s r)).image
              (fun q ↦ rOverSBlockFactor r s p + q)) := by
  ext x
  simp only [mem_rOverSDyckFinset, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_Icc]
  constructor
  · rintro ⟨hx_semi, hx_dyck⟩
    have hx0 : x ≠ 0 := mt semilength_eq_zero_iff.mpr (by omega)
    have hx2 : x.HeightBounded 2 := ((isROverSDyck_def r s x).mp hx_dyck).1
    obtain ⟨hx_eq, _⟩ := eq_elev_add_of_heightBounded_two hx0 hx2
    set k := x.insidePart.semilength
    set q := x.outsidePart
    have hsemi_kq : k + 1 + q.semilength = n := by
      calc k + 1 + q.semilength = (elev k + q).semilength := by
            rw [semilength_add, semilength_elev]
        _ = x.semilength := by rw [← hx_eq]
        _ = n := hx_semi
    rcases eq_or_ne k 0 with hk0 | hk_pos
    · refine Or.inl ⟨q, ⟨by omega, ?_⟩, ?_⟩
      · have hdyck' := hx_dyck
        rw [hx_eq, hk0, isROverSDyck_elev_zero_add_iff] at hdyck'
        exact hdyck'
      · rw [← hk0, ← hx_eq]
    · have hk1 : 1 ≤ k := by omega
      have hdyck' := hx_dyck
      rw [hx_eq, isROverSDyck_elev_add_iff hr hs hk1] at hdyck'
      rcases hdyck' with ⟨hkr, hq0 | ⟨hkr_eq, hq_le, _⟩ | ⟨t, _, ht_dyck, hq_eq⟩⟩
      · rw [hq0, semilength_zero] at hsemi_kq
        omega
      · omega
      · refine Or.inr ⟨k, ⟨hk1, hkr⟩, t, ⟨?_, ht_dyck⟩, ?_⟩
        · have hsemi_t : k + ceilRatio k s r + t.semilength = n := by
            calc k + ceilRatio k s r + t.semilength
                = (rOverSBlockFactor r s k + t).semilength := by
                    rw [semilength_add, semilength_rOverSBlockFactor hr hs hk1]
              _ = n := by rw [rOverSBlockFactor_def, add_assoc, ← hq_eq, ← hx_eq, hx_semi]
          omega
        · rw [rOverSBlockFactor_def, add_assoc, ← hq_eq, ← hx_eq]
  · rintro (⟨q, ⟨hq_semi, hq_dyck⟩, rfl⟩ | ⟨p, ⟨hp1, hpr⟩, t, ⟨ht_semi, ht_dyck⟩, rfl⟩)
    · refine ⟨?_, isROverSDyck_elev_zero_add_iff.mpr hq_dyck⟩
      rw [semilength_add, semilength_elev, hq_semi]
      omega
    · have hceil_le : ceilRatio p s r ≤ s := ceilRatio_le_of_le hr hpr
      have ht_ne : t ≠ 0 := mt semilength_eq_zero_iff.mpr (by omega)
      refine ⟨?_, (isROverSDyck_rOverSBlockFactor_add_iff hr hs hp1 hpr ht_ne).mpr ht_dyck⟩
      rw [semilength_add, semilength_rOverSBlockFactor hr hs hp1, ht_semi]
      omega

/-! ### Enumerating sequence $w_n$ (`rOverSSeq`) and main enumeration theorem -/

/-- The enumerating sequence $w_n$ counting $\mathcal{D}_n^{r/s}$ (Section 3.2, lines 222–231):
* $w_0 = 1$,
* $w_1 = 1$,
* for `2 ≤ n ≤ r + s`,
  $w_n = w_{n-1} + 1 + \sum_{p=1}^{r-1} \chi(n - p - \lceil p s / r \rceil \ge 1)\,
    w_{n - p - \lceil p s / r \rceil}$, and
* for `n > r + s`,
  $w_n = w_{n-1} + \sum_{p=1}^{r} w_{n - p - \lceil p s / r \rceil}$. -/
def rOverSSeq (r s : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    if n + 2 ≤ r + s then
      rOverSSeq r s (n + 1) + 1 +
        ∑ p ∈ Finset.Icc 1 (r - 1),
          if 1 ≤ (n + 2) - p - ceilRatio p s r then
            rOverSSeq r s ((n + 1) - (p - 1) - ceilRatio p s r)
          else 0
    else
      rOverSSeq r s (n + 1) +
        ∑ p ∈ Finset.Icc 1 r,
          rOverSSeq r s ((n + 1) - (p - 1) - ceilRatio p s r)
termination_by n => n
decreasing_by all_goals omega

@[simp]
theorem rOverSSeq_zero (r s : ℕ) : rOverSSeq r s 0 = 1 := by
  rw [rOverSSeq]

@[simp]
theorem rOverSSeq_one (r s : ℕ) : rOverSSeq r s 1 = 1 := by
  rw [rOverSSeq]

/-- Recurrence equation for `rOverSSeq` in the initial regime `2 ≤ n ≤ r + s` (lines 227–228). -/
theorem rOverSSeq_of_two_le_le {r s n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ r + s) :
    rOverSSeq r s n =
      rOverSSeq r s (n - 1) + 1 +
        ∑ p ∈ Finset.Icc 1 (r - 1),
          if 1 ≤ n - p - ceilRatio p s r then
            rOverSSeq r s (n - p - ceilRatio p s r)
          else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [rOverSSeq]
  simp only [hn, ite_true]
  refine congrArg (rOverSSeq r s (m + 1) + 1 + ·) (Finset.sum_congr rfl fun p hp ↦ ?_)
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
  have hsub : m + 1 - (p - 1) = m + 2 - p := by omega
  rw [hsub]

/-- Recurrence equation for `rOverSSeq` in the general regime `r + s < n` with `2 ≤ n`
(line 229). -/
theorem rOverSSeq_of_gt {r s n : ℕ} (hn2 : 2 ≤ n) (hn : r + s < n) :
    rOverSSeq r s n =
      rOverSSeq r s (n - 1) +
        ∑ p ∈ Finset.Icc 1 r, rOverSSeq r s (n - p - ceilRatio p s r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hnot : ¬ (m + 2 ≤ r + s) := by omega
  rw [rOverSSeq]
  simp only [hnot, ite_false]
  refine congrArg (rOverSSeq r s (m + 1) + ·) (Finset.sum_congr rfl fun p hp ↦ ?_)
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
  have hsub : m + 1 - (p - 1) = m + 2 - p := by omega
  rw [hsub]

/-- Complete four-branch unfolding equation for `rOverSSeq`. -/
theorem rOverSSeq_def (r s n : ℕ) :
    rOverSSeq r s n =
      if n = 0 then 1
      else if n = 1 then 1
      else if n ≤ r + s then
        rOverSSeq r s (n - 1) + 1 +
          ∑ p ∈ Finset.Icc 1 (r - 1),
            if 1 ≤ n - p - ceilRatio p s r then
              rOverSSeq r s (n - p - ceilRatio p s r)
            else 0
      else
        rOverSSeq r s (n - 1) +
          ∑ p ∈ Finset.Icc 1 r, rOverSSeq r s (n - p - ceilRatio p s r) := by
  rcases n with _ | _ | m
  · simp
  · simp
  · simp only [Nat.add_eq_zero_iff, and_false, ite_false, Nat.reduceEqDiff]
    split_ifs with h
    · exact rOverSSeq_of_two_le_le (by omega) h
    · exact rOverSSeq_of_gt (by omega) (by omega)

private theorem disjoint_image_elev_zero_rOverSPrefixFactor {r s n : ℕ} (hr : 1 ≤ r)
    (hn2 : 2 ≤ n) :
    Disjoint
      ((rOverSDyckFinset r s (n - 1)).image (fun q ↦ elev 0 + q))
      {rOverSPrefixFactor r n} := by
  rw [Finset.disjoint_singleton_right, Finset.mem_image]
  rintro ⟨q, _, heq⟩
  rw [rOverSPrefixFactor_def] at heq
  split_ifs at heq with h
  · have heq' : elev 0 + q = elev (n - 1) + 0 := by rw [add_zero, heq]
    have hk := (elev_add_eq_elev_add_iff.mp heq').1
    omega
  · have hk := (elev_add_eq_elev_add_iff.mp heq).1
    omega

private theorem pairwiseDisjoint_image_rOverSBlockFactor (r s n : ℕ) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint
      (fun p ↦
        (rOverSDyckFinset r s (n - p - ceilRatio p s r)).image
          (fun q ↦ rOverSBlockFactor r s p + q)) := by
  intro p₁ _ p₂ _ hpne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_image] at hx₁ hx₂
  obtain ⟨q₁, _, rfl⟩ := hx₁
  obtain ⟨q₂, _, heq⟩ := hx₂
  rw [rOverSBlockFactor_def, rOverSBlockFactor_def, add_assoc, add_assoc] at heq
  exact hpne (elev_add_eq_elev_add_iff.mp heq).1.symm

private theorem disjoint_image_elev_zero_biUnion_rOverSBlockFactor (r s n : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 1 ≤ p) :
    Disjoint
      ((rOverSDyckFinset r s (n - 1)).image (fun q ↦ elev 0 + q))
      (S.biUnion fun p ↦
        (rOverSDyckFinset r s (n - p - ceilRatio p s r)).image
          (fun q ↦ rOverSBlockFactor r s p + q)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_image] at hx₁
  rw [Finset.mem_biUnion] at hx₂
  obtain ⟨q₁, _, rfl⟩ := hx₁
  obtain ⟨p, hpS, hx₂⟩ := hx₂
  rw [Finset.mem_image] at hx₂
  obtain ⟨q₂, _, heq⟩ := hx₂
  rw [rOverSBlockFactor_def, add_assoc] at heq
  have hp0 : p = 0 := (elev_add_eq_elev_add_iff.mp heq).1
  have hp1 : 1 ≤ p := hS p hpS
  omega

private theorem disjoint_singleton_rOverSPrefixFactor_biUnion {r s n : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) :
    Disjoint
      ({rOverSPrefixFactor r n} : Finset DyckWord)
      (((Finset.Icc 1 (r - 1)).filter (fun p ↦ p + ceilRatio p s r + 1 ≤ n)).biUnion
        (fun p ↦
          (rOverSDyckFinset r s (n - p - ceilRatio p s r)).image
            (fun q ↦ rOverSBlockFactor r s p + q))) := by
  rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
  rintro ⟨p, hp, hx⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  obtain ⟨⟨hp1, hpr⟩, hbound⟩ := hp
  rw [Finset.mem_image] at hx
  obtain ⟨q, _, heq⟩ := hx
  rw [rOverSBlockFactor_def, add_assoc, rOverSPrefixFactor_def] at heq
  split_ifs at heq with h
  · have heq' : elev p + (zigZag (ceilRatio p s r - 1) + q) = elev (n - 1) + 0 := by
      rw [add_zero, heq]
    have hp_eq : p = n - 1 := (elev_add_eq_elev_add_iff.mp heq').1
    have hc_pos : 1 ≤ ceilRatio p s r := ceilRatio_pos hp1 hs hr
    omega
  · have hp_eq : p = r := (elev_add_eq_elev_add_iff.mp heq).1
    omega

/-- **Main enumeration theorem for $\mathcal{D}_n^{r/s}$** (Section 3.2, lines 220–237): for all
`1 ≤ r`, `1 ≤ s`, and `n : ℕ` (in particular for reduced positive rationals $q = r / s$),
$|\mathcal{D}_n^{r/s}| = w_n$. -/
theorem card_rOverSDyckFinset {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (n : ℕ) :
    (rOverSDyckFinset r s n).card = rOverSSeq r s n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rcases le_or_gt (m + 2) (r + s) with hle | hgt
      · rw [rOverSDyckFinset_of_two_le_le hr hs (by omega) hle,
          rOverSSeq_of_two_le_le (by omega) hle]
        set S := (Finset.Icc 1 (r - 1)).filter (fun p ↦ p + ceilRatio p s r + 1 ≤ m + 2)
        have hdisj_AB :
            Disjoint
              ((rOverSDyckFinset r s (m + 2 - 1)).image (fun q ↦ elev 0 + q))
              {rOverSPrefixFactor r (m + 2)} :=
          disjoint_image_elev_zero_rOverSPrefixFactor hr (Nat.le_add_left 2 m)
        have hdisj_AC :
            Disjoint
              ((rOverSDyckFinset r s (m + 2 - 1)).image (fun q ↦ elev 0 + q))
              (S.biUnion fun p ↦
                (rOverSDyckFinset r s (m + 2 - p - ceilRatio p s r)).image
                  (fun q ↦ rOverSBlockFactor r s p + q)) :=
          disjoint_image_elev_zero_biUnion_rOverSBlockFactor r s (m + 2) S
            (fun p hp ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
        have hdisj_BC :
            Disjoint
              ({rOverSPrefixFactor r (m + 2)} : Finset DyckWord)
              (S.biUnion fun p ↦
                (rOverSDyckFinset r s (m + 2 - p - ceilRatio p s r)).image
                  (fun q ↦ rOverSBlockFactor r s p + q)) :=
          disjoint_singleton_rOverSPrefixFactor_biUnion hr hs
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩),
          Finset.card_union_of_disjoint hdisj_AB,
          Finset.card_image_of_injective _ (add_right_injective (elev 0)),
          Finset.card_singleton,
          Finset.card_biUnion (pairwiseDisjoint_image_rOverSBlockFactor r s (m + 2) S),
          ih (m + 2 - 1) (by omega)]
        refine congrArg (rOverSSeq r s (m + 2 - 1) + 1 + ·) ?_
        calc ∑ p ∈ S,
              ((rOverSDyckFinset r s (m + 2 - p - ceilRatio p s r)).image
                (fun q ↦ rOverSBlockFactor r s p + q)).card
            = ∑ p ∈ S, rOverSSeq r s (m + 2 - p - ceilRatio p s r) := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              rw [Finset.card_image_of_injective _
                  (add_right_injective (rOverSBlockFactor r s p)),
                ih (m + 2 - p - ceilRatio p s r) (by omega)]
          _ = ∑ p ∈ Finset.Icc 1 (r - 1),
                if p + ceilRatio p s r + 1 ≤ m + 2 then
                  rOverSSeq r s (m + 2 - p - ceilRatio p s r)
                else 0 := by
              rw [Finset.sum_filter]
          _ = ∑ p ∈ Finset.Icc 1 (r - 1),
                if 1 ≤ m + 2 - p - ceilRatio p s r then
                  rOverSSeq r s (m + 2 - p - ceilRatio p s r)
                else 0 := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have hiff :
                  (p + ceilRatio p s r + 1 ≤ m + 2) ↔ (1 ≤ m + 2 - p - ceilRatio p s r) := by
                omega
              simp only [hiff]
      · rw [rOverSDyckFinset_of_gt hr hs hgt, rOverSSeq_of_gt (by omega) hgt]
        have hdisj_AC :
            Disjoint
              ((rOverSDyckFinset r s (m + 2 - 1)).image (fun q ↦ elev 0 + q))
              ((Finset.Icc 1 r).biUnion fun p ↦
                (rOverSDyckFinset r s (m + 2 - p - ceilRatio p s r)).image
                  (fun q ↦ rOverSBlockFactor r s p + q)) :=
          disjoint_image_elev_zero_biUnion_rOverSBlockFactor r s (m + 2) (Finset.Icc 1 r)
            (fun p hp ↦ (Finset.mem_Icc.mp hp).1)
        rw [Finset.card_union_of_disjoint hdisj_AC,
          Finset.card_image_of_injective _ (add_right_injective (elev 0)),
          Finset.card_biUnion
            (pairwiseDisjoint_image_rOverSBlockFactor r s (m + 2) (Finset.Icc 1 r)),
          ih (m + 2 - 1) (by omega)]
        refine congrArg (rOverSSeq r s (m + 2 - 1) + ·) (Finset.sum_congr rfl fun p hp ↦ ?_)
        have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
        rw [Finset.card_image_of_injective _
            (add_right_injective (rOverSBlockFactor r s p)),
          ih (m + 2 - p - ceilRatio p s r) (by omega)]

/-! ### Cross-section consistency with $q = 1/s$ (Sec. 3.1) and $q \in \mathbb{N}^+$ (Sec. 2) -/

/-- Consistency at `r = 1` (`1 ≤ s`): `IsROverSDyck 1 s` agrees with `IsOneOverSDyck s`. -/
theorem isROverSDyck_one_left_iff {s : ℕ} (hs : 1 ≤ s) {p : DyckWord} :
    IsROverSDyck 1 s p ↔ IsOneOverSDyck s p := by
  rw [isROverSDyck_def, isOneOverSDyck_def]
  refine and_congr_right fun hmax ↦ ⟨fun h i hi ↦ ?_, fun h k i hm ↦ ?_⟩
  · obtain ⟨k, i₀, a, ha, rfl, hm⟩ := exists_isMaximalOnePeakBlockAt_of_isPeakAtHeight hi
    obtain ⟨hk1, hcases⟩ := h k i₀ hm
    have hk_eq : k = 1 := by
      have hpos : 0 < k := ((isMaximalOnePeakBlockAt_def p k i₀).mp hm).1
      omega
    subst hk_eq
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, ceilRatio_one_denom, one_mul] at hcases ⊢
    rcases hcases with hval | ⟨_, hno⟩ | hend
    · exact Or.inl hval
    · refine Or.inr fun j hj hpj ↦ ?_
      rcases eq_or_lt_of_le (by omega : i₀ + 1 ≤ j) with rfl | hj2
      · rw [isPeakAtHeight_def] at hi hpj
        obtain ⟨_, _, hD, _⟩ := hi
        obtain ⟨_, hU, _, _⟩ := hpj
        exact absurd (hD.symm.trans hU) (by decide)
      · exact hno j (by omega) hpj
    · refine Or.inr fun j hj hpj ↦ ?_
      rcases eq_or_lt_of_le (by omega : i₀ + 1 ≤ j) with rfl | hj2
      · rw [isPeakAtHeight_def] at hi hpj
        obtain ⟨_, _, hD, _⟩ := hi
        obtain ⟨_, hU, _, _⟩ := hpj
        exact absurd (hD.symm.trans hU) (by decide)
      · rw [isPeakAtHeight_def] at hpj
        obtain ⟨hlt, _⟩ := hpj
        omega
  · have hm' := (isMaximalOnePeakBlockAt_def p k i).mp hm
    obtain ⟨hk_pos, hc, _, hright⟩ := hm'
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      rw [consecPeaksAt_def] at hc
      have hp0 := hc 0 (by omega)
      have hp1 := hc 1 (by omega)
      rcases h i hp0 with hval | hlast
      · rw [consecValleysAt_def] at hval
        have hv := hval 0 hs
        rw [isValleyAtHeight_def] at hv
        rw [isPeakAtHeight_def] at hp1
        obtain ⟨_, hD, _, _⟩ := hv
        obtain ⟨_, hU, _, _⟩ := hp1
        exact absurd (hD.symm.trans hU) (by decide)
      · exact hlast (i + 2) (by omega) hp1
    subst hk1
    refine ⟨le_rfl, ?_⟩
    rw [consecPeaksAt_def] at hc
    have hp0 : p.IsPeakAtHeight 1 i := by simpa using hc 0 hk_pos
    rcases h i hp0 with hval | hlast
    · simp only [Nat.mul_one, ceilRatio_one_denom, one_mul]
      exact Or.inl hval
    · exact Or.inr (Or.inl ⟨rfl, fun j hj ↦ hlast j (by omega)⟩)

/-- Finite-set consistency at `r = 1` (`1 ≤ s`): `rOverSDyckFinset 1 s n = oneOverSDyckFinset s n`.
-/
theorem rOverSDyckFinset_one_left {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    rOverSDyckFinset 1 s n = oneOverSDyckFinset s n := by
  ext p
  rw [mem_rOverSDyckFinset, mem_oneOverSDyckFinset, isROverSDyck_one_left_iff hs]

/-- Sequence consistency at `r = 1` (`1 ≤ s`): `rOverSSeq 1 s n = oneOverSSeq s n`. -/
theorem rOverSSeq_one_left {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    rOverSSeq 1 s n = oneOverSSeq s n := by
  rw [← card_rOverSDyckFinset le_rfl hs n, rOverSDyckFinset_one_left hs n,
    card_oneOverSDyckFinset hs n]

/-- Consistency at `s = 1` (`1 ≤ q`): `IsROverSDyck q 1` agrees with `IsQBoundedDyck q`. -/
theorem isROverSDyck_one_right_iff {q : ℕ} (hq : 1 ≤ q) {p : DyckWord} :
    IsROverSDyck q 1 p ↔ IsQBoundedDyck q p := by
  rw [isROverSDyck_def, isQBoundedDyck_def]
  refine and_congr_right fun hmax ↦ ?_
  rw [forall_not_consecPeaksAt_one_iff_forall_isMaximalOnePeakBlockAt_le hq]
  constructor
  · intro h k i hm
    exact (h k i hm).1
  · intro h k i hm
    have hkq := h k i hm
    have hk_pos : 1 ≤ k := ((isMaximalOnePeakBlockAt_def p k i).mp hm).1
    refine ⟨hkq, ?_⟩
    rcases isValleyAtHeight_zero_or_end_of_isMaximalOnePeakBlockAt hmax hm with hend | hv
    · exact Or.inr (Or.inr hend)
    · refine Or.inl ?_
      rw [ceilRatio_one_right hk_pos hkq, consecValleysAt_def]
      intro j hj
      obtain rfl : j = 0 := by omega
      simpa using hv

/-- Finite-set consistency at `s = 1` (`1 ≤ q`): `rOverSDyckFinset q 1 n = qBoundedDyckFinset q n`.
-/
theorem rOverSDyckFinset_one_right {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    rOverSDyckFinset q 1 n = qBoundedDyckFinset q n := by
  ext p
  rw [mem_rOverSDyckFinset, mem_qBoundedDyckFinset, isROverSDyck_one_right_iff hq]

/-- Sequence consistency at `s = 1` (`1 ≤ q`):
`rOverSSeq q 1 n = Nat.kBonacci (q + 1) (n + q)`. -/
theorem rOverSSeq_one_right {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    rOverSSeq q 1 n = Nat.kBonacci (q + 1) (n + q) := by
  rw [← card_rOverSDyckFinset hq le_rfl n, rOverSDyckFinset_one_right hq n,
    card_qBoundedDyckFinset]

/-! ### Non-vacuity witnesses for `rOverSDyckFinset` -/

/-- Concrete $q = 4/5$ witness inside `rOverSDyckFinset 4 5 8`. -/
theorem exampleAllowedFourFifths_mem_rOverSDyckFinset :
    exampleAllowedFourFifths ∈ rOverSDyckFinset 4 5 8 :=
  mem_rOverSDyckFinset.mpr
    ⟨semilength_exampleAllowedFourFifths, isROverSDyck_exampleAllowedFourFifths⟩

/-- Parametric non-vacuity witness: for all `1 ≤ r` and `1 ≤ s`,
`rOverSBlockFactor r s r + elev 1 ∈ rOverSDyckFinset r s (r + s + 2)`. -/
theorem exists_rOverSDyckFinset_two_blocks {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ p : DyckWord, p ∈ rOverSDyckFinset r s (r + s + 2) ∧ p.IsPeakAtHeight 1 1 := by
  let p : DyckWord := rOverSBlockFactor r s r + elev 1
  have hp_semi : p.semilength = r + s + 2 := by
    dsimp [p]
    rw [semilength_add, semilength_rOverSBlockFactor hr hs hr, ceilRatio_self hr, semilength_elev]
  have hp_dyck : IsROverSDyck r s p := by
    dsimp [p]
    rw [isROverSDyck_rOverSBlockFactor_add_iff hr hs hr le_rfl (elev_ne_zero 1)]
    exact isROverSDyck_elev_of_le hr hs hr
  have hp_peak : p.IsPeakAtHeight 1 1 := by
    dsimp [p]
    rw [rOverSBlockFactor_def, add_assoc, isPeakAtHeight_one_elev_add_iff]
    exact Or.inl ⟨0, by omega, by simp⟩
  exact ⟨p, mem_rOverSDyckFinset.mpr ⟨hp_semi, hp_dyck⟩, hp_peak⟩

end Papers.arxiv_2406_16394

end
