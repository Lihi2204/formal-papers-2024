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

public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2406_16394.PeakBlocks

/-!
# Section 3.2: General Case $q = r/s$ — Definitions, Three Bullets, Examples, and Factors

Formalization of the definitions, three-bullet characterization, concrete $q = 4/5$ examples, and
prime-factor decomposition of Section 3.2 (*The general case $q = r/s$*, lines 173–200) of
Barcucci, Bernini, Bilotta, and Pinzani, *Dyck Paths Enumerated by the $\mathbb{Q}$-bonacci
Numbers* (`arXiv:2406.16394v1`):

* **Ceiling ratio $\lceil p s / r \rceil$ and valley inequality** (equations `\label{numvalli}`
  and line 193): `ceilRatio`, `ceilRatio_le_iff`, and `rat_div_le_iff_ceilRatio_le`.
* **Definition `\label{r su s}` (`IsROverSDyck`, lines 182–189)**: restricted Dyck paths
  $\mathcal{D}^{r/s}$, decidability `instDecidablePredIsROverSDyck`, exact three-bullet
  equivalence `isROverSDyck_iff_three_bullets`, and Bullet-3 terminal block theorems
  `IsROverSDyck.terminal_block_le` and `isROverSDyck_elev_of_le`.
* **Concrete benchmark examples for $q = 4/5$** (lines 195–196):
  `exampleDisallowedFourFifths` ($UUDUDDUDUD \notin \mathcal{D}_5^{4/5}$) and
  `exampleAllowedFourFifths` ($UUDUDUDUDDUDUDUD \in \mathcal{D}_8^{4/5}$).
* **Building block factors and prime-head decomposition** (lines 198–199): `rOverSBlockFactor`
  ($U(UD)^p(DU)^{\lceil ps/r \rceil - 1}D$), `rOverSPrefixFactor`
  ($U \cdot p_{n-1}((UD)^r(DU)^{s-1}) \cdot D$), `isROverSDyck_elev_zero_add_iff`,
  `isROverSDyck_zigZag_add_iff`, and `isROverSDyck_elev_add_iff`.

## Main declarations

* `Papers.arxiv_2406_16394.ceilRatio`, `Papers.arxiv_2406_16394.rat_div_le_iff_ceilRatio_le`
* `Papers.arxiv_2406_16394.IsROverSDyck`,
  `Papers.arxiv_2406_16394.isROverSDyck_iff_three_bullets`,
  `Papers.arxiv_2406_16394.IsROverSDyck.terminal_block_le`,
  `Papers.arxiv_2406_16394.isROverSDyck_elev_of_le`
* `Papers.arxiv_2406_16394.exampleDisallowedFourFifths`,
  `Papers.arxiv_2406_16394.not_isROverSDyck_exampleDisallowedFourFifths`,
  `Papers.arxiv_2406_16394.exampleAllowedFourFifths`,
  `Papers.arxiv_2406_16394.isROverSDyck_exampleAllowedFourFifths`
* `Papers.arxiv_2406_16394.rOverSBlockFactor`,
  `Papers.arxiv_2406_16394.rOverSPrefixFactor`,
  `Papers.arxiv_2406_16394.isROverSDyck_elev_add_iff`

## Source correspondence

- `BAR_BER_BIL_PIN_revised_GASCom_2024_EPTCS_.tex` (Section 3.2,
  lines 173–200):
  - Equation `\label{numvalli}` ($p / v \le r / s \iff v \ge \lceil p s / r \rceil$, lines
    177–194): `ceilRatio`, `ceilRatio_le_iff`, `rat_div_le_iff_ceilRatio_le`.
  - Definition `\label{r su s}` ($\mathcal{D}_n^{r/s}$, lines 182–189): `IsROverSDyck`,
    `isROverSDyck_iff_three_bullets`, `IsROverSDyck.terminal_block_le`,
    `isROverSDyck_elev_of_le`.
  - Concrete $q = 4/5$ examples (lines 195–196): `exampleDisallowedFourFifths`,
    `not_isROverSDyck_exampleDisallowedFourFifths`, `exampleAllowedFourFifths`,
    `isROverSDyck_exampleAllowedFourFifths`.
  - Building blocks (lines 198–199): `rOverSBlockFactor`, `rOverSPrefixFactor`,
    `toList_rOverSBlockFactor`, `toList_rOverSPrefixFactor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16394

open PaperLib.DyckWord hiding HeightBounded IsValley IsPeakAtHeight IsValleyAtHeight ConsecPeaksAt
  ConsecValleysAt heightBounded_def heightBounded_add_iff isValley_def isPeakAtHeight_def
  isValleyAtHeight_def consecPeaksAt_def consecValleysAt_def
open DyckWord DyckStep

/-! ### Ceiling ratio $\lceil p s / r \rceil$ and valley inequality -/

/-- The natural ceiling ratio $\lceil p s / r \rceil = (p s + r - 1) / r$, giving the minimum
number of consecutive `0`-valleys required after a block of `p` consecutive `1`-peaks for the
parameter $q = r / s$. -/
def ceilRatio (p s r : ℕ) : ℕ :=
  (p * s + r - 1) / r

/-- Definitional expansion of `ceilRatio`. -/
theorem ceilRatio_def (p s r : ℕ) :
    ceilRatio p s r = (p * s + r - 1) / r := by
  rw [ceilRatio]

/-- For `1 ≤ r`, `ceilRatio p s r ≤ v` holds if and only if `p * s ≤ v * r`. -/
theorem ceilRatio_le_iff {p s r v : ℕ} (hr : 1 ≤ r) :
    ceilRatio p s r ≤ v ↔ p * s ≤ v * r := by
  rw [ceilRatio_def, Nat.div_le_iff_le_mul_add_pred (by omega), Nat.mul_comm r v]
  omega

/-- For `1 ≤ r`, `1 ≤ s`, and `1 ≤ v`, the rational valley constraint
`(p : ℚ) / (v : ℚ) ≤ (r : ℚ) / (s : ℚ)` is equivalent to `ceilRatio p s r ≤ v`. -/
theorem rat_div_le_iff_ceilRatio_le {p v r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hv : 1 ≤ v) :
    (p : ℚ) / (v : ℚ) ≤ (r : ℚ) / (s : ℚ) ↔ ceilRatio p s r ≤ v := by
  have hv_pos : (0 : ℚ) < (v : ℚ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hv_pos hs_pos, mul_comm (r : ℚ) (v : ℚ), ← Nat.cast_mul, ← Nat.cast_mul,
    Nat.cast_le, ceilRatio_le_iff hr]

@[simp]
theorem ceilRatio_self {r s : ℕ} (hr : 1 ≤ r) :
    ceilRatio r s r = s := by
  apply le_antisymm
  · rw [ceilRatio_le_iff hr, Nat.mul_comm]
  · rw [ceilRatio_def, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm s r]
    omega

@[simp]
theorem ceilRatio_one_denom {p s : ℕ} :
    ceilRatio p s 1 = p * s := by
  rw [ceilRatio_def]
  simp

/-- When `1 ≤ p`, `p ≤ r`, and `s = 1`, `ceilRatio p 1 r = 1`. -/
theorem ceilRatio_one_right {p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) :
    ceilRatio p 1 r = 1 := by
  rw [ceilRatio_def]
  apply le_antisymm
  · rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega
  · rw [Nat.le_div_iff_mul_le (by omega)]
    omega

/-- When `1 ≤ p`, `1 ≤ s`, and `1 ≤ r`, `ceilRatio p s r` is at least `1`. -/
theorem ceilRatio_pos {p s r : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    1 ≤ ceilRatio p s r := by
  rw [ceilRatio_def, Nat.le_div_iff_mul_le (by omega)]
  have hps : 1 ≤ p * s := Nat.mul_pos hp hs
  omega

/-- Monotonicity of `ceilRatio` in its first argument `p`. -/
theorem ceilRatio_mono_left {p₁ p₂ s r : ℕ} (hp : p₁ ≤ p₂) :
    ceilRatio p₁ s r ≤ ceilRatio p₂ s r := by
  rw [ceilRatio_def, ceilRatio_def]
  have hmul : p₁ * s ≤ p₂ * s := Nat.mul_le_mul_right s hp
  exact Nat.div_le_div_right (by omega)

/-- For `1 ≤ r` and `p ≤ r`, `ceilRatio p s r` is at most `s`. -/
theorem ceilRatio_le_of_le {p s r : ℕ} (hr : 1 ≤ r) (hp : p ≤ r) :
    ceilRatio p s r ≤ s :=
  (ceilRatio_mono_left hp).trans (by rw [ceilRatio_self hr])

/-! ### Restricted Dyck paths $\mathcal{D}_n^{r/s}$ (`IsROverSDyck`) -/

/-- Predicate characterizing the restricted Dyck paths $\mathcal{D}_n^{r/s}$ for parameter
$q = r / s$ (Definition `\label{r su s}`, lines 182–189): `p` has height at most `2`, every maximal
block of `k` consecutive `1`-peaks starting at step index `i` satisfies `k ≤ r`, and either:
* `p` has at least `ceilRatio k s r = ⌈k s / r⌉` consecutive `0`-valleys starting at `i + 2 * k`,
* the block has length `k = r` and is the rightmost block of `1`-peaks in `p`
  (`∀ j ≥ i + 2 * k, ¬ p.IsPeakAtHeight 1 j`), or
* the block reaches the end of `p` (`i + 2 * k + 1 = p.toList.length`, so `p` ends with
  `(UD)^k D`). -/
def IsROverSDyck (r s : ℕ) (p : DyckWord) : Prop :=
  p.HeightBounded 2 ∧
    ∀ k i : ℕ, IsMaximalOnePeakBlockAt p k i →
      k ≤ r ∧
        (p.ConsecValleysAt 0 (ceilRatio k s r) (i + 2 * k) ∨
          (k = r ∧ ∀ j ≥ i + 2 * k, ¬ p.IsPeakAtHeight 1 j) ∨
          i + 2 * k + 1 = p.toList.length)

/-- Definitional expansion of `IsROverSDyck`. -/
theorem isROverSDyck_def (r s : ℕ) (p : DyckWord) :
    IsROverSDyck r s p ↔
      p.HeightBounded 2 ∧
        ∀ k i : ℕ, IsMaximalOnePeakBlockAt p k i →
          k ≤ r ∧
            (p.ConsecValleysAt 0 (ceilRatio k s r) (i + 2 * k) ∨
              (k = r ∧ ∀ j ≥ i + 2 * k, ¬ p.IsPeakAtHeight 1 j) ∨
              i + 2 * k + 1 = p.toList.length) := by
  rw [IsROverSDyck]

/-- Bounded-quantifier characterization of `IsROverSDyck`. -/
theorem isROverSDyck_iff {r s : ℕ} {p : DyckWord} :
    IsROverSDyck r s p ↔
      p.HeightBounded 2 ∧
        ∀ k < p.toList.length + 1, ∀ i < p.toList.length + 1,
          IsMaximalOnePeakBlockAt p k i →
            k ≤ r ∧
              (p.ConsecValleysAt 0 (ceilRatio k s r) (i + 2 * k) ∨
                (k = r ∧ ∀ j < p.toList.length, i + 2 * k ≤ j → ¬ p.IsPeakAtHeight 1 j) ∨
                i + 2 * k + 1 = p.toList.length) := by
  rw [isROverSDyck_def]
  refine ⟨fun ⟨hmax, hblk⟩ ↦ ⟨hmax, fun k _ i _ hm ↦ ?_⟩,
    fun ⟨hmax, hblk⟩ ↦ ⟨hmax, fun k i hm ↦ ?_⟩⟩
  · obtain ⟨hkr, hcases⟩ := hblk k i hm
    refine ⟨hkr, ?_⟩
    rcases hcases with hval | ⟨hr_eq, hno⟩ | hend
    · exact Or.inl hval
    · exact Or.inr (Or.inl ⟨hr_eq, fun j _ hj ↦ hno j hj⟩)
    · exact Or.inr (Or.inr hend)
  · obtain ⟨hk_lt, hi_lt⟩ := bounds_of_isMaximalOnePeakBlockAt hm
    obtain ⟨hkr, hcases⟩ := hblk k hk_lt i hi_lt hm
    refine ⟨hkr, ?_⟩
    rcases hcases with hval | ⟨hr_eq, hno⟩ | hend
    · exact Or.inl hval
    · refine Or.inr (Or.inl ⟨hr_eq, fun j hj hp ↦ ?_⟩)
      rw [isPeakAtHeight_def] at hp
      obtain ⟨hlt, hrest⟩ := hp
      exact hno j (by omega) hj (by rw [isPeakAtHeight_def]; exact ⟨hlt, hrest⟩)
    · exact Or.inr (Or.inr hend)

/-- Decidability of `IsROverSDyck r s`. -/
instance instDecidablePredIsROverSDyck (r s : ℕ) : DecidablePred (IsROverSDyck r s) := fun p ↦
  let _ : DecidablePred fun k ↦
      ∀ i < p.toList.length + 1,
        IsMaximalOnePeakBlockAt p k i →
          k ≤ r ∧
            (p.ConsecValleysAt 0 (ceilRatio k s r) (i + 2 * k) ∨
              (k = r ∧ ∀ j < p.toList.length, i + 2 * k ≤ j → ¬ p.IsPeakAtHeight 1 j) ∨
              i + 2 * k + 1 = p.toList.length) :=
    fun _ ↦ Nat.decidableBallLT _ _
  decidable_of_iff
    (p.HeightBounded 2 ∧
      ∀ k < p.toList.length + 1, ∀ i < p.toList.length + 1,
        IsMaximalOnePeakBlockAt p k i →
          k ≤ r ∧
            (p.ConsecValleysAt 0 (ceilRatio k s r) (i + 2 * k) ∨
              (k = r ∧ ∀ j < p.toList.length, i + 2 * k ≤ j → ¬ p.IsPeakAtHeight 1 j) ∨
              i + 2 * k + 1 = p.toList.length))
    isROverSDyck_iff.symm

@[simp]
theorem isROverSDyck_zero (r s : ℕ) : IsROverSDyck r s 0 := by
  rw [isROverSDyck_def]
  refine ⟨heightBounded_zero_left 2, fun k i hm ↦ ?_⟩
  rw [isMaximalOnePeakBlockAt_def, consecPeaksAt_def] at hm
  obtain ⟨hk, hc, _, _⟩ := hm
  exact absurd (hc 0 hk) (not_isPeakAtHeight_zero_word 1 i)

/-- Every alternating word `zigZag m = (UD)^m` has no `1`-peaks and therefore belongs to
$\mathcal{D}_m^{r/s}$ for all `r, s : ℕ`. -/
theorem isROverSDyck_zigZag (r s m : ℕ) : IsROverSDyck r s (zigZag m) := by
  rw [isROverSDyck_def]
  refine ⟨(heightBounded_def 2 (zigZag m)).mpr fun i ↦
      Nat.le_trans ((heightBounded_def 1 (zigZag m)).mp (heightBounded_zigZag_one m) i) (by decide),
    fun k i hm ↦ ?_⟩
  rw [isMaximalOnePeakBlockAt_def, consecPeaksAt_def] at hm
  obtain ⟨hk, hc, _, _⟩ := hm
  exact absurd (hc 0 hk) (not_isPeakAtHeight_one_zigZag m i)

/-- **Three-bullet characterization of `IsROverSDyck`** (Definition `\label{r su s}`, lines
182–189): for `1 ≤ r` and `1 ≤ s`, `IsROverSDyck r s p` holds if and only if `p` has height at most
`2` and satisfies:
1. every non-terminal maximal `1`-peak block has length at most `r`, and every maximal block of `r`
   consecutive `1`-peaks is either followed by at least `s` consecutive `0`-valleys or is the
   rightmost block of `1`-peaks in `p`;
2. every maximal block of `k` consecutive `1`-peaks with `1 ≤ k ≤ r - 1` either terminates `p` or is
   followed by `v ≥ 1` consecutive `0`-valleys with `(k : ℚ) / (v : ℚ) ≤ (r : ℚ) / (s : ℚ)`;
3. every terminal maximal `1`-peak block `(UD)^t D` ending at `i + 2 * t + 1 = p.toList.length`
   satisfies `1 ≤ t ≤ r`. -/
theorem isROverSDyck_iff_three_bullets {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {p : DyckWord} :
    IsROverSDyck r s p ↔
      p.HeightBounded 2 ∧
        ((∀ k i : ℕ, IsMaximalOnePeakBlockAt p k i →
            i + 2 * k + 1 < p.toList.length → k ≤ r) ∧
          (∀ i : ℕ, IsMaximalOnePeakBlockAt p r i →
            p.ConsecValleysAt 0 s (i + 2 * r) ∨ ∀ j ≥ i + 2 * r, ¬ p.IsPeakAtHeight 1 j)) ∧
        (∀ k i : ℕ, 1 ≤ k → k ≤ r - 1 → IsMaximalOnePeakBlockAt p k i →
          i + 2 * k + 1 = p.toList.length ∨
            ∃ v : ℕ, 1 ≤ v ∧ (k : ℚ) / (v : ℚ) ≤ (r : ℚ) / (s : ℚ) ∧
              p.ConsecValleysAt 0 v (i + 2 * k)) ∧
        (∀ t i : ℕ, IsMaximalOnePeakBlockAt p t i →
          i + 2 * t + 1 = p.toList.length → 1 ≤ t ∧ t ≤ r) := by
  rw [isROverSDyck_def]
  constructor
  · rintro ⟨hmax, hblk⟩
    refine ⟨hmax, ⟨fun k i hm _ ↦ (hblk k i hm).1, fun i hm ↦ ?_⟩, fun k i hk1 hkr hm ↦ ?_,
      fun t i hm _ ↦ ?_⟩
    · obtain ⟨_, hcases⟩ := hblk r i hm
      rw [ceilRatio_self hr] at hcases
      rcases hcases with hval | ⟨_, hno⟩ | hend
      · exact Or.inl hval
      · exact Or.inr hno
      · refine Or.inr fun j hj hp ↦ ?_
        rw [isPeakAtHeight_def] at hp
        obtain ⟨hlt, _⟩ := hp
        omega
    · obtain ⟨_, hcases⟩ := hblk k i hm
      rcases hcases with hval | ⟨hr_eq, _⟩ | hend
      · refine Or.inr ⟨ceilRatio k s r, ceilRatio_pos hk1 hs hr, ?_, hval⟩
        exact (rat_div_le_iff_ceilRatio_le hr hs (ceilRatio_pos hk1 hs hr)).mpr le_rfl
      · omega
      · exact Or.inl hend
    · have ht_pos : 0 < t := ((isMaximalOnePeakBlockAt_def p t i).mp hm).1
      exact ⟨by omega, (hblk t i hm).1⟩
  · rintro ⟨hmax, ⟨hnonterm, hbullet1⟩, hbullet2, hbullet3⟩
    refine ⟨hmax, fun k i hm ↦ ?_⟩
    have hend_le := end_le_length_of_isMaximalOnePeakBlockAt hm
    have hk_pos : 0 < k := ((isMaximalOnePeakBlockAt_def p k i).mp hm).1
    have hkr : k ≤ r := by
      rcases lt_or_eq_of_le hend_le with hlt | hend
      · exact hnonterm k i hm hlt
      · exact (hbullet3 k i hm hend).2
    refine ⟨hkr, ?_⟩
    rcases eq_or_lt_of_le hkr with rfl | hlt
    · rw [ceilRatio_self hr]
      rcases hbullet1 i hm with hval | hno
      · exact Or.inl hval
      · exact Or.inr (Or.inl ⟨rfl, hno⟩)
    · rcases hbullet2 k i (by omega) (by omega) hm with hend | ⟨v, hv1, hrat, hval⟩
      · exact Or.inr (Or.inr hend)
      · have hceil : ceilRatio k s r ≤ v := (rat_div_le_iff_ceilRatio_le hr hs hv1).mp hrat
        exact Or.inl (consecValleysAt_mono hceil hval)

/-- Bullet-3 terminal-block consequence: if `IsROverSDyck r s p` holds and a maximal `1`-peak
block of length `t` at `i` terminates `p`, then `1 ≤ t ≤ r` and the suffix of `p` from `i` is
`(UD)^t D`. -/
theorem IsROverSDyck.terminal_block_le {r s : ℕ} {p : DyckWord} (hp : IsROverSDyck r s p)
    {t i : ℕ} (hm : IsMaximalOnePeakBlockAt p t i) (hend : i + 2 * t + 1 = p.toList.length) :
    1 ≤ t ∧ t ≤ r ∧ p.toList.drop i = (List.replicate t [U, D]).flatten ++ [D] := by
  have ht_pos : 0 < t := ((isMaximalOnePeakBlockAt_def p t i).mp hm).1
  have htr : t ≤ r := (((isROverSDyck_def r s p).mp hp).2 t i hm).1
  have hsuf := (suffix_eq_of_isMaximalOnePeakBlockAt_terminal hm hend).2
  exact ⟨by omega, htr, hsuf⟩

/-! ### Building block factors $U(UD)^p(DU)^{\lceil p s / r \rceil - 1}D$ and prefix factors -/

/-- The building block Dyck factor $U(UD)^p(DU)^{\lceil p s / r \rceil - 1}D$, represented as
`elev p + zigZag (ceilRatio p s r - 1)`. -/
def rOverSBlockFactor (r s p : ℕ) : DyckWord :=
  elev p + zigZag (ceilRatio p s r - 1)

/-- Definitional expansion of `rOverSBlockFactor`. -/
theorem rOverSBlockFactor_def (r s p : ℕ) :
    rOverSBlockFactor r s p = elev p + zigZag (ceilRatio p s r - 1) := by
  rw [rOverSBlockFactor]

@[simp]
theorem semilength_rOverSBlockFactor {r s p : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    (rOverSBlockFactor r s p).semilength = p + ceilRatio p s r := by
  have hpos : 1 ≤ ceilRatio p s r := ceilRatio_pos hp hs hr
  rw [rOverSBlockFactor_def, semilength_add, semilength_elev, semilength_zigZag]
  omega

/-- The prefix factor $U \cdot p_{n-1}((UD)^r(DU)^{s-1}) \cdot D$ of semilength `n` (for
`2 ≤ n ≤ r + s`), equal to `elev (n - 1)` when `n ≤ r + 1` and `elev r + zigZag (n - 1 - r)`
when `r + 1 < n`. -/
def rOverSPrefixFactor (r n : ℕ) : DyckWord :=
  if n ≤ r + 1 then elev (n - 1) else elev r + zigZag (n - 1 - r)

/-- Definitional expansion of `rOverSPrefixFactor`. -/
theorem rOverSPrefixFactor_def (r n : ℕ) :
    rOverSPrefixFactor r n = if n ≤ r + 1 then elev (n - 1) else elev r + zigZag (n - 1 - r) := by
  rw [rOverSPrefixFactor]

@[simp]
theorem semilength_rOverSPrefixFactor {r n : ℕ} (hn : 1 ≤ n) :
    (rOverSPrefixFactor r n).semilength = n := by
  rw [rOverSPrefixFactor_def]
  split_ifs with h
  · rw [semilength_elev]
    omega
  · rw [semilength_add, semilength_elev, semilength_zigZag]
    omega

/-- Explicit step list of `rOverSBlockFactor r s p` in the paper's notation
$U(UD)^p(DU)^{\lceil p s / r \rceil - 1}D$. -/
theorem toList_rOverSBlockFactor (r s p : ℕ) :
    (rOverSBlockFactor r s p).toList =
      [U] ++ (List.replicate p [U, D]).flatten ++
        (List.replicate (ceilRatio p s r - 1) [D, U]).flatten ++ [D] := by
  rw [rOverSBlockFactor_def, toList_elev_add_zigZag]

/-- Explicit step list of `rOverSPrefixFactor r n` for `n ≤ r + s`, matching the paper's prefix
notation $U \cdot p_{n-1}((UD)^r(DU)^{s-1}) \cdot D$. -/
theorem toList_rOverSPrefixFactor {r s n : ℕ} (hn : n ≤ r + s) :
    (rOverSPrefixFactor r n).toList =
      [U] ++
        (((List.replicate r [U, D]).flatten ++ (List.replicate (s - 1) [D, U]).flatten).take
          (2 * (n - 1))) ++
        [D] := by
  rw [rOverSPrefixFactor_def]
  split_ifs with h
  · rw [toList_elev, toList_zigZag]
    have hlen : 2 * (n - 1) ≤ (List.replicate r [U, D]).flatten.length := by
      rw [length_replicate_pair_flatten]
      omega
    rw [List.take_append_of_le_length hlen, take_two_mul_replicate_pair_flatten (by omega)]
  · rw [toList_elev_add_zigZag, List.take_append, length_replicate_pair_flatten]
    have hlen : (List.replicate r [U, D]).flatten.length = 2 * r :=
      length_replicate_pair_flatten r U D
    have htake_all :
        ((List.replicate r [U, D]).flatten).take (2 * (n - 1)) =
          (List.replicate r [U, D]).flatten :=
      List.take_of_length_le (by rw [hlen]; omega)
    have hsub : 2 * (n - 1) - 2 * r = 2 * (n - 1 - r) := by omega
    rw [htake_all, hsub, take_two_mul_replicate_pair_flatten (by omega)]
    simp only [List.append_assoc]

/-! ### Prime-factor decomposition of `IsROverSDyck` -/

/-- Prepending `UD = elev 0` preserves `IsROverSDyck r s`. -/
theorem isROverSDyck_elev_zero_add_iff {r s : ℕ} {q : DyckWord} :
    IsROverSDyck r s (elev 0 + q) ↔ IsROverSDyck r s q := by
  have hlen : (elev 0 + q).toList.length = 2 + q.toList.length := by
    have hadd : (elev 0 + q).toList = (elev 0).toList ++ q.toList := rfl
    rw [hadd, List.length_append, length_toList_elev]
  rw [isROverSDyck_def, isROverSDyck_def]
  constructor
  · rintro ⟨hmax, hblk⟩
    refine ⟨((heightBounded_add_iff 2 (elev 0) q).mp hmax).2, fun k i hm ↦ ?_⟩
    have hm' : IsMaximalOnePeakBlockAt (elev 0 + q) k (i + 2) :=
      isMaximalOnePeakBlockAt_elev_zero_add_iff.mpr ⟨by omega, by simpa using hm⟩
    obtain ⟨hkr, hcases⟩ := hblk k (i + 2) hm'
    refine ⟨hkr, ?_⟩
    rcases hcases with hval | ⟨hr_eq, hno⟩ | hend
    · refine Or.inl ?_
      have hval' :=
        (consecValleysAt_zero_elev_zero_add_iff (i := i + 2 + 2 * k) (by omega)).mp hval
      simpa [show i + 2 + 2 * k - 2 = i + 2 * k by omega] using hval'
    · refine Or.inr (Or.inl ⟨hr_eq, fun j hj hp ↦ hno (j + 2) (by omega) ?_⟩)
      exact isPeakAtHeight_one_elev_zero_add_iff.mpr ⟨by omega, by simpa using hp⟩
    · exact Or.inr (Or.inr (by omega))
  · rintro ⟨hmax, hblk⟩
    refine ⟨(heightBounded_add_iff 2 (elev 0) q).mpr ⟨heightBounded_two_elev 0, hmax⟩,
      fun k i hm ↦ ?_⟩
    obtain ⟨hi2, hm'⟩ := isMaximalOnePeakBlockAt_elev_zero_add_iff.mp hm
    obtain ⟨hkr, hcases⟩ := hblk k (i - 2) hm'
    refine ⟨hkr, ?_⟩
    rcases hcases with hval | ⟨hr_eq, hno⟩ | hend
    · refine Or.inl ((consecValleysAt_zero_elev_zero_add_iff (by omega)).mpr ?_)
      simpa [show i + 2 * k - 2 = i - 2 + 2 * k by omega] using hval
    · refine Or.inr (Or.inl ⟨hr_eq, fun j hj hp ↦ ?_⟩)
      obtain ⟨_, hp'⟩ := isPeakAtHeight_one_elev_zero_add_iff.mp hp
      exact hno (j - 2) (by omega) hp'
    · exact Or.inr (Or.inr (by omega))

/-- Prepending `(UD)^m = zigZag m` preserves `IsROverSDyck r s`. -/
theorem isROverSDyck_zigZag_add_iff {r s m : ℕ} {q : DyckWord} :
    IsROverSDyck r s (zigZag m + q) ↔ IsROverSDyck r s q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [zigZag_succ, add_assoc, ← elev_zero, isROverSDyck_elev_zero_add_iff, ih]

private theorem isROverSDyck_elev_add_iff_aux {r s k : ℕ} (hk : 1 ≤ k) {q : DyckWord} :
    IsROverSDyck r s (elev k + q) ↔
      IsROverSDyck r s q ∧
        k ≤ r ∧
          ((elev k + q).ConsecValleysAt 0 (ceilRatio k s r) (2 * k + 1) ∨
            (k = r ∧ ¬ HasOnePeak q) ∨
            q = 0) := by
  have hlen : (elev k + q).toList.length = 2 * k + 2 + q.toList.length := by
    have hadd : (elev k + q).toList = (elev k).toList ++ q.toList := rfl
    rw [hadd, List.length_append, length_toList_elev]
  have hno_peak_iff :
      (∀ j ≥ 2 * k + 1, ¬ (elev k + q).IsPeakAtHeight 1 j) ↔ ¬ HasOnePeak q := by
    rw [hasOnePeak_iff]
    constructor
    · intro hno ⟨j, hj⟩
      refine hno (2 * k + 2 + j) (by omega) ?_
      exact isPeakAtHeight_one_elev_add_iff.mpr (Or.inr ⟨by omega, by simpa using hj⟩)
    · intro hno j hj hp
      rcases isPeakAtHeight_one_elev_add_iff.mp hp with ⟨j₀, hj₀, rfl⟩ | ⟨_, hp'⟩
      · omega
      · exact hno ⟨j - (2 * k + 2), hp'⟩
  have hterm_iff : 2 * k + 2 = (elev k + q).toList.length ↔ q = 0 := by
    rw [hlen, ← semilength_eq_zero_iff, ← two_mul_semilength_eq_length]
    omega
  rw [isROverSDyck_def, isROverSDyck_def]
  constructor
  · rintro ⟨hmax, hblk⟩
    have hq_max : q.HeightBounded 2 := ((heightBounded_add_iff 2 (elev k) q).mp hmax).2
    have hm1 : IsMaximalOnePeakBlockAt (elev k + q) k 1 :=
      (isMaximalOnePeakBlockAt_elev_add_iff hk).mpr (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨hkr, h1_cases⟩ := hblk k 1 hm1
    have hhead :
        (elev k + q).ConsecValleysAt 0 (ceilRatio k s r) (2 * k + 1) ∨
          (k = r ∧ ¬ HasOnePeak q) ∨ q = 0 := by
      have hidx1 : 1 + 2 * k = 2 * k + 1 := by omega
      have hidx2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      rw [hidx1, hidx2, hno_peak_iff, hterm_iff] at h1_cases
      exact h1_cases
    refine ⟨⟨hq_max, fun m i hm ↦ ?_⟩, hkr, hhead⟩
    have hm_shift : IsMaximalOnePeakBlockAt (elev k + q) m (2 * k + 2 + i) :=
      (isMaximalOnePeakBlockAt_elev_add_iff hk).mpr (Or.inr ⟨by omega, by simpa using hm⟩)
    obtain ⟨hmr, hm_cases⟩ := hblk m (2 * k + 2 + i) hm_shift
    refine ⟨hmr, ?_⟩
    rcases hm_cases with hval | ⟨hr_eq, hno⟩ | hend
    · refine Or.inl ?_
      have hval' :=
        (consecValleysAt_zero_elev_add_shift (k := k) (i := 2 * k + 2 + i + 2 * m) (by omega)).mp
          hval
      simpa [show 2 * k + 2 + i + 2 * m - (2 * k + 2) = i + 2 * m by omega] using hval'
    · refine Or.inr (Or.inl ⟨hr_eq, fun j hj hp ↦ hno (2 * k + 2 + j) (by omega) ?_⟩)
      exact isPeakAtHeight_one_elev_add_iff.mpr (Or.inr ⟨by omega, by simpa using hp⟩)
    · exact Or.inr (Or.inr (by omega))
  · rintro ⟨⟨hq_max, hq_blk⟩, hkr, hhead⟩
    refine ⟨(heightBounded_add_iff 2 (elev k) q).mpr ⟨heightBounded_two_elev k, hq_max⟩,
      fun m i hm ↦ ?_⟩
    rcases (isMaximalOnePeakBlockAt_elev_add_iff hk).mp hm with ⟨rfl, rfl⟩ | ⟨hi_ge, hm'⟩
    · refine ⟨hkr, ?_⟩
      have hidx1 : 1 + 2 * m = 2 * m + 1 := by omega
      have hidx2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      rw [hidx1, hidx2, hno_peak_iff, hterm_iff]
      exact hhead
    · obtain ⟨hmr, hm_cases⟩ := hq_blk m (i - (2 * k + 2)) hm'
      refine ⟨hmr, ?_⟩
      rcases hm_cases with hval | ⟨hr_eq, hno⟩ | hend
      · refine Or.inl ((consecValleysAt_zero_elev_add_shift (by omega)).mpr ?_)
        simpa [show i + 2 * m - (2 * k + 2) = i - (2 * k + 2) + 2 * m by omega] using hval
      · refine Or.inr (Or.inl ⟨hr_eq, fun j hj hp ↦ ?_⟩)
        rcases isPeakAtHeight_one_elev_add_iff.mp hp with ⟨j₀, hj₀, rfl⟩ | ⟨_, hp'⟩
        · omega
        · exact hno (j - (2 * k + 2)) (by omega) hp'
      · exact Or.inr (Or.inr (by omega))

/-- **Prime-head decomposition of `IsROverSDyck`** for `1 ≤ k`: when `1 ≤ r`, `1 ≤ s`, and
`1 ≤ k`, `IsROverSDyck r s (elev k + q)` holds if and only if `k ≤ r` and either:
* `q = 0` (`elev k`),
* `k = r`, `q.semilength ≤ s - 1`, and `q = zigZag q.semilength`, or
* `q = zigZag (ceilRatio k s r - 1) + t` for a nonempty path `t` satisfying `IsROverSDyck r s t`. -/
theorem isROverSDyck_elev_add_iff {r s k : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hk : 1 ≤ k)
    {q : DyckWord} :
    IsROverSDyck r s (elev k + q) ↔
      k ≤ r ∧
        (q = 0 ∨
          (k = r ∧ q.semilength ≤ s - 1 ∧ q = zigZag q.semilength) ∨
          ∃ t : DyckWord, t ≠ 0 ∧ IsROverSDyck r s t ∧ q = zigZag (ceilRatio k s r - 1) + t) := by
  rw [isROverSDyck_elev_add_iff_aux hk]
  have hc_pos : 1 ≤ ceilRatio k s r := ceilRatio_pos hk hs hr
  constructor
  · rintro ⟨hq, hkr, hhead⟩
    refine ⟨hkr, ?_⟩
    have hmax : q.HeightBounded 2 := (isROverSDyck_def r s q).mp hq |>.1
    by_cases hhas : HasOnePeak q
    · have hq0 : q ≠ 0 := by
        rintro rfl
        exact not_hasOnePeak_zero hhas
      have hval : (elev k + q).ConsecValleysAt 0 (ceilRatio k s r) (2 * k + 1) := by
        rcases hhead with hval | ⟨_, hno⟩ | h0
        · exact hval
        · exact absurd hhas hno
        · exact absurd h0 hq0
      have hle : ceilRatio k s r ≤ leadingUDCount q + 1 :=
        (consecValleysAt_zero_after_elev_of_hasOnePeak hmax hhas).mp hval
      set t := zigZag (leadingUDCount q - (ceilRatio k s r - 1)) + leadingUDTail q
      have hq_eq : q = zigZag (ceilRatio k s r - 1) + t := by
        dsimp [t]
        rw [← add_assoc, ← zigZag_add,
          Nat.add_sub_of_le (by omega : ceilRatio k s r - 1 ≤ leadingUDCount q),
          zigZag_add_leadingUDTail]
      have ht_has : HasOnePeak t := by
        have hq_has := hhas
        rwa [hq_eq, hasOnePeak_zigZag_add_iff] at hq_has
      have ht_ne : t ≠ 0 := by
        rintro h0
        rw [h0] at ht_has
        exact not_hasOnePeak_zero ht_has
      have ht_dyck : IsROverSDyck r s t := by
        have hq_dyck := hq
        rwa [hq_eq, isROverSDyck_zigZag_add_iff] at hq_dyck
      exact Or.inr (Or.inr ⟨t, ht_ne, ht_dyck, hq_eq⟩)
    · have hq_ud : q = zigZag q.semilength :=
        not_not.mp (mt (hasOnePeak_iff_ne_zigZag hmax).mpr hhas)
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · have hsemi_pos : 1 ≤ q.semilength := by
          have hne : q.semilength ≠ 0 := semilength_eq_zero_iff.not.mpr hq0
          omega
        rcases le_or_gt (ceilRatio k s r) q.semilength with hle | hgt
        · set t := zigZag (q.semilength - (ceilRatio k s r - 1))
          have ht_ne : t ≠ 0 := by
            dsimp [t]
            exact mt zigZag_eq_zero_iff.mp (by omega)
          have hq_eq : q = zigZag (ceilRatio k s r - 1) + t := by
            dsimp [t]
            rw [← zigZag_add, Nat.add_sub_of_le (by omega)]
            exact hq_ud
          exact Or.inr (Or.inr ⟨t, ht_ne, isROverSDyck_zigZag r s _, hq_eq⟩)
        · have hnval : ¬ (elev k + q).ConsecValleysAt 0 (ceilRatio k s r) (2 * k + 1) := by
            rw [consecValleysAt_zero_after_elev_of_not_hasOnePeak hmax hhas]
            omega
          rcases hhead with hval | ⟨hkr_eq, _⟩ | h0
          · exact absurd hval hnval
          · rw [hkr_eq, ceilRatio_self hr] at hgt
            exact Or.inr (Or.inl ⟨hkr_eq, by omega, hq_ud⟩)
          · exact absurd h0 hq0
  · rintro ⟨hkr, rfl | ⟨hkr_eq, hsemi_le, hq_ud⟩ | ⟨t, ht_ne, ht_dyck, rfl⟩⟩
    · exact ⟨isROverSDyck_zero r s, hkr, Or.inr (Or.inr rfl)⟩
    · refine ⟨hq_ud ▸ isROverSDyck_zigZag r s q.semilength, hkr, Or.inr (Or.inl ⟨hkr_eq, ?_⟩)⟩
      rw [hq_ud]
      exact not_hasOnePeak_zigZag _
    · have hq_dyck : IsROverSDyck r s (zigZag (ceilRatio k s r - 1) + t) :=
        isROverSDyck_zigZag_add_iff.mpr ht_dyck
      have hq_max : (zigZag (ceilRatio k s r - 1) + t).HeightBounded 2 :=
        (isROverSDyck_def r s _).mp hq_dyck |>.1
      refine ⟨hq_dyck, hkr, Or.inl ?_⟩
      by_cases hhas : HasOnePeak (zigZag (ceilRatio k s r - 1) + t)
      · rw [consecValleysAt_zero_after_elev_of_hasOnePeak hq_max hhas,
          leadingUDCount_zigZag_add]
        omega
      · rw [consecValleysAt_zero_after_elev_of_not_hasOnePeak hq_max hhas, semilength_add,
          semilength_zigZag]
        have ht_semi : t.semilength ≠ 0 := semilength_eq_zero_iff.not.mpr ht_ne
        omega

/-- Any single elevated block `elev t` with `t ≤ r` belongs to $\mathcal{D}^{r/s}$ (Bullet 3
realizability). -/
theorem isROverSDyck_elev_of_le {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : t ≤ r) :
    IsROverSDyck r s (elev t) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [elev_zero, ← zigZag_one]
    exact isROverSDyck_zigZag r s 1
  · rw [← add_zero (elev t), isROverSDyck_elev_add_iff hr hs (by omega)]
    exact ⟨ht, Or.inl rfl⟩

/-- For `1 ≤ r`, `1 ≤ s`, and `2 ≤ n ≤ r + s`, the prefix factor `rOverSPrefixFactor r n` satisfies
`IsROverSDyck r s`. -/
theorem isROverSDyck_rOverSPrefixFactor {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn2 : 2 ≤ n)
    (hn : n ≤ r + s) :
    IsROverSDyck r s (rOverSPrefixFactor r n) := by
  rw [rOverSPrefixFactor_def]
  split_ifs with h
  · exact isROverSDyck_elev_of_le hr hs (by omega)
  · refine (isROverSDyck_elev_add_iff hr hs hr (q := zigZag (n - 1 - r))).mpr
      ⟨le_rfl, Or.inr (Or.inl ⟨rfl, ?_, by simp⟩)⟩
    rw [semilength_zigZag]
    omega

/-- For `1 ≤ r`, `1 ≤ s`, `1 ≤ p ≤ r`, and `t ≠ 0`, `rOverSBlockFactor r s p + t` satisfies
`IsROverSDyck r s` if and only if `t` does. -/
theorem isROverSDyck_rOverSBlockFactor_add_iff {r s p : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hp1 : 1 ≤ p) (hpr : p ≤ r) {t : DyckWord} (ht : t ≠ 0) :
    IsROverSDyck r s (rOverSBlockFactor r s p + t) ↔ IsROverSDyck r s t := by
  rw [rOverSBlockFactor_def, add_assoc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hq := ((isROverSDyck_elev_add_iff_aux hp1).mp h).1
    exact isROverSDyck_zigZag_add_iff.mp hq
  · exact (isROverSDyck_elev_add_iff hr hs hp1).mpr ⟨hpr, Or.inr (Or.inr ⟨t, ht, h, rfl⟩)⟩

/-! ### Concrete benchmark examples for $q = 4/5$ (Section 3.2, lines 195–196) -/

/-- The Dyck path $P = UUDUDDUDUD = U(UD)^2 D \cdot (UD)^2$ of semilength `5`, which is disallowed
for $q = 4/5$ because its block of $p = 2 < 4$ consecutive `1`-peaks is followed by only `2`
consecutive `0`-valleys whereas $\lceil 2 \cdot 5 / 4 \rceil = 3$ are required (line 195). -/
def exampleDisallowedFourFifths : DyckWord :=
  elev 2 + zigZag 2

/-- Definitional expansion of `exampleDisallowedFourFifths`. -/
theorem exampleDisallowedFourFifths_def :
    exampleDisallowedFourFifths = elev 2 + zigZag 2 := by
  rw [exampleDisallowedFourFifths]

/-- Explicit step list $UUDUDDUDUD$ of `exampleDisallowedFourFifths`. -/
theorem toList_exampleDisallowedFourFifths :
    exampleDisallowedFourFifths.toList = [U, U, D, U, D, D, U, D, U, D] := by
  rw [exampleDisallowedFourFifths_def, toList_elev_add_zigZag]
  simp [List.replicate]

@[simp]
theorem semilength_exampleDisallowedFourFifths :
    exampleDisallowedFourFifths.semilength = 5 := by
  rw [exampleDisallowedFourFifths_def, semilength_add, semilength_elev, semilength_zigZag]

/-- For $q = 4/5$, $P = UUDUDDUDUD$ does not belong to $\mathcal{D}_5^{4/5}$ (line 195). -/
theorem not_isROverSDyck_exampleDisallowedFourFifths :
    ¬ IsROverSDyck 4 5 exampleDisallowedFourFifths := by
  rw [exampleDisallowedFourFifths_def,
    isROverSDyck_elev_add_iff (by decide) (by decide) (by decide)]
  rintro ⟨_, h0 | ⟨h24, _⟩ | ⟨t, ht_ne, _, heq⟩⟩
  · have := zigZag_eq_zero_iff.mp h0
    omega
  · omega
  · have hceil : ceilRatio 2 5 4 = 3 := by rw [ceilRatio_def]
    rw [hceil] at heq
    have hsemi := congrArg semilength heq
    rw [semilength_add, semilength_zigZag] at hsemi
    have ht0 : t = 0 := semilength_eq_zero_iff.mp (by omega)
    exact ht_ne ht0

/-- The Dyck path $P = UUDUDUDUDDUDUDUD = U(UD)^4 D \cdot (UD)^3$ of semilength `8`, which is
allowed for $q = 4/5$ because its rightmost block of $r = 4$ consecutive `1`-peaks is permitted to
be followed by $3 < 5$ consecutive `0`-valleys (line 196). -/
def exampleAllowedFourFifths : DyckWord :=
  elev 4 + zigZag 3

/-- Definitional expansion of `exampleAllowedFourFifths`. -/
theorem exampleAllowedFourFifths_def :
    exampleAllowedFourFifths = elev 4 + zigZag 3 := by
  rw [exampleAllowedFourFifths]

/-- Explicit step list $UUDUDUDUDDUDUDUD$ of `exampleAllowedFourFifths`. -/
theorem toList_exampleAllowedFourFifths :
    exampleAllowedFourFifths.toList = [U, U, D, U, D, U, D, U, D, D, U, D, U, D, U, D] := by
  rw [exampleAllowedFourFifths_def, toList_elev_add_zigZag]
  simp [List.replicate]

@[simp]
theorem semilength_exampleAllowedFourFifths :
    exampleAllowedFourFifths.semilength = 8 := by
  rw [exampleAllowedFourFifths_def, semilength_add, semilength_elev, semilength_zigZag]

/-- For $q = 4/5$, $P = UUDUDUDUDDUDUDUD$ belongs to $\mathcal{D}_8^{4/5}$ (line 196). -/
theorem isROverSDyck_exampleAllowedFourFifths :
    IsROverSDyck 4 5 exampleAllowedFourFifths := by
  rw [exampleAllowedFourFifths_def, isROverSDyck_elev_add_iff (by decide) (by decide) (by decide)]
  refine ⟨le_rfl, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)⟩ <;> simp

end Papers.arxiv_2406_16394

end
